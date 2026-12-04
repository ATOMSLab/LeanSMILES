/-
Copyright (c) 2026 Tyler Josephson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Josephson, Kevin Ishimwe, Samiha Sharlin
-/
import LeanSMILES.SMILES.Canon
import LeanSMILES.Chem.Graph
import LeanSMILES.Chem.Charge
import LeanSMILES.Fingerprint.Morgan
import LeanSMILES.Aromaticity.Perceive
import LeanSMILES.Depict.Svg
import LeanSMILES.Data.CSVparser
import LeanLearn.Regression.SparseRidge
import LeanLearn.Regression.RidgeFloat
import LeanLearn.Regression.OLSFloat
import LeanLearn.Regression.Metrics
import LeanLearn.Regression.Solvers
import LeanLearn.Regression.Certificates
import LeanLearn.Regression.SparseProblem
import LeanLearn.Plot.Parity
import Pipelines.Representation
import Pipelines.Pipeline
import Pipelines.Certificates
import Pipelines.Data
import Lean.Data.Json

/-!
# The web API's Lean worker

One long-lived process behind `server/`: it reads one request per line on
stdin (`parse`, `tanimoto`, `dataset`, `fit`, tab-separated) and answers each
with one line `__JSON_START__{...}__JSON_END__`, in order, after announcing
`__WORKER_READY__`. `server/workers/leanWorker.js` spawns it, queues requests
and caches answers. Build it with `lake build worker`; the binary is
`.lake/build/bin/worker`. Compiled, not interpreted: everything the interpreter
page and the Regression page compute runs here as native code.
-/

open LeanSMILES LeanSMILES.SMILES LeanSMILES.Molecule Lean
open LeanLearn LeanLearn.Regression LeanLearn.Plot Pipelines

/-- How the interpreter page labels one SMILES token: an atom's own SMILES, a bond's symbol,
or a short tag such as `ring 1`. -/
def tokenLabel (t : Token) : String :=
  match t.kind with
  | .atom a => a.toSmiles
  | .bond k => k.symbol
  | .dirBond d => d.toChar.toString
  | .dot => "."
  | .branchOpen => "("
  | .branchClose => ")"
  | .ring k => s!"ring {k}"

/-- The lowercase name of a bond kind, as the API's `bonds[].kind` field spells it. -/
def bondKindName : BondKind → String
  | .single => "single"
  | .double => "double"
  | .triple => "triple"
  | .quadruple => "quadruple"
  | .aromatic => "aromatic"

/-- A rational as the API prints it: `num/den`, or just `num` when the denominator is 1. -/
def ratStr (q : ℚ) : String :=
  if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

/-- `x` in scientific notation with `digits` decimals in the mantissa: `2.61e-9`. -/
def sci (x : Float) (digits : Nat := 2) : String :=
  if x == 0 || !x.isFinite then s!"{x}" else
    let e := (Float.log10 x.abs).floor
    let mant := x / (10 : Float) ^ e
    let (mant, e) := if 10 ≤ mant.abs then (mant / 10, e + 1) else (mant, e)
    s!"{fixed mant digits}e{e.toInt64.toInt}"

/-- Split an optional `e`/`E` exponent off a trimmed numeric string, returning `(mantissa, exp)`
or `none` if the exponent is malformed. -/
def splitExponent? (s : String) : Option (String × Int) :=
  let parts := (s.replace "E" "e").splitOn "e"
  match parts with
  | [m] => some (m, 0)
  | [m, eStr] =>
    if m.isEmpty || eStr.isEmpty then none else
    let eNeg := eStr.startsWith "-"
    let eBody :=
      if eNeg || eStr.startsWith "+" then (eStr.drop 1).toString else eStr
    match eBody.toNat? with
    | some k => some (m, if eNeg then -(k : Int) else (k : Int))
    | none => none
  | _ => none

/-- A decimal or scientific-notation number such as `-3.3`, `+1.25`, `.5` or `1.5e-4` as a `Float`;
`none` when blank or malformed. -/
def parseSigned? (s : String) : Option Float := do
  let s := s.trimAscii.toString
  if s.isEmpty then failure
  let (mantStr, exp) ← splitExponent? s
  let neg := mantStr.startsWith "-"
  let body :=
    if neg || mantStr.startsWith "+" then (mantStr.drop 1).toString else mantStr
  if body.isEmpty || body == "." then failure
  let (digits, fracLen) ← match body.splitOn "." with
    | [i, f] => some (i ++ f, f.length)
    | [i] => some (i, 0)
    | _ => none
  let n ← digits.toNat?
  let netExp : Int := exp - (fracLen : Int)
  let mag : Float :=
    if netExp ≥ 0 then Float.ofScientific n false netExp.toNat
    else Float.ofScientific n true (-netExp).toNat
  return if neg then -mag else mag

/-- The numbers `parseSigned?` reads, read exactly as a rational instead; malformed input
gives `0` rather than failing. -/
def parseRat (s : String) : ℚ :=
  let s := s.trimAscii.toString
  match splitExponent? s with
  | none => 0
  | some (mantStr, exp) =>
    let neg := mantStr.startsWith "-"
    let body :=
      if neg || mantStr.startsWith "+" then (mantStr.drop 1).toString else mantStr
    let baseQ : ℚ := match body.splitOn "." with
      | [i, f] =>
        let num : ℕ := (i ++ f).toNat?.getD 0
        let den : ℕ := 10 ^ f.length
        (num : ℚ) / den
      | [i] => (i.toNat?.getD 0 : ℚ)
      | _ => 0
    let powQ : ℚ :=
      if exp ≥ 0 then ((10 : ℕ) ^ exp.toNat : ℚ)
      else 1 / ((10 : ℕ) ^ (-exp).toNat : ℚ)
    let q := baseQ * powQ
    if neg then -q else q

/-- What `runParse` reports about one molecule, computed once by `buildMolSnap`: canonical
form, fingerprint, 2D depiction, and the JSON tables of atoms, bonds and bond orders. -/
structure MolSnap where
  /-- The canonical SMILES. -/
  canon : String
  /-- The molecular formula in Hill order (`hillFormula`). -/
  formula : String
  /-- The on-bits of the Morgan fingerprint (`Mol.morganBits` at its defaults). -/
  bits : List ℕ
  /-- Hydrogens summed over all atoms (`Atom.totalH`). -/
  totalH : ℕ
  /-- The number of symmetry classes of the initial atom ranks. -/
  symClasses : ℕ
  /-- The 2D depiction as an SVG document. -/
  svgStr : String
  /-- The same 2D layout as a V2000 MolBlock. -/
  molBlk : String
  /-- The layout's atom coordinates, one `{x, y}` object per atom. -/
  coordsJson : Array Json
  /-- One object per atom: element, degree, hydrogens, charge, ring membership and ranks. -/
  atomsJson : Array Json
  /-- One object per bond: its two endpoints and its kind. -/
  bondsJson : Array Json
  /-- The bond-order matrix, row by row, each entry printed by `ratStr`. -/
  matJson : Array Json
  /-- The valence check as JSON: `ok`, and on failure the first bad atom, its message, the
  charge that would fix it, and every invalid atom. -/
  valenceStatus : Json
  /-- The valence check as the interpreter's log shows it: `Except.ok ()` or the first error. -/
  valenceLog : String
  /-- The 2D layout itself, kept so the aromatized molecule can reuse it. -/
  pos : Array Depict.Pt

/-- The molecular formula in Hill order: `C`, then `H`, then the other elements alphabetically
(all alphabetically when there is no carbon), with implicit hydrogens counted; `—` when empty. -/
def hillFormula (M : Mol) : String := Id.run do
  let mut counts : List (String × ℕ) := []
  let addCount (tbl : List (String × ℕ)) (sym : String) (k : ℕ) : List (String × ℕ) :=
    if k == 0 then tbl
    else if tbl.any (·.1 == sym) then
      tbl.map fun (s, c) ↦ if s == sym then (s, c + k) else (s, c)
    else tbl ++ [(sym, k)]
  for i in List.finRange M.n do
    let a := M.mol.atom i
    let sym := match a.element with | some e => e.symbol | none => "*"
    if sym == "H" then
      counts := addCount counts "H" (1 + a.totalH)
    else
      counts := addCount counts sym 1
      counts := addCount counts "H" a.totalH
  if counts.isEmpty then return "—"
  let hasC := counts.any (·.1 == "C")
  let sorted := counts.mergeSort fun (a, _) (b, _) ↦
    if hasC then
      if a == "C" then true
      else if b == "C" then false
      else if a == "H" then true
      else if b == "H" then false
      else a ≤ b
    else a ≤ b
  return String.join (sorted.map fun (sym, c) ↦ if c == 1 then sym else s!"{sym}{c}")

/-- Checks atom `i` of `w` against the valence table the way `Work.implicitHs` reads it: the
atom passes when some allowed valence is at least its explicit valence. Returns the explicit
valence, the largest allowed valence, whether the atom passes, and for a failing atom the first
formal charge among `+1, -1, +2, -2` that makes its valence allowed (none is tried for an atom
of the first two periods with valence above 4). -/
def atomValenceCheck (w : Aromaticity.Work) (i : ℕ) : ℕ × ℕ × Bool × Option ℤ := Id.run do
  let wa := w.atoms[i]!
  let ev := w.explicitValence i
  let mut eff := Aromaticity.Work.effectiveZ wa
  let mut evCheck : ℤ := ev
  if Aromaticity.Work.canBeHypervalent wa eff then
    eff := wa.z
    evCheck := evCheck - wa.charge
  let allowed := Aromaticity.valences eff
  let allowedMax := allowed.getLast?.getD ev
  let ok := allowed.isEmpty || allowed.any (evCheck ≤ ·)
  if ok then
    return (ev, allowedMax, true, none)
  let mut suggested : Option ℤ := none
  if !(wa.z ≤ 10 && 4 < ev) then
    for c in ([1, -1, 2, -2] : List ℤ) do
      if suggested.isNone then
        let wa' : Aromaticity.WAtom := { wa with charge := c }
        if (Aromaticity.valences (Aromaticity.Work.effectiveZ wa')).contains ev then
          suggested := some c
  return (ev, allowedMax, false, suggested)

/-- One atom that fails `atomValenceCheck`: index, symbol, formal charge, explicit valence,
largest allowed valence, and the charge that would fix it. -/
abbrev BadValence := ℕ × String × ℤ × ℕ × ℕ × Option ℤ

/-- The message shown for an atom that fails the valence check. -/
def BadValence.message : BadValence → String
  | (k, s, kc, v, _, some c) =>
    s!"atom {k} ({s}) has valence {v} with charge {signedString kc}; \
      expected formal charge {signedString c}"
  | (k, s, _, v, mx, none) => s!"atom {k} ({s}) has valence {v}; maximum allowed for {s} is {mx}"

/-- Everything the interpreter shows for one molecule. The 2D layout is the expensive step
(hundreds of stress-majorisation sweeps): pass one made for the same skeleton as `pos?`. -/
def buildMolSnap (M : Mol) (pos? : Option (Array Depict.Pt) := none) : MolSnap :=
  let inRing := M.mol.inRingVector
  let B := M.mol.toBondMatrix
  let canon := M.canonicalSmiles
  let formula := hillFormula M
  let bits := M.morganBits
  let totalH := ((List.finRange M.n).map fun i ↦ (M.mol.atom i).totalH).sum
  let dg := Depict.Graph.ofMol M
  let pos := match pos? with | some p => p | none => Depict.layout dg
  let svgStr := (Depict.svgWith dg pos 36).render
  let molBlk := Depict.molBlockWith dg pos
  let initRanks := M.mol.toMolData.initialRanks
  let symClasses := numClasses initRanks
  let canonRanks := M.mol.canonicalRanks
  let canonPerm := M.mol.canonicalPerm
  let work := (Aromaticity.Work.ofMolecule M.mol).freezeHs.cleanUp
  let coordsJson : Array Json := pos.map fun (p : Float × Float) ↦
    Json.mkObj [("x", toJson p.1), ("y", toJson p.2)]
  let atomsJson : Array Json := (List.finRange M.n).toArray.map fun i ↦
    let a := M.mol.atom i
    let sym := match a.element with | some e => e.symbol | none => "*"
    let (ev, allowedMax, valOk, sugChg) := atomValenceCheck work i.val
    let chgOk := decide a.chargeConsistent
    let stereoJson : Json := match M.mol.stereo[i] with
      | some (.tetra _) => toJson "tetrahedral"
      | some (.planar _) => toJson "planar"
      | none => Json.null
    Json.mkObj [
      ("idx", toJson i.val),
      ("raw", toJson a.toSmiles),
      ("symbol", toJson sym),
      ("degree", toJson (M.mol.degree i)),
      ("totalH", toJson a.totalH),
      ("charge", toJson a.charge),
      ("aromatic", toJson a.aromatic),
      ("stereo", stereoJson),
      ("inRing", toJson inRing[i]),
      ("symmetryRank", toJson initRanks[i]),
      ("canonicalRank", toJson canonRanks[i]),
      ("canonicalIdx", toJson (canonPerm i).val),
      ("explicitValence", toJson ev),
      ("allowedValence", toJson allowedMax),
      ("valenceOk", toJson valOk),
      ("chargeOk", toJson chgOk),
      ("suggestedCharge", match sugChg with | some c => toJson c | none => Json.null)
    ]
  let badValences : List BadValence := (List.finRange M.n).filterMap fun i ↦
    let a := M.mol.atom i
    let sym := match a.element with | some e => e.symbol | none => "*"
    let (ev, allowedMax, valOk, sugChg) := atomValenceCheck work i.val
    if valOk then none else some (i.val, sym, a.charge, ev, allowedMax, sugChg)
  let chargeJson : Option ℤ → Json := fun | some c => toJson c | none => Json.null
  let (valenceStatus, valenceLog) := match badValences with
    | [] => (Json.mkObj [("ok", toJson true)], "Except.ok ()")
    | first :: _ =>
      let itemsJson : Array Json := badValences.toArray.map fun bad ↦
        Json.mkObj [
          ("atomIdx", toJson bad.1),
          ("symbol", toJson bad.2.1),
          ("explicitValence", toJson bad.2.2.2.1),
          ("allowedValence", toJson bad.2.2.2.2.1),
          ("suggestedCharge", chargeJson bad.2.2.2.2.2),
          ("message", toJson bad.message)
        ]
      (Json.mkObj [
        ("ok", toJson false),
        ("atomIdx", toJson first.1),
        ("suggestedCharge", chargeJson first.2.2.2.2.2),
        ("message", toJson first.message),
        ("invalidAtoms", toJson itemsJson)
      ], s!"Except.error \"{first.message}\"")
  let bondsJson : Array Json := M.mol.bonds.toArray.map fun (b : Bond M.n) ↦
    Json.mkObj [
      ("src", toJson b.src.val),
      ("dst", toJson b.dst.val),
      ("kind", toJson (bondKindName b.kind)),
      ("dir", match b.dir with | some d => toJson d.toChar.toString | none => Json.null)
    ]
  let matJson : Array Json := (List.finRange M.n).toArray.map fun i ↦
    toJson ((List.finRange M.n).toArray.map fun j ↦ ratStr (B i j))
  { canon, formula, bits, totalH, symClasses, svgStr, molBlk, coordsJson, atomsJson, bondsJson,
    matJson, valenceStatus, valenceLog, pos }

/-- Answer a `parse` request: tokenize and parse the SMILES, and print the molecule, its charge
check and its aromatized form as one JSON line, or the tokenizer's or parser's error. -/
def runParse (s : String) : IO Unit := do
  match tokenize s, parse s with
  | .ok toks, .ok M =>
    let snap := buildMolSnap M
    let toksJson : Array Json := toks.map fun (t : Token) ↦
      Json.mkObj [("pos", toJson t.pos), ("show", toJson (tokenLabel t))]
    let (chargeStatus, chargeLog) := match M.mol.firstBadCharge, M.checkCharges with
      | _, .ok () => (Json.mkObj [("ok", toJson true)], "Except.ok ()")
      | some idx, .error msg =>
        (Json.mkObj [("ok", toJson false), ("atomIdx", toJson idx.val), ("message", toJson msg)],
          s!"Except.error \"{msg}\"")
      | none, .error msg =>
        (Json.mkObj [("ok", toJson false), ("message", toJson msg)], s!"Except.error \"{msg}\"")
    let (aromStatus, aromLog) := match M.aromatize with
      | .ok MA =>
        -- aromatization changes bond kinds, not the skeleton: reuse the layout
        let snapA := buildMolSnap MA (some snap.pos)
        let toksJsonA : Array Json := match tokenize snapA.canon with
          | .ok ts => ts.map fun (t : Token) ↦
            Json.mkObj [("pos", toJson t.pos), ("show", toJson (tokenLabel t))]
          | .error _ => toksJson
        (Json.mkObj [
          ("ok", toJson true),
          ("canonicalSmiles", toJson snapA.canon),
          ("formula", toJson snapA.formula),
          ("isNormal", toJson MA.isNormal),
          ("symmetryClasses", toJson snapA.symClasses),
          ("totalHydrogens", toJson snapA.totalH),
          ("svg", toJson snapA.svgStr),
          ("molBlock", toJson snapA.molBlk),
          ("coordinates", toJson snapA.coordsJson),
          ("atoms", toJson snapA.atomsJson),
          ("bonds", toJson snapA.bondsJson),
          ("adjMatrix", toJson snapA.matJson),
          ("tokens", toJson toksJsonA),
          ("morganBits", toJson snapA.bits)
        ], s!"Except.ok \"{snapA.canon}\"")
      | .error msg =>
        (Json.mkObj [("ok", toJson false), ("message", toJson msg)], s!"Except.error \"{msg}\"")
    let logs : Array String := #[
      s!"tokenize \"{s}\" --> Except.ok ({toks.size} tokens)",
      s!"parse \"{s}\" --> Except.ok (Molecule {M.n} : {M.n} atoms, {M.mol.numBonds} bonds, \
        {snap.totalH} H)",
      s!"numClasses M.mol.toMolData.initialRanks --> {snap.symClasses} symmetry classes",
      s!"(Mol.ofSmiles! \"{s}\").canonicalSmiles --> \"{snap.canon}\"",
      s!"(Depict.svgWith dg pos 36).render --> 2D SVG ({snap.svgStr.length} chars) \
        + V2000 MolBlock",
      s!"M.checkCharges --> {chargeLog}",
      s!"M.checkValence --> {snap.valenceLog}",
      s!"M.aromatize --> {aromLog}",
      s!"M.morganBits 2 --> {snap.bits} ({snap.bits.length} on-bits)"
    ]
    let out := Json.mkObj [
      ("ok", toJson true),
      ("smiles", toJson s),
      ("canonicalSmiles", toJson snap.canon),
      ("formula", toJson snap.formula),
      ("svg", toJson snap.svgStr),
      ("molBlock", toJson snap.molBlk),
      ("coordinates", toJson snap.coordsJson),
      ("n", toJson M.n),
      ("numBonds", toJson M.mol.numBonds),
      ("totalHydrogens", toJson snap.totalH),
      ("isNormal", toJson M.isNormal),
      ("symmetryClasses", toJson snap.symClasses),
      ("chargeCheck", chargeStatus),
      ("valenceCheck", snap.valenceStatus),
      ("aromatized", aromStatus),
      ("tokens", toJson toksJson),
      ("atoms", toJson snap.atomsJson),
      ("bonds", toJson snap.bondsJson),
      ("adjMatrix", toJson snap.matJson),
      ("morganBits", toJson snap.bits),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  | _, .error e =>
    let logs : Array String := #[
      s!"parse \"{s}\" --> Except.error ({reprStr e})",
      s!"-- {toString e}"
    ]
    let out := Json.mkObj [
      ("ok", toJson false),
      ("error", toJson (toString e)),
      ("constructor", toJson (reprStr e)),
      ("isGrammarDeviation", toJson e.isGrammarDeviation),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  | .error e, _ =>
    let logs : Array String := #[
      s!"tokenize \"{s}\" --> Except.error ({reprStr e})",
      s!"-- {toString e}"
    ]
    let out := Json.mkObj [
      ("ok", toJson false),
      ("error", toJson (toString e)),
      ("constructor", toJson (reprStr e)),
      ("isGrammarDeviation", toJson e.isGrammarDeviation),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"

/-- Build the JSON fields for a Tanimoto comparison of two parsed molecules `mA` and `mB`. -/
def buildTanimotoFields (sA sB : String) (mA mB : Mol) : List (String × Json) × Array String :=
  let bitsA := mA.morganBits
  let bitsB := mB.morganBits
  let shared := bitsA.filter bitsB.contains
  let unionCount := bitsA.length + bitsB.length - shared.length
  let q := tanimoto bitsA bitsB
  let score : Float := if unionCount == 0 then 0.0 else shared.length.toFloat / unionCount.toFloat
  let logs : Array String := #[
    s!"(Mol.ofSmiles! \"{sA}\").morganBits --> {bitsA.length} bits",
    s!"(Mol.ofSmiles! \"{sB}\").morganBits --> {bitsB.length} bits",
    s!"tanimoto bitsA bitsB --> {q.num} / {q.den} ({shared.length} shared of {unionCount} union)"
  ]
  ([
    ("molA", Json.mkObj [
      ("smiles", toJson sA),
      ("canonicalSmiles", toJson mA.canonicalSmiles),
      ("morganBits", toJson bitsA)
    ]),
    ("molB", Json.mkObj [
      ("smiles", toJson sB),
      ("canonicalSmiles", toJson mB.canonicalSmiles),
      ("morganBits", toJson bitsB)
    ]),
    ("sharedBits", toJson shared),
    ("intersection", toJson shared.length),
    ("union", toJson unionCount),
    ("rational", toJson s!"{q.num} / {q.den}"),
    ("tanimoto", toJson score)
  ], logs)

/-- Answer a `tanimoto` request: the Morgan fingerprints of two SMILES, their shared bits, and
their Tanimoto similarity, both exact (`num / den`) and as a `Float` score (plus `aromatized`
when both inputs aromatize, or using the aromatized molecules directly when `sanitized = true`). -/
def runTanimoto (sA sB : String) (sanitized : Bool := false) : IO Unit := do
  match parse sA, parse sB with
  | .ok mA, .ok mB =>
    let aromFields? : Option (List (String × Json) × Array String) :=
      match mA.aromatize, mB.aromatize with
      | .ok mAA, .ok mBA => some (buildTanimotoFields sA sB mAA mBA)
      | _, _ => none
    let (primaryFields, logs) :=
      match sanitized, aromFields? with
      | true, some af => af
      | _, _ => buildTanimotoFields sA sB mA mB
    let aromJson : Json := match aromFields? with
      | some (af, _) => Json.mkObj (("ok", toJson true) :: af)
      | none => Json.mkObj [("ok", toJson false)]
    let out := Json.mkObj (
      ("ok", toJson true) ::
      primaryFields ++ [
        ("aromatized", aromJson),
        ("logs", toJson logs)
      ]
    )
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  | .error e, _ =>
    let logs : Array String := #[
      s!"parse \"{sA}\" --> Except.error ({reprStr e})",
      s!"-- {toString e}"
    ]
    let out := Json.mkObj [
      ("ok", toJson false),
      ("error", toJson s!"Molecule A: {toString e}"),
      ("constructor", toJson (reprStr e)),
      ("isGrammarDeviation", toJson e.isGrammarDeviation),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  | _, .error e =>
    let logs : Array String := #[
      s!"parse \"{sB}\" --> Except.error ({reprStr e})",
      s!"-- {toString e}"
    ]
    let out := Json.mkObj [
      ("ok", toJson false),
      ("error", toJson s!"Molecule B: {toString e}"),
      ("constructor", toJson (reprStr e)),
      ("isGrammarDeviation", toJson e.isGrammarDeviation),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"

/-- Answer a `dataset` request: for `delaney` the first 30 rows of the Delaney CSV, for any other
id the first 25 of the thermophysical-properties CSV, each with its canonical SMILES. -/
def runDataset (datasetId : String) : IO Unit := do
  if datasetId == "delaney" then
    let path := "datasets/delaney-processed.csv"
    let records := CSVparser.load path
    let raw ← IO.FS.readFile path
    let lines := (raw.splitOn "\n").map (fun l ↦ (l.dropEndWhile (· == '\r')).toString)
      |>.drop 1 |>.filter (fun l ↦ !l.trimAscii.isEmpty)
    let slice := (lines.zip records.toList).take 30
    let rowsJson : Array Json := slice.toArray.map fun (line, recMol) ↦
      let cells := CSVparser.splitLine line
      let name := (cells.getD 0 "").trimAscii.toString
      let logS := recMol.get .measuredLogSolubility
      let (atoms, bonds, canon) := match parse recMol.smiles with
        | .ok M => (M.n, M.mol.numBonds, M.canonicalSmiles)
        | .error _ => (0, 0, recMol.smiles)
      Json.mkObj [
        ("name", toJson name),
        ("smiles", toJson recMol.smiles),
        ("canonicalSmiles", toJson canon),
        ("atoms", toJson atoms),
        ("bonds", toJson bonds),
        ("metricLabel", toJson "Measured LogS"),
        ("metricValue", toJson logS)
      ]
    let logs : Array String := #[
      s!"let records := CSVparser.load \"{path}\" --> {records.size} molecules",
      s!"records[0] --> {reprStr (records.getD 0 default)}",
      s!"records.map (Mol.ofSmiles! ·.smiles).canonicalSmiles --> {rowsJson.size} rows evaluated"
    ]
    let out := Json.mkObj [
      ("ok", toJson true),
      ("datasetId", toJson datasetId),
      ("totalCount", toJson records.size),
      ("rows", toJson rowsJson),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  else
    let path := "datasets/ThermoPropertiesSMILES.csv"
    let raw ← IO.FS.readFile path
    let lines := (raw.splitOn "\n").map (fun l ↦ (l.dropEndWhile (· == '\r')).toString)
      |>.drop 1 |>.filter (fun l ↦ !l.trimAscii.isEmpty)
    let slice := lines.take 25
    let rowsJson : Array Json := slice.toArray.map fun line ↦
      let cells := CSVparser.splitLine line
      let name := (cells.getD 0 "").trimAscii.toString
      let mw := (cells.getD 1 "").trimAscii.toString
      let bp := (cells.getD 4 "").trimAscii.toString
      let smi := (cells.getD 7 "").trimAscii.toString
      let (atoms, bonds, canon) := match parse smi with
        | .ok M => (M.n, M.mol.numBonds, M.canonicalSmiles)
        | .error _ => (0, 0, smi)
      Json.mkObj [
        ("name", toJson name),
        ("smiles", toJson smi),
        ("canonicalSmiles", toJson canon),
        ("atoms", toJson atoms),
        ("bonds", toJson bonds),
        ("metricLabel", toJson s!"BP (K) · MW {mw}"),
        ("metricValue", toJson bp)
      ]
    let logs : Array String := #[
      s!"CSVparser.splitLine \"{path}\" --> {lines.length} fluid compounds",
      s!"slice.map (Mol.ofSmiles! ·).canonicalSmiles --> {rowsJson.size} molecules evaluated"
    ]
    let out := Json.mkObj [
      ("ok", toJson true),
      ("datasetId", toJson "thermo"),
      ("totalCount", toJson lines.length),
      ("rows", toJson rowsJson),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"

/-- One usable row of a fit TSV: the parsed molecule, its fingerprint, and the target read both
as a `Float` and exactly as a rational. -/
structure FitSample where
  /-- The compound name from the row's first column. -/
  name : String
  /-- The row's SMILES, trimmed. -/
  smiles : String
  /-- The molecule the SMILES parses to. -/
  mol : Mol
  /-- `mol` aromatized (`mol` itself if that fails): what the fingerprint and the
  certified pipeline's descriptors are read from. -/
  aro : Mol
  /-- The on-bits of the Morgan fingerprint of `aro` (radius 2, 2048 bits). -/
  bits : Array ℕ
  /-- The target as a `Float` (`parseSigned?`). -/
  yFloat : Float
  /-- The same target read exactly (`parseRat`). -/
  yRat : ℚ
  /-- Whether the row is held out for testing: its split column, or every fifth line when that
  column is neither `train` nor `test`. -/
  isTest : Bool

instance : Inhabited FitSample := ⟨⟨"", "", Mol.empty, Mol.empty, #[], 0.0, 0, false⟩⟩

/-- Read and featurize a fit TSV (`name, smiles, target, split`): the samples, and one message
per row whose SMILES or target fails to parse. The last nine files read stay in `cacheRef`. -/
def loadSamplesCached (cacheRef : IO.Ref (List (String × Array FitSample × Array String)))
    (tsvPath : String) : IO (Array FitSample × Array String) := do
  let cache ← cacheRef.get
  match cache.find? (·.1 == tsvPath) with
  | some (_, s, sk) => return (s, sk)
  | none =>
    let raw ← IO.FS.readFile tsvPath
    let lines := (raw.splitOn "\n").map (fun l ↦ (l.dropEndWhile (· == '\r')).toString)
      |>.filter (fun l ↦ !l.trimAscii.isEmpty)
    let mut samples : Array FitSample := #[]
    let mut skipped : Array String := #[]
    for (line, idx) in lines.zipIdx do
      let parts := line.splitOn "\t"
      match parts with
      | name :: smi :: yStr :: rest =>
        let sp := (rest.head?.getD "").trimAscii.toString
        let isTest := if sp == "test" then true else if sp == "train" then false else (idx % 5 == 0)
        match parse smi.trimAscii.toString, parseSigned? yStr with
        | .ok M, some yf =>
          let MA := match M.aromatize with | .ok mA => mA | .error _ => M
          let bits := (MA.morganBits 2 2048).toArray
          samples := samples.push {
            name := name.trimAscii.toString,
            smiles := smi.trimAscii.toString,
            mol := M,
            aro := MA,
            bits := bits,
            yFloat := yf,
            yRat := parseRat yStr,
            isTest := isTest
          }
        | .error e, _ => skipped := skipped.push s!"{name}: {e}"
        | _, none => skipped := skipped.push s!"{name}: invalid numeric target '{yStr}'"
      | _ => pure ()
    cacheRef.modify fun c ↦ (tsvPath, samples, skipped) :: c.take 8
    return (samples, skipped)

/-- Answer a `fit` request: train `modelType` (`dense-qr`, `gradient-descent`, `gauss-seidel`,
`jacobi`, else sparse ridge); print metrics, parity plot, predictions and any certificate. -/
def runFit (cacheRef : IO.Ref (List (String × Array FitSample × Array String)))
    (tsvPath modelType alphaStr targetLabel : String) : IO Unit := do
  let (samples, skipped) ← loadSamplesCached cacheRef tsvPath
  if samples.size < 4 then
    let out := Json.mkObj [
      ("ok", toJson false),
      ("error", toJson s!"Need at least 4 valid (SMILES, target) rows; parsed {samples.size} rows.")
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
    return ()
  -- The split (the first fifth stands in for a missing test set) and α, as `Float` and as `ℚ`.
  let trainSamples := samples.filter (!·.isTest)
  let testSamples :=
    if (samples.filter (·.isTest)).isEmpty then samples.extract 0 (max 1 (samples.size / 5))
    else samples.filter (·.isTest)
  let alphaFloat := (parseSigned? alphaStr).getD 1.0
  let alphaRat := parseRat alphaStr
  -- One branch per model type; any type not named below is sparse ridge.
  if modelType == "dense-qr" then
    let featOf (M : Mol) : Array Float :=
      let c := (Representation.counts M).toArray.map Rat.toFloat
      #[1.0] ++ c
    let XTrain : RidgeFloat.Design := trainSamples.map (featOf ·.aro)
    let yTrain : Array Float := trainSamples.map (·.yFloat)
    let pen := if alphaFloat ≤ 0.0 then 0.0001 else alphaFloat
    let qrCfg : RidgeFloat.Config := { penalty := pen, unpenalizedColumn := some 0 }
    match RidgeFloat.fit XTrain yTrain qrCfg with
    | .ok model =>
      let predictMol (M : Mol) : Float :=
        let row := featOf M
        (List.range row.size).foldl
          (fun s j ↦ s + row.getD j 0.0 * model.coefficients.getD j 0.0) 0.0
      let trainPairs : Array (Float × Float) :=
        trainSamples.map fun s ↦ (s.yFloat, predictMol s.aro)
      let testPairs : Array (Float × Float) :=
        testSamples.map fun s ↦ (s.yFloat, predictMol s.aro)
      let trR2 := r2 trainPairs
      let trRmse := rmse trainPairs
      let trMae := mae trainPairs
      let teR2 := r2 testPairs
      let teRmse := rmse testPairs
      let teMae := mae testPairs
      let svg := paritySvg
        s!"Householder-QR Ridge Regression (λ = {fixed pen 2})"
        "LeanLearn.Regression.RidgeFloat on Representation.counts \
          (atoms, bonds, H, aromatic, hetero)"
        targetLabel
        [
          { label := "Training", points := trainPairs, r2 := trR2, rmse := trRmse, mae := trMae,
            filled := false },
          { label := "Test", points := testPairs, r2 := teR2, rmse := teRmse, mae := teMae,
            filled := true }
        ]
      let names :=
        #["Intercept", "Heavy Atoms (n)", "Bonds", "Total H", "Aromatic Atoms", "Heteroatoms"]
      let topJson : Array Json := (List.range names.size).toArray.map fun j ↦
        Json.mkObj [("feature", toJson (names.getD j "")),
          ("weight", toJson (model.coefficients.getD j 0.0))]
      let predsJson : Array Json := (samples.take 20).map fun s ↦
        Json.mkObj [
          ("name", toJson s.name),
          ("smiles", toJson s.smiles),
          ("split", toJson (if s.isTest then "test" else "train")),
          ("actual", toJson s.yFloat),
          ("predicted", toJson (predictMol s.aro))
        ]
      let logs : Array String := #[
        s!"Representation.counts (×{samples.size}) --> 5 exact descriptors + intercept",
        s!"RidgeFloat.fit XTrain yTrain (penalty = {fixed pen 2}) --> Householder QR solved",
        s!"train metrics --> R² {fixed trR2 3}, RMSE {fixed trRmse 3}, MAE {fixed trMae 3}",
        s!"test metrics  --> R² {fixed teR2 3}, RMSE {fixed teRmse 3}, MAE {fixed teMae 3}"
      ]
      let out := Json.mkObj [
        ("ok", toJson true),
        ("taskType", toJson "regression"),
        ("modelType", toJson modelType),
        ("trainCount", toJson trainSamples.size),
        ("testCount", toJson testSamples.size),
        ("skippedCount", toJson skipped.size),
        ("iterations", toJson 6),
        ("svg", toJson svg),
        ("metrics", Json.mkObj [
          ("trainR2", toJson trR2),
          ("trainRmse", toJson trRmse),
          ("trainMae", toJson trMae),
          ("testR2", toJson teR2),
          ("testRmse", toJson teRmse),
          ("testMae", toJson teMae)
        ]),
        ("topFeatures", toJson topJson),
        ("predictions", toJson predsJson),
        ("logs", toJson logs)
      ]
      IO.println s!"__JSON_START__{out.compress}__JSON_END__"
    | .error e =>
      let out := Json.mkObj [("ok", toJson false), ("error", toJson (toString e))]
      IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  else if modelType == "gradient-descent" then
    -- The verified algorithm on the full fingerprint. `pipe.model Float` runs
    -- `gradientDescent` — the text `loss_gradientDescent_le` is about — on the normal
    -- equations of the pipeline's exact problem, read in Float: Morgan bits (radius 2,
    -- 2048 bits) as 0/1 features, the target centred on its training mean (the ridge
    -- penalises the bias with the weights), λ = α/m so that α is scikit-learn's alpha. The
    -- step size is η = 1/(2Λ) with Λ the exact smoothness of this training set
    -- (`Pipeline.smoothnessExact`), so `checkGDData` holds by construction and
    -- `checkGDData_sound` says, for every u: L(θ) ≤ L(u) + ‖u‖²/(2ηk).
    let m := trainSamples.size
    let mQ : ℚ := m
    let rep : Representation 2048 := Representation.morgan 2 2048
    let yBar : ℚ := (trainSamples.foldl (fun acc s ↦ acc + s.yRat) (0 : ℚ)) / mQ
    let molVec : Vector Mol m := Vector.ofFn fun i ↦ trainSamples[i.val]!.aro
    let yVec : Vector ℚ m := Vector.ofFn fun i ↦ trainSamples[i.val]!.yRat - yBar
    let labelled : LabeledMolecules m := { molecules := molVec, targets := yVec }
    let alphaQ : ℚ := if alphaRat ≤ 0 then 1 else alphaRat
    let ridgeVal : ℚ := alphaQ / mQ
    let steps : ℕ := 800
    let base : Pipeline m 2048 :=
      { data := labelled, representation := rep, ridge := ridgeVal,
        algorithm := .gradientDescent 0 steps }
    let smooth : ℚ := base.smoothnessExact
    let η : ℚ := base.maxStepSizeData
    let pipe : Pipeline m 2048 := { base with algorithm := .gradientDescent η steps }
    let gdOk := pipe.checkGDData
    let rate : ℚ := pipe.gdRate
    let θ : Vec Float 2049 := pipe.model Float
    let normSq : Float := dot θ θ
    let smoothF := smooth.toFloat
    let rateF := rate.toFloat
    let certSummary :=
      if gdOk then
        s!"checkGDData = true: λ = α/m = {ratStr ridgeVal}, Λ = {fixed smoothF 3}, \
          η = 1/(2Λ) = {ratStr η}, k = {steps} — for every u: L(θ) ≤ L(u) + ‖u‖²/(2ηk) = \
          L(u) + {fixed rateF 4} · ‖u‖²"
      else
        s!"checkGDData = false (λ = {ratStr ridgeVal}, Λ = {fixed smoothF 3}, η = {ratStr η}, \
          k = {steps})"
    let yBarF := yBar.toFloat
    let predictMol (s : FitSample) : Float := pipe.predictWith θ s.aro + yBarF
    let trainPairs : Array (Float × Float) := trainSamples.map fun s ↦ (s.yFloat, predictMol s)
    let testPairs : Array (Float × Float) := testSamples.map fun s ↦ (s.yFloat, predictMol s)
    let trR2 := r2 trainPairs
    let trRmse := rmse trainPairs
    let trMae := mae trainPairs
    let teR2 := r2 testPairs
    let teRmse := rmse testPairs
    let teMae := mae testPairs
    let svg := paritySvg
      s!"Verified Gradient Descent on Morgan Fingerprints (α = {fixed alphaQ.toFloat 2})"
      s!"parse, aromatize, Morgan (2048 bits) · gradientDescent, {steps} steps, η = 1/(2Λ) · \
        L(θ) ≤ L(u) + {fixed rateF 3} ‖u‖²"
      targetLabel
      [
        { label := "Training", points := trainPairs, r2 := trR2, rmse := trRmse, mae := trMae,
          filled := false },
        { label := "Test", points := testPairs, r2 := teR2, rmse := teRmse, mae := teMae,
          filled := true }
      ]
    let predsJson : Array Json := (samples.take 20).map fun s ↦
      Json.mkObj [
        ("name", toJson s.name),
        ("smiles", toJson s.smiles),
        ("split", toJson (if s.isTest then "test" else "train")),
        ("actual", toJson s.yFloat),
        ("predicted", toJson (predictMol s))
      ]
    let logs : Array String := #[
      s!"morganFeatures (×{samples.size}) --> {trainSamples.size} train, \
        {testSamples.size} test (skipped {skipped.size})",
      s!"Pipeline.exactProblem ({m} molecules, Representation.morgan 2 2048, target centred on \
        {fixed yBarF 2}, λ = α/m = {ratStr ridgeVal}) --> 2049×2049 normal equations over ℚ, \
        read in Float",
      s!"pipe.smoothnessExact --> Λ = (1/m) Σ ‖xᵣ‖² + λ = {fixed smoothF 4}; \
        η = 1/(2Λ) = {ratStr η}; pipe.checkGDData (λ ≥ 0, η > 0, 2ηΛ ≤ 1, k > 0) --> {gdOk}",
      s!"pipe.model Float (gradientDescent, {steps} steps from θ = 0) --> \
        train R² {fixed trR2 3}, test R² {fixed teR2 3}, ‖θ‖² = {fixed normSq 3}",
      s!"Pipeline.checkGDData_sound --> {certSummary}",
      s!"LeanLearn.Plot.paritySvg --> rendered SVG parity plot"
    ]
    let out := Json.mkObj [
      ("ok", toJson true),
      ("taskType", toJson "regression"),
      ("modelType", toJson "gradient-descent"),
      ("trainCount", toJson trainSamples.size),
      ("testCount", toJson testSamples.size),
      ("skippedCount", toJson skipped.size),
      ("iterations", toJson steps),
      ("svg", toJson svg),
      ("certificate", Json.mkObj [
        ("certified", toJson gdOk),
        ("summary", toJson certSummary),
        ("theorem", toJson "Pipeline.checkGDData_sound"),
        ("rate", toJson rateF),
        ("smoothness", toJson smoothF),
        ("stepSize", toJson η.toFloat),
        ("steps", toJson steps),
        ("ridge", toJson ridgeVal.toFloat),
        ("weightNormSq", toJson normSq)
      ]),
      ("metrics", Json.mkObj [
        ("trainR2", toJson trR2),
        ("trainRmse", toJson trRmse),
        ("trainMae", toJson trMae),
        ("testR2", toJson teR2),
        ("testRmse", toJson teRmse),
        ("testMae", toJson teMae)
      ]),
      ("topFeatures", toJson (#[] : Array Json)),
      ("predictions", toJson predsJson),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  else if modelType == "gauss-seidel" || modelType == "jacobi" then
    let m := trainSamples.size
    let mQ : ℚ := m
    -- The pipeline's exact ℚ problem: the five count descriptors of the aromatized
    -- molecule, each centred on its training mean and divided by its training mean
    -- absolute deviation, and the target centred on its training mean. The ridge
    -- penalises the bias with the weights, so without the centring a boiling point
    -- near 475 K is pulled toward 0 as soon as λ is large enough to certify; and
    -- without the scaling the raw counts (hydrogens run past 40) are never
    -- diagonally dominant. Both are part of the pipeline (its representation and its
    -- data), so the certificate covers exactly the problem that is trained.
    let trainCounts : Array (Vector ℚ 5) := trainSamples.map fun s ↦ Representation.counts s.aro
    let μ : Vector ℚ 5 := Vector.ofFn fun j ↦
      (trainCounts.foldl (fun acc v ↦ acc + v[j]) (0 : ℚ)) / mQ
    let σ : Vector ℚ 5 := Vector.ofFn fun j ↦
      let sj := (trainCounts.foldl (fun acc v ↦ acc + |v[j] - μ[j]|) (0 : ℚ)) / mQ
      if sj == 0 then 1 else sj
    let rep : Representation 5 := fun M ↦
      let c := Representation.counts M
      Vector.ofFn fun j ↦ (c[j] - μ[j]) / σ[j]
    let yBar : ℚ := (trainSamples.foldl (fun acc s ↦ acc + s.yRat) (0 : ℚ)) / mQ
    let molVec : Vector Mol m := Vector.ofFn fun i ↦ trainSamples[i.val]!.aro
    let yVec : Vector ℚ m := Vector.ofFn fun i ↦ trainSamples[i.val]!.yRat - yBar
    let labelled : LabeledMolecules m := { molecules := molVec, targets := yVec }
    let ridgeVal : ℚ := if alphaRat ≤ 0 then 1 else alphaRat
    let alg : Algorithm :=
      if modelType == "jacobi" then .jacobi 30 else .gaussSeidel 30
    let pipe : Pipeline m 5 :=
      { data := labelled, representation := rep, ridge := ridgeVal, algorithm := alg }
    let W := pipe.suggestWitness
    let rhoFloat := W.ratio.toFloat
    let certExcessOpt := pipe.certifiedSolverExcess
    -- The a priori witness: checked before training, it says what the solver will do, but
    -- only where the normal equations are diagonally dominant (large λ).
    let witnessOk := certExcessOpt.isSome
    let witnessSummary :=
      match certExcessOpt with
      | some e => s!"checkSolver = true (ρ = {fixed rhoFloat 3} < 1, excess ≤ {fixed e.toFloat 6})"
      | none =>
        s!"uncertified (diagonal dominance ratio ρ = {fixed rhoFloat 2} ≥ 1; increase ridge λ)"
    let θ : Vec Float 6 := pipe.model Float
    -- The a posteriori certificate: read the trained Float weights exactly and check the
    -- residual of the exact normal equations at them. `Pipeline.checkResidual_sound` then
    -- bounds the excess training loss of exactly these weights, at any λ > 0, whatever the
    -- solver did: the tolerance is one millionth of their own training loss.
    let θQ : Vec ℚ 6 := θ.map ratOfFloatExact
    let lossQ : ℚ := pipe.exactProblem.loss θQ
    let resExcess : ℚ := pipe.residualExcess θQ
    let resTol : ℚ := lossQ / 1000000
    let isCertified := pipe.checkResidual θQ resTol
    let resExcessF := resExcess.toFloat
    let lossF := lossQ.toFloat
    let resShare := if 0 < lossF then resExcessF / lossF else 0
    let certSummary :=
      if isCertified then
        s!"checkResidual = true: ‖Aθ − b‖²/λ = {sci resExcessF} ≤ 10⁻⁶ · L(θ) \
          (L(θ) = {fixed lossF 4})"
      else
        s!"checkResidual = false: ‖Aθ − b‖²/λ = {sci resExcessF} = {sci resShare} · L(θ) \
          (L(θ) = {fixed lossF 4}), above the 10⁻⁶ · L(θ) tolerance — 30 sweeps stopped short \
          of the optimum"
    let certShort :=
      if isCertified then s!"residual certificate: excess loss ≤ {sci resExcessF}"
      else s!"residual bound {sci resExcessF}, above the 10⁻⁶ L(θ) tolerance"
    let yBarF := yBar.toFloat
    let predictMol (s : FitSample) : Float := pipe.predictWith θ s.aro + yBarF
    let trainPairs : Array (Float × Float) := trainSamples.map fun s ↦ (s.yFloat, predictMol s)
    let testPairs : Array (Float × Float) := testSamples.map fun s ↦ (s.yFloat, predictMol s)
    let trR2 := r2 trainPairs
    let trRmse := rmse trainPairs
    let trMae := mae trainPairs
    let teR2 := r2 testPairs
    let teRmse := rmse testPairs
    let teMae := mae testPairs
    let svg := paritySvg
      s!"Certified Pipeline ({modelType}, λ = {fixed ridgeVal.toFloat 1})"
      s!"Pipelines.Pipeline on 5 standardized count descriptors · {certShort}"
      targetLabel
      [
        { label := "Training", points := trainPairs, r2 := trR2, rmse := trRmse, mae := trMae,
          filled := false },
        { label := "Test", points := testPairs, r2 := teR2, rmse := teRmse, mae := teMae,
          filled := true }
      ]
    let predsJson : Array Json := (samples.take 20).map fun s ↦
      Json.mkObj [
        ("name", toJson s.name),
        ("smiles", toJson s.smiles),
        ("split", toJson (if s.isTest then "test" else "train")),
        ("actual", toJson s.yFloat),
        ("predicted", toJson (predictMol s))
      ]
    let names := #["Heavy Atoms (n)", "Bonds", "Total H", "Aromatic Atoms", "Heteroatoms"]
    let topJson : Array Json := (List.range names.size).toArray.map fun j ↦
      Json.mkObj [("feature", toJson (names.getD j "")), ("weight", toJson (θ.toArray.getD j 0.0))]
    let logs : Array String := #[
      s!"Pipeline.exactProblem ({m} molecules, Representation.counts centred and scaled by mean \
        absolute deviation, target centred on {fixed yBarF 2}) --> 6×6 normal equations over ℚ",
      s!"pipe.suggestWitness (a priori, before training) --> ρ = {fixed rhoFloat 4}: \
        {witnessSummary}",
      s!"pipe.model Float ({modelType}) --> train R² {fixed trR2 3}, test R² {fixed teR2 3}",
      s!"pipe.checkResidual θ (a posteriori, θ read exactly as ℚ, ε = 10⁻⁶ L(θ)) --> {certSummary}",
      s!"paritySvg --> generated SVG parity plot"
    ]
    let out := Json.mkObj [
      ("ok", toJson true),
      ("taskType", toJson "regression"),
      ("modelType", toJson modelType),
      ("trainCount", toJson trainSamples.size),
      ("testCount", toJson testSamples.size),
      ("skippedCount", toJson skipped.size),
      ("iterations", toJson 30),
      ("svg", toJson svg),
      ("certificate", Json.mkObj [
        ("certified", toJson isCertified),
        ("summary", toJson certSummary),
        ("residualExcess", toJson resExcessF),
        ("trainLoss", toJson lossF),
        ("tolerance", toJson resTol.toFloat),
        ("witnessOk", toJson witnessOk),
        ("ratio", toJson rhoFloat),
        ("witnessSummary", toJson witnessSummary)
      ]),
      ("metrics", Json.mkObj [
        ("trainR2", toJson trR2),
        ("trainRmse", toJson trRmse),
        ("trainMae", toJson trMae),
        ("testR2", toJson teR2),
        ("testRmse", toJson teRmse),
        ("testMae", toJson teMae)
      ]),
      ("topFeatures", toJson topJson),
      ("predictions", toJson predsJson),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"
  else
    let trainData : Array (Array ℕ × Float) := trainSamples.map fun s ↦ (s.bits, s.yFloat)
    let pen := if alphaFloat ≤ 0.0 then 0.01 else alphaFloat
    let srCfg : SparseRidge.Config Float := { alpha := pen, maxIter := 500, tol := 0.00001 }
    let (model, iters) := SparseRidge.fit srCfg 2048 trainData
    -- The a posteriori certificate, as for the certified pipeline: read the trained Float
    -- weights exactly, pad them with a zero bias, and check the residual of the exact normal
    -- equations at them. The exact problem is scikit-learn's objective in `Problem` form: bit
    -- columns centred on their training means, the target on its mean, λ = α/m (so
    -- `m · Problem.loss` is the objective at its optimal intercept, and on centred data the
    -- optimal bias is 0). The residual is computed from the bit lists
    -- (`SparseProblem.residual`, proved equal to the dense `Problem.residualAt` by
    -- `SparseProblem.residual_eq`); `SparseProblem.checkResidual_sound` then bounds the excess
    -- training loss of exactly these weights, whatever conjugate gradients did in Float.
    let m := trainSamples.size
    let mQ : ℚ := m
    let alphaQ : ℚ := if alphaRat ≤ 0 then 1 / 100 else alphaRat
    let ridgeQ : ℚ := alphaQ / mQ
    let bitsQ : Vector (List (Fin 2048)) m := Vector.ofFn fun i ↦
      trainSamples[i.val]!.bits.toList.filterMap fun b ↦ if h : b < 2048 then some ⟨b, h⟩ else none
    let yQ : Vector ℚ m := Vector.ofFn fun i ↦ trainSamples[i.val]!.yRat
    let sparse : SparseProblem m 2048 := { bits := bitsQ, y := yQ, ridge := ridgeQ }
    let θQ : Vec ℚ 2049 :=
      (Vector.ofFn fun j : Fin 2048 ↦ ratOfFloatExact (model.weights.getD j.val 0.0)).push 0
    let lossQ : ℚ := sparse.loss θQ
    let resExcess : ℚ := sparse.residualExcess θQ
    let resTol : ℚ := lossQ / 1000000
    let isCertified := sparse.checkResidual θQ resTol
    let resExcessF := resExcess.toFloat
    let lossF := lossQ.toFloat
    let resShare := if 0 < lossF then resExcessF / lossF else 0
    let certSummary :=
      if isCertified then
        s!"checkResidual = true: ‖Aθ − b‖²/λ = {sci resExcessF} ≤ 10⁻⁶ · L(θ) \
          (L(θ) = {fixed lossF 4}, λ = α/m = {ratStr ridgeQ})"
      else
        s!"checkResidual = false: ‖Aθ − b‖²/λ = {sci resExcessF} = {sci resShare} · L(θ) \
          (L(θ) = {fixed lossF 4}, λ = α/m = {ratStr ridgeQ}), above the 10⁻⁶ · L(θ) tolerance \
          — {iters} conjugate-gradient steps stopped short of the optimum"
    let certShort :=
      if isCertified then s!"residual certificate: excess loss ≤ {sci resExcessF}"
      else s!"residual bound {sci resExcessF}, above the 10⁻⁶ L(θ) tolerance"
    let trainPairs : Array (Float × Float) :=
      trainSamples.map fun s ↦ (s.yFloat, model.predict s.bits)
    let testPairs : Array (Float × Float) :=
      testSamples.map fun s ↦ (s.yFloat, model.predict s.bits)
    let trR2 := r2 trainPairs
    let trRmse := rmse trainPairs
    let trMae := mae trainPairs
    let teR2 := r2 testPairs
    let teRmse := rmse testPairs
    let teMae := mae testPairs
    let svg := paritySvg
      s!"Sparse Ridge on Morgan Fingerprints (α = {fixed pen 2})"
      s!"parse, aromatize, Morgan (2048 bits), {iters} CG steps · {certShort}"
      targetLabel
      [
        { label := "Training", points := trainPairs, r2 := trR2, rmse := trRmse, mae := trMae,
          filled := false },
        { label := "Test", points := testPairs, r2 := teR2, rmse := teRmse, mae := teMae,
          filled := true }
      ]
    let topWeights := ((List.range 2048).map fun j ↦ (j, model.weights.getD j 0.0)).mergeSort
      (fun a b ↦ b.2.abs ≤ a.2.abs) |>.take 6
    let topJson : Array Json := topWeights.toArray.map fun (bit, w) ↦
      Json.mkObj [("feature", toJson s!"Bit #{bit}"), ("weight", toJson w)]
    let predsJson : Array Json := (samples.take 20).map fun s ↦
      Json.mkObj [
        ("name", toJson s.name),
        ("smiles", toJson s.smiles),
        ("split", toJson (if s.isTest then "test" else "train")),
        ("actual", toJson s.yFloat),
        ("predicted", toJson (model.predict s.bits))
      ]
    let logs : Array String := #[
      s!"morganFeatures (×{samples.size}) --> {trainSamples.size} train, \
        {testSamples.size} test (skipped {skipped.size})",
      s!"SparseRidge.fit (alpha = {fixed pen 2}) 2048 train --> {iters} conjugate-gradient steps",
      s!"sparse.checkResidual θ (a posteriori, 2048 weights read exactly as ℚ, bias 0, \
        bits and target centred, λ = α/m, ε = 10⁻⁶ L(θ)) --> {certSummary}",
      s!"train metrics --> R² {fixed trR2 3}, RMSE {fixed trRmse 3}, MAE {fixed trMae 3}",
      s!"test metrics  --> R² {fixed teR2 3}, RMSE {fixed teRmse 3}, MAE {fixed teMae 3}",
      s!"LeanLearn.Plot.paritySvg --> rendered SVG parity plot"
    ]
    let out := Json.mkObj [
      ("ok", toJson true),
      ("taskType", toJson "regression"),
      ("modelType", toJson "sparse-ridge"),
      ("trainCount", toJson trainSamples.size),
      ("testCount", toJson testSamples.size),
      ("skippedCount", toJson skipped.size),
      ("iterations", toJson iters),
      ("svg", toJson svg),
      ("certificate", Json.mkObj [
        ("certified", toJson isCertified),
        ("summary", toJson certSummary),
        ("residualExcess", toJson resExcessF),
        ("trainLoss", toJson lossF),
        ("tolerance", toJson resTol.toFloat),
        ("witnessOk", toJson false)
      ]),
      ("metrics", Json.mkObj [
        ("trainR2", toJson trR2),
        ("trainRmse", toJson trRmse),
        ("trainMae", toJson trMae),
        ("testR2", toJson teR2),
        ("testRmse", toJson teRmse),
        ("testMae", toJson teMae)
      ]),
      ("topFeatures", toJson topJson),
      ("predictions", toJson predsJson),
      ("logs", toJson logs)
    ]
    IO.println s!"__JSON_START__{out.compress}__JSON_END__"

/-- Serve requests from `stdin` until end of input: one answer line per request (an error object
for an unknown command), flushed after each. -/
partial def loop (cacheRef : IO.Ref (List (String × Array FitSample × Array String)))
    (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return ()
  let parts := line.trimAscii.toString.splitOn "\t"
  match parts with
  | ["parse", s] =>
    runParse s
    stdout.flush
  | ["tanimoto", a, b] =>
    runTanimoto a b false
    stdout.flush
  | ["tanimoto", a, b, mode] =>
    runTanimoto a b (mode == "sanitized" || mode == "true" || mode == "1")
    stdout.flush
  | ["dataset", d] =>
    runDataset d
    stdout.flush
  | ["fit", tsvPath, modelType, alphaStr, targetLabel] =>
    runFit cacheRef tsvPath modelType alphaStr targetLabel
    stdout.flush
  | _ =>
    IO.println "__JSON_START__{\"ok\":false,\"error\":\"Unknown command\"}__JSON_END__"
    stdout.flush
  loop cacheRef stdin stdout

/-- The worker's entry point: print `__WORKER_READY__`, then serve requests until stdin closes. -/
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let cacheRef ← IO.mkRef []
  IO.println "__WORKER_READY__"
  stdout.flush
  loop cacheRef stdin stdout
  return 0
