import Lean.Replay
import Lean.Util.CollectAxioms

/-! Kernel replay for simultaneous three-color Ramsey estimates. -/
open Lean

def lines (p : String) : IO (Array String) := do
  let s ← IO.FS.readFile p
  return ((s.splitOn "\n").filter (· != "")).toArray

def requireThat (b : Bool) (s : String) : IO Unit := do
  unless b do throw (IO.userError s)

/-- Read one local module at a time and replay it into the same evolving
kernel environment. Only the external dependencies are loaded by import.
Each inductive family, with its constructors and recursors, is kept intact. -/
def insertFiles (label : String) (env : Environment) (paths : Array String)
    (report : IO.FS.Handle) (prev : Std.HashSet Name) :
    IO (Environment × Std.HashSet Name) := do
  let stdout ← IO.getStdout
  let mut e := env
  let mut norm := prev
  let mut count : Nat := 0
  for path in paths do
    let mut table : Std.HashMap Name ConstantInfo := {}
    let (data, _) ← readModuleData path
    for c in data.constants do
      let n := c.name
      let key := privateToUserName n
      requireThat (!c.isPartial && !c.isUnsafe) s!"Partial or unsafe declaration {n}"
      requireThat (!table.contains n && !e.contains n) s!"Duplicate declaration {n}"
      requireThat (!norm.contains key) s!"Duplicate declaration after normalization {key}"
      if let .axiomInfo _ := c then throw (IO.userError s!"Unexpected axiom {n}")
      table := table.insert n c
      norm := norm.insert key
      report.putStrLn s!"{label}\t{n}\t{key}"
    let result ← Environment.replay table e
    for (n,_) in table.toList do
      requireThat (result.contains n) s!"Missing replayed declaration {n}"
    e := result
    count := count + table.size
    let name := ((path.splitOn "/").getLast?.getD "").dropRight 6
    IO.println s!"Replayed {name} {table.size}"
    stdout.flush
    report.flush
  IO.println s!"{label} objects {paths.size} declarations {count} skipped 0"
  return (e, norm)

def inspectTheorem (env : Environment) (name : Name) : IO Unit := do
  let some (.thmInfo _) := env.find? name |
    throw (IO.userError s!"Missing audited theorem {name}")
  let (deps, _) ← (collectAxioms name : CoreM (Array Name)).toIO
    {fileName := "CertificateReplay",fileMap := default} {env}
  for n in deps do
    unless [`propext,`Classical.choice,`Quot.sound].contains n do
      throw (IO.userError s!"Unexpected dependency {n} in {name}")
  IO.println s!"{name} {deps}"

def exactTarget (env : Environment) (name expected : Name) : IO Unit := do
  let some (.thmInfo info) := env.find? name |
    throw (IO.userError s!"Missing exact theorem {name}")
  requireThat (info.type == mkConst expected) s!"Incorrect type for {name}"
  IO.println s!"{name} matches {expected}"

set_option maxRecDepth 32768 in
def main (args : List String) : IO Unit := do
  let [depsFile,dir,checksFile,namesFile] := args |
    throw (IO.userError "Expected dependencies, object directory, checks and inventory")
  initSearchPath (← findSysroot)
  let deps ← lines depsFile
  requireThat (deps == #["Mathlib.Analysis.Calculus.LocalExtr.Basic", "Mathlib.Analysis.Convex.Combination", "Mathlib.Analysis.Convex.Jensen", "Mathlib.Analysis.Convex.Mul", "Mathlib.Analysis.Convex.SpecificFunctions.Basic", "Mathlib.Analysis.SpecialFunctions.Log.Deriv", "Mathlib.Analysis.SpecialFunctions.Pow.Continuity", "Mathlib.Analysis.SpecialFunctions.Pow.Deriv", "Mathlib.Analysis.SpecialFunctions.Pow.Real", "Mathlib.Data.Fin.VecNotation", "Mathlib.Data.Fintype.Powerset", "Mathlib.Tactic.FieldSimp", "Mathlib.Tactic.FinCases", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Positivity", "Mathlib.Tactic.Ring"]) "Unexpected dependency set"
  let env ← importModules (deps.map fun d => ({module := d.toName} : Import)) {} 0
  let log ← IO.FS.Handle.mk namesFile .write
  let expected : Array (Name × Name) := #[
    (`Page.Affine.affine_bound, `Page.Affine.AffineClaim),
    (`Page.Affine.five_planes, `Page.Affine.FivePlaneClaim),
    (`Page.Affine.three_orders, `Page.Affine.TripleOrderClaim),
    (`Page.Affine.graph_rate, `Page.Affine.RateClaim),
    (`Page.Affine.log_order, `Page.Affine.OrderClaim),
    (`Page.Affine.ramsey, `Page.Affine.RamseyClaim),
    (`Page.Affine.root, `Page.Affine.RootClaim)]
  for (proofName, assertion) in expected do
    requireThat (!env.contains proofName) s!"Unclean environment for {proofName}"
    requireThat (!env.contains assertion) s!"Unclean environment for {assertion}"
  let statements := (#["AffineStatement"]).map (fun m => dir ++ "/" ++ m ++ ".olean")
  let (question, known) ← insertFiles "claims" env statements log {}
  for (proofName, assertion) in expected do
    requireThat (question.contains assertion) s!"Missing claim {assertion}"
    requireThat (!question.contains proofName) s!"Proof already present for {proofName}"
  let arguments := (#["ProfileBase", "PageCore", "PageTests", "PageColumn", "AffineGrades", "PageTwin", "PageAim", "PageTerms", "AffineCoverDefs", "AffineCycle", "AffineClosing", "AffineFiniteCover", "AffineRaw", "AffineBook", "PageScaledExp", "PageExp", "PageFraction", "AffineGrid", "TwinData", "AffineLinear", "AffineProfiles", "AffData", "AffineTop", "AffineThird", "AffineCubic", "AffineThirdWindow", "AffineConclusion", "AffineMix", "AffineTransfer", "AffineLinearProof", "AffineFirstRun", "AffineFirstRows0", "AffineFirstRows1", "AffineFirstRows2", "AffineFirstRows3", "AffineFirstRows4", "AffineFirstRows5", "AffineFirstRows6", "AffineFirstRows7", "AffineFirstData", "AffineDiv", "AffinePair", "AffineFee", "AffineBands", "AffinePairChain", "AffinePairRows1238", "AffinePairRows1260", "AffinePairRows1279", "AffinePairRows1295", "AffinePairRows1310", "AffinePairRows1326", "AffinePairRows1338", "AffinePairRows1352", "AffinePairRows1368", "AffinePairRows1379", "AffinePairRows1392", "AffinePairRows1408", "AffinePairData", "AffinePatches", "AffineConvex", "PageGrid", "AffinePrices", "PageVariational", "PageEngine", "PageShape", "PageRoom", "PageFine", "PagePivot", "PageThreshold", "PageExtremal", "PageWorld", "PageStationary", "PageShifts", "PageRegular", "PageGram", "PagePayments", "PageDiagonal", "PageAverage", "PageCommon", "PageMaximum", "PageTransfer", "PageSchur", "PageMoment", "PageDeviation", "PageGeneralTilt", "PageStandard", "PageEnvelope", "PageSingle", "AffineOffer", "PageTwinPower", "PageUniversal", "PageData", "PageQuad", "PageNat", "PageTree", "PageChecker", "TwinCheck", "TwinGeometry", "PageBalance", "PageTranslation", "PageAffine", "PageSafety", "PageBounds", "TwinTangent", "TwinShape", "TwinTile0", "TwinTile1", "TwinTile2", "TwinTile3", "TwinTile4", "TwinTile5", "TwinProof", "AffGeometry", "AffBernsteinPack", "AffBernstein", "AffineAssemble", "AffineOrders", "AffQuad", "AffRapid", "AffVerify", "AffLower", "AffCorner", "AffTranslation", "AffBalance", "AffChecker", "AffSafety", "AffBounds", "AffFaceRule", "AffTile00", "AffTile01", "AffTile02", "AffTile03", "AffTile04", "AffTile05", "AffTile06", "AffTile07", "AffTile08", "AffTile09", "AffTile10", "AffTile11", "AffTile12", "AffTile13", "AffTile14", "AffTile15", "AffTile16", "AffTile17", "AffTile18", "AffTile19", "AffTile20", "AffTile21", "AffTile22", "AffTile23", "AffTile24", "AffTile25", "AffTile26", "AffTile27", "AffTile28", "AffTile29", "AffFaces", "AffineMain"]).map (fun m => dir ++ "/" ++ m ++ ".olean")
  let (proof, _) ← insertFiles "proof" question arguments log known
  log.flush
  let claims ← lines checksFile
  requireThat (claims == #["Page.Affine.affine_bound", "Page.Affine.five_planes", "Page.Affine.three_orders", "Page.Affine.graph_rate", "Page.Affine.log_order", "Page.Affine.ramsey", "Page.Affine.root"]) "Different endpoints"
  for (proofName, assertion) in expected do exactTarget proof proofName assertion
  for n in #["Page.maximum", "Page.norm_bound", "Page.transfer", "Page.moment", "Page.deviation", "Page.entropy_shape", "Page.small_shift", "Page.general_tilt", "Page.envelopes", "Page.gram", "Page.cover", "Page.Twin.shapes", "Page.room_exists", "Page.fine_exists", "Page.Avoid.pivot", "Page.Allowed.neighborhood", "Page.column_cost", "Page.bounded", "Page.World.stationary", "Page.World.shift_control", "Page.World.regular", "Page.World.tilted_dot", "Page.World.pivot_payment", "Page.World.diagonal_payment", "Page.World.lower", "Page.World.upper", "Page.World.impossible", "Page.exclude", "Page.common", "Page.universal", "Page.standard_comparison", "Page.linear_comparison", "Page.linear_offer", "Page.pair_comparison", "Page.Checked.div_sound", "Page.Checked.exp_upper", "Page.Affine.Box.tangent", "Page.Affine.Box.lines_lower", "Page.Affine.Box.full_triangle", "Page.Affine.Box.exhaustive", "Page.Affine.Box.child_value", "Page.Affine.Box.corner_bound", "Page.Affine.Box.accepts_sound", "Page.Affine.Box.square_ok", "Page.Affine.Box.original", "Page.Affine.Rapid.balance", "Page.Affine.Rapid.direct_eval", "Page.Affine.face_rule", "Page.Affine.faces", "Page.Affine.geometry", "Page.Affine.bernstein", "Page.Affine.poly_positive", "Page.Affine.poly_growth", "Page.Affine.positive", "Page.Affine.anchor", "Page.Affine.mix_sound", "Page.Affine.window_transfer", "Page.Affine.close", "Page.Affine.close_uniform", "Page.Affine.permute_window", "Page.Affine.first_sound", "Page.Affine.first_records", "Page.Affine.fee_sound", "Page.Affine.pair_sound", "Page.Affine.pair_records", "Page.Affine.prices", "Page.Affine.patch_cover", "Page.Affine.extend", "Page.Affine.tri_envelope", "Page.Affine.tri_bill", "Page.Affine.tri_approved", "Page.Affine.third_sound", "Page.Affine.single_windows", "Page.Affine.double_windows", "Page.Affine.triple_window", "Page.Affine.all_windows", "Page.Affine.all_planes", "Page.Affine.five_from_windows", "Page.Affine.simultaneous", "Page.Affine.unequal_of_plane", "Page.Affine.equal_orders", "Page.Affine.three_orders_from", "Page.Affine.diagonal_rate", "Page.Affine.exp_bound", "Page.Affine.eventually_below", "Page.Affine.Box.cover00", "Page.Affine.Box.cover01", "Page.Affine.Box.cover02", "Page.Affine.Box.cover03", "Page.Affine.Box.cover04", "Page.Affine.Box.cover05", "Page.Affine.Box.cover06", "Page.Affine.Box.cover07", "Page.Affine.Box.cover08", "Page.Affine.Box.cover09", "Page.Affine.Box.cover10", "Page.Affine.Box.cover11", "Page.Affine.Box.cover12", "Page.Affine.Box.cover13", "Page.Affine.Box.cover14", "Page.Affine.Box.cover15", "Page.Affine.Box.cover16", "Page.Affine.Box.cover17", "Page.Affine.Box.cover18", "Page.Affine.Box.cover19", "Page.Affine.Box.cover20", "Page.Affine.Box.cover21", "Page.Affine.Box.cover22", "Page.Affine.Box.cover23", "Page.Affine.Box.cover24", "Page.Affine.Box.cover25", "Page.Affine.Box.cover26", "Page.Affine.Box.cover27", "Page.Affine.Box.cover28", "Page.Affine.Box.cover29"] do
    inspectTheorem proof n.toName
  for n in claims do inspectTheorem proof n.toName
  IO.println s!"PASS {claims.size} endpoints"
