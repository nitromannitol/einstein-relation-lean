import EinsteinFull.Dec19.Closing
import EinsteinFull.Dec19.VelocityExpansionProof

/-!
# What the numbered results use

The build of this file fails if a theorem of `Closing` uses an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, or if a proposition of `Statements` has no theorem of exactly
this type in `Closing`. It also fails if the expansion of the velocity or the mobility estimate of
`Closing` uses the previously proved expansion of the velocity or the previously proved mobility
estimate, under any of their names. As a control the same search has to find the previous expansion
under `velocityExpansion_proved`, which cites it.
-/

open Lean Elab Command

namespace EinsteinFull.Dec19.Audit

/-- All constants of this repository reached from `root` through types and values. -/
def reached (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let isOwn : Array Bool := env.header.moduleNames.map fun m =>
    m.getRoot == `EinsteinFull || m.getRoot == `EinsteinRelation
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    if let some i := env.getModuleIdxFor? n then
      unless isOwn[i.toNat]! do continue
    seen := seen.insert n
    let some info := env.find? n | continue
    for m in info.type.getUsedConstants do
      unless seen.contains m do todo := todo.push m
    if let some v := info.value? (allowOpaque := true) then
      for m in v.getUsedConstants do
        unless seen.contains m do todo := todo.push m
  return seen

/-- Is `n` one of the two previous theorems, under any of their names? -/
def isPreviousMain (env : Environment) (n : Name) : Bool :=
  let last := match n with
    | .str _ s => s
    | _ => ""
  let head := (env.find? n).bind fun i => i.type.getForallBody.getAppFn.constName?
  last == "uniform_small_force_expansion" || last == "mobility_rate" ||
    head == some ``EinsteinFull.Blueprint.node_t_u3A_expansionStmt ||
    head == some ``EinsteinFull.Blueprint.node_t_u2E_mainStmt

/-- The declarations of one file. -/
def declarations (env : Environment) (file : Name) : CommandElabM (Array Name) := do
  let some i := env.getModuleIdx? file | throwError "{file} is not imported"
  return env.header.moduleData[i.toNat]!.constNames

run_cmd do
  let env ← getEnv
  let results := (← declarations env `EinsteinFull.Dec19.Closing).filter fun n =>
    !n.isInternal && ((env.find? n).any fun i => i matches .thmInfo _)
  for n in results do
    for a in ← liftCoreM (collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} uses the axiom {a}"
  let mut stated : Nat := 0
  for s in ← declarations env `EinsteinFull.Dec19.Statements do
    unless s.toString.endsWith "Statement" do continue
    -- `RenewalStatement` is the conjunction of these two
    if s == ``RenewalMomentStatement || s == ``RenewalGeneratingFunctionStatement then continue
    unless results.any fun n => (env.find? n).any fun i => i.type.isConstOf s do
      throwError "no theorem of Closing has the type {s}"
    stated := stated + 1
  logInfo m!"{results.size} theorems, {stated} propositions of Statements"

run_cmd do
  let env ← getEnv
  for root in [``Closing.velocityExpansion, ``Closing.mobilityRate,
      ``velocityFamily_expansion_by_kernels] do
    let s := reached env root
    unless s.contains ``correlationRepresentation_proved &&
        s.contains ``correlationIntegralExpansion_of_profile_tail do
      throwError "{root} does not use the two steps through the correlation kernels"
    let bad := s.toList.filter (isPreviousMain env)
    unless bad.isEmpty do throwError "{root} uses {bad}"
    logInfo (m!"{root}: {s.size} constants of this repository, neither the previous expansion of " ++
      m!"the velocity nor the previous mobility estimate among them")
  let control := (reached env ``velocityExpansion_proved).toList.filter (isPreviousMain env)
  if control.isEmpty then throwError "the control failed: the search found nothing"
  logInfo m!"control velocityExpansion_proved: {control}"

end EinsteinFull.Dec19.Audit
