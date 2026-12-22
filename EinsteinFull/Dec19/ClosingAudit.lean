import EinsteinFull.Dec19.Closing
import EinsteinFull.Dec19.VelocityExpansionProof

/-!
# What the main theorem uses

A walk over all constants used, directly or indirectly, by the theorems of `Closing`. The build of
this file fails if one of them reaches the previously proved expansion of the velocity or the
previously proved first-order rate, or a declaration concluding one of their two statements. As a
control the same walk has to find the previous expansion under `velocityExpansion_proved`, which
cites it.
-/

open Lean Elab Command

namespace EinsteinFull.Dec19.Audit

/-- All constants reached from `root` through types and values, `root` included. -/
def reached (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some info := env.find? n then
        for m in info.getUsedConstantsAsSet do
          unless seen.contains m do
            todo := todo.push m
  return seen

/-- Is `n` one of the two previous main theorems, under any of their names? -/
def isPreviousMain (env : Environment) (n : Name) : Bool :=
  let last := match n with
    | .str _ s => s
    | _ => ""
  let head := (env.find? n).bind fun i => i.type.getForallBody.getAppFn.constName?
  last == "uniform_small_force_expansion" || last == "mobility_rate" ||
    head == some ``EinsteinFull.Blueprint.node_t_u3A_expansionStmt ||
    head == some ``EinsteinFull.Blueprint.node_t_u2E_mainStmt

run_cmd do
  let env ← getEnv
  for root in [``velocityExpansion_of_profile_tail, ``mobilityRate_of_profile_tail,
      ``velocityFamily_expansion_of_profile_tail] do
    let s := reached env root
    let bad := s.toList.filter (isPreviousMain env)
    logInfo m!"{root}: {s.size} constants reached; previous main theorems among them: {bad}"
    unless s.contains ``correlationRepresentation_proved &&
        s.contains ``correlationIntegralExpansion_of_profile_tail do
      throwError "the walk does not reach the two edges under {root}"
    unless bad.isEmpty do
      throwError "{root} reaches a previous main theorem"
  let control := (reached env ``velocityExpansion_proved).toList.filter (isPreviousMain env)
  logInfo m!"control velocityExpansion_proved: {control}"
  if control.isEmpty then
    throwError "the control failed: the walk found nothing"

end EinsteinFull.Dec19.Audit
