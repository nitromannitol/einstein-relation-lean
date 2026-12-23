import Mathlib.Data.Fin.Basic

/-! Vocabulary for `EinsteinFull.Frozen.JointObservationIndex`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

namespace EinsteinFull

/-- Indices for the d-by-d commutator and the one clock coordinate. -/
abbrev JointObservationIndex (d : ℕ) := (Fin d × Fin d) ⊕ Unit

end EinsteinFull
