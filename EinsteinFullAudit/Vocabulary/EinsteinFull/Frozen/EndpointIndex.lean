import Mathlib.Data.Fin.Basic

/-! Vocabulary for `EinsteinFull.Frozen.EndpointIndex`: the declarations of that library module which the challenge statements use, copied verbatim in their context. -/

namespace EinsteinFull

/-- Indices for velocity endpoints (inl i), transpose (inr true), and clock (inr false). -/
abbrev EndpointIndex (d : ℕ) := Fin d ⊕ Bool

end EinsteinFull
