import Lake
open Lake DSL

package EinsteinFull

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc2"

-- Continuous-path Markov processes, killed processes, exit times, Feynman–Kac.
require «MarkovProcess» from git
  "https://github.com/scottnarmstrong/MarkovProcess" @ "666cda029098a1106914fc9fa7abd1727573284a"

-- Reusable probability results, including martingale limit theorems.
require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "4813e841be22ce80bb1ad2d24ba606a63eb98b8a"

-- The coarse-graining library of Armstrong and Kuusi (library name `Homogenization`).
require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

-- Homogenization at a polynomial scale in high contrast (Armstrong, Kuusi, Loher): non-isotropic
-- quantitative homogenization, first-order correctors, Liouville theorem, large-scale regularity.
require «HighContrastHomogenization» from git
  "https://github.com/scottnarmstrong/HighContrastHomogenization" @ "7a13dbcd8d6609264a713373f5c69ceeac870472"

-- De Giorgi–Nash–Moser, Harnack, parabolic Caccioppoli, Nash–Aronson, Schauder.
require «elliptic_regularity» from git
  "https://github.com/scottnarmstrong/EllipticRegularityLean" @ "1e29da02bcc6e3c2359a5b8e0559e76d02ec4002"

-- Diffusions in random fields as Feller processes; invariance principle.
require «superdiffusion_clt» from git
  "https://github.com/scottnarmstrong/SuperdiffusionCLT" @ "86a3370af08834e804bbb307b6f10e9157036dbe"

-- Reversible diffusion `a⁻¹ ∇·(a ∇)` in a random environment (Armstrong, Bou-Rabee, Kuusi).
require SubdiffusiveProcess from git
  "https://github.com/nitromannitol/subdiffusive-process" @ "4c6b8fa60357a07fd5713e5104a6cc70f8e432dc"

-- Armstrong, Kuusi and Mourrat, Quantitative Stochastic Homogenization and Large-Scale Regularity:
-- the statements of the book used here, proved.
require QuantitativeStochasticHomogenization from git
  "https://github.com/nitromannitol/Quantitative-Stochastic-Homogenization" @ "8ffd2793799b2ce352ff91cbe1eaaa1343197822"

-- The blueprint library of the paper (environments, diffusions, generators), vendored.
lean_lib EinsteinRelation where
  srcDir := "vendor/EinsteinRelation"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

-- The root module and its imports, and every module of `EinsteinFull/Homogenization/` and
-- `EinsteinFull/Dec19/`.
@[default_target]
lean_lib EinsteinFull where
  globs := #[.one `EinsteinFull, .submodules `EinsteinFull.Homogenization, .submodules `EinsteinFull.Dec19]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib EinsteinFullAudit where
  globs := #[.submodules `EinsteinFullAudit]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
