# Independent statement comparisons

Theorems 1.1 and 1.2 and Proposition 7.1 of the paper in [`paper/`](../paper/) are restated here using
nothing but Mathlib.
Each restatement is proved from the library, and
[leanprover/comparator](https://github.com/leanprover/comparator) checks that the statement proved from
the library is the restated one. A reader who wants to know what these results say, and what they
assume, therefore needs only the corresponding challenge and the vocabulary, not the library.

A fourth pair, `Dec19`, does the same for the revised version of the paper, whose text is
not in this repository: its challenge states every
theorem of [`EinsteinFull/Dec19/Closing.lean`](../EinsteinFull/Dec19/Closing.lean), 25 in all. They are the
numbered results of the revised version and some facts used between them. Each is a proposition of
`Statements.lean`, restated in the vocabulary, except one, which writes its type out: the decay of the
centered fluxes and the comparison of the evolved fields hold with the same exponent.

## How a pair is built and checked

| File | Role |
| --- | --- |
| `<Pair>/Challenge.lean` | The statements, each with `sorry` as its proof: one theorem in each of the first three pairs, 25 in `Dec19`. Its module docstring states the results in words, or says where the words are, and names the axioms that the proofs use. **This is the file to read**, together with the vocabulary it imports. |
| `Vocabulary/` | The definitions that the statements use, and the literature inputs with their statements, restated: one file per library module that declares one of them. Fourteen files declare nothing and keep the import structure of the challenges, because the inputs of their library modules, or the inputs whose statements use their declarations, are proved: `EinsteinFull/External/DFGWInvariance.lean`, `EinsteinFull/External/AKMWhiteNoiseExistence.lean`, `EinsteinFull/External/AKMSublinearCorrectors.lean`, `EinsteinFull/External/AKMAveragedCorrector.lean`, `EinsteinFull/External/AKMBlockBoundary.lean`, `EinsteinFull/External/AKMBlockChange.lean`, `EinsteinFull/External/AKMBlockClt.lean`, `EinsteinFull/External/AKMCoarsenedCoefficientEstimates.lean`, `EinsteinFull/External/AKMLocalizedEnergy.lean`, `EinsteinFull/External/AKMNegativeSobolev.lean`, `EinsteinFull/External/Source/AKMSelectedLocalizedEnergy.lean`, `EinsteinFull/External/Draft/AKMBlockEstimates.lean`, `EinsteinFull/External/GMPVelocity.lean`, and `EinsteinFull/External/BassContinuousElliptic.lean`. The file `EinsteinFull/Frozen/GantertRegenerationTail.lean` declares nothing and keeps the import structure of the challenges; the library has no module of that name, and the statement of the regeneration tail is the theorem `EinsteinFull.External.gantert_regeneration_tail_holds`. These files import only Mathlib and each other. |
| `<Pair>/Solution.lean` | The proof. It imports the library, states the same theorems and proves each with the library theorem. |
| `<Pair>/comparator.json` | The comparator configuration: the challenge and solution modules, the theorem names and the permitted axioms, namely `propext`, `Classical.choice` and `Quot.sound`. |
| `Axioms.lean` | The axiom report of all twenty-one numbered results, the strengthened renewal theorem, every theorem of `EinsteinFull/Dec19/Closing.lean`, `localizedSolution_everywhere`, and the theorems of `ReflectionSymmetry.lean` and `NoTaylorExpansion.lean` in the same folder, checked by `scripts/check_axioms.py`. |

**What the vocabulary restates.** The definitions are restated under their library names, copied from the
library source in the context (`namespace`, `open`, `variable`, local attributes) in which they are
declared there, together with the instances declared next to them and the lemmas that some definitions
need. A literature input that a result uses would be restated as the same named axiom, with its
statement; every input of these results is now proved, so the vocabulary declares none. The
comparator compares each restated declaration with the library's declaration of the same name, so a
definition that differs from the library's, even in an instance or an auxiliary proof, is rejected.

**Why one vocabulary file per library module.** Lean resolves type-class instances from the modules that
a file imports, and it shares an auxiliary proof between declarations of one file when they prove the
same proposition. Each vocabulary file therefore restates one library module and imports exactly the
Mathlib modules that this library module sees, together with the vocabulary files of the library
modules below it. Each challenge imports the vocabulary and the Mathlib modules seen by the library
module that states its result.

## Running the check

```bash
./scripts/run_comparators.sh --palomar
```

builds the library and the audit modules and runs the four pairs with the comparator, which replays
each solution with Lean's kernel and with NanoDa, both bundled with the pinned toolchain; it needs
`bubblewrap`. The con-ron kernel, in its verified mode, declines every proof that uses an axiom beyond
the standard three; it is not configured. The
[comparator workflow](../.github/workflows/comparator.yml) runs the same check after each successful CI run on `main`, and on manual dispatch.
