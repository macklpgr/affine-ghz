# Classical GHZ on affine question sources

[AffineGHZ.lean](AffineGHZ.lean) proves all three assertions of Theorem 1 of the [tagged paper](https://github.com/macklpgr/affine-ghz/releases/tag/v1.0.0) from the binary game. The result holds in every dimension, including zero. The proof also covers the weighted projected-test formula, the sharp bound for a fixed test, and the equality case. There is no assumption on the unknown ordinary values.

## Replay

Use Lean 4.37.1 and an existing built mathlib cache at revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, including its dependencies. From this directory run

```sh
./replay.sh /absolute/path/to/.lake/packages
```

Set `LEAN_BIN` if your Lean binary lies outside the standard Elan toolchain directory. The script uses one worker at reduced priority, treats warnings as errors and prints the axiom dependencies of seven results. It makes no downloads.

The replayed source has SHA-256 `8dda061718f3d998d52245cd4a8c5864f611e33f6462a2f022872e6d3ca78e08`. All seven axiom checks report exactly `propext`, `Classical.choice` and `Quot.sound`.

## Theorems

All names below are in the namespace `AffineGHZ`.

| Statement | Checked declaration |
|---|---|
| Theorem 1, all three conclusions | `affine_ghz` |
| Exact value on an affine subspace | `exact_value` |
| Largest value at dimension m, with an attaining source | `max_value` |
| Perfect play exactly when the common direction space is zero | `perfect_iff` |
| Largest dimension permitting perfect play is ⌊3n/2⌋ | `perfect_threshold` |
| Proposition 2, arbitrary real coset probabilities and binary linear tests | `rank_formula` |
| Corollary 3, maximum for a fixed test | `max_test` |
| Common basis giving paired coordinates at equality | `paired_form` |
| Ordinary value is nonincreasing, with ω₀ = 1 and ω₁ = 3/4 | `omega_antitone`, `omega_zero`, `omega_one` |
| Independent finite mixtures cannot improve the optimum | `mixture_bound` |

## What is modeled

A strategy is a triple of unrestricted functions from binary vectors to binary vectors. `actual` is the sum of the three local responses on x, y and x+y, plus the coordinatewise OR. A zero error means all rounds are won. `omegaGHZ` optimizes that indicator over all response tables on a uniform independent question pair. The finite maximum is attained. `Perfect` asks for a single strategy that succeeds at every point of the translated source.

An affine source is a submodule H of the product space and a translation u. A law gives a nonnegative real weight to each element of H, with total one. `CosetLaw` requires invariance under shifts by common directions on either input, so zero-mass cosets are allowed. The test codomain is a finite binary coordinate space, which can always be chosen by identifying the finite-dimensional image of the test with such a space. Natural-number subtraction gives the positive part of a dimension expression. The maximizing-source statements use `IsGreatest`, proving both the bound and its attainment.

## Proof choices

The proof uses a linear section in place of the paper’s simultaneous basis decomposition. Write the source equations as Xx + Yy = 0, where X and Y map into the quotient by H. The kernel of v ↦ (Xv,Yv) is the common direction space K. A section of its image splits the part left after extracting the tested coordinates. The first player can compute Yy from Xx. The second can compute Xx from Yy. This lets them supply the two residual products locally. The lemma `polar` handles every rectangular binary linear map, so the remaining quadratic corrections are local functions of the three questions.

For the reverse inequality, `restrict_game` freezes an arbitrary translated block and produces an ordinary strategy. `mix` averages over these shifts without selecting representatives of the cosets. To attain the extremal rank, `attained_rank` uses a maximum-rank map from the test image into two copies of the constraint space. If the resulting equations are dependent it takes a subspace of the requested dimension. No strict decrease of ordinary values is needed.

## Scope

The later entropy-growth and additive-energy theorems, the lifted-cube bound and their external inputs are outside this formalization. The finite checks in the paper are independent and are not used here. OpenAI Codex prepared the proof under Mack Grenfell’s direction. No human mathematical review is claimed.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
