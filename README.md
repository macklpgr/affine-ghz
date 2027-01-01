# Classical GHZ on affine question sources

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/affine-ghz/releases/tag/v1.0.1)

Three players try to win every round of a repeated GHZ game. What happens when the two input strings are chosen uniformly subject to binary linear equations? Count the independent directions that can be added to either string separately while preserving the equations. The best classical winning probability is exactly that of the ordinary game with this many rounds. Each equation can remove at most two rounds, and this bound is sharp. For any law supported on pairs won by one fixed strategy, adding two independent samples increases entropy by a fixed fraction of the excess above $3n/2$ bits. This bounds the number of additive quadruples among the winning pairs.

## Changes since [v1.0.0](https://github.com/macklpgr/affine-ghz/releases/tag/v1.0.0)

Clarified uniformity and fixed-strategy hypotheses and documented two corrections to the proof of Liao’s entropy lemma. Separated the conditional Song–Yue refinement from the principal bounds.

## Scope and verification

The affine value formula and the version with linear tests on the answers are self-contained. Proposition 2 allows arbitrary weights on the common-direction cosets, with uniform sampling within each coset. Uniformity of the three individual questions alone is insufficient.

The entropy and counting bounds use exponential decay for the ordinary game and [Liao’s Lemma 7](https://arxiv.org/pdf/2404.09639v1). The proof of Theorem 4 corrects two steps in the derivation of the constant 8. [Song and Yue, equation (7)](https://hexagonmath.org/pdf/2612.08763v1#page=4) already give the corrected endgame coefficient. The numerical example uses Theorem 1 of [Crossing at maximum entropy](https://github.com/macklpgr/ghz-repetition/releases/tag/v1.0.0). Only the separate refinement is conditional on [Song and Yue’s Lemma 4.161](https://hexagonmath.org/pdf/2612.08763v1). Its computational certificate has not been independently checked here.

Run `python3 -B check/finite.py` from the repository root and compare with [the recorded output](check/output.txt). The program uses only the Python standard library. It optimizes over all 307 two-bit affine sources and all five answer kernels with uniform weights and a second choice of weights constant within each common-direction coset. It also tests perfect play by binary elimination for all 26,387 three-bit affine sources and all 16 answer kernels. The three-bit check does not compute imperfect values. The tests do not verify the entropy arguments.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean proves all of Theorem 1 from the binary game, the projected-test formula and the sharp fixed-test bound with its equality case. The extension below treats the later entropy arguments under explicit hypotheses. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves cubic-energy rigidity without external entropy inputs. Theorems 4 and 5, the weighted energy inequality and Corollary 6 follow assuming ordinary GHZ decay and Liao’s entropy inequality. The decay proof in the separate GHZ project has no formal link here. Liao’s inequality and the exact flat-information identity remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/affine-ghz/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
