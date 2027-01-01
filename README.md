# Classical GHZ on affine question sources

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/affine-ghz/releases/tag/v1.0.0)

Three players try to win every round of a repeated GHZ game. What happens when the two input strings are chosen uniformly subject to binary linear equations? Count the independent directions that can be added to either string separately while preserving the equations. The best classical winning probability is exactly that of the ordinary game with this many rounds. Each equation can remove at most two rounds, and this bound is sharp. We also show that if a strategy wins on a set of pairs carrying more than three halves of a bit of entropy per round, adding two independent samples increases entropy by a fixed fraction of the excess. This bounds the number of additive quadruples among the winning pairs.

## Scope and verification

The affine value formula and the version with linear tests on the answers are self-contained. They do not improve the unrestricted repetition rate. The entropy and counting bounds use exponential decay for the ordinary game and Liao’s Lemma 7. The numerical example uses Theorem 1 of [Crossing at maximum entropy](https://github.com/macklpgr/ghz-repetition/releases/tag/v1.0.0). A separate refinement uses Song and Yue’s Lemma 4.161. The external proofs and certificates were not reverified here.

Run `python3 -B check/finite.py` from the repository root and compare with [the recorded output](check/output.txt). The program uses only the Python standard library. It optimizes over all 307 two-bit affine sources and all five answer kernels with uniform weights and a second choice of weights constant within each common-direction coset. It also tests perfect play by binary elimination for all 26,387 three-bit affine sources and all 16 answer kernels. The three-bit check does not compute imperfect values. The tests do not verify the entropy arguments.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/affine-ghz/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
