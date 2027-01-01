# Entropy and additive energy of GHZ wins

[GhzResults.lean](GhzResults.lean) imports all results. Names are in `AffineGHZ` and use the binary questions, unrestricted local tables and OR error `actual` from the released `AffineGHZ` module.

## External inputs

Theorems 4 and 5, the weighted bound and Corollary 6 take two explicit hypotheses defined in [GhzPenalty.lean](GhzPenalty.lean).

* `Rate n t` means $0<t\le 1/2$ and $\omega_j\le 2^{-tj/2}$ for every $0\le j\le n$. Thus $t=2\lambda$.
* `Liao n` is the paper’s external Lemma 7 on the binary pair space. For every continuous real functional $\phi=2\tau$ on weight vectors, require translation invariance on laws, increase under independent addition at most the entropy increase, and average increase under finite conditioning at most the entropy loss. The input asserts that for each law $X$ some subspace $H$ satisfies $\phi(U_H)\le\phi(X)+8\Delta(X)$.

Neither external estimate is proved here. The distance bound uses only `Rate`. The rigidity and counting identities below use neither.

## Correspondence

| Paper | Lean declarations and scope |
|---|---|
| §3 | `distance_from_flat` bounds twice the entropic Ruzsa distance to every uniform subspace law when one strategy wins on the support. |
| Theorem 4 | `theorem_four` gives both inequalities in bits for every probability law. `information_min` proves attainment of the minimum of $H(S)-H(S\mid X)$ over winning channels. Rows at null questions can be filled by any winning table. |
| §5 and Theorem 5 | `expansion` and `additive_energy` use one fixed distribution on strategies with win probability at least $p>0$ throughout the support or nonempty set, respectively. `quadruple_count` identifies the ordered zero-sum count with the sum of squared pair counts. |
| §6 | `weighted_energy` allows arbitrary nonnegative weights with the same guarantee wherever positive. `energy_triples` expands the weighted sum with the fourth entry determined. `lifted_cubes` counts ordered tuples for $d\ge2$ on a nonempty subset of one strategy’s wins, allowing repeats. `cube_count` works for every section of reduction modulo two. |
| Sharpness and rigidity | `uniform_growth` gives zero growth on subspaces. `cubic_iff_affine` characterizes nonempty sets with $E=M^3$. `cubic_wins_iff` additionally requires zero common directions for simultaneous wins. `max_cubic_wins` proves the maximum size $2^{\lfloor3n/2\rfloor}$ and attainment. |

Internally entropy uses natural logs. `threshold n t p` equals $L_p\ln 2$. The definitions `coefficient`, `slope`, `saving` and `powerIndex` give $C=8(1-t)$, $a=t/C$, $\gamma=a/(2+a)$ and $4/(3-\gamma)$. `numerical_scale` checks the arithmetic at $\lambda=99564/551569$ without establishing that rate.

## Proof route

The penalty minimizes cross entropy against positive functions whose averages on every translated subspace obey the affine game bound. Lean checks compactness, the log-sum inequality, both penalty conditions and removal of the positivity floor. A winning channel’s marginal then gives the information bound. For energy, swapping two entries preserves the weighted quadruple law. Comparing each pair with a product of power weights yields the stated exponent.

The proof bypasses the exact flat information identity. Liao’s endgame corrections and the conditional Song–Yue refinement are outside this formalization.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
