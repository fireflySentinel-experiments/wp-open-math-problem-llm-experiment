# A three-dimensional reversible cellular automaton that is not locally reversible

Lean 4 formalization of a three-dimensional counterexample to local reversibility of reversible cellular automata.

## The result

Toffoli and Margolus (1990, Conjecture 8.1) conjectured that every reversible cellular automaton is structurally reversible: after grouping cells into blocks, one step can be written as a finite composition of invertible finite primitives without extra state variables. Kari (1996) formalized this via block permutations and partial shifts, proved it in dimensions one and two, and conjectured that it holds in all dimensions (Kari 1996, Conjecture 5.3; Kari 2018, Problem 3). This repository proves that the conjecture fails in dimension three.

Qiyuan (Alex) Gu, [*A three-dimensional reversible cellular automaton that is not locally reversible*](../paper/revca.pdf). [Zenodo](https://doi.org/10.5281/zenodo.25150493).

## Statement

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states Theorems 1.2 and 1.3 of the paper:

| Declaration | Statement |
|---|---|
| `ReversibleCellularAutomata.exists_non_locally_reversible_3d_ca` | Theorem 1.2: there exist a finite nonempty alphabet `T` and a reversible 3D cellular automaton `F` on `T^{ℤ³}` that is not locally reversible, such that `F` has neighbourhood `[-1,2]×[-2,3]×{0,1}` and `F⁻¹` has neighbourhood `[-1,2]×[-2,3]×{-1,0}` |
| `ReversibleCellularAutomata.exists_planar_factors_of_full_shift` | Theorem 1.3: there are planar shifts of finite type `X`, `Y` and an integer `λ > 1` such that `X × Y` is conjugate to the full shift on `λ²` symbols, `X` and `Y` each have `λ^{mn}` points fixed by the translations `(m,0)` and `(0,n)`, and `X^{[a,b]} × F_C` is not conjugate to any full shift, for all `a, b ≥ 1` and every finite nonempty alphabet `C` |

Conventions in [`Challenge.lean`](Challenge.lean):

* `HasNeighbourhood F N`: `F` is given on the finite neighbourhood `N : Finset (Fin 3 → ℤ)` by a local rule `f : (N → A) → A`.
* `IsCellularAutomaton F`: `HasNeighbourhood F N` holds for some finite `N`.
* `IsReversibleCA F`: `F` is a cellular automaton with a two-sided inverse `G` that is also a cellular automaton.
* `groupConfig n`: groups cells of `ℤ³` into rectangular blocks of size `n 0 × n 1 × n 2`.
* `IsBlockPermutation G`: given positive periods `m : Fin 3 → ℕ`, a finite set `D ⊂ ℤ³` whose translates `D + m ⊙ κ` partition `ℤ³`, and a permutation `π` of `B^D`, `G` applies `π` independently to every block.
* `IsPartialShift G`: given a finite track index `ι`, track alphabets `T : ι → Type`, a bijection `χ : B ≃ ∀ i, T i`, and displacement vectors `v : ι → ℤ³`, `G` shifts each track `i` by `v i`.
* `IsLocallyReversible F`: after some rectangular grouping `n`, the grouped map `F^{[n]}` is a finite composition of block permutations and partial shifts.
* `IsShiftOfFiniteType X`: `X ⊂ A^{ℤ²}` is the set of configurations none of whose translates shows a forbidden pattern on a finite window.
* `IsConjugate X Y`: a bijection `X ≃ Y` given in both directions by local rules on finite neighbourhoods.
* `productShift X Y`, `groupPlane a b`, `torusPoints X m n`: the product subshift, the grouping into `a × b` rectangles, and the points of `X` fixed by the translations `(m,0)` and `(0,n)`.

[`Solution.lean`](Solution.lean) proves both theorems from the development in [`RevCA/`](RevCA). [`comparator.json`](comparator.json) lists them for `lake comparator` with the axioms `propext`, `Quot.sound` and `Classical.choice`.

## Proof outline

The construction builds two 2D subshifts of finite type $X$ and $Y$ whose product $X \times Y$ is conjugate to a full shift $\mathcal{F}_T$, while no grouping $X^{[n_1,n_2]} \times \mathcal{F}_C$ is conjugate to a full shift. The 3D reversible cellular automaton $F$ decodes each horizontal layer of $T^{\mathbb{Z}^3}$ into $(x_z, y_z) \in X \times Y$ and shifts the $Y$-components vertically by one layer. If $F$ were locally reversible, horizontal slab spaces would force $X^{[n_1,n_2]} \times \mathcal{F}_C$ to be conjugate to a full shift.

| Step | Lean source |
|---|---|
| Quaternion division algebra $D = (\theta, -1)_{\mathbb{Q}}$ ($\theta = 1 - 2^{-50}$), bases, swap tensor $\Omega$, rank-one identity | [`RevCA/Quat.lean`](RevCA/Quat.lean) |
| $L^1$-norm positivity bounds and positive integer matrices $M, N, U, V, W$ | [`RevCA/Positivity.lean`](RevCA/Positivity.lean) |
| General 2D symbolic dynamics, sliding-block conjugacies, and 2D spatial blocking | [`RevCA/Shifts2D.lean`](RevCA/Shifts2D.lean) |
| 2D subshifts $X, Y$ and explicit four-stage conjugacy $\Phi : X \times Y \simeq \mathcal{F}_T$ | [`RevCA/Factors2D.lean`](RevCA/Factors2D.lean) |
| Upper triangularization over $\mathbb{C}$, Vandermonde eigenvalue lemma, and division-ring obstruction | [`RevCA/LinearObstruction.lean`](RevCA/LinearObstruction.lean) |
| Vertically periodic strip counts and proof that $X^{[a,b]} \times \mathcal{F}_C \not\simeq \mathcal{F}_B$ | [`RevCA/StripCount.lean`](RevCA/StripCount.lean) |
| Periodic-point counts $\lambda^{mn}$ of $X$ and $Y$ on rectangular tori | [`RevCA/PeriodicCounts.lean`](RevCA/PeriodicCounts.lean) |
| 3D reversible CA, slab spaces, normal form for periodic block permutations and partial shifts, and non-local-reversibility | [`RevCA/CA3D.lean`](RevCA/CA3D.lean) |
| Bridge to the Mathlib-only statement in `Challenge.lean` | [`Solution.lean`](Solution.lean) |

## Building and verifying

The project uses Lean `v4.35.0-rc4` and Mathlib `v4.35.0-rc4`, and every Lean file uses the module system.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## AI use

The result and the Lean development were obtained with LLM assistance.

## Licence

Apache-2.0 (see [`LICENSE`](LICENSE)).
