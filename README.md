# Wikipedia Open Math Problem LLM Experiment

This repository collects raw research output, it is not actively maintained. The Lean formalizations are used for checking. They are correct as far as they go, but they may be incomplete, and they may not match the current version of the corresponding paper, since the papers are revised separately.

[![Lean](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/actions/workflows/lean.yml)

Each folder has the paper (PDF and LaTeX source) and, where linked, a Lean 4 formalization with no `sorry` (axioms: propext, Classical.choice, Quot.sound).

| Problem | Result | Files |
|---|---|---|
| Scholz conjecture | False: some n has ℓ(2ⁿ−1) > n−1+ℓ(n) | [paper](scholz-conjecture/paper/scholz-counterexample.pdf) · [Lean](scholz-conjecture/lean) |
| Lattice sphere packing | Density ≥ 2⁻ᵈ·d³·exp(−C(log d)^(2/3)(log log d)^(1/3)), C = 3(169π/336)^(1/3) | [paper](lattice-sphere-packing/paper/lattice-packing-d3-explicit.pdf) · [Lean](lattice-sphere-packing/lean) |
| Graham's pebbling conjecture | False: π(K₂□H) > π(K₂)π(H) for some H | [paper](graham-pebbling/paper/graham_pebbling_counterexample.pdf) · [Lean](graham-pebbling/lean) |
| Grünbaum–Nash-Williams conjecture | True: every 4-connected toroidal graph is Hamiltonian | [paper](grunbaum-nash-williams/paper/grunbaum-nash-williams.pdf) · [Lean](grunbaum-nash-williams/lean) |
| Toffoli–Margolus conjecture | False: a 3D reversible cellular automaton that is not locally reversible | [paper](reversible-cellular-automata/paper/revca.pdf) · [Lean](reversible-cellular-automata/lean) |
| Lander's conjecture | False: a Hadamard difference set in C₉ × C₈³ × C₂⁵ | [paper](lander-conjecture/paper/lander_counterexample.pdf) · [Lean](lander-conjecture/lean) |
| Universal C-free graphs | Existence is Π¹₁-complete, hence undecidable | [paper](cfree-universality/paper/cfree-universal.pdf) · [Lean](cfree-universality/lean) |
| Shelah's conjecture on the local Hanf number below the continuum | Independent of ZFC even when $\aleph_{\omega_1} < 2^{\aleph_0}$ | [paper](shelah-hanf-number/paper/shelah.pdf) |
| Symplectic isotopy conjecture for smooth plane curves | True: every smooth symplectic surface in ℂP² is symplectically isotopic to a nonsingular algebraic curve | [paper](symplectic-isotopy/paper/symplectic_isotopy.pdf) |
| Kudla's modularity conjecture for arithmetic special cycles | True: the arithmetic theta series on the ℤ-model of orthogonal Shimura varieties is a Siegel modular form in every codimension, with singular coefficients fixed by integral change of basis | [paper](kudla-modularity/paper/kudlamodular.pdf) |
| Siebert–Tian holomorphicity problem for hyperelliptic Lefschetz fibrations | Answered for every genus g ≥ 2: with irreducible singular fibers, distinct critical values and transitive monodromy on the Weierstrass points the fibration is holomorphic; when critical values may coincide there are nonholomorphic examples in every genus | [paper](hyperelliptic-lefschetz/paper/hyperelliptic.pdf) |
| Strominger–Yau–Zaslow conjecture (global special Lagrangian torus fibrations) | False for varying Kähler classes near a large complex structure limit: a maximally unipotent degeneration of abelian threefolds with flat Kähler metrics and Kapustin–Orlov mirrors on which no closed special Lagrangian current of any phase is supported on a three-torus, so there is no global piecewise smooth special Lagrangian torus fibration | [paper](syz-conjecture/paper/syz_abelian.pdf) |

