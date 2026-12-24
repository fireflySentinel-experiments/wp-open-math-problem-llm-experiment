# Universal graphs with forbidden subgraphs and the decision problem of Cherlin and Shelah

Lean 4 formalization of the six theorems of the paper *Universal graphs with forbidden subgraphs and the decision problem of Cherlin and Shelah* by Qiyuan (Alex) Gu ([paper](../paper/cfree-universal.pdf), [LaTeX source](../paper/cfree-universal.tex)).

## The result

For a family C of graphs, K(C) is the class of countable graphs containing no member of C as a subgraph. A member of K(C) is weakly universal if every member of K(C) is isomorphic to a subgraph of it, and strongly universal if every member is isomorphic to an induced subgraph of it. Cherlin and Shelah asked whether there is an algorithm deciding, for a finite family C of finite connected graphs, whether K(C) has a weakly universal member. The paper answers this in the negative: the existence of a strongly universal member is Π¹₁-complete, also for families of connected graphs, and the existence of a weakly universal member is Π¹₁-hard for such families. It also characterizes strong universality by joint embeddings of finite rooted graphs, gives a finitely branching tree description of the rooted ages, and gives a criterion for families containing countably infinite graphs.

## Statement

[`Challenge.lean`](Challenge.lean) states the six theorems. It imports Mathlib and the definition files in [`Challenge/`](Challenge), which import only Mathlib.

| Paper | Declaration | Statement |
|---|---|---|
| Theorem 1.2 | `CherlinShelah.mainResult` | existence of a strongly universal member of K(C) is Π¹₁-complete, also for families of connected graphs; existence of a weakly universal member is Π¹₁-hard for families of connected graphs; neither is decidable |
| Theorem 1.3 | `CherlinShelah.reduction` | from a program deciding a tree D ⊆ ℕ^{<ω} one computes a finite family C_D of finite connected graphs with edges such that K(C_D) has a strongly universal member if D is well founded and no weakly universal member if D has an infinite branch |
| Theorem 1.4 | `CherlinShelah.obstructions` | for a finite family C of finite graphs with K(C) nonempty, K(C) has a strongly universal member iff any two finite C-free graphs are compatible over the empty tuple and for no n ≥ 1 is there a family (H_s) indexed by finite binary sequences of finite C-free graphs with n roots, H_s ≼ H_{s0}, H_s ≼ H_{s1}, H_{s0} and H_{s1} incompatible |
| Theorem 3.1 | `CherlinShelah.transfer` | from a finite relational language L with arities at least 2 and a finite family F of finite connected L-structures with a fact one computes a finite family B of finite connected graphs with edges such that a universal member of K_L(F) for injective homomorphisms, a strongly universal member of K(B) and a weakly universal member of K(B) exist together or not at all |
| Theorem 6.4 | `CherlinShelah.levels` | truncation makes the levels T_n of depth-d closures a tree in which every node lies on a branch, its branches are in bijection with the rooted ages 𝒯_n of n-tuples in countable existentially closed C-free graphs, and K(C) has a strongly universal member iff T_0 has exactly one node on each level and no T_n contains a binary subdivision |
| Theorem 7.2 | `CherlinShelah.ordinal` | for a finite family C of graphs with a countably infinite member, K(C) has a strongly universal member iff for some 0 < α < ω₁ there is a class of finite α-labelled graphs that is closed under embeddings, has one empty member, labels every finite C_fin-free graph, has amalgamation, and whose trees D(𝒜, β) are well founded for all 0 < β < ω₁ |

Finite graphs are given by a number of vertices and a list of edges (`FinGraph`), finite relational structures likewise (`FinStructure`), finite families by lists, and programs by `Nat.Partrec.Code`. Π¹₁ sets are defined by formulas ∀ f ∈ ℕ^ℕ φ(e, f) with φ an arithmetical formula with the function symbol f (`IsPi11`), and completeness and hardness refer to computable many-one reductions on codes of finite families (`IsPi11Complete`, `IsPi11Hard`). The definitions of Section 6 (separations, transversal families τ, closures of depth d, fixed families, the bounds h, b, x_i, M(n, d), the nodes and branches of T_n) are in [`Challenge/Closure.lean`](Challenge/Closure.lean), those of Section 7 (α-labellings, the trees D(𝒜, β)) in [`Challenge/Labelled.lean`](Challenge/Labelled.lean).

[`Solution.lean`](Solution.lean) proves the six statements from the development in [`CFree/`](CFree). [`comparator.json`](comparator.json) lists them for [Comparator](https://github.com/leanprover/comparator) with the axioms `propext`, `Quot.sound` and `Classical.choice`.

## Proof outline

| Paper | Lean source |
|---|---|
| Lemma 2.1 (countable universal labelled graph from amalgamation) | `CFree/Amalgam.lean` |
| Lemma 2.2 (recursive tree normal form for Π¹₁ sets) | `CFree/Theorem2/KleenePi11.lean` |
| Section 3: the conditions (G1)–(G4), the family B, Lemma 3.2, the host J(Z) of Lemma 3.4, Theorem 3.1 | `CFree/Transfer/*.lean`, `CFree/Transfer.lean` |
| Section 4: counter machines, Proposition 4.1, the machine of Theorem 1.3 | `CFree/Theorem2/CounterMachine*.lean`, `CFree/Theorem2/TM2ToCounter.lean`, `CFree/Theorem2/RecordSystem.lean`, `CFree/Words.lean`, `CFree/Reduction.lean` |
| Section 5: Lemma 5.1, existentially closed extensions, Proposition 5.2, Lemma 5.3, Theorem 1.4 | `CFree/RootedAge.lean`, `CFree/Obstructions.lean` |
| Corollary 5.5 and Theorem 1.2 | `CFree/Upper.lean`, `CFree/Main.lean` |
| Section 6: Lemmas 6.1 and 6.3, Proposition 6.2, Theorem 6.4 | `CFree/Closure.lean`, `CFree/Levels.lean` |
| Section 7: α-labellings, Lemma 7.1, Theorem 7.2 | `CFree/Theorem3.lean`, `CFree/Ordinal.lean` |
| Supporting material: graphs on finite types, König's lemma for trees with finite levels, transversals, chains of graphs, primitive recursive list operations, the graph encoding of relational structures | `CFree/Defs.lean`, `CFree/TreeLemmas.lean`, `CFree/Theorem1/*.lean`, `CFree/Theorem2/CliqueEncoding.lean` |

## Building and verifying

```
lake exe cache get
lake build
lake comparator --config comparator.json
```

## AI use

The result and the Lean development were obtained with LLM assistance.
