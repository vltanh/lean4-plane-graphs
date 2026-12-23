module

public import PlaneGraphs.Cactus.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Subdivisions of a graph

A subdivision of `H` in `G` (a topological minor) maps the vertices of `H` injectively to vertices
of `G`, its branch vertices, and each edge of `H` to a path of `G` between the branch vertices of
its ends, so that the paths of distinct edges meet only in common ends, and no path passes through
another branch vertex.

* `SimpleGraph.Subdivision H G`.
* `SimpleGraph.Subdivision.exists_isCycle_of_complete_or_bipartite`: a graph with a subdivision of
  `K₅` or of `K₃,₃` has two cycles with distinct subgraphs and two common vertices.
* `SimpleGraph.IsCactus.isEmpty_subdivision_complete`,
  `SimpleGraph.IsCactus.isEmpty_subdivision_bipartite`: a cactus has no subdivision of `K₅` or of
  `K₃,₃`.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subdivision of `H` in `G`: an injective map of the vertices of `H` to vertices of `G` and, for
each edge of `H`, a path of `G` between the images of its ends, avoiding the images of the other
vertices, such that the paths of distinct edges meet only in images of vertices. -/
structure Subdivision (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- The branch vertex of each vertex of `H`. -/
  toEmbedding : W ↪ V
  /-- The path of an edge of `H`. -/
  path : ∀ ⦃a b : W⦄, H.Adj a b → G.Walk (toEmbedding a) (toEmbedding b)
  isPath : ∀ ⦃a b : W⦄ (h : H.Adj a b), (path h).IsPath
  path_symm : ∀ ⦃a b : W⦄ (h : H.Adj a b), path h.symm = (path h).reverse
  notMem_support : ∀ ⦃a b : W⦄ (h : H.Adj a b) (c : W), c ≠ a → c ≠ b →
    toEmbedding c ∉ (path h).support
  mem_range_of_mem_support : ∀ ⦃a b a' b' : W⦄ (h : H.Adj a b) (h' : H.Adj a' b'),
    s(a, b) ≠ s(a', b') → ∀ x ∈ (path h).support, x ∈ (path h').support → x ∈ range toEmbedding

namespace Subdivision

/-- If `H` has two cycles with distinct subgraphs and two common vertices, so has every graph with
a subdivision of `H`. -/
theorem exists_isCycle (f : Subdivision H G) {a b : W} (C : H.Walk a a) (C' : H.Walk b b)
    (hC : C.IsCycle) (hC' : C'.IsCycle) (hne : C.toSubgraph ≠ C'.toSubgraph)
    (hint : ¬ (C.toSubgraph.verts ∩ C'.toSubgraph.verts).Subsingleton) :
    ∃ (u v : V) (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle ∧ c'.IsCycle ∧
      c.toSubgraph ≠ c'.toSubgraph ∧ ¬ (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  sorry

/-- A graph with a subdivision of `K₅` or of `K₃,₃` has two cycles with distinct subgraphs and two
common vertices: two triangles of `K₅` with a common edge, or two `4`-cycles of `K₃,₃` with a
common edge. -/
theorem exists_isCycle_of_complete_or_bipartite
    (h : Nonempty (Subdivision (completeGraph (Fin 5)) G) ∨
      Nonempty (Subdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G)) :
    ∃ (u v : V) (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle ∧ c'.IsCycle ∧
      c.toSubgraph ≠ c'.toSubgraph ∧ ¬ (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  sorry

end Subdivision

/-- A cactus has no subdivision of `K₅`. -/
theorem IsCactus.isEmpty_subdivision_complete (hG : G.IsCactus) :
    IsEmpty (Subdivision (completeGraph (Fin 5)) G) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨u, v, c, c', hc, hc', hne, hint⟩ :=
    Subdivision.exists_isCycle_of_complete_or_bipartite (G := G) (Or.inl ⟨f⟩)
  exact hint (hG.subsingleton_inter hc hc' hne)

/-- A cactus has no subdivision of `K₃,₃`. -/
theorem IsCactus.isEmpty_subdivision_bipartite (hG : G.IsCactus) :
    IsEmpty (Subdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨u, v, c, c', hc, hc', hne, hint⟩ :=
    Subdivision.exists_isCycle_of_complete_or_bipartite (G := G) (Or.inr ⟨f⟩)
  exact hint (hG.subsingleton_inter hc hc' hne)

end SimpleGraph
