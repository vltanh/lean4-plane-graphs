module

public import PlaneGraphs.Cactus.Defs

/-! # Induced subgraphs of a cactus

A connected induced subgraph of a cactus is a cactus: its cycles are cycles of the cactus.

* `SimpleGraph.IsCactus.induce`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A connected induced subgraph of a cactus is a cactus. Two cycles of the subgraph with a common
edge are, in the cactus, two cycles with a common edge, so they have the same subgraph. -/
theorem IsCactus.induce (hG : G.IsCactus) {s : Set V} (hs : (G.induce s).Connected) :
    (G.induce s).IsCactus := by
  refine ⟨hs, fun u v c c' hc hc' e he he' => ?_⟩
  let f : G.induce s →g G := (Embedding.induce (G := G) s).toHom
  have hf : Function.Injective f := (Embedding.induce (G := G) s).injective
  have hmem : ∀ {w : s} (q : (G.induce s).Walk w w), e ∈ q.edges → e.map f ∈ (q.map f).edges :=
    fun q h => by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem h
  have h := hG.2 (c.map f) (c'.map f) (hc.map hf) (hc'.map hf) _ (hmem c he) (hmem c' he')
  rw [Walk.toSubgraph_map, Walk.toSubgraph_map] at h
  refine Subgraph.ext ?_ ?_
  · have h' := congrArg Subgraph.verts h
    simp only [Subgraph.map_verts] at h'
    exact Set.image_injective.2 hf h'
  · ext a b
    have h' := congrArg (fun H : G.Subgraph => H.Adj (f a) (f b)) h
    simp only [Subgraph.map_adj, Relation.Map, hf.eq_iff, exists_eq_right_right,
      exists_eq_right] at h'
    exact h' ▸ Iff.rfl

end SimpleGraph
