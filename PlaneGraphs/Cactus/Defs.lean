module

public import PlaneGraphs.Drawing.Local

/-! # Cactus graphs

A cactus is a connected graph in which every edge lies on at most one cycle; equivalently, two
cycles with distinct subgraphs share at most one vertex.

* `SimpleGraph.IsCactus`.
* `SimpleGraph.isCactus_iff_subsingleton_inter`: the characterization by common vertices.
* `SimpleGraph.PlaneDrawing.IsRegular.exists_gap_subset_inside`: in a regular drawing, the two
  edges of a cycle at a vertex are consecutive in the counterclockwise order, and the gap between
  them that lies inside the cycle meets no point of the drawing.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A cactus: a connected graph in which every edge lies on at most one cycle, that is, two cycles
through a common edge have the same subgraph. -/
def IsCactus (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃u v : V⦄ (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle → c'.IsCycle →
    ∀ e ∈ c.edges, e ∈ c'.edges → c.toSubgraph = c'.toSubgraph

theorem IsCactus.connected (hG : G.IsCactus) : G.Connected := hG.1

/-- In a cactus, two cycles with distinct subgraphs share at most one vertex. -/
theorem IsCactus.subsingleton_inter (hG : G.IsCactus) {u v : V} {c : G.Walk u u}
    {c' : G.Walk v v} (hc : c.IsCycle) (hc' : c'.IsCycle) (hne : c.toSubgraph ≠ c'.toSubgraph) :
    (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  sorry

/-- A connected graph is a cactus exactly when two cycles with distinct subgraphs share at most one
vertex. -/
theorem isCactus_iff_subsingleton_inter : G.IsCactus ↔ G.Connected ∧
    ∀ ⦃u v : V⦄ (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle → c'.IsCycle →
      c.toSubgraph ≠ c'.toSubgraph → (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  sorry

namespace PlaneDrawing

variable [Finite V] {D : G.PlaneDrawing} {u v a b : V} {c : G.Walk u u}

/-- In a regular drawing, the two edges of a cycle at a vertex `v`, to `a` and to `b`, are
consecutive in the counterclockwise order at `v`, and the gap between them that lies inside the
cycle meets no point of the drawing, for a small radius. -/
theorem IsRegular.exists_gap_subset_inside (hD : D.IsRegular) (hc : c.IsCycle)
    (ha : s(v, a) ∈ c.edges) (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) :
    ∃ r > 0,
      (D.nextCCW v a = b ∧ D.gap v a r ⊆ D.inside c ∧ Disjoint (D.gap v a r) D.image) ∨
      (D.nextCCW v b = a ∧ D.gap v b r ⊆ D.inside c ∧ Disjoint (D.gap v b r) D.image) := by
  sorry

end PlaneDrawing

end SimpleGraph
