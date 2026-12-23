module

public import PlaneGraphs.Cactus.Contour.Defs

/-! # The contour of a regular drawing of a cactus is a Jordan curve around it

Let `D` be a regular straight-line drawing of a finite connected cactus with at least two vertices,
and `T` its outer face walk. For every small enough `ε > 0`, the contour at distance `ε`:

1. is a simple closed curve, the image of the circle under an injective continuous map, and misses
   the drawing;
2. has the drawing and the inside of every cycle in its inside;
3. lies outside every cycle, and is made of the offset segments of the darts of the outer face
   walk, parallel to their edges at distance `ε` on their right, and of arcs of radius `ε` around
   the vertices;
4. has a point `markPoint v` for each vertex `v`, injective in `v`, such that the segment from the
   point of `v` to `markPoint v` meets the contour only in `markPoint v` and the drawing only in the
   point of `v`;
5. has cross-cuts through the cuts of the graph: for a bridge, the segment across it at its middle
   between its two offset segments; for two edges of a cycle, an arc from the offset of the middle
   of one edge across it, inside the cycle to the middle of the other edge and across it to its
   offset. A cross-cut meets the contour in its ends, lies inside the contour otherwise, meets the
   drawing in the middles of the edges that it crosses, and misses the segments of item 4;
6. near the middle of an edge that it crosses, a cross-cut is the segment through the middle
   perpendicular to the edge, so that the two halves of the edge lie on different sides of it.

* `SimpleGraph.PlaneDrawing.ContourProperties`: the properties above for one `ε`.
* `SimpleGraph.PlaneDrawing.IsRegular.exists_contourProperties`: they hold for all small `ε`.
-/

@[expose] public section

open Set Metric Complex ComplexConjugate

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] (D : G.PlaneDrawing)

/-- The properties of the contour at distance `ε` of the drawing `D` along the outer face walk `T`:
the contour is a simple closed curve around the drawing and the insides of the cycles, made of
offset segments and arcs of radius `ε`, with a point `markPoint v` joined to each vertex `v` by a
segment, and with cross-cuts through the bridges and through pairs of edges of a cycle. -/
structure ContourProperties (T : D.OuterTour) (ε : ℝ) : Prop where
  isSimpleClosedCurve : Janiszewski.IsSimpleClosedCurve (D.contour T ε)
  exists_circle : ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧
    range f = D.contour T ε
  disjoint_image : Disjoint (D.contour T ε) D.image
  image_subset_inside : D.image ⊆ (D.contour T ε).inside
  inside_subset_inside : ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle →
    D.inside c ⊆ (D.contour T ε).inside
  subset_outside : ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle → D.contour T ε ⊆ D.outside c
  /-- The offset segment of the dart `(u, v)` is parallel to its edge at distance `ε` on its right,
  and passes the middle of the edge. -/
  offsetSeg_eq : ∀ k, ∃ a b : ℝ, 0 ≤ a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b ≤ 1 ∧
    D.offsetSeg T ε k = (fun t : ℝ => D.pos (T.dart k).1 +
      t * (D.pos (T.dart k).2 - D.pos (T.dart k).1) -
        ε * I * D.udir (T.dart k).1 (T.dart k).2) '' Icc a b
  cornerArc_subset : ∀ k, D.cornerArc ε (T.dart k).2 (T.dart k).1 ⊆ sphere (D.pos (T.dart k).2) ε
  markPoint_mem : ∀ v, D.markPoint T ε v ∈ D.contour T ε
  markPoint_injective : Function.Injective (D.markPoint T ε)
  segment_markPoint_inter_contour : ∀ v,
    segment ℝ (D.pos v) (D.markPoint T ε v) ∩ D.contour T ε = {D.markPoint T ε v}
  segment_markPoint_inter_image : ∀ v,
    segment ℝ (D.pos v) (D.markPoint T ε v) ∩ D.image = {D.pos v}
  /-- The cross-cut through a bridge: the segment across it at its middle, between its two offset
  segments. Near the middle, it is the line through the middle perpendicular to the edge. -/
  crossCut_bridge : ∀ ⦃u v : V⦄, G.Adj u v →
    (∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle → s(u, v) ∉ c.edges) →
    IsArc (segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u)) (D.offsetMid ε u v)
        (D.offsetMid ε v u) ∧
      segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) ∩ D.contour T ε =
        {D.offsetMid ε u v, D.offsetMid ε v u} ∧
      segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) \
        {D.offsetMid ε u v, D.offsetMid ε v u} ⊆ (D.contour T ε).inside ∧
      segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) ∩ D.image =
        {midpoint ℝ (D.pos u) (D.pos v)} ∧
      (∀ w, Disjoint (segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u))
        (segment ℝ (D.pos w) (D.markPoint T ε w))) ∧
      ∃ ρ > 0, ∀ z ∈ ball (midpoint ℝ (D.pos u) (D.pos v)) ρ,
        (z ∈ segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) ↔
          ((z - midpoint ℝ (D.pos u) (D.pos v)) * conj (D.pos v - D.pos u)).re = 0)
  /-- The cross-cut through two distinct edges of a cycle, given by their darts in the outer face
  walk: from the offset of the middle of the first edge across it, inside the cycle to the middle
  of the second edge, and across it to its offset. Near the middle of each edge, it is the line
  through the middle perpendicular to the edge. -/
  crossCut_cycle : ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle → ∀ j k : ZMod T.len,
    s((T.dart j).1, (T.dart j).2) ∈ c.edges → s((T.dart k).1, (T.dart k).2) ∈ c.edges →
    s((T.dart j).1, (T.dart j).2) ≠ s((T.dart k).1, (T.dart k).2) →
    ∃ L, IsArc L (D.offsetMid ε (T.dart j).1 (T.dart j).2)
        (D.offsetMid ε (T.dart k).1 (T.dart k).2) ∧
      L ∩ D.contour T ε =
        {D.offsetMid ε (T.dart j).1 (T.dart j).2, D.offsetMid ε (T.dart k).1 (T.dart k).2} ∧
      L \ {D.offsetMid ε (T.dart j).1 (T.dart j).2, D.offsetMid ε (T.dart k).1 (T.dart k).2} ⊆
        (D.contour T ε).inside ∧
      L ∩ D.image = {midpoint ℝ (D.pos (T.dart j).1) (D.pos (T.dart j).2),
        midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)} ∧
      (∀ x, Disjoint L (segment ℝ (D.pos x) (D.markPoint T ε x))) ∧
      (∃ ρ > 0, ∀ z ∈ ball (midpoint ℝ (D.pos (T.dart j).1) (D.pos (T.dart j).2)) ρ,
        (z ∈ L ↔ ((z - midpoint ℝ (D.pos (T.dart j).1) (D.pos (T.dart j).2)) *
          conj (D.pos (T.dart j).2 - D.pos (T.dart j).1)).re = 0)) ∧
      ∃ ρ > 0, ∀ z ∈ ball (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)) ρ,
        (z ∈ L ↔ ((z - midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)) *
          conj (D.pos (T.dart k).2 - D.pos (T.dart k).1)).re = 0)

variable {D}

/-- For a regular drawing of a finite connected cactus with at least two vertices and its outer
face walk, the contour at distance `ε` has the properties `ContourProperties` for every small
enough `ε > 0`. -/
theorem IsRegular.exists_contourProperties (hG : G.IsCactus) (hD : D.IsRegular) [Nontrivial V]
    (T : D.OuterTour) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → D.ContourProperties T ε := by
  sorry

end SimpleGraph.PlaneDrawing
