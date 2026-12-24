module

public import PlaneGraphs.Cactus.Contour.CrossCut

/-! # The contour of a regular drawing of a cactus is a Jordan curve around it

Let `D` be a regular straight-line drawing of a finite connected cactus with at least two vertices,
and `T` its outer face walk. For every small enough `ε > 0`, the contour at distance `ε`:

1. is a simple closed curve, the image of the circle under an injective continuous map, and misses
   the drawing;
2. has the drawing and the inside of every cycle in its inside;
3. lies outside every cycle, and is made of the offset segments of the darts of the outer face
   walk, parallel to their edges at distance `ε` on their right, and of arcs of radius `ε` around
   the vertices;
4. meets the segment from the head of each dart of the outer face walk to the end of its offset
   segment only in that end; has a point `markPoint v` for each vertex `v`, one of these ends,
   injective in `v`, such that the segment from the point of `v` to `markPoint v` meets the contour
   only in `markPoint v` and the drawing only in the point of `v`;
5. has cross-cuts through the cuts of the graph: for a bridge, the segment across it at its middle
   between its two offset segments; for two edges of a cycle, an arc from the offset of the middle
   of one edge across it, inside the cycle to the middle of the other edge and across it to its
   offset. A cross-cut meets the contour in its ends, lies inside the contour otherwise, meets the
   drawing in the middles of the edges that it crosses, and misses the segments from the heads of
   the darts to the ends of their offset segments;
6. near the middle of an edge that it crosses, a cross-cut is the segment through the middle
   perpendicular to the edge, so that the two halves of the edge lie on different sides of it.

* `SimpleGraph.PlaneDrawing.ContourProperties`: the properties above for one `ε`.
* `SimpleGraph.PlaneDrawing.IsRegular.exists_contourProperties`: they hold for all small `ε`.

## References

* E. A. Dinitz, A. V. Karzanov, M. V. Lomonosov, *On the structure of the system of minimum edge
  cuts of a graph*, in *Studies in Discrete Optimization* (A. A. Fridman, ed.), Nauka, Moscow, 1976,
  290-306 (in Russian), Section 7: the contour of a regular drawing of a cactus, the curve that
  bounds the drawing thickened and with the insides of its cycles filled, with one side for each
  edge of a cycle and two for each other edge. The proofs here are the package's own.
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
  /-- The contour is the image of the circle under an injective continuous map. This follows from
  `isSimpleClosedCurve` by `Set.exists_circle_of_isSimpleClosedCurve`, and is a field for direct
  use. -/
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
  segment_cornerIn_inter_contour : ∀ k,
    segment ℝ (D.pos (T.dart k).2) (D.cornerIn ε (T.dart k).2 (T.dart k).1) ∩ D.contour T ε =
      {D.cornerIn ε (T.dart k).2 (T.dart k).1}
  markPoint_mem : ∀ v, D.markPoint T ε v ∈ D.contour T ε
  markPoint_injective : Function.Injective (D.markPoint T ε)
  segment_markPoint_inter_contour : ∀ v,
    segment ℝ (D.pos v) (D.markPoint T ε v) ∩ D.contour T ε = {D.markPoint T ε v}
  segment_markPoint_inter_image : ∀ v,
    segment ℝ (D.pos v) (D.markPoint T ε v) ∩ D.image = {D.pos v}
  /-- The cross-cut through a bridge: the segment across it at its middle, between its two offset
  segments. It misses the segment from the head of each dart of the outer face walk to the end of
  its offset segment, and near the middle, it is the line through the middle perpendicular to the
  edge. -/
  crossCut_bridge : ∀ ⦃u v : V⦄, G.Adj u v → G.IsBridge s(u, v) →
    IsArc (segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u)) (D.offsetMid ε u v)
        (D.offsetMid ε v u) ∧
      segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) ∩ D.contour T ε =
        {D.offsetMid ε u v, D.offsetMid ε v u} ∧
      segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) \
        {D.offsetMid ε u v, D.offsetMid ε v u} ⊆ (D.contour T ε).inside ∧
      segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) ∩ D.image =
        {midpoint ℝ (D.pos u) (D.pos v)} ∧
      (∀ j, Disjoint (segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u))
        (segment ℝ (D.pos (T.dart j).2) (D.cornerIn ε (T.dart j).2 (T.dart j).1))) ∧
      ∃ ρ > 0, ∀ z ∈ ball (midpoint ℝ (D.pos u) (D.pos v)) ρ,
        (z ∈ segment ℝ (D.offsetMid ε u v) (D.offsetMid ε v u) ↔
          ((z - midpoint ℝ (D.pos u) (D.pos v)) * conj (D.pos v - D.pos u)).re = 0)
  /-- The cross-cut through two distinct edges of a cycle, given by their darts in the outer face
  walk: from the offset of the middle of the first edge across it, inside the cycle to the middle
  of the second edge, and across it to its offset. It misses the segment from the head of each dart
  of the outer face walk to the end of its offset segment, and near the middle of each edge, it is
  the line through the middle perpendicular to the edge. -/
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
      (∀ i, Disjoint L (segment ℝ (D.pos (T.dart i).2) (D.cornerIn ε (T.dart i).2 (T.dart i).1))) ∧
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
  obtain ⟨r, δ, hsep⟩ := D.exists_isSeparation
  obtain ⟨ε₀, hε₀, h⟩ := hsep.exists_isContourScale
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  have hs := h ε hε hεε₀
  refine
    { isSimpleClosedCurve := hs.isSimpleClosedCurve
      exists_circle := exists_circle_of_isSimpleClosedCurve hs.isSimpleClosedCurve
      disjoint_image := hs.disjoint_image
      image_subset_inside := hs.image_subset_inside hG
      inside_subset_inside := fun _ _ hc => hs.inside_subset_inside hG hc
      subset_outside := fun _ c _ => hs.contour_subset_outside hG c
      offsetSeg_eq := fun k => ?_
      cornerArc_subset := fun k z hz => by
        rw [mem_sphere, dist_eq]
        exact hs.norm_cornerArc (T.ne k).symm hz
      segment_cornerIn_inter_contour := hs.segment_cornerIn_inter_contour
      markPoint_mem := markPoint_mem_contour hG hD
      markPoint_injective := hs.markPoint_injective hG hD
      segment_markPoint_inter_contour := hs.segment_markPoint_inter_contour hG hD
      segment_markPoint_inter_image := hs.segment_markPoint_inter_image hG hD
      crossCut_bridge := fun _ _ huv hb => hs.crossCut_bridge hG huv hb
      crossCut_cycle := fun _ _ hc _ _ hj hk hjk => hs.crossCut_cycle hG hD hc hj hk hjk }
  -- The offset segment in the frame of the tail, rescaled to the edge.
  have h1 := hs.cornerCot_lt (T.adj (k - 1)).symm
  have h2 := hs.cornerCot_lt (T.adj k).symm
  have h3 := hs.dir_gt (T.ne k)
  have hr := hs.pos
  set L := ‖D.dir (T.dart k).1 (T.dart k).2‖ with hLdef
  have hL : 0 < L := by linarith
  set a := ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1)
  set b := L - ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1)
  have ha0 : 0 ≤ a := mul_nonneg hε.le (cornerCot_nonneg _)
  have hb1 : b ≤ L := by
    have := mul_nonneg hε.le (cornerCot_nonneg (D.gapAngle (T.dart k).2 (T.dart k).1))
    linarith
  refine ⟨a / L, b / L, div_nonneg ha0 hL.le, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hL]
    linarith
  · rw [lt_div_iff₀ hL]
    linarith
  · rw [div_le_one hL]
    exact hb1
  have hvu : D.pos (T.dart k).2 - D.pos (T.dart k).1 = L * D.udir (T.dart k).1 (T.dart k).2 := by
    rw [D.pos_eq_add_udir (T.ne k)]
    ring
  rw [offsetSeg_eq_tail, uIcc_of_le (by linarith)]
  ext z
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨s / L, ⟨div_le_div_of_nonneg_right hs1 hL.le,
      div_le_div_of_nonneg_right hs2 hL.le⟩, ?_⟩
    simp only
    rw [hvu]
    have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
    push_cast
    field_simp
    ring
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨t * L, ⟨(div_le_iff₀ hL).1 ht1, (le_div_iff₀ hL).1 ht2⟩, ?_⟩
    simp only
    rw [hvu]
    push_cast
    ring

end SimpleGraph.PlaneDrawing
