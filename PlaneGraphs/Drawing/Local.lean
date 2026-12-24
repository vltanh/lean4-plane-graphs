module

public import PlaneGraphs.Drawing.Cycle
public import PlaneGraphs.Topology.Sector

/-! # The drawing near a vertex

Near the point of a vertex, a straight-line plane drawing of a finite graph is the union of the
initial pieces of the segments of the edges at the vertex. The neighbours of a vertex are ordered
counterclockwise by the directions of these edges, and two consecutive edges bound an open sector
of a small disk, a gap, that no edge enters. The two edges of a cycle at one of its vertices cut a
small disk into two open sectors, one inside the cycle and the other outside it.

* `SimpleGraph.PlaneDrawing.exists_ball_inter_image_eq`: near a vertex the drawing is the union of
  the segments of the edges at the vertex.
* `SimpleGraph.PlaneDrawing.dir`: the direction of an edge at a vertex;
  `SimpleGraph.PlaneDrawing.ccwAngle_dir_pos`: distinct neighbours lie in distinct directions.
* `SimpleGraph.PlaneDrawing.nextCCW`: the next neighbour counterclockwise.
* `SimpleGraph.PlaneDrawing.bijOn_nextCCW`: it permutes the neighbours.
* `SimpleGraph.PlaneDrawing.gap`: the open sector between an edge and the next one
  counterclockwise, and `SimpleGraph.PlaneDrawing.exists_disjoint_gap_image`: a small gap meets no
  point of the drawing.
* `SimpleGraph.Walk.IsCycle.eq_or_eq_of_mem_edges`: a cycle has two edges at each of its vertices.
* `SimpleGraph.PlaneDrawing.exists_ball_diff_polygon_eq`: near a vertex of a cycle, the complement
  of the polygon is the union of the two sectors between the edges of the cycle at the vertex.
* `SimpleGraph.PlaneDrawing.exists_diskSector_subset_inside`: one of these sectors lies inside the
  cycle, the other outside it.
-/

@[expose] public noncomputable section

open Set Metric Complex

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing) {u v w x y a b : V}

/-- The direction of the edge from `v` to `w`. -/
def dir (v w : V) : ℂ := D.pos w - D.pos v

theorem dir_ne_zero (h : v ≠ w) : D.dir v w ≠ 0 :=
  sub_ne_zero.2 fun h' => h (D.injective h'.symm)

/-- The segment of an edge at `v` lies on the ray from the point of `v` in the direction of the
edge. -/
theorem seg_subset_closedRay (v w : V) : D.seg s(v, w) ⊆ closedRay (D.pos v) (D.dir v w) :=
  segment_subset_closedRay _ _

/-- A point of the segment of an edge at `v` other than the point of `v` lies in the direction of
the edge. -/
theorem exists_eq_mul_dir_of_mem_seg {z : ℂ} (hz : z ∈ D.seg s(v, w)) (hzv : z ≠ D.pos v) :
    ∃ t : ℝ, 0 < t ∧ z - D.pos v = t * D.dir v w := by
  obtain ⟨t, ht, rfl⟩ := D.seg_subset_closedRay v w hz
  refine ⟨t, lt_of_le_of_ne ht ?_, by ring⟩
  rintro rfl
  exact hzv (by rw [ofReal_zero, zero_mul, add_zero])

/-- Near the point of `v`, the segment of an edge at `v` is its ray. -/
theorem ball_inter_seg_eq {r : ℝ} (hr : r ≤ ‖D.dir v w‖) :
    ball (D.pos v) r ∩ D.seg s(v, w) = ball (D.pos v) r ∩ closedRay (D.pos v) (D.dir v w) := by
  refine Subset.antisymm (inter_subset_inter_right _ (D.seg_subset_closedRay v w)) ?_
  rintro _ ⟨hz, t, ht, rfl⟩
  refine ⟨hz, ?_⟩
  rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg ht] at hz
  have ht1 : t ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (D.dir v w)]
  rw [seg_mk, segment_eq_image']
  exact ⟨t, ⟨ht, ht1⟩, by simp only [real_smul, dir]⟩

/-- Distinct neighbours of `v` lie in distinct directions from `v`. -/
theorem ccwAngle_dir_pos (hw : G.Adj v w) (hx : G.Adj v x) (hwx : w ≠ x) :
    0 < ccwAngle (D.dir v w) (D.dir v x) := by
  refine lt_of_le_of_ne (ccwAngle_nonneg _ _) (Ne.symm fun h => ?_)
  obtain ⟨t, ht, hxt⟩ := (ccwAngle_eq_zero_iff (D.dir_ne_zero hw.ne) (D.dir_ne_zero hx.ne)).1 h
  simp only [dir] at hxt
  rcases le_total t 1 with ht1 | ht1
  · refine D.notMem_segment hw hx.ne' (Ne.symm hwx) ?_
    rw [segment_eq_image']
    refine ⟨t, ⟨ht.le, ht1⟩, ?_⟩
    simp only [real_smul]
    linear_combination -hxt
  · refine D.notMem_segment hx hw.ne' hwx ?_
    rw [segment_eq_image']
    refine ⟨t⁻¹, ⟨inv_nonneg.2 ht.le, inv_le_one_of_one_le₀ ht1⟩, ?_⟩
    simp only [real_smul, ofReal_inv]
    rw [hxt, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.2 ht.ne'), one_mul]
    ring

/-- Two neighbours of `v` at the same counterclockwise angle from a direction are equal. -/
theorem eq_of_ccwAngle_eq {d : ℂ} (hd : d ≠ 0) (hx : G.Adj v x) (hy : G.Adj v y)
    (h : ccwAngle d (D.dir v x) = ccwAngle d (D.dir v y)) : x = y := by
  by_contra hxy
  have h1 := D.ccwAngle_dir_pos hx hy hxy
  rw [ccwAngle_sub hd (D.dir_ne_zero hx.ne) (D.dir_ne_zero hy.ne), h, sub_self,
    toIcoMod_apply_left] at h1
  exact lt_irrefl _ h1

/-- Near the point of a vertex, the drawing of a finite graph is the union of the segments of the
edges at the vertex. -/
theorem exists_ball_inter_image_eq [Finite V] (v : V) :
    ∃ r > 0, ball (D.pos v) r ∩ D.image =
      ball (D.pos v) r ∩ ({D.pos v} ∪ ⋃ w ∈ G.neighborSet v, D.seg s(v, w)) := by
  -- The points of the other vertices and the segments of the edges not at `v` form a compact set
  -- that does not contain the point of `v`.
  have hKc : IsCompact (D.pos '' {u | u ≠ v} ∪ ⋃ e ∈ {e | e ∈ G.edgeSet ∧ v ∉ e}, D.seg e) :=
    (Set.toFinite _).isCompact.union
      ((Set.toFinite _).isCompact_biUnion fun e _ => D.isCompact_seg e)
  have hvK : D.pos v ∉ D.pos '' {u | u ≠ v} ∪ ⋃ e ∈ {e | e ∈ G.edgeSet ∧ v ∉ e}, D.seg e := by
    rintro (⟨u, hu, huv⟩ | hv)
    · exact hu (D.injective huv)
    · obtain ⟨e, ⟨he, hve⟩, hve'⟩ := mem_iUnion₂.1 hv
      exact hve ((D.pos_mem_seg_iff he).1 hve')
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 (hKc.isClosed.isOpen_compl.mem_nhds hvK)
  refine ⟨r, hr, Subset.antisymm ?_ (inter_subset_inter_right _ ?_)⟩
  · rintro z ⟨hz, hzi⟩
    refine ⟨hz, ?_⟩
    rcases D.mem_image.1 hzi with ⟨u, rfl⟩ | ⟨e, he, hze⟩
    · by_cases huv : u = v
      · exact Or.inl (huv ▸ rfl)
      · exact absurd (Or.inl ⟨u, huv, rfl⟩) (hrK hz)
    · by_cases hve : v ∈ e
      · induction e using Sym2.ind with
        | h a b =>
          rcases Sym2.mem_iff.1 hve with rfl | rfl
          · exact Or.inr (mem_biUnion (x := b) he hze)
          · refine Or.inr (mem_biUnion (x := a) (G.adj_symm he) ?_)
            rwa [Sym2.eq_swap]
      · exact absurd (Or.inr (mem_biUnion (x := e) (s := {e | e ∈ G.edgeSet ∧ v ∉ e})
          ⟨he, hve⟩ hze)) (hrK hz)
  · rintro z (rfl | hz)
    · exact D.pos_mem_image v
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
      exact D.seg_subset_image hw hzw

section Order

variable [Finite V]

/-- The next neighbour of `v` after `w` in the counterclockwise order: the neighbour other than `w`
whose direction makes the least counterclockwise angle with the direction of `w`, or `w` itself
when it is the only neighbour. -/
def nextCCW (v w : V) : V :=
  open Classical in if h : (G.neighborSet v \ {w}).Nonempty then
    (Set.Finite.exists_minimalFor (fun x => ccwAngle (D.dir v w) (D.dir v x)) _ (Set.toFinite _)
      h).choose
  else w

private theorem nextCCW_spec (h : (G.neighborSet v \ {w}).Nonempty) :
    D.nextCCW v w ∈ G.neighborSet v \ {w} ∧ ∀ x ∈ G.neighborSet v \ {w},
      ccwAngle (D.dir v w) (D.dir v (D.nextCCW v w)) ≤ ccwAngle (D.dir v w) (D.dir v x) := by
  classical
  have hspec := (Set.Finite.exists_minimalFor (fun x => ccwAngle (D.dir v w) (D.dir v x)) _
    (Set.toFinite _) h).choose_spec
  have heq : D.nextCCW v w = (Set.Finite.exists_minimalFor
      (fun x => ccwAngle (D.dir v w) (D.dir v x)) _ (Set.toFinite _) h).choose := by
    rw [nextCCW, dite_eq_left h]
  rw [heq]
  exact ⟨hspec.1, fun x hx => (le_total _ _).elim id (hspec.2 hx)⟩

private theorem nextCCW_of_not_nonempty (h : ¬ (G.neighborSet v \ {w}).Nonempty) :
    D.nextCCW v w = w := by
  classical
  rw [nextCCW, dite_eq_right h]

theorem adj_nextCCW (h : G.Adj v w) : G.Adj v (D.nextCCW v w) := by
  by_cases hn : (G.neighborSet v \ {w}).Nonempty
  · exact (D.nextCCW_spec hn).1.1
  · rwa [D.nextCCW_of_not_nonempty hn]

theorem nextCCW_eq_self_iff (h : G.Adj v w) : D.nextCCW v w = w ↔ G.neighborSet v = {w} := by
  constructor
  · intro hn
    by_cases hS : (G.neighborSet v \ {w}).Nonempty
    · exact absurd hn (D.nextCCW_spec hS).1.2
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hS
      exact Subset.antisymm hS (singleton_subset_iff.2 h)
  · intro hN
    refine D.nextCCW_of_not_nonempty fun ⟨x, hx, hxw⟩ => hxw ?_
    rw [hN] at hx
    exact hx

theorem nextCCW_ne_self (hx : G.Adj v x) (hxw : x ≠ w) : D.nextCCW v w ≠ w :=
  (D.nextCCW_spec ⟨x, hx, hxw⟩).1.2

/-- No neighbour of `v` lies strictly between `w` and `nextCCW v w` in the counterclockwise
order. -/
theorem ccwAngle_nextCCW_le (hx : G.Adj v x) (hxw : x ≠ w) :
    ccwAngle (D.dir v w) (D.dir v (D.nextCCW v w)) ≤ ccwAngle (D.dir v w) (D.dir v x) :=
  (D.nextCCW_spec ⟨x, hx, hxw⟩).2 x ⟨hx, hxw⟩

/-- `nextCCW v w` is the neighbour `x ≠ w` of `v` with no neighbour strictly between `w` and `x`
counterclockwise. -/
theorem nextCCW_eq_iff (hw : G.Adj v w) (hx : G.Adj v x) (hxw : x ≠ w) :
    D.nextCCW v w = x ↔ ∀ y, G.Adj v y → y ≠ w →
      ccwAngle (D.dir v w) (D.dir v x) ≤ ccwAngle (D.dir v w) (D.dir v y) := by
  refine ⟨fun h y hy hyw => h ▸ D.ccwAngle_nextCCW_le hy hyw, fun h => ?_⟩
  have hn := D.nextCCW_spec ⟨x, hx, hxw⟩
  exact D.eq_of_ccwAngle_eq (D.dir_ne_zero hw.ne) hn.1.1 hx
    (le_antisymm (hn.2 x ⟨hx, hxw⟩) (h _ hn.1.1 hn.1.2))

/-- The next neighbour counterclockwise permutes the neighbours. -/
theorem bijOn_nextCCW (v : V) : BijOn (D.nextCCW v) (G.neighborSet v) (G.neighborSet v) := by
  refine ((Set.toFinite _).injOn_iff_bijOn_of_mapsTo fun w hw => D.adj_nextCCW hw).1 ?_
  intro w₁ hw₁ w₂ hw₂ h
  by_contra hne
  set x := D.nextCCW v w₁ with hx
  have hx₁ : x ≠ w₁ := D.nextCCW_ne_self hw₂ (Ne.symm hne)
  have hx₂ : x ≠ w₂ := h ▸ D.nextCCW_ne_self hw₁ hne
  have hxa : G.Adj v x := D.adj_nextCCW hw₁
  have hd₁ := D.dir_ne_zero hw₁.ne
  have hd₂ := D.dir_ne_zero hw₂.ne
  have hdx := D.dir_ne_zero hxa.ne
  -- The angles from `w₁` to `x` and to `w₂`.
  have hα := D.ccwAngle_dir_pos hw₁ hxa (Ne.symm hx₁)
  have hle := D.ccwAngle_nextCCW_le (w := w₁) hw₂ (Ne.symm hne)
  rw [← hx] at hle
  have hlt : ccwAngle (D.dir v w₁) (D.dir v x) < ccwAngle (D.dir v w₁) (D.dir v w₂) :=
    lt_of_le_of_ne hle fun h' => hx₂ (D.eq_of_ccwAngle_eq hd₁ hxa hw₂ h')
  -- Seen from `w₂`, the vertex `w₁` lies strictly between `w₂` and `x`.
  have hle₂ := D.ccwAngle_nextCCW_le (w := w₂) hw₁ hne
  rw [← h, ccwAngle_sub hd₁ hd₂ hdx, ccwAngle_sub hd₁ hd₂ hd₁, ccwAngle_self hd₁,
    Real.toIcoMod_two_pi_sub_of_mem_Ico (ccwAngle_mem_Ico _ _) (ccwAngle_mem_Ico _ _),
    Real.toIcoMod_two_pi_sub_of_mem_Ico ⟨le_rfl, Real.two_pi_pos⟩ (ccwAngle_mem_Ico _ _),
    ite_eq_right (not_le.2 hlt)] at hle₂
  have h0 : ¬ ccwAngle (D.dir v w₁) (D.dir v w₂) ≤ 0 :=
    not_le.2 (D.ccwAngle_dir_pos hw₁ hw₂ hne)
  rw [ite_eq_right h0] at hle₂
  linarith

/-- The gap after the edge from `v` to `w`: the open sector of the disk of radius `r` at the point
of `v` between the directions of `w` and of the next neighbour counterclockwise. When `w` is the
only neighbour of `v`, it is the punctured disk without the segment of the edge. -/
def gap (v w : V) (r : ℝ) : Set ℂ := diskSector (D.pos v) r (D.dir v w) (D.dir v (D.nextCCW v w))

theorem isOpen_gap (hw : G.Adj v w) (r : ℝ) : IsOpen (D.gap v w r) :=
  isOpen_diskSector (D.dir_ne_zero hw.ne)

theorem isConnected_gap (hw : G.Adj v w) {r : ℝ} (hr : 0 < r) : IsConnected (D.gap v w r) :=
  isConnected_diskSector (D.dir_ne_zero hw.ne) hr

/-- A small gap at `v` meets no point of the drawing. -/
theorem exists_disjoint_gap_image (v : V) :
    ∃ r > 0, ∀ w, G.Adj v w → Disjoint (D.gap v w r) D.image := by
  obtain ⟨r, hr, hball⟩ := D.exists_ball_inter_image_eq v
  refine ⟨r, hr, fun w hw => Set.disjoint_left.2 fun z hz hzi => ?_⟩
  have hz' : z ∈ ball (D.pos v) r ∩ D.image := ⟨diskSector_subset_ball hz, hzi⟩
  rw [hball] at hz'
  rcases hz'.2 with hzv | hzs
  · exact center_notMem_diskSector (hzv ▸ hz)
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzs
  obtain ⟨t, ht, hzt⟩ := D.exists_eq_mul_dir_of_mem_seg hzy hz.2.1
  obtain ⟨-, -, h1, h2⟩ := hz
  rw [hzt, ccwAngle_mul_ofReal_right ht] at h1 h2
  by_cases hyw : y = w
  · subst hyw
    rw [ccwAngle_self (D.dir_ne_zero hw.ne)] at h1
    exact lt_irrefl _ h1
  rcases h2 with h2 | h2
  · exact not_le.2 h2 (D.ccwAngle_nextCCW_le hy hyw)
  · have hn := D.nextCCW_ne_self hy hyw
    exact (D.ccwAngle_dir_pos hw (D.adj_nextCCW hw) (Ne.symm hn)).ne' h2

end Order

/-! ### The sectors of a cycle at a vertex -/

variable {c : G.Walk u u}

omit D in
/-- The edges of a cycle at one of its vertices are the two edges to its neighbours on the
cycle. -/
theorem _root_.SimpleGraph.Walk.IsCycle.eq_or_eq_of_mem_edges (hc : c.IsCycle)
    (ha : s(v, a) ∈ c.edges) (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) {y : V}
    (hy : s(v, y) ∈ c.edges) : y = a ∨ y = b := by
  have hv : v ∈ c.support := c.fst_mem_support_of_mem_edges ha
  have hsub : ({a, b} : Set V) ⊆ c.toSubgraph.neighborSet v := by
    rintro z (rfl | rfl)
    · exact Walk.adj_toSubgraph_iff_mem_edges.2 ha
    · exact Walk.adj_toSubgraph_iff_mem_edges.2 hb
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hc.ncard_neighborSet_toSubgraph_eq_two hv, ncard_pair hab])
    (c.finite_neighborSet_toSubgraph)
  have hy' : y ∈ c.toSubgraph.neighborSet v := Walk.adj_toSubgraph_iff_mem_edges.2 hy
  rw [← heq] at hy'
  exact hy'

/-- Near a vertex `v` of a cycle, with neighbours `a` and `b` on the cycle, the polygon is the union
of the segments of the edges to `a` and to `b`. -/
theorem exists_ball_inter_polygon_eq (hc : c.IsCycle) (ha : s(v, a) ∈ c.edges)
    (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) :
    ∃ r > 0, ball (D.pos v) r ∩ D.polygon c =
      ball (D.pos v) r ∩ (D.seg s(v, a) ∪ D.seg s(v, b)) := by
  have hKc : IsCompact (⋃ e ∈ {e | e ∈ c.edges ∧ v ∉ e}, D.seg e) :=
    ((List.finite_toSet c.edges).subset (t := {e | e ∈ c.edges ∧ v ∉ e})
      fun _ he => he.1).isCompact_biUnion
      fun e _ => D.isCompact_seg e
  have hvK : D.pos v ∉ ⋃ e ∈ {e | e ∈ c.edges ∧ v ∉ e}, D.seg e := by
    intro hv
    obtain ⟨e, ⟨he, hve⟩, hve'⟩ := mem_iUnion₂.1 hv
    exact hve ((D.pos_mem_seg_iff (c.edges_subset_edgeSet he)).1 hve')
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 (hKc.isClosed.isOpen_compl.mem_nhds hvK)
  refine ⟨r, hr, Subset.antisymm ?_ (inter_subset_inter_right _
    (union_subset (D.seg_subset_polygon ha) (D.seg_subset_polygon hb)))⟩
  rintro z ⟨hz, hzp⟩
  refine ⟨hz, ?_⟩
  obtain ⟨e, he, hze⟩ := D.mem_polygon.1 hzp
  by_cases hve : v ∈ e
  · induction e using Sym2.ind with
    | h x y =>
      have hy : ∃ y', s(v, y') ∈ c.edges ∧ z ∈ D.seg s(v, y') := by
        rcases Sym2.mem_iff.1 hve with rfl | rfl
        · exact ⟨y, he, hze⟩
        · exact ⟨x, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
      obtain ⟨y', hy', hzy'⟩ := hy
      rcases hc.eq_or_eq_of_mem_edges ha hb hab hy' with rfl | rfl
      · exact Or.inl hzy'
      · exact Or.inr hzy'
  · exact absurd (mem_biUnion (x := e) (s := {e | e ∈ c.edges ∧ v ∉ e}) ⟨he, hve⟩ hze) (hrK hz)

/-- Near a vertex `v` of a cycle, with neighbours `a` and `b` on the cycle, the complement of the
polygon is the union of the two open sectors between the directions of `a` and `b`. -/
theorem exists_ball_diff_polygon_eq (hc : c.IsCycle) (ha : s(v, a) ∈ c.edges)
    (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) :
    ∃ r > 0, ball (D.pos v) r \ D.polygon c =
      diskSector (D.pos v) r (D.dir v a) (D.dir v b) ∪
        diskSector (D.pos v) r (D.dir v b) (D.dir v a) := by
  have hva : G.Adj v a := c.adj_of_mem_edges ha
  have hvb : G.Adj v b := c.adj_of_mem_edges hb
  obtain ⟨r₀, hr₀, hball⟩ := D.exists_ball_inter_polygon_eq hc ha hb hab
  set r := min r₀ (min ‖D.dir v a‖ ‖D.dir v b‖) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min (norm_pos_iff.2 (D.dir_ne_zero hva.ne))
    (norm_pos_iff.2 (D.dir_ne_zero hvb.ne)))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hra : r ≤ ‖D.dir v a‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ ‖D.dir v b‖ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, ?_⟩
  rw [← ball_diff_closedRay_union_closedRay (D.dir_ne_zero hva.ne) (D.dir_ne_zero hvb.ne)
    (D.ccwAngle_dir_pos hva hvb hab).ne']
  have hsub : ball (D.pos v) r ⊆ ball (D.pos v) r₀ := ball_subset_ball hrr₀
  ext z
  constructor
  · rintro ⟨hz, hzp⟩
    refine ⟨hz, fun hzr => hzp ?_⟩
    have : z ∈ ball (D.pos v) r ∩ (D.seg s(v, a) ∪ D.seg s(v, b)) := by
      rcases hzr with hzr | hzr
      · exact ⟨hz, Or.inl ((Set.ext_iff.1 (D.ball_inter_seg_eq hra) z).2 ⟨hz, hzr⟩).2⟩
      · exact ⟨hz, Or.inr ((Set.ext_iff.1 (D.ball_inter_seg_eq hrb) z).2 ⟨hz, hzr⟩).2⟩
    rcases this.2 with h' | h'
    · exact D.seg_subset_polygon ha h'
    · exact D.seg_subset_polygon hb h'
  · rintro ⟨hz, hzr⟩
    refine ⟨hz, fun hzp => hzr ?_⟩
    have h' : z ∈ ball (D.pos v) r₀ ∩ D.polygon c := ⟨hsub hz, hzp⟩
    rw [hball] at h'
    rcases h'.2 with h'' | h''
    · exact Or.inl ((Set.ext_iff.1 (D.ball_inter_seg_eq hra) z).1 ⟨hz, h''⟩).2
    · exact Or.inr ((Set.ext_iff.1 (D.ball_inter_seg_eq hrb) z).1 ⟨hz, h''⟩).2

/-- A connected set off the polygon of a cycle lies inside it or outside it. -/
theorem subset_inside_or_subset_outside {S : Set ℂ} (hS : IsConnected S)
    (hSp : Disjoint S (D.polygon c)) : S ⊆ D.inside c ∨ S ⊆ D.outside c := by
  obtain ⟨z, hz⟩ := hS.nonempty
  have hz' : z ∈ D.inside c ∪ D.outside c := by
    rw [inside_union_outside]
    exact hSp.subset_compl_right hz
  rcases hz' with hz' | hz'
  · exact Or.inl (hS.isPreconnected.subset_inside hSp hz hz')
  · exact Or.inr (hS.isPreconnected.subset_outside hSp hz hz')

/-- Near a vertex `v` of a cycle, with neighbours `a` and `b` on the cycle, one of the two open
sectors between the directions of `a` and `b` lies inside the cycle and the other outside it. -/
theorem exists_diskSector_subset_inside (hc : c.IsCycle) (ha : s(v, a) ∈ c.edges)
    (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) :
    ∃ r > 0,
      (diskSector (D.pos v) r (D.dir v a) (D.dir v b) ⊆ D.inside c ∧
        diskSector (D.pos v) r (D.dir v b) (D.dir v a) ⊆ D.outside c) ∨
      (diskSector (D.pos v) r (D.dir v a) (D.dir v b) ⊆ D.outside c ∧
        diskSector (D.pos v) r (D.dir v b) (D.dir v a) ⊆ D.inside c) := by
  have hva : G.Adj v a := c.adj_of_mem_edges ha
  have hvb : G.Adj v b := c.adj_of_mem_edges hb
  obtain ⟨r, hr, hdiff⟩ := D.exists_ball_diff_polygon_eq hc ha hb hab
  refine ⟨r, hr, ?_⟩
  have hS : ∀ {d d' : ℂ}, d ≠ 0 → diskSector (D.pos v) r d d' ⊆ ball (D.pos v) r \ D.polygon c →
      diskSector (D.pos v) r d d' ⊆ D.inside c ∨ diskSector (D.pos v) r d d' ⊆ D.outside c :=
    fun hd hsub => D.subset_inside_or_subset_outside (isConnected_diskSector hd hr)
      (Set.disjoint_left.2 fun _ hz => (hsub hz).2)
  have h₁ := hS (D.dir_ne_zero hva.ne) (hdiff ▸ subset_union_left)
  have h₂ := hS (D.dir_ne_zero hvb.ne) (hdiff ▸ subset_union_right)
  -- The point of `v` lies on the frontier of the inside and of the outside, so near it there are
  -- points of both.
  have hv : D.pos v ∈ D.polygon c :=
    (D.pos_mem_polygon_iff hc.not_nil).2 (c.fst_mem_support_of_mem_edges ha)
  have hnear : ∀ {U : Set ℂ}, frontier U = D.polygon c → U ⊆ (D.polygon c)ᶜ →
      ∃ z ∈ U, z ∈ ball (D.pos v) r \ D.polygon c := by
    intro U hU hUc
    have hcl : D.pos v ∈ closure U := frontier_subset_closure (hU ▸ hv)
    obtain ⟨z, hzU, hz⟩ := Metric.mem_closure_iff.1 hcl r hr
    exact ⟨z, hzU, by rw [mem_ball, dist_comm]; exact hz, hUc hzU⟩
  obtain ⟨zi, hzi, hzi'⟩ := hnear (D.frontier_inside hc) (inside_subset_compl _)
  obtain ⟨zo, hzo, hzo'⟩ := hnear (D.frontier_outside hc) (outside_subset_compl _)
  rw [hdiff] at hzi' hzo'
  have hdio := D.disjoint_inside_outside c
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exfalso
    rcases hzo' with h | h
    · exact Set.disjoint_left.1 hdio (h₁ h) hzo
    · exact Set.disjoint_left.1 hdio (h₂ h) hzo
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₁, h₂⟩
  · exfalso
    rcases hzi' with h | h
    · exact Set.disjoint_left.1 hdio hzi (h₁ h)
    · exact Set.disjoint_left.1 hdio hzi (h₂ h)

end SimpleGraph.PlaneDrawing
