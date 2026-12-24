module

public import PlaneGraphs.Cactus.Contour.Simple

/-! # The contour near a vertex, and the marked points

Near the point of a vertex `v`, in the gap after the edge to `u`, where `(u, v)` is a dart of the
outer face walk, the contour consists of the end of the offset segment of `(u, v)`, the arc of the
corner, and the start of the offset segment of the next dart. Each vertex is the head of a dart of
the outer face walk; its marked point is the end of the offset segment of such a dart, and the
segment from the vertex to it lies in the gap, so that it meets the contour only in the marked
point and the drawing only in the vertex.

* `SimpleGraph.PlaneDrawing.IsContourScale.mem_contour_gap`: the contour in a gap.
* `SimpleGraph.PlaneDrawing.OuterTour.exists_snd_eq`: every vertex is the head of a dart of the
  outer face walk.
* `SimpleGraph.PlaneDrawing.IsContourScale.segment_cornerIn_inter_contour`,
  `SimpleGraph.PlaneDrawing.IsContourScale.segment_cornerIn_inter_image`,
  `SimpleGraph.PlaneDrawing.IsContourScale.segment_cornerIn_subset`: the segment from the head of a
  dart to the end of its offset segment.
* `SimpleGraph.PlaneDrawing.IsContourScale.segment_markPoint_inter_contour`,
  `SimpleGraph.PlaneDrawing.IsContourScale.segment_markPoint_inter_image`: the segment to the marked
  point.
-/

@[expose] public noncomputable section

open Set Metric Complex
open scoped Real

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] {D : G.PlaneDrawing} {T : D.OuterTour}

/-- In a regular drawing of a cactus with at least two vertices, every vertex is the head of a dart
of the outer face walk. -/
theorem OuterTour.exists_snd_eq [Nontrivial V] (hG : G.IsCactus) (hD : D.IsRegular)
    (T : D.OuterTour) (v : V) : ∃ k, (T.dart k).2 = v := by
  obtain ⟨u, hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
  rcases hD.isOuterDart_or_isOuterDart hG hu.symm with h | h
  · obtain ⟨k, hk⟩ := T.surj u v hu.symm h
    exact ⟨k, by rw [hk]⟩
  · obtain ⟨k, hk⟩ := T.surj v u hu h
    exact ⟨k - 1, by rw [← T.fst_eq, hk]⟩

theorem markPoint_eq_of_exists {ε : ℝ} {v : V} (h : ∃ k, (T.dart k).2 = v) :
    ∃ k, (T.dart k).2 = v ∧ D.markPoint T ε v = D.cornerIn ε v (T.dart k).1 :=
  ⟨h.choose, h.choose_spec, by simp only [markPoint, h, ↓reduceDIte]⟩

variable {ε r δ : ℝ} (hs : D.IsContourScale r δ ε)
include hs

/-- Near the point of the head `v` of a dart `(u, v)` of the outer face walk, in the gap after the
edge to `u`, a point of the contour lies on the end of the offset segment of the dart, on the arc of
the corner, or on the start of the offset segment of the next dart. -/
theorem IsContourScale.mem_contour_gap {k : ZMod T.len} {z : ℂ} (hz : z ∈ D.contour T ε)
    (hzb : z ∈ ball (D.pos (T.dart k).2) (r / 2))
    (hzg : z ∈ D.gap (T.dart k).2 (T.dart k).1 r) :
    (∃ t : ℝ, ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) ≤ t ∧
      z = D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (t + ε * I)) ∨
    z ∈ D.cornerArc ε (T.dart k).2 (T.dart k).1 ∨
    (∃ s : ℝ, ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) ≤ s ∧
      z = D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
        (exp (D.gapAngle (T.dart k).2 (T.dart k).1 * I) * (s - ε * I))) := by
  rw [contour_eq_iUnion, mem_iUnion] at hz
  obtain ⟨j, hzj⟩ := hz
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  -- The gap at `v` that contains `z` is that of the dart `j` or of the dart `j - 1`.
  have key : ∀ m : ZMod T.len, (T.dart m).2 = (T.dart k).2 →
      z ∈ D.gap (T.dart m).2 (T.dart m).1 r → m = k := by
    intro m hm hzm
    refine T.eq_of_dart_eq ?_ hm
    by_contra hne
    rw [hm] at hzm
    exact Set.disjoint_left.1 (D.disjoint_gap (hm ▸ (T.adj m).symm) hadj hne r) hzm hzg
  rcases hs.mem_contourPiece_ball hzj hzb with ⟨hx, hg⟩ | ⟨hx, hsj, hg⟩
  · have := key j hx.symm hg
    subst this
    rcases hzj with hzj | hzj
    · obtain ⟨t, ht, -, rfl⟩ := hs.mem_offsetSeg_head hzj
      exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr (Or.inl hzj)
  · have hj : j - 1 = k := key (j - 1) (by rw [← T.fst_eq]; exact hx.symm) hg
    have hj' : j = k + 1 := by rw [← hj, sub_add_cancel]
    subst hj'
    obtain ⟨s, hs1, -, rfl⟩ := hs.mem_offsetSeg_tail hsj
    rw [add_sub_cancel_right] at hs1
    refine Or.inr (Or.inr ⟨s, hs1, ?_⟩)
    rw [T.fst_succ, T.snd_succ, D.udir_nextCCW hadj, mul_assoc]

/-- The points of the segment from the head of a dart to the end of its offset segment, other than
the head, lie near the head in the gap of the dart. -/
theorem IsContourScale.segment_cornerIn_mem (k : ZMod T.len) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
        (l * ((ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) : ℝ) + ε * I)) ∈
      ball (D.pos (T.dart k).2) (r / 4) ∩ D.gap (T.dart k).2 (T.dart k).1 r := by
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  have hε := hs.eps_pos
  have hκ : 0 ≤ cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) := cornerCot_nonneg _
  have hnorm : ‖(((l * ε) * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) : ℝ) : ℂ) +
      (l * ε : ℝ) * I‖ < r / 4 := by
    refine (norm_corner_le (by positivity) (by positivity)).trans_lt ?_
    have := hs.corner hadj
    nlinarith [mul_nonneg (sub_nonneg.2 hl1)
      (by positivity : 0 ≤ ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) + ε)]
  have heq : (l : ℂ) * ((ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) : ℝ) + ε * I) =
      (((l * ε) * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) : ℝ) : ℂ) +
        (l * ε : ℝ) * I := by
    push_cast
    ring
  rw [heq]
  refine ⟨?_, D.head_mem_gap hadj (by positivity) le_rfl (by linarith [hs.pos])⟩
  rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, D.norm_udir hadj.ne, one_mul]
  exact hnorm

/-- The segment from the head of a dart of the outer face walk to the end of its offset segment
meets the contour only in that end. -/
theorem IsContourScale.segment_cornerIn_inter_contour (k : ZMod T.len) :
    segment ℝ (D.pos (T.dart k).2) (D.cornerIn ε (T.dart k).2 (T.dart k).1) ∩ D.contour T ε =
      {D.cornerIn ε (T.dart k).2 (T.dart k).1} := by
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  have hε := hs.eps_pos
  have he := D.udir_ne_zero hadj.ne
  have hin : D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ D.contour T ε := by
    rw [contour_eq_iUnion, mem_iUnion]
    exact ⟨k, Or.inl (right_mem_segment ℝ _ _)⟩
  refine Subset.antisymm (fun z ⟨hzs, hzc⟩ => ?_) (by
    rintro z rfl
    exact ⟨right_mem_segment ℝ _ _, hin⟩)
  rw [segment_eq_image', cornerIn_eq_head, add_sub_cancel_left] at hzs
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hzs
  dsimp only at hzc ⊢
  rcases hl0.eq_or_lt with rfl | hl0
  · -- The head itself is a point of the drawing.
    exfalso
    simp only [zero_smul, add_zero] at hzc
    exact Set.disjoint_left.1 hs.disjoint_image hzc (D.pos_mem_image _)
  have hmem := hs.segment_cornerIn_mem k hl0 hl1
  set κ := cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1)
  rw [real_smul, ← mul_assoc, mul_comm (l : ℂ), mul_assoc] at hzc ⊢
  rw [mem_singleton_iff, cornerIn_eq_head]
  rcases hs.mem_contour_gap hzc (ball_subset_ball (by linarith [hs.pos]) hmem.1) hmem.2 with
    ⟨t, ht, h⟩ | h | ⟨s, hs1, h⟩
  · -- On the offset segment of the dart: the heights agree.
    have h' := congrArg im (mul_left_cancel₀ he (add_left_cancel h))
    simp only [mul_add, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_im,
      zero_add, add_zero, zero_mul] at h'
    have hl : l = 1 := by
      have := mul_right_cancel₀ hε.ne' (h'.trans (one_mul ε).symm)
      exact this
    rw [hl, ofReal_one, one_mul]
  · -- On the arc: the gap is at least a half turn and the distance is `ε`.
    have hn := hs.norm_cornerArc hadj.ne h
    obtain ⟨φ, hφ0, hφ, -⟩ := mem_cornerArc h
    have hκ : κ = 0 := cornerCot_of_ge (by linarith) (D.gapAngle_le _ _)
    rw [add_sub_cancel_left, norm_mul, D.norm_udir hadj.ne, one_mul, hκ, mul_zero, ofReal_zero,
      zero_add, norm_mul, norm_mul, norm_real, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg hl0.le, Real.norm_of_nonneg hε.le] at hn
    have hl : l = 1 := by nlinarith
    rw [hl, ofReal_one, one_mul]
  · -- On the start of the next offset segment: the corner point.
    have h' := mul_left_cancel₀ he (add_left_cancel h)
    obtain ⟨hγ, hs'⟩ := corner_eq_of_ray_eq_tail (D.gapAngle_pos _ _) (D.gapAngle_le _ _) hε
      hl0.le hs1 h'.symm
    rw [h, hs']
    have := D.cornerIn_eq_cornerOut hadj ε hγ
    rw [cornerIn_eq_head, D.cornerOut_eq hadj] at this
    exact this.symm

/-- The segment from the head of a dart of the outer face walk to the end of its offset segment
meets the drawing only in the head. -/
theorem IsContourScale.segment_cornerIn_inter_image (k : ZMod T.len) :
    segment ℝ (D.pos (T.dart k).2) (D.cornerIn ε (T.dart k).2 (T.dart k).1) ∩ D.image =
      {D.pos (T.dart k).2} := by
  refine Subset.antisymm (fun z ⟨hzs, hzi⟩ => ?_) (by
    rintro z rfl
    exact ⟨left_mem_segment ℝ _ _, D.pos_mem_image _⟩)
  rw [segment_eq_image', cornerIn_eq_head, add_sub_cancel_left] at hzs
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hzs
  dsimp only at hzi ⊢
  rcases hl0.eq_or_lt with rfl | hl0
  · simp
  exfalso
  have hmem := hs.segment_cornerIn_mem k hl0 hl1
  rw [real_smul, ← mul_assoc, mul_comm (l : ℂ), mul_assoc] at hzi
  exact Set.disjoint_left.1 (hs.disjoint_gap (T.adj k).symm) hmem.2 hzi

omit hs in
/-- The end of the offset segment of a dart of the outer face walk is a point of the contour. -/
theorem cornerIn_mem_contour (ε : ℝ) (k : ZMod T.len) :
    D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ D.contour T ε := by
  rw [contour_eq_iUnion, mem_iUnion]
  exact ⟨k, Or.inl (right_mem_segment ℝ _ _)⟩

/-- The segment from the head of a dart of the outer face walk to the end of its offset segment
lies near the head. -/
theorem IsContourScale.segment_cornerIn_subset (k : ZMod T.len) :
    segment ℝ (D.pos (T.dart k).2) (D.cornerIn ε (T.dart k).2 (T.dart k).1) ⊆
      ball (D.pos (T.dart k).2) (r / 4) := by
  refine (convex_ball _ _).segment_subset (mem_ball_self (by linarith [hs.pos])) ?_
  have := (hs.segment_cornerIn_mem k one_pos le_rfl).1
  rw [cornerIn_eq_head]
  rwa [ofReal_one, one_mul] at this

/-- The marked points lie near their vertices, and are pairwise distinct. -/
theorem IsContourScale.markPoint_mem_ball [Nontrivial V] (hG : G.IsCactus) (hD : D.IsRegular)
    (v : V) : D.markPoint T ε v ∈ ball (D.pos v) (r / 4) := by
  obtain ⟨k, hk, heq⟩ := markPoint_eq_of_exists (ε := ε) (T.exists_snd_eq hG hD v)
  have := (hs.segment_cornerIn_mem k one_pos le_rfl).1
  rw [heq, ← hk, cornerIn_eq_head]
  rwa [ofReal_one, one_mul] at this

theorem IsContourScale.markPoint_injective [Nontrivial V] (hG : G.IsCactus) (hD : D.IsRegular) :
    Function.Injective (D.markPoint T ε) := by
  intro v w h
  by_contra hne
  have h1 := hs.markPoint_mem_ball (T := T) hG hD v
  have h2 := hs.markPoint_mem_ball (T := T) hG hD w
  rw [h, mem_ball] at h1
  rw [mem_ball] at h2
  have := hs.dist_pos hne
  have := dist_triangle_left (D.pos v) (D.pos w) (D.markPoint T ε w)
  linarith [hs.pos]

omit hs in
theorem markPoint_mem_contour [Nontrivial V] (hG : G.IsCactus) (hD : D.IsRegular)
    (v : V) : D.markPoint T ε v ∈ D.contour T ε := by
  obtain ⟨k, hk, heq⟩ := markPoint_eq_of_exists (ε := ε) (T.exists_snd_eq hG hD v)
  rw [heq, ← hk]
  rw [contour_eq_iUnion, mem_iUnion]
  exact ⟨k, Or.inl (right_mem_segment ℝ _ _)⟩

/-- The segment from a vertex to its marked point meets the contour only in the marked point. -/
theorem IsContourScale.segment_markPoint_inter_contour [Nontrivial V] (hG : G.IsCactus)
    (hD : D.IsRegular) (v : V) :
    segment ℝ (D.pos v) (D.markPoint T ε v) ∩ D.contour T ε = {D.markPoint T ε v} := by
  obtain ⟨k, hk, heq⟩ := markPoint_eq_of_exists (ε := ε) (T.exists_snd_eq hG hD v)
  rw [heq, ← hk]
  exact hs.segment_cornerIn_inter_contour k

/-- The segment from a vertex to its marked point meets the drawing only in the vertex. -/
theorem IsContourScale.segment_markPoint_inter_image [Nontrivial V] (hG : G.IsCactus)
    (hD : D.IsRegular) (v : V) :
    segment ℝ (D.pos v) (D.markPoint T ε v) ∩ D.image = {D.pos v} := by
  obtain ⟨k, hk, heq⟩ := markPoint_eq_of_exists (ε := ε) (T.exists_snd_eq hG hD v)
  rw [heq, ← hk]
  exact hs.segment_cornerIn_inter_image k

end SimpleGraph.PlaneDrawing
