module

public import PlaneGraphs.Cactus.Contour.Inside

/-! # The contour near the middle of an edge, and the cross-cut of a bridge

Near the middle `c` of the edge of a dart of the outer face walk, in the frame `c + e ζ` of the unit
direction `e` of the edge, the drawing is the line `Im ζ = 0`, and the perpendicular through the
middle meets the contour only at the heights `± ε`. The segment across a bridge at its middle,
between its two offset segments, meets the contour in its ends and the drawing in the middle of the
bridge, lies inside the contour otherwise, and is the line through the middle perpendicular to the
bridge.

* `SimpleGraph.PlaneDrawing.IsContourScale.mid_mem_image`,
  `SimpleGraph.PlaneDrawing.IsContourScale.mid_mem_contour`: the drawing and the contour near the
  middle of an edge.
* `SimpleGraph.PlaneDrawing.IsContourScale.crossCut_bridge`: the cross-cut of a bridge.
-/

@[expose] public noncomputable section

open Set Metric Complex ComplexConjugate
open scoped Real

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] {D : G.PlaneDrawing} {T : D.OuterTour}

theorem midpoint_eq_head (k : ZMod T.len) :
    midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) = D.pos (T.dart k).2 +
      D.udir (T.dart k).2 (T.dart k).1 * ((‖D.dir (T.dart k).2 (T.dart k).1‖ / 2 : ℝ) : ℂ) := by
  rw [midpoint_eq_smul_add, D.pos_eq_add_udir (T.ne k).symm, invOf_eq_inv, real_smul]
  push_cast
  ring

theorem offsetMid_eq_head (ε : ℝ) (k : ZMod T.len) :
    D.offsetMid ε (T.dart k).1 (T.dart k).2 = D.pos (T.dart k).2 +
      D.udir (T.dart k).2 (T.dart k).1 *
        (((‖D.dir (T.dart k).2 (T.dart k).1‖ / 2 : ℝ) : ℂ) + ε * I) := by
  rw [offsetMid, midpoint_eq_head, D.udir_swap (T.dart k).2 (T.dart k).1]
  ring

theorem offsetMid_swap_eq_head (ε : ℝ) (k : ZMod T.len) :
    D.offsetMid ε (T.dart k).2 (T.dart k).1 = D.pos (T.dart k).2 +
      D.udir (T.dart k).2 (T.dart k).1 *
        (((‖D.dir (T.dart k).2 (T.dart k).1‖ / 2 : ℝ) : ℂ) - ε * I) := by
  rw [offsetMid, midpoint_comm, midpoint_eq_head]
  ring

variable {ε r δ : ℝ} (hs : D.IsContourScale r δ ε)
include hs

/-- The middle of an edge is at distance at least `r` from the points of all vertices. -/
theorem IsContourScale.dist_midpoint (k : ZMod T.len) (x : V) :
    r ≤ dist (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)) (D.pos x) := by
  have hL := hs.dir_gt (T.ne k).symm
  by_cases hxv : x = (T.dart k).2
  · rw [hxv, midpoint_eq_head, dist_eq, add_sub_cancel_left, norm_mul,
      D.norm_udir (T.ne k).symm, one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [hs.pos]
  by_cases hxu : x = (T.dart k).1
  · rw [hxu, midpoint_eq_head, dist_eq, D.pos_eq_add_udir (T.ne k).symm,
      show D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
        ((‖D.dir (T.dart k).2 (T.dart k).1‖ / 2 : ℝ) : ℂ) -
        (D.pos (T.dart k).2 + ‖D.dir (T.dart k).2 (T.dart k).1‖ *
          D.udir (T.dart k).2 (T.dart k).1) = D.udir (T.dart k).2 (T.dart k).1 *
            ((-(‖D.dir (T.dart k).2 (T.dart k).1‖ / 2) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, D.norm_udir (T.ne k).symm, one_mul, norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    linarith [hs.pos]
  have hxe : x ∉ s((T.dart k).1, (T.dart k).2) := by
    rw [Sym2.mem_iff]
    push Not
    exact ⟨hxu, hxv⟩
  exact hs.dist_seg (T.adj k) hxe _ (midpoint_mem_segment _ _)

/-- Near the middle of an edge, points are far from the points of all vertices. -/
theorem IsContourScale.dist_mid_ge (k : ZMod T.len) {ζ : ℂ} (hζ : ‖ζ‖ ≤ r / 2) (x : V) :
    r / 2 ≤ dist (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * ζ) (D.pos x) := by
  have h1 := hs.dist_midpoint k x
  have h2 := dist_triangle (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2))
    (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) + D.udir (T.dart k).2 (T.dart k).1 * ζ)
    (D.pos x)
  rw [dist_self_add_right, norm_mul, D.norm_udir (T.ne k).symm, one_mul] at h2
  linarith

omit hs in
theorem midpoint_mem_seg (k : ZMod T.len) :
    midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) ∈ D.seg s((T.dart k).1, (T.dart k).2) := by
  rw [seg_mk]
  exact midpoint_mem_segment _ _

/-- Near the middle of an edge, the drawing is the edge: points of the drawing at distance less
than `δ` from the middle, and at most `r / 2`, lie on the line of the edge. -/
theorem IsContourScale.mid_mem_image (k : ZMod T.len) {ζ : ℂ} (hζ : ‖ζ‖ ≤ r / 2)
    (hζδ : ‖ζ‖ < δ) (h : midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * ζ ∈ D.image) : ζ.im = 0 := by
  have he : D.udir (T.dart k).2 (T.dart k).1 ≠ 0 := D.udir_ne_zero (T.ne k).symm
  rcases D.mem_image.1 h with ⟨x, hx⟩ | ⟨e', he', hze⟩
  · have := hs.dist_mid_ge k hζ x
    rw [← hx, dist_self] at this
    linarith [hs.pos]
  by_cases hee : e' = s((T.dart k).1, (T.dart k).2)
  · subst hee
    rw [Sym2.eq_swap] at hze
    by_cases hzv : midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        D.udir (T.dart k).2 (T.dart k).1 * ζ = D.pos (T.dart k).2
    · have := hs.dist_mid_ge k hζ (T.dart k).2
      rw [hzv, dist_self] at this
      linarith [hs.pos]
    obtain ⟨t, -, ht⟩ := D.exists_eq_mul_dir_of_mem_seg hze hzv
    rw [midpoint_eq_head, add_assoc, add_sub_cancel_left, ← mul_add] at ht
    conv_rhs at ht => rw [D.dir_eq_norm_mul_udir (T.ne k).symm]
    have h1 : D.udir (T.dart k).2 (T.dart k).1 *
        (((‖D.dir (T.dart k).2 (T.dart k).1‖ / 2 : ℝ) : ℂ) + ζ) =
        D.udir (T.dart k).2 (T.dart k).1 * ((t * ‖D.dir (T.dart k).2 (T.dart k).1‖ : ℝ) : ℂ) := by
      rw [ht]
      push_cast
      ring
    have h2 := congrArg im (mul_left_cancel₀ he h1)
    simpa using h2
  · have hd : dist (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2))
        (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
          D.udir (T.dart k).2 (T.dart k).1 * ζ) < δ := by
      rw [dist_self_add_right, norm_mul, D.norm_udir (T.ne k).symm, one_mul]
      exact hζδ
    obtain ⟨w, -, -, hw, -⟩ := hs.sep (T.adj k) he' (Ne.symm hee) _ (midpoint_mem_seg k) _ hze hd
    linarith [hs.dist_midpoint k w, hs.pos]

/-- Near the middle of an edge, on the line through the middle perpendicular to the edge, the
contour is at the distance `ε` from the edge. -/
theorem IsContourScale.mid_mem_contour (k : ZMod T.len) {σ : ℝ} (hσ : |σ| ≤ ε)
    (h : midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * (σ * I) ∈ D.contour T ε) : |σ| = ε := by
  have hε := hs.eps_pos
  have he : D.udir (T.dart k).2 (T.dart k).1 ≠ 0 := D.udir_ne_zero (T.ne k).symm
  have hζ : ‖(σ : ℂ) * I‖ = |σ| := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hfar : ∀ x, midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * (σ * I) ∉ ball (D.pos x) (r / 2) := fun x hx => by
    have := hs.dist_mid_ge k (ζ := σ * I) (by rw [hζ]; linarith [hs.eps_lt]) x
    rw [mem_ball] at hx
    linarith
  rw [contour_eq_iUnion, mem_iUnion] at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨t, ht0, htL, hzt⟩ := hs.exists_of_far hj hfar
  obtain ⟨hf, hfz⟩ := hs.foot_mem (k := j) ht0 htL
  rw [← hzt] at hfz
  by_cases hee : s((T.dart j).1, (T.dart j).2) = s((T.dart k).1, (T.dart k).2)
  · rcases Sym2.eq_iff.1 hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- The same dart: the offset segment at the height `ε`.
      have hjk := T.eq_of_dart_eq h1 h2
      subst hjk
      rw [midpoint_eq_head, add_assoc, ← mul_add] at hzt
      have h3 := congrArg im (mul_left_cancel₀ he (add_left_cancel hzt))
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add] at h3
      rw [h3, abs_of_pos hε]
    · -- The opposite dart: the offset segment at the height `−ε`.
      rw [h1, h2, midpoint_eq_head, D.udir_swap (T.dart k).2 (T.dart k).1,
        D.pos_eq_add_udir (T.ne k).symm] at hzt
      have h3 : D.udir (T.dart k).2 (T.dart k).1 *
          (((‖D.dir (T.dart k).2 (T.dart k).1‖ / 2 : ℝ) : ℂ) + σ * I) =
          D.udir (T.dart k).2 (T.dart k).1 *
            ((‖D.dir (T.dart k).2 (T.dart k).1‖ - t : ℝ) - ε * I) := by
        push_cast at hzt ⊢
        linear_combination hzt
      have h4 := congrArg im (mul_left_cancel₀ he h3)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, sub_im, zero_sub] at h4
      rw [h4, abs_neg, abs_of_pos hε]
  · -- Another edge: its points are too far from the middle.
    have hd : dist (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2))
        (D.pos (T.dart j).2 + t * D.udir (T.dart j).2 (T.dart j).1) < δ := by
      have := dist_triangle (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2))
        (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
          D.udir (T.dart k).2 (T.dart k).1 * (σ * I))
        (D.pos (T.dart j).2 + t * D.udir (T.dart j).2 (T.dart j).1)
      rw [dist_self_add_right, norm_mul, D.norm_udir (T.ne k).symm, one_mul, hζ,
        dist_eq (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
          D.udir (T.dart k).2 (T.dart k).1 * (σ * I)), hfz] at this
      linarith [hs.four_eps_lt]
    obtain ⟨w, -, -, hw, -⟩ := hs.sep (T.adj k) (T.adj j) (Ne.symm hee) _
      (midpoint_mem_seg k) _ hf hd
    linarith [hs.dist_midpoint k w, hs.pos]

/-- The segment from the middle of an edge to a point on the perpendicular at height at most `ε`
misses the contour except at the height `ε`. -/
theorem IsContourScale.segment_mid_inter_contour (k : ZMod T.len) {σ : ℝ} (hσ : |σ| < ε) :
    Disjoint (segment ℝ (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2))
      (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        D.udir (T.dart k).2 (T.dart k).1 * (σ * I))) (D.contour T ε) := by
  rw [Set.disjoint_left]
  intro z hz hzc
  rw [segment_eq_image'] at hz
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hz
  dsimp only at hzc
  rw [add_sub_cancel_left, real_smul,
    show (l : ℂ) * (D.udir (T.dart k).2 (T.dart k).1 * (σ * I)) =
      D.udir (T.dart k).2 (T.dart k).1 * ((l * σ : ℝ) * I) by push_cast; ring] at hzc
  have habs : |l * σ| = l * |σ| := by rw [abs_mul, abs_of_nonneg hl0]
  have h := hs.mid_mem_contour k (by rw [habs]; nlinarith [abs_nonneg σ]) hzc
  rw [habs] at h
  nlinarith [abs_nonneg σ]

/-- The points on the perpendicular through the middle of an edge at height less than `ε` lie
inside the contour. -/
theorem IsContourScale.mid_mem_inside [Nontrivial V] (hG : G.IsCactus) (k : ZMod T.len) {σ : ℝ}
    (hσ : |σ| < ε) :
    midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * (σ * I) ∈ (D.contour T ε).inside := by
  have hc : midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) ∈ D.image :=
    D.seg_subset_image (T.adj k) (midpoint_mem_seg k)
  exact (convex_segment _ _).isPreconnected.subset_inside (hs.segment_mid_inter_contour k hσ)
    (left_mem_segment ℝ _ _) (hs.image_subset_inside hG hc) (right_mem_segment ℝ _ _)

/-- The segments of the marked points lie near their vertices. -/
theorem IsContourScale.segment_markPoint_subset [Nontrivial V] (hG : G.IsCactus)
    (hD : D.IsRegular) (x : V) :
    segment ℝ (D.pos x) (D.markPoint T ε x) ⊆ ball (D.pos x) (r / 4) :=
  (convex_ball _ _).segment_subset (mem_ball_self (by linarith [hs.pos]))
    (hs.markPoint_mem_ball hG hD x)

/-- Near the middle of an edge, the segment across it of half-length `ε` is the line through the
middle perpendicular to the edge. -/
theorem IsContourScale.mem_segment_mid_iff (k : ZMod T.len) {z : ℂ}
    (hz : z ∈ ball (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)) ε) :
    z ∈ segment ℝ (D.offsetMid ε (T.dart k).1 (T.dart k).2)
        (D.offsetMid ε (T.dart k).2 (T.dart k).1) ↔
      ((z - midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)) *
        conj (D.pos (T.dart k).2 - D.pos (T.dart k).1)).re = 0 := by
  have hε := hs.eps_pos
  have hp : D.offsetMid ε (T.dart k).1 (T.dart k).2 =
      midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        (ε : ℝ) * (D.udir (T.dart k).2 (T.dart k).1 * I) := by
    rw [offsetMid_eq_head, midpoint_eq_head]
    ring
  have hq : D.offsetMid ε (T.dart k).2 (T.dart k).1 =
      midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        (-ε : ℝ) * (D.udir (T.dart k).2 (T.dart k).1 * I) := by
    rw [offsetMid_swap_eq_head, midpoint_eq_head]
    push_cast
    ring
  have hvu : D.pos (T.dart k).2 - D.pos (T.dart k).1 =
      -(‖D.dir (T.dart k).2 (T.dart k).1‖ * D.udir (T.dart k).2 (T.dart k).1) := by
    rw [D.pos_eq_add_udir (T.ne k).symm]
    ring
  rw [hp, hq, segment_add_mul, uIcc_of_ge (by linarith), hvu]
  set c := midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)
  set e := D.udir (T.dart k).2 (T.dart k).1
  set L := ‖D.dir (T.dart k).2 (T.dart k).1‖
  have he : e ≠ 0 := D.udir_ne_zero (T.ne k).symm
  have hen : ‖e‖ = 1 := D.norm_udir (T.ne k).symm
  have hee : e * conj e = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hen]
    simp
  have hL : 0 < L := D.norm_dir_pos (T.ne k).symm
  have hzζ : z = c + e * ((z - c) / e) := by
    field_simp
    ring
  have hζn : ‖(z - c) / e‖ < ε := by
    rw [mem_ball, dist_eq] at hz
    rw [norm_div, hen, div_one]
    exact hz
  have hcz : (z - c) * conj (-(L * e)) = -(L * ((z - c) / e)) := by
    rw [map_neg, map_mul, conj_ofReal]
    field_simp
    linear_combination (-(L : ℂ) * (z - c)) * hee
  rw [hcz, neg_re, re_ofReal_mul, neg_eq_zero, mul_eq_zero, or_iff_right hL.ne']
  constructor
  · rintro ⟨t, -, rfl⟩
    rw [add_sub_cancel_left, mul_comm e I, ← mul_assoc, mul_div_assoc, div_self he, mul_one]
    simp
  · intro h
    have hζ : (z - c) / e = ((z - c) / e).im * I := Complex.ext (by simp [h]) (by simp)
    refine ⟨((z - c) / e).im, ⟨?_, ?_⟩, ?_⟩
    · linarith [neg_abs_le ((z - c) / e).im, abs_im_le_norm ((z - c) / e)]
    · linarith [le_abs_self ((z - c) / e).im, abs_im_le_norm ((z - c) / e)]
    · simp only
      conv_rhs => rw [hzζ, hζ]
      ring

omit hs in
/-- The segment across an edge at its middle, between the offsets at distance `ε` on its two
sides. -/
theorem segment_offsetMid_eq (k : ZMod T.len) (hε : 0 < ε) :
    segment ℝ (D.offsetMid ε (T.dart k).1 (T.dart k).2) (D.offsetMid ε (T.dart k).2 (T.dart k).1) =
      (fun σ : ℝ => midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        D.udir (T.dart k).2 (T.dart k).1 * (σ * I)) '' Icc (-ε) ε := by
  have hp : D.offsetMid ε (T.dart k).1 (T.dart k).2 =
      midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        (ε : ℝ) * (D.udir (T.dart k).2 (T.dart k).1 * I) := by
    rw [offsetMid_eq_head, midpoint_eq_head]
    ring
  have hq : D.offsetMid ε (T.dart k).2 (T.dart k).1 =
      midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        (-ε : ℝ) * (D.udir (T.dart k).2 (T.dart k).1 * I) := by
    rw [offsetMid_swap_eq_head, midpoint_eq_head]
    push_cast
    ring
  rw [hp, hq, segment_add_mul, uIcc_of_ge (by linarith)]
  congr 1
  funext σ
  ring

/-- The offset of the middle of a dart lies on its offset segment. -/
theorem IsContourScale.offsetMid_mem (k : ZMod T.len) :
    D.offsetMid ε (T.dart k).1 (T.dart k).2 ∈ D.offsetSeg T ε k := by
  have h := hs.lt_offsetEnd k
  have h1 := hs.cornerCot_lt (T.adj k).symm
  have h2 := hs.cornerCot_lt (T.adj (k - 1)).symm
  have h3 := hs.dir_gt (T.ne k).symm
  rw [offsetSeg_eq_head, offsetMid_eq_head, uIcc_of_le (by linarith [hs.pos])]
  refine ⟨‖D.dir (T.dart k).2 (T.dart k).1‖ / 2, ⟨by linarith [hs.pos], by linarith [hs.pos]⟩,
    rfl⟩

theorem IsContourScale.offsetMid_mem_contour (k : ZMod T.len) :
    D.offsetMid ε (T.dart k).1 (T.dart k).2 ∈ D.contour T ε := by
  rw [contour_eq_iUnion, mem_iUnion]
  exact ⟨k, Or.inl (hs.offsetMid_mem k)⟩

/-- The cross-cut of a bridge: the segment across it at its middle, between its two offset
segments, meets the contour in its two ends, lies inside the contour otherwise, meets the drawing
in the middle of the bridge, misses the segment from the head of each dart of the outer face walk to
the end of its offset segment, and near the middle is the line through the middle perpendicular to
the bridge. -/
theorem IsContourScale.crossCut_bridge [Nontrivial V] (hG : G.IsCactus)
    {u v : V} (huv : G.Adj u v)
    (hb : ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle → s(u, v) ∉ c.edges) :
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
          ((z - midpoint ℝ (D.pos u) (D.pos v)) * conj (D.pos v - D.pos u)).re = 0) := by
  have hε := hs.eps_pos
  have houter : ∀ a b : V, s(a, b) = s(u, v) → D.IsOuterDart a b := by
    rintro a b hab ⟨w, c, hc, he, -⟩
    exact hb c hc (hab ▸ he)
  obtain ⟨k, hk⟩ := T.surj u v huv (houter u v rfl)
  obtain ⟨k', hk'⟩ := T.surj v u huv.symm (houter v u Sym2.eq_swap)
  have hu : u = (T.dart k).1 := by rw [hk]
  have hv : v = (T.dart k).2 := by rw [hk]
  have hq : D.offsetMid ε v u = D.offsetMid ε (T.dart k').1 (T.dart k').2 := by rw [hk']
  have hqc : D.offsetMid ε v u ∈ D.contour T ε := hq ▸ hs.offsetMid_mem_contour k'
  rw [hu, hv] at hqc ⊢
  have hseg := segment_offsetMid_eq (D := D) (T := T) k hε
  have hζ : ∀ σ : ℝ, ‖(σ : ℂ) * I‖ = |σ| := fun σ => by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hp_eq : D.offsetMid ε (T.dart k).1 (T.dart k).2 =
      midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        D.udir (T.dart k).2 (T.dart k).1 * ((ε : ℝ) * I) := by
    rw [offsetMid_eq_head, midpoint_eq_head]
    ring
  have hq_eq : D.offsetMid ε (T.dart k).2 (T.dart k).1 =
      midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        D.udir (T.dart k).2 (T.dart k).1 * ((-ε : ℝ) * I) := by
    rw [offsetMid_swap_eq_head, midpoint_eq_head]
    push_cast
    ring
  have hne : D.offsetMid ε (T.dart k).1 (T.dart k).2 ≠ D.offsetMid ε (T.dart k).2 (T.dart k).1 := by
    rw [hp_eq, hq_eq]
    intro h
    have h' := congrArg im (mul_left_cancel₀ (D.udir_ne_zero (T.ne k).symm) (add_left_cancel h))
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h'
    linarith
  refine ⟨PlaneGraphs.isArc_segment hne, ?_, ?_, ?_, ?_, ε, hε,
    fun z hz => hs.mem_segment_mid_iff k hz⟩
  · refine Subset.antisymm (fun z ⟨hzs, hzc⟩ => ?_) ?_
    · rw [hseg] at hzs
      obtain ⟨σ, ⟨h1, h2⟩, rfl⟩ := hzs
      have h := hs.mid_mem_contour k (abs_le.2 ⟨h1, h2⟩) hzc
      rcases abs_eq hε.le |>.1 h with rfl | rfl
      · exact Or.inl hp_eq.symm
      · exact Or.inr hq_eq.symm
    · rintro z (rfl | rfl)
      · exact ⟨left_mem_segment ℝ _ _, hs.offsetMid_mem_contour k⟩
      · exact ⟨right_mem_segment ℝ _ _, hqc⟩
  · rintro z ⟨hzs, hzpq⟩
    rw [hseg] at hzs
    obtain ⟨σ, ⟨h1, h2⟩, rfl⟩ := hzs
    have hσ1 : σ ≠ -ε := fun h => hzpq (Or.inr (by simp only [mem_singleton_iff, hq_eq, h]))
    have hσ2 : σ ≠ ε := fun h => hzpq (Or.inl (by simp only [hp_eq, h]))
    exact hs.mid_mem_inside hG k (abs_lt.2 ⟨lt_of_le_of_ne h1 (Ne.symm hσ1),
      lt_of_le_of_ne h2 hσ2⟩)
  · refine Subset.antisymm (fun z ⟨hzs, hzi⟩ => ?_) ?_
    · rw [hseg] at hzs
      obtain ⟨σ, ⟨h1, h2⟩, rfl⟩ := hzs
      have habs : |σ| ≤ ε := abs_le.2 ⟨h1, h2⟩
      have h := hs.mid_mem_image k (ζ := σ * I) (by rw [hζ]; linarith [hs.eps_lt])
        (by rw [hζ]; linarith [hs.four_eps_lt]) hzi
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h
      rw [h, mem_singleton_iff]
      simp
    · rintro z rfl
      refine ⟨?_, D.seg_subset_image (T.adj k) (midpoint_mem_seg k)⟩
      rw [hseg]
      exact ⟨0, ⟨by linarith, hε.le⟩, by simp⟩
  · intro j
    rw [Set.disjoint_left]
    intro z hzs hzw
    rw [hseg] at hzs
    obtain ⟨σ, ⟨h1, h2⟩, rfl⟩ := hzs
    have hσ : |σ| ≤ ε := abs_le.2 ⟨h1, h2⟩
    have h := hs.dist_mid_ge k (ζ := σ * I) (by rw [hζ]; linarith [hs.eps_lt]) (T.dart j).2
    have := hs.segment_cornerIn_subset j hzw
    rw [mem_ball] at this
    linarith [hs.pos]

end SimpleGraph.PlaneDrawing
