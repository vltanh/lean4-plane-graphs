module

public import PlaneGraphs.Cactus.Contour.Mid

/-! # The cross-cut through two edges of a cycle

Let `e₁` and `e₂` be distinct edges of a cycle `c`, passed by the outer face walk on their outer
sides. Near the middle of `e₁`, the drawing is the edge, its outer side lies outside `c` (it reaches
the contour, which is outside `c`), so its inner side lies inside `c`, the middle being on the
frontier of the inside. The cross-cut goes from the offset of the middle of `e₁` across `e₁`, along
the perpendicular into the inside of `c`, through the inside of `c` (a connected open set) to the
perpendicular of `e₂`, and across `e₂` to the offset of its middle. Extracting an arc from this
path keeps the perpendiculars near the middles, since the rest of the path is at a positive distance
from them: near each middle, the cross-cut is the perpendicular line.

* `SimpleGraph.PlaneDrawing.IsContourScale.exists_inner_side`: the inner side of an edge of a cycle.
* `SimpleGraph.PlaneDrawing.IsContourScale.crossCut_cycle`: the cross-cut through two edges of a
  cycle.

## References

* An arc inside the image of a path between distinct points is ContinuumTheory's
  `Path.exists_isArc_subset_range`.
-/

@[expose] public noncomputable section

open Set Metric Complex ComplexConjugate
open scoped Real

/-- A connected set that contains `c` and a point at distance at least `ρ` from `c`, and whose
points within `ρ` of `c` lie on the ray `c + f (−σ i)`, `σ ≥ 0`, for a unit `f`, contains that ray
up to the distance `ρ`. -/
private theorem IsPreconnected.ray_subset {L : Set ℂ} (hL : IsPreconnected L) {c d f : ℂ} {ρ : ℝ}
    (hc : c ∈ L) (hd : d ∈ L) (hcd : ρ ≤ dist c d) (hf : ‖f‖ = 1)
    (hsub : ∀ y ∈ L, dist c y < ρ → ∃ σ : ℝ, 0 ≤ σ ∧ y = c + f * ((-σ : ℝ) * I)) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ < ρ) : c + f * ((-σ : ℝ) * I) ∈ L := by
  have himg : IsPreconnected ((fun y => dist c y) '' L) := hL.image _ (by fun_prop)
  have hmem := himg.Icc_subset ⟨c, hc, dist_self c⟩ ⟨d, hd, rfl⟩ ⟨hσ0, by linarith⟩
  obtain ⟨y, hy, hyσ⟩ := hmem
  obtain ⟨σ', hσ', rfl⟩ := hsub y hy (by simp only at hyσ; linarith)
  have hd' : dist c (c + f * ((-σ' : ℝ) * I)) = σ' := by
    rw [dist_self_add_right, norm_mul, hf, one_mul, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hσ']
  simp only at hyσ
  rw [hd'] at hyσ
  rwa [← hyσ]

/-- Near a point `m`, a set made of the segment from `m` to `m + e ε i`, a connected set `L₀`
through `m` that near `m` runs along the ray `m + e (−σ i)`, `σ ≥ 0`, and reaches the distance `ρ`,
and a set `X` at distance at least `ρ`, is the line through `m` in the direction `e i`. -/
private theorem mem_union_iff_of_near {m e : ℂ} (he : ‖e‖ = 1) {ε ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε)
    {L₀ X : Set ℂ} (hL₀ : IsPreconnected L₀) {d : ℂ} (hm : m ∈ L₀) (hd : d ∈ L₀)
    (hdist : ρ ≤ dist m d)
    (hsub : ∀ y ∈ L₀, dist m y < ρ → ∃ σ : ℝ, 0 ≤ σ ∧ y = m + e * ((-σ : ℝ) * I))
    (hX : ∀ y ∈ X, ρ ≤ dist m y) {z : ℂ} (hz : z ∈ ball m ρ) :
    z ∈ segment ℝ (m + e * ((ε : ℝ) * I)) m ∪ L₀ ∪ X ↔ ∃ σ : ℝ, z = m + e * (σ * I) := by
  have hseg : segment ℝ (m + e * ((ε : ℝ) * I)) m = (fun t : ℝ => m + t * (e * I)) '' Icc 0 ε := by
    have h := segment_add_mul m (e * I) ε 0
    rw [uIcc_of_ge (by linarith), ofReal_zero, zero_mul, add_zero] at h
    rw [show m + e * ((ε : ℝ) * I) = m + (ε : ℝ) * (e * I) by ring]
    exact h
  rw [mem_ball, dist_comm] at hz
  constructor
  · rintro ((hzs | hzL) | hzX)
    · rw [hseg] at hzs
      obtain ⟨t, -, rfl⟩ := hzs
      exact ⟨t, by ring⟩
    · obtain ⟨σ, -, rfl⟩ := hsub z hzL hz
      exact ⟨-σ, rfl⟩
    · exact absurd (hX z hzX) (not_le.2 hz)
  · rintro ⟨σ, rfl⟩
    have hdσ : dist m (m + e * (σ * I)) = |σ| := by
      rw [dist_self_add_right, norm_mul, he, one_mul, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs]
    rw [hdσ] at hz
    rcases le_or_gt 0 σ with h | h
    · refine Or.inl (Or.inl ?_)
      rw [hseg]
      exact ⟨σ, ⟨h, by linarith [le_abs_self σ]⟩, by ring⟩
    · refine Or.inl (Or.inr ?_)
      have := hL₀.ray_subset hm hd hdist he hsub (σ := -σ) (by linarith)
        (by rw [abs_of_neg h] at hz; exact hz)
      rwa [neg_neg] at this

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] {D : G.PlaneDrawing} {T : D.OuterTour}

theorem offsetMid_eq_mid (ε : ℝ) (k : ZMod T.len) :
    D.offsetMid ε (T.dart k).1 (T.dart k).2 =
      midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        D.udir (T.dart k).2 (T.dart k).1 * ((ε : ℝ) * I) := by
  rw [offsetMid_eq_head, midpoint_eq_head]
  ring

/-- The perpendicular through the middle of an edge, in the frame of the edge. -/
theorem re_mul_conj_eq_zero_iff (k : ZMod T.len) (z : ℂ) :
    ((z - midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)) *
        conj (D.pos (T.dart k).2 - D.pos (T.dart k).1)).re = 0 ↔
      ∃ σ : ℝ, z = midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        D.udir (T.dart k).2 (T.dart k).1 * (σ * I) := by
  have hvu : D.pos (T.dart k).2 - D.pos (T.dart k).1 =
      -(‖D.dir (T.dart k).2 (T.dart k).1‖ * D.udir (T.dart k).2 (T.dart k).1) := by
    rw [D.pos_eq_add_udir (T.ne k).symm]
    ring
  rw [hvu]
  set c := midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)
  set e := D.udir (T.dart k).2 (T.dart k).1
  set L := ‖D.dir (T.dart k).2 (T.dart k).1‖
  have he : e ≠ 0 := D.udir_ne_zero (T.ne k).symm
  have hen : ‖e‖ = 1 := D.norm_udir (T.ne k).symm
  have hee : e * conj e = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hen]
    simp
  have hL : 0 < L := D.norm_dir_pos (T.ne k).symm
  have hcz : (z - c) * conj (-(L * e)) = -(L * ((z - c) / e)) := by
    rw [map_neg, map_mul, conj_ofReal]
    field_simp
    linear_combination (-(L : ℂ) * (z - c)) * hee
  rw [hcz, neg_re, re_ofReal_mul, neg_eq_zero, mul_eq_zero, or_iff_right hL.ne']
  constructor
  · intro h
    refine ⟨((z - c) / e).im, ?_⟩
    have hζ : (z - c) / e = ((z - c) / e).im * I := Complex.ext (by simp [h]) (by simp)
    rw [← hζ]
    field_simp
    ring
  · rintro ⟨σ, rfl⟩
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ he]
    simp

variable {ε r δ : ℝ} (hs : D.IsContourScale r δ ε)
include hs

omit [Finite V] hs in
theorem norm_ofReal_mul_I' (σ : ℝ) : ‖(σ : ℂ) * I‖ = |σ| := by
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

/-- The points of the perpendicular through the middle of an edge, at a height `σ ≠ 0` with
`|σ| ≤ ε`, are not points of the drawing. -/
theorem IsContourScale.mid_notMem_image (k : ZMod T.len) {σ : ℝ} (hσ0 : σ ≠ 0) (hσ : |σ| ≤ ε) :
    midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * (σ * I) ∉ D.image := by
  intro h
  have := hs.mid_mem_image k (ζ := σ * I) (by rw [norm_ofReal_mul_I']; linarith [hs.eps_lt, hs.pos])
    (by rw [norm_ofReal_mul_I']; linarith [hs.four_eps_lt, hs.eps_pos]) h
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at this
  exact hσ0 this

/-- The middles of two distinct edges are farther apart than `δ`. -/
theorem IsContourScale.dist_midpoint_midpoint {j k : ZMod T.len}
    (hjk : s((T.dart j).1, (T.dart j).2) ≠ s((T.dart k).1, (T.dart k).2)) :
    δ ≤ dist (midpoint ℝ (D.pos (T.dart j).1) (D.pos (T.dart j).2))
      (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2)) := by
  by_contra h
  push Not at h
  obtain ⟨w, -, -, hw, -⟩ := hs.sep (T.adj j) (T.adj k) hjk _ (midpoint_mem_seg j) _
    (midpoint_mem_seg k) h
  linarith [hs.dist_midpoint j w, hs.pos]

/-- On the outer side of an edge passed by the outer face walk, the perpendicular through the
middle, up to the contour, lies outside every cycle. -/
theorem IsContourScale.mid_mem_outside [Nontrivial V] (hG : G.IsCactus) (k : ZMod T.len)
    {w : V} (c : G.Walk w w) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ ε) :
    midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * (σ * I) ∈ D.outside c := by
  have hε := hs.eps_pos
  have hseg : segment ℝ (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * (σ * I)) (D.offsetMid ε (T.dart k).1 (T.dart k).2) =
      (fun t : ℝ => midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
        t * (D.udir (T.dart k).2 (T.dart k).1 * I)) '' Icc σ ε := by
    rw [offsetMid_eq_mid,
      show D.udir (T.dart k).2 (T.dart k).1 * (σ * I) =
        (σ : ℂ) * (D.udir (T.dart k).2 (T.dart k).1 * I) by ring,
      show D.udir (T.dart k).2 (T.dart k).1 * ((ε : ℝ) * I) =
        (ε : ℂ) * (D.udir (T.dart k).2 (T.dart k).1 * I) by ring,
      segment_add_mul, uIcc_of_le hσ]
  have hdisj : Disjoint (segment ℝ (midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * (σ * I)) (D.offsetMid ε (T.dart k).1 (T.dart k).2))
      (D.polygon c) := by
    rw [hseg, Set.disjoint_left]
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩ hp
    refine hs.mid_notMem_image k (σ := t) (by linarith) (by rw [abs_of_pos (by linarith)]; exact h2)
      ?_
    rw [show D.udir (T.dart k).2 (T.dart k).1 * (t * I) =
      (t : ℂ) * (D.udir (T.dart k).2 (T.dart k).1 * I) by ring]
    exact D.polygon_subset_image c hp
  exact (convex_segment _ _).isPreconnected.subset_outside hdisj (right_mem_segment ℝ _ _)
    (hs.contour_subset_outside hG c (hs.offsetMid_mem_contour k)) (left_mem_segment ℝ _ _)

omit [Finite V] hs in
/-- An open half-disk is convex. -/
theorem convex_halfDisk (m e : ℂ) (ρ s : ℝ) :
    Convex ℝ (ball m ρ ∩ {z | 0 < s * ((z - m) / e).im}) := by
  refine (convex_ball m ρ).inter ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have h1 : a • x + b • y - m = a * (x - m) + b * (y - m) := by
    rw [real_smul, real_smul]
    linear_combination m * hab'
  have key : ((a • x + b • y - m) / e).im = a * ((x - m) / e).im + b * ((y - m) / e).im := by
    rw [h1, add_div, mul_div_assoc, mul_div_assoc, add_im, im_ofReal_mul, im_ofReal_mul]
  rw [key]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    linarith
  · have := mul_pos ha' hx
    have := mul_nonneg hb hy.le
    nlinarith

/-- On the inner side of an edge of a cycle, passed by the outer face walk on its outer side, the
perpendicular through the middle lies inside the cycle near the middle. -/
theorem IsContourScale.exists_inner_side [Nontrivial V] (hG : G.IsCactus)
    {w : V} {c : G.Walk w w} (hc : c.IsCycle) (k : ZMod T.len)
    (he : s((T.dart k).1, (T.dart k).2) ∈ c.edges) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < ε) :
    midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) +
      D.udir (T.dart k).2 (T.dart k).1 * ((-σ : ℝ) * I) ∈ D.inside c := by
  have hε := hs.eps_pos
  have hen : ‖D.udir (T.dart k).2 (T.dart k).1‖ = 1 := D.norm_udir (T.ne k).symm
  have hne : D.udir (T.dart k).2 (T.dart k).1 ≠ 0 := D.udir_ne_zero (T.ne k).symm
  set m := midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) with hm
  set e := D.udir (T.dart k).2 (T.dart k).1 with he'
  -- The open half-disks at the middle, on the two sides of the edge.
  have hz_eq : ∀ z : ℂ, z = m + e * ((z - m) / e) := fun z => by field_simp; ring
  have hz_norm : ∀ z : ℂ, ‖(z - m) / e‖ = dist z m := fun z => by
    rw [norm_div, hen, div_one, dist_eq]
  have hHimage : ∀ s : ℝ, s ≠ 0 → Disjoint (ball m ε ∩ {z | 0 < s * ((z - m) / e).im})
      (D.polygon c) := by
    intro s hs0
    rw [Set.disjoint_left]
    rintro z ⟨hzb, hzs⟩ hzp
    simp only [mem_ofPred_eq] at hzs
    rw [mem_ball] at hzb
    have hzi := D.polygon_subset_image c hzp
    rw [hz_eq z] at hzi
    have := hs.mid_mem_image k (ζ := (z - m) / e) (by rw [hz_norm]; linarith [hs.eps_lt])
      (by rw [hz_norm]; linarith [hs.four_eps_lt]) hzi
    rw [this, mul_zero] at hzs
    exact lt_irrefl _ hzs
  -- The outer side lies outside the cycle.
  have hplus : ball m ε ∩ {z | 0 < 1 * ((z - m) / e).im} ⊆ D.outside c := by
    have hpt : m + e * ((ε / 2 : ℝ) * I) ∈ ball m ε ∩ {z | 0 < 1 * ((z - m) / e).im} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, hen, one_mul, norm_ofReal_mul_I',
          abs_of_pos (by positivity)]
        linarith
      · simp only [mem_ofPred_eq]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
        simp only [one_mul, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
        positivity
    exact (convex_halfDisk m e ε 1).isPreconnected.subset_outside (hHimage 1 one_ne_zero) hpt
      (hs.mid_mem_outside hG k c (by positivity) (by linarith))
  -- The middle is on the frontier of the inside, so the inner side meets the inside.
  have hmc : m ∈ D.polygon c := D.seg_subset_polygon he (midpoint_mem_seg k)
  have hmf : m ∈ closure (D.inside c) := by
    rw [← D.frontier_inside hc] at hmc
    exact frontier_subset_closure hmc
  obtain ⟨z, hzin, hzd⟩ := Metric.mem_closure_iff.1 hmf ε hε
  rw [dist_comm] at hzd
  have hzim : ((z - m) / e).im < 0 := by
    rcases lt_trichotomy ((z - m) / e).im 0 with h | h | h
    · exact h
    · -- On the edge itself.
      exfalso
      have hζ : (z - m) / e = (((z - m) / e).re : ℂ) := Complex.ext (by simp) (by simp [h])
      have hz' : z = D.pos (T.dart k).2 + ((‖D.dir (T.dart k).2 (T.dart k).1‖ / 2 +
          ((z - m) / e).re : ℝ) : ℂ) * e := by
        conv_lhs => rw [hz_eq z, hζ]
        rw [hm, midpoint_eq_head]
        push_cast
        ring
      have hre : |((z - m) / e).re| < ε :=
        lt_of_le_of_lt (abs_re_le_norm _) (by rw [hz_norm]; exact hzd)
      have hL := hs.dir_gt (T.ne k).symm
      have hseg : z ∈ D.seg s((T.dart k).1, (T.dart k).2) := by
        rw [hz']
        exact pos_add_mem_seg (by linarith [(abs_lt.1 hre).1, hs.eps_lt, hs.pos])
          (by linarith [(abs_lt.1 hre).2, hs.eps_lt, hs.pos])
      exact Set.disjoint_left.1 (D.disjoint_polygon_inside c) (D.seg_subset_polygon he hseg) hzin
    · exfalso
      refine Set.disjoint_left.1 (D.disjoint_inside_outside c) hzin (hplus ⟨?_, ?_⟩)
      · rw [mem_ball]
        exact hzd
      · simp only [mem_ofPred_eq, one_mul]
        exact h
  have hzH : z ∈ ball m ε ∩ {z | 0 < -1 * ((z - m) / e).im} := by
    refine ⟨by rw [mem_ball]; exact hzd, ?_⟩
    simp only [mem_ofPred_eq]
    linarith
  have hminus := (convex_halfDisk m e ε (-1)).isPreconnected.subset_inside
    (hHimage (-1) (by norm_num)) hzH hzin
  refine hminus ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, hen, one_mul, norm_ofReal_mul_I',
      abs_neg, abs_of_pos hσ0]
    exact hσ
  · simp only [mem_ofPred_eq]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith

/-- The points of the segment from the head of a dart of the outer face walk to the end of its
offset segment, other than the head, lie outside every cycle. -/
theorem IsContourScale.segment_cornerIn_outside [Nontrivial V] (hG : G.IsCactus) {w : V}
    (c : G.Walk w w) (k : ZMod T.len) {y : ℂ}
    (hy : y ∈ segment ℝ (D.pos (T.dart k).2) (D.cornerIn ε (T.dart k).2 (T.dart k).1))
    (hyx : y ≠ D.pos (T.dart k).2) : y ∈ D.outside c := by
  set x := (T.dart k).2
  set m := D.cornerIn ε (T.dart k).2 (T.dart k).1
  have hmc : m ∈ D.contour T ε := cornerIn_mem_contour ε k
  have hne : m - D.pos x ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact Set.disjoint_left.1 hs.disjoint_image hmc (h ▸ D.pos_mem_image x)
  rw [segment_eq_image'] at hy
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hy
  have hl : 0 < l := by
    refine lt_of_le_of_ne hl0 (Ne.symm fun h => hyx ?_)
    simp [h]
  have hseg : segment ℝ (D.pos x + l • (m - D.pos x)) m =
      (fun t : ℝ => D.pos x + t * (m - D.pos x)) '' Icc l 1 := by
    have h := segment_add_mul (D.pos x) (m - D.pos x) l 1
    rw [uIcc_of_le hl1, ofReal_one, one_mul, add_sub_cancel] at h
    rw [real_smul]
    exact h
  have hdisj : Disjoint (segment ℝ (D.pos x + l • (m - D.pos x)) m) (D.polygon c) := by
    rw [hseg, Set.disjoint_left]
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩ hp
    have hin : D.pos x + t * (m - D.pos x) ∈ segment ℝ (D.pos x) m ∩ D.image := by
      refine ⟨?_, D.polygon_subset_image c hp⟩
      rw [segment_eq_image']
      exact ⟨t, ⟨by linarith, h2⟩, by simp only [real_smul]⟩
    rw [hs.segment_cornerIn_inter_image k, mem_singleton_iff, add_eq_left] at hin
    exact (mul_ne_zero (ofReal_ne_zero.2 (by linarith)) hne) hin
  exact (convex_segment _ _).isPreconnected.subset_outside hdisj (right_mem_segment ℝ _ _)
    (hs.contour_subset_outside hG c hmc) (left_mem_segment ℝ _ _)

/-- The points of the segment from a vertex to its marked point, other than the vertex, lie outside
every cycle. -/
theorem IsContourScale.segment_markPoint_outside [Nontrivial V] (hG : G.IsCactus)
    (hD : D.IsRegular) {w : V} (c : G.Walk w w) (x : V) {y : ℂ}
    (hy : y ∈ segment ℝ (D.pos x) (D.markPoint T ε x)) (hyx : y ≠ D.pos x) : y ∈ D.outside c := by
  have hmc := markPoint_mem_contour (T := T) (ε := ε) hG hD x
  have hne : D.markPoint T ε x - D.pos x ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact Set.disjoint_left.1 hs.disjoint_image hmc (h ▸ D.pos_mem_image x)
  rw [segment_eq_image'] at hy
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hy
  have hl : 0 < l := by
    refine lt_of_le_of_ne hl0 (Ne.symm fun h => hyx ?_)
    simp [h]
  have hseg : segment ℝ (D.pos x + l • (D.markPoint T ε x - D.pos x)) (D.markPoint T ε x) =
      (fun t : ℝ => D.pos x + t * (D.markPoint T ε x - D.pos x)) '' Icc l 1 := by
    have h := segment_add_mul (D.pos x) (D.markPoint T ε x - D.pos x) l 1
    rw [uIcc_of_le hl1, ofReal_one, one_mul, add_sub_cancel] at h
    rw [real_smul]
    exact h
  have hdisj : Disjoint (segment ℝ (D.pos x + l • (D.markPoint T ε x - D.pos x))
      (D.markPoint T ε x)) (D.polygon c) := by
    rw [hseg, Set.disjoint_left]
    rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩ hp
    have hin : D.pos x + t * (D.markPoint T ε x - D.pos x) ∈
        segment ℝ (D.pos x) (D.markPoint T ε x) ∩ D.image := by
      refine ⟨?_, D.polygon_subset_image c hp⟩
      rw [segment_eq_image']
      exact ⟨t, ⟨by linarith, h2⟩, by simp only [real_smul]⟩
    rw [hs.segment_markPoint_inter_image hG hD x, mem_singleton_iff, add_eq_left] at hin
    exact (mul_ne_zero (ofReal_ne_zero.2 (by linarith)) hne) hin
  exact (convex_segment _ _).isPreconnected.subset_outside hdisj (right_mem_segment ℝ _ _)
    (hs.contour_subset_outside hG c hmc) (left_mem_segment ℝ _ _)

/-- The cross-cut through two distinct edges of a cycle, given by their darts in the outer face
walk: from the offset of the middle of the first edge across it, inside the cycle to the middle of
the second edge, and across it to its offset. It meets the contour in its ends, lies inside the
contour otherwise, meets the drawing in the two middles, misses the segment from the head of each
dart of the outer face walk to the end of its offset segment, and near each middle is the line
through the middle perpendicular to the edge. -/
theorem IsContourScale.crossCut_cycle [Nontrivial V] (hG : G.IsCactus) (hD : D.IsRegular)
    {w : V} {c : G.Walk w w} (hc : c.IsCycle) {j k : ZMod T.len}
    (hj : s((T.dart j).1, (T.dart j).2) ∈ c.edges) (hk : s((T.dart k).1, (T.dart k).2) ∈ c.edges)
    (hjk : s((T.dart j).1, (T.dart j).2) ≠ s((T.dart k).1, (T.dart k).2)) :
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
          conj (D.pos (T.dart k).2 - D.pos (T.dart k).1)).re = 0) := by
  have hε := hs.eps_pos
  have hr := hs.pos
  have hεr := hs.eps_lt
  have hεδ := hs.four_eps_lt
  have hδ := hs.dist_midpoint_midpoint hjk
  set mj := midpoint ℝ (D.pos (T.dart j).1) (D.pos (T.dart j).2) with hmj
  set mk := midpoint ℝ (D.pos (T.dart k).1) (D.pos (T.dart k).2) with hmk
  set ej := D.udir (T.dart j).2 (T.dart j).1 with hej
  set ek := D.udir (T.dart k).2 (T.dart k).1 with hek
  have hejn : ‖ej‖ = 1 := D.norm_udir (T.ne j).symm
  have hekn : ‖ek‖ = 1 := D.norm_udir (T.ne k).symm
  have hpj : D.offsetMid ε (T.dart j).1 (T.dart j).2 = mj + ej * ((ε : ℝ) * I) :=
    offsetMid_eq_mid ε j
  have hpk : D.offsetMid ε (T.dart k).1 (T.dart k).2 = mk + ek * ((ε : ℝ) * I) :=
    offsetMid_eq_mid ε k
  rw [hpj, hpk]
  have hmjk : mj ≠ mk := fun h => by rw [h, dist_self] at hδ; linarith
  -- The points of the perpendiculars.
  have hdist_perp : ∀ (m : ℂ) (e : ℂ), ‖e‖ = 1 → ∀ t : ℝ, dist m (m + e * (t * I)) = |t| := by
    intro m e he t
    rw [dist_self_add_right, norm_mul, he, one_mul, norm_ofReal_mul_I']
  have hsegN : ∀ (m e : ℂ) (a b : ℝ), a ≤ b → segment ℝ (m + e * (a * I)) (m + e * (b * I)) =
      (fun t : ℝ => m + e * (t * I)) '' Icc a b := by
    intro m e a b hab
    rw [show m + e * (a * I) = m + a * (e * I) by ring,
      show m + e * (b * I) = m + b * (e * I) by ring, segment_add_mul, uIcc_of_le hab]
    congr 1
    funext t
    ring
  -- Inner points at the depth `ε / 2`, and a path between them inside the cycle.
  set xj := mj + ej * ((-(ε / 2) : ℝ) * I) with hxj
  set xk := mk + ek * ((-(ε / 2) : ℝ) * I) with hxk
  have hxjin : xj ∈ D.inside c := hs.exists_inner_side hG hc j hj (by positivity) (by linarith)
  have hxkin : xk ∈ D.inside c := hs.exists_inner_side hG hc k hk (by positivity) (by linarith)
  have hpath : IsPathConnected (D.inside c) :=
    (D.isOpen_inside hc).isConnected_iff_isPathConnected.1 (D.isConnected_inside hc)
  set γ₀ := (hpath.joinedIn xj hxjin xk hxkin).somePath
  have hγ₀ : range γ₀ ⊆ D.inside c :=
    range_subset_iff.2 (hpath.joinedIn xj hxjin xk hxkin).somePath_mem
  set Γ := ((Path.segment mj xj).trans γ₀).trans (Path.segment xk mk)
  have hΓ : range Γ = segment ℝ mj xj ∪ range γ₀ ∪ segment ℝ xk mk := by
    simp only [Γ, Path.trans_range, Path.range_segment]
  obtain ⟨L₀, hL₀R, hL₀⟩ := Γ.exists_isArc_subset_range hmjk
  rw [hΓ] at hL₀R
  -- The inner perpendiculars.
  have hsegj : segment ℝ mj xj = (fun t : ℝ => mj + ej * (t * I)) '' Icc (-(ε / 2)) 0 := by
    have h := hsegN mj ej (-(ε / 2)) 0 (by linarith)
    rw [ofReal_zero, zero_mul, mul_zero, add_zero] at h
    rw [segment_symm]
    exact h
  have hsegk : segment ℝ xk mk = (fun t : ℝ => mk + ek * (t * I)) '' Icc (-(ε / 2)) 0 := by
    have h := hsegN mk ek (-(ε / 2)) 0 (by linarith)
    rw [ofReal_zero, zero_mul, mul_zero, add_zero] at h
    exact h
  -- The outer perpendiculars.
  set Nj := segment ℝ (mj + ej * ((ε : ℝ) * I)) mj with hNjdef
  set Nk := segment ℝ mk (mk + ek * ((ε : ℝ) * I)) with hNkdef
  have hNj : Nj = (fun t : ℝ => mj + ej * (t * I)) '' Icc 0 ε := by
    have h := hsegN mj ej 0 ε hε.le
    rw [ofReal_zero, zero_mul, mul_zero, add_zero] at h
    rw [hNjdef, segment_symm]
    exact h
  have hNk : Nk = (fun t : ℝ => mk + ek * (t * I)) '' Icc 0 ε := by
    have h := hsegN mk ek 0 ε hε.le
    rw [ofReal_zero, zero_mul, mul_zero, add_zero] at h
    exact h
  have hmjimg : mj ∈ D.image := D.seg_subset_image (T.adj j) (midpoint_mem_seg j)
  have hmkimg : mk ∈ D.image := D.seg_subset_image (T.adj k) (midpoint_mem_seg k)
  -- The path lies inside the cycle, except for the two middles.
  have hRin : ∀ y ∈ segment ℝ mj xj ∪ range γ₀ ∪ segment ℝ xk mk,
      y ∈ D.inside c ∨ y = mj ∨ y = mk := by
    rintro y ((hy | hy) | hy)
    · rw [hsegj] at hy
      obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
      rcases h2.eq_or_lt with rfl | h2
      · exact Or.inr (Or.inl (by simp))
      · left
        have := hs.exists_inner_side hG hc j hj (σ := -t) (by linarith) (by linarith)
        rwa [neg_neg] at this
    · exact Or.inl (hγ₀ hy)
    · rw [hsegk] at hy
      obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
      rcases h2.eq_or_lt with rfl | h2
      · exact Or.inr (Or.inr (by simp))
      · left
        have := hs.exists_inner_side hG hc k hk (σ := -t) (by linarith) (by linarith)
        rwa [neg_neg] at this
  -- The outer perpendiculars meet the path only in the middles.
  have hNR : ∀ (i : ZMod T.len), s((T.dart i).1, (T.dart i).2) ∈ c.edges → ∀ t : ℝ, 0 < t →
      t ≤ ε → midpoint ℝ (D.pos (T.dart i).1) (D.pos (T.dart i).2) +
        D.udir (T.dart i).2 (T.dart i).1 * (t * I) ∉
          segment ℝ mj xj ∪ range γ₀ ∪ segment ℝ xk mk := by
    intro i _ t h1 h2 hyR
    have hout := hs.mid_mem_outside hG i c h1 h2
    have hni := hs.mid_notMem_image i (σ := t) h1.ne' (by rw [abs_of_pos h1]; exact h2)
    rcases hRin _ hyR with h | h | h
    · exact Set.disjoint_left.1 (D.disjoint_inside_outside c) h hout
    · exact hni (by rw [h]; exact hmjimg)
    · exact hni (by rw [h]; exact hmkimg)
  have hNjR : ∀ y ∈ Nj, y ∈ segment ℝ mj xj ∪ range γ₀ ∪ segment ℝ xk mk → y = mj := by
    intro y hyN hyR
    rw [hNj] at hyN
    obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hyN
    rcases h1.eq_or_lt with rfl | h1
    · simp
    · exact absurd hyR (hNR j hj t h1 h2)
  have hNkR : ∀ y ∈ Nk, y ∈ segment ℝ mj xj ∪ range γ₀ ∪ segment ℝ xk mk → y = mk := by
    intro y hyN hyR
    rw [hNk] at hyN
    obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hyN
    rcases h1.eq_or_lt with rfl | h1
    · simp
    · exact absurd hyR (hNR k hk t h1 h2)
  -- Points near the two middles.
  have hnearj : ∀ y ∈ Nj, dist mj y ≤ ε := by
    intro y hy
    rw [hNj] at hy
    obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
    rw [hdist_perp mj ej hejn, abs_of_nonneg h1]
    exact h2
  have hneark : ∀ y ∈ Nk, dist mk y ≤ ε := by
    intro y hy
    rw [hNk] at hy
    obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
    rw [hdist_perp mk ek hekn, abs_of_nonneg h1]
    exact h2
  have hNjNk : Disjoint Nj Nk := by
    rw [Set.disjoint_left]
    intro y hyj hyk
    have := dist_triangle_right mj mk y
    linarith [hnearj y hyj, hneark y hyk]
  -- The cross-cut.
  have hpjne : mj + ej * ((ε : ℝ) * I) ≠ mj := fun h => by
    have := hdist_perp mj ej hejn ε
    rw [h, dist_self, abs_of_pos hε] at this
    linarith
  have hpkne : mk ≠ mk + ek * ((ε : ℝ) * I) := fun h => by
    have := hdist_perp mk ek hekn ε
    rw [← h, dist_self, abs_of_pos hε] at this
    linarith
  have hA2 : IsArc (Nj ∪ L₀) (mj + ej * ((ε : ℝ) * I)) mk := by
    refine (PlaneGraphs.isArc_segment hpjne).union hL₀ (Subset.antisymm (fun y hy => ?_) ?_)
    · exact hNjR y hy.1 (hL₀R hy.2)
    · rintro y rfl
      exact ⟨right_mem_segment ℝ _ _, hL₀.left_mem⟩
  have hA3 : IsArc (Nj ∪ L₀ ∪ Nk) (mj + ej * ((ε : ℝ) * I)) (mk + ek * ((ε : ℝ) * I)) := by
    refine hA2.union (PlaneGraphs.isArc_segment hpkne) (Subset.antisymm (fun y hy => ?_) ?_)
    · rcases hy.1 with hy1 | hy1
      · exact absurd hy.2 (Set.disjoint_left.1 hNjNk hy1)
      · exact hNkR y hy.2 (hL₀R hy1)
    · rintro y rfl
      exact ⟨Or.inr hL₀.right_mem, left_mem_segment ℝ _ _⟩
  have hpjc : mj + ej * ((ε : ℝ) * I) ∈ D.contour T ε := hpj ▸ hs.offsetMid_mem_contour j
  have hpkc : mk + ek * ((ε : ℝ) * I) ∈ D.contour T ε := hpk ▸ hs.offsetMid_mem_contour k
  have hL₀out : ∀ y ∈ L₀, y ∉ D.contour T ε := by
    intro y hy hyc
    rcases hRin y (hL₀R hy) with h | h | h
    · exact Set.disjoint_left.1 (D.disjoint_inside_outside c) h (hs.contour_subset_outside hG c hyc)
    · exact Set.disjoint_left.1 hs.disjoint_image hyc (h ▸ hmjimg)
    · exact Set.disjoint_left.1 hs.disjoint_image hyc (h ▸ hmkimg)
  -- The neighbourhoods of the middles that miss the path inside the cycle.
  have hball : ∀ m ∈ ({mj, mk} : Set ℂ), ∃ ρ₀ > 0, ball m ρ₀ ⊆ (range γ₀)ᶜ := by
    intro m hm
    have hmn : m ∉ range γ₀ := fun h => by
      have := hγ₀ h
      rcases hm with rfl | rfl
      · exact Set.disjoint_left.1 (hD c hc) hmjimg this
      · exact Set.disjoint_left.1 (hD c hc) hmkimg this
    exact Metric.isOpen_iff.1 (isCompact_range γ₀.continuous).isClosed.isOpen_compl m hmn
  obtain ⟨ρj, hρj, hballj⟩ := hball mj (Or.inl rfl)
  obtain ⟨ρk, hρk, hballk⟩ := hball mk (Or.inr rfl)
  refine ⟨Nj ∪ L₀ ∪ Nk, hA3, ?_, ?_, ?_, ?_, ⟨min ρj (ε / 2), lt_min hρj (by positivity), ?_⟩,
    ⟨min ρk (ε / 2), lt_min hρk (by positivity), ?_⟩⟩
  · -- The ends are the only points on the contour.
    refine Subset.antisymm (fun y ⟨hy, hyc⟩ => ?_) ?_
    · rcases hy with (hy | hy) | hy
      · rw [hNj] at hy
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
        have := hs.mid_mem_contour j (σ := t) (by rw [abs_of_nonneg h1]; exact h2) hyc
        rw [abs_of_nonneg h1] at this
        rw [this]
        exact Or.inl rfl
      · exact absurd hyc (hL₀out y hy)
      · rw [hNk] at hy
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
        have := hs.mid_mem_contour k (σ := t) (by rw [abs_of_nonneg h1]; exact h2) hyc
        rw [abs_of_nonneg h1] at this
        rw [this]
        exact Or.inr rfl
    · rintro y (rfl | rfl)
      · exact ⟨Or.inl (Or.inl (left_mem_segment ℝ _ _)), hpjc⟩
      · exact ⟨Or.inr (right_mem_segment ℝ _ _), hpkc⟩
  · -- The other points are inside the contour.
    rintro y ⟨hy, hyne⟩
    rcases hy with (hy | hy) | hy
    · rw [hNj] at hy
      obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
      refine hs.mid_mem_inside hG j (abs_lt.2 ⟨by linarith, lt_of_le_of_ne h2 fun h => hyne ?_⟩)
      exact Or.inl (by rw [h])
    · rcases hRin y (hL₀R hy) with h | h | h
      · exact hs.inside_subset_inside hG hc h
      · exact hs.image_subset_inside hG (h ▸ hmjimg)
      · exact hs.image_subset_inside hG (h ▸ hmkimg)
    · rw [hNk] at hy
      obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
      refine hs.mid_mem_inside hG k (abs_lt.2 ⟨by linarith, lt_of_le_of_ne h2 fun h => hyne ?_⟩)
      exact Or.inr (by rw [h]; exact mem_singleton _)
  · -- The points on the drawing are the middles.
    refine Subset.antisymm (fun y ⟨hy, hyi⟩ => ?_) ?_
    · rcases hy with (hy | hy) | hy
      · rw [hNj] at hy
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
        rcases h1.eq_or_lt with rfl | h1
        · exact Or.inl (by simp)
        · exact absurd hyi (hs.mid_notMem_image j h1.ne' (by rw [abs_of_pos h1]; exact h2))
      · rcases hRin y (hL₀R hy) with h | h | h
        · exact absurd h (Set.disjoint_left.1 (hD c hc) hyi)
        · exact Or.inl h
        · exact Or.inr h
      · rw [hNk] at hy
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
        rcases h1.eq_or_lt with rfl | h1
        · exact Or.inr (by simp)
        · exact absurd hyi (hs.mid_notMem_image k h1.ne' (by rw [abs_of_pos h1]; exact h2))
    · rintro y (rfl | rfl)
      · exact ⟨Or.inl (Or.inl (right_mem_segment ℝ _ _)), hmjimg⟩
      · exact ⟨Or.inr (left_mem_segment ℝ _ _), hmkimg⟩
  · -- The segments to the ends of the offset segments are near their vertices or outside the
    -- cycle.
    intro n
    rw [Set.disjoint_left]
    intro y hy hyx
    set x := (T.dart n).2
    have hyb := hs.segment_cornerIn_subset n hyx
    rw [mem_ball] at hyb
    have hfar : ∀ (i : ZMod T.len) (t : ℝ), |t| ≤ ε → y = midpoint ℝ (D.pos (T.dart i).1)
        (D.pos (T.dart i).2) + D.udir (T.dart i).2 (T.dart i).1 * (t * I) → False := by
      intro i t ht hyt
      have := hs.dist_mid_ge i (ζ := t * I) (by rw [norm_ofReal_mul_I']; linarith) x
      rw [← hyt] at this
      linarith
    rcases hy with (hy | hy) | hy
    · rw [hNj] at hy
      obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
      exact hfar j t (by rw [abs_of_nonneg h1]; exact h2) rfl
    · rcases hRin y (hL₀R hy) with h | h | h
      · have hyne : y ≠ D.pos x := fun h' =>
          Set.disjoint_left.1 (hD c hc) (h' ▸ D.pos_mem_image x) h
        exact Set.disjoint_left.1 (D.disjoint_inside_outside c) h
          (hs.segment_cornerIn_outside hG c n hyx hyne)
      · exact hfar j 0 (by simp [hε.le]) (by rw [h]; simp [hmj])
      · exact hfar k 0 (by simp [hε.le]) (by rw [h]; simp [hmk])
    · rw [hNk] at hy
      obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy
      exact hfar k t (by rw [abs_of_nonneg h1]; exact h2) rfl
  · -- Near the middle of the first edge.
    intro z hz
    rw [re_mul_conj_eq_zero_iff j z]
    have hρ := min_le_right ρj (ε / 2)
    have hρ' := min_le_left ρj (ε / 2)
    refine mem_union_iff_of_near hejn (by positivity) (by linarith) hL₀.isConnected.isPreconnected
      hL₀.left_mem hL₀.right_mem (by linarith) (fun y hy hyd => ?_) (fun y hy => ?_) hz
    · rcases hL₀R hy with (hy' | hy') | hy'
      · rw [hsegj] at hy'
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy'
        exact ⟨-t, by linarith, by rw [neg_neg]⟩
      · exact absurd hy' (hballj (by rw [mem_ball, dist_comm]; linarith))
      · rw [hsegk] at hy'
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy'
        have := hdist_perp mk ek hekn t
        have := dist_triangle mj (mk + ek * (t * I)) mk
        rw [dist_comm (mk + ek * (t * I)) mk] at this
        rw [abs_of_nonpos h2] at *
        linarith
    · have := hneark y hy
      have := dist_triangle mj y mk
      rw [dist_comm y mk] at this
      linarith
  · -- Near the middle of the second edge.
    intro z hz
    rw [re_mul_conj_eq_zero_iff k z]
    have hρ := min_le_right ρk (ε / 2)
    have hρ' := min_le_left ρk (ε / 2)
    have hLeq : Nj ∪ L₀ ∪ Nk = segment ℝ (mk + ek * ((ε : ℝ) * I)) mk ∪ L₀ ∪ Nj := by
      rw [hNkdef, segment_symm ℝ mk]
      ext y
      simp only [mem_union]
      tauto
    rw [hLeq]
    refine mem_union_iff_of_near hekn (by positivity) (by linarith) hL₀.isConnected.isPreconnected
      hL₀.right_mem hL₀.left_mem (by rw [dist_comm]; linarith) (fun y hy hyd => ?_)
      (fun y hy => ?_) hz
    · rcases hL₀R hy with (hy' | hy') | hy'
      · rw [hsegj] at hy'
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy'
        have := hdist_perp mj ej hejn t
        have := dist_triangle mk (mj + ej * (t * I)) mj
        rw [dist_comm (mj + ej * (t * I)) mj] at this
        rw [abs_of_nonpos h2] at *
        rw [dist_comm] at hδ
        linarith
      · exact absurd hy' (hballk (by rw [mem_ball, dist_comm]; linarith))
      · rw [hsegk] at hy'
        obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hy'
        exact ⟨-t, by linarith, by rw [neg_neg]⟩
    · have := hnearj y hy
      have := dist_triangle mk y mj
      rw [dist_comm y mj] at this
      rw [dist_comm] at hδ
      linarith

end SimpleGraph.PlaneDrawing
