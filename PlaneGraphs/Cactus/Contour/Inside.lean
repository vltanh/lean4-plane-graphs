module

public import PlaneGraphs.Cactus.Contour.Mark
public import Mathlib.Order.Prod.Lex.Basic

/-! # The drawing lies inside its contour

Let `v₀` be the vertex whose point is greatest in the lexicographic order of the real and the
imaginary parts. The direction `1` at `v₀` lies in a gap of `v₀` that is not inside any cycle, and
that gap is more than a half turn, so the contour has an arc of radius `ε` around `v₀` there. Let
`m` be the middle of that arc. Every point of the contour is within `ε` of the drawing, so the
horizontal ray from `v₀` beyond `ε` misses the contour, and the points just beyond the arc near `m`
are joined to that ray off the contour: they lie outside the contour. Since `m` is on the frontier
of the inside of the contour, the points just before the arc near `m` lie inside it, and so does
the segment from them to `v₀`, and then the whole drawing, which is connected.

The contour is connected and meets no cycle, and `m` is joined to infinity off the drawing: the
contour lies outside every cycle. The closure of the inside of a cycle is connected, misses the
contour and contains points of the drawing: it lies inside the contour.

* `SimpleGraph.PlaneDrawing.exists_extreme_dart`: the dart of the extreme vertex.
* `SimpleGraph.PlaneDrawing.IsContourScale.image_subset_inside`: the drawing lies inside the
  contour.
* `SimpleGraph.PlaneDrawing.IsContourScale.contour_subset_outside`: the contour lies outside every
  cycle.
* `SimpleGraph.PlaneDrawing.IsContourScale.inside_subset_inside`: the inside of every cycle lies
  inside the contour.

## References

* The Jordan curve theorem, for the contour and for the cycles, is ContinuumTheory's
  `exists_compl_range_circle_eq_union`, through `Set.frontier_inside_of_isSimpleClosedCurve`.
-/

@[expose] public noncomputable section

open Set Metric Complex Topology Filter
open scoped Real

/-- An angle in `(0, 2π)` of a direction in the closed left half-plane, not straight up, lies in
`(π/2, 3π/2]`. -/
private theorem angle_mem_of_left {α : ℝ} (h0 : 0 < α) (h2 : α < 2 * π)
    (h : Real.cos α < 0 ∨ (Real.cos α = 0 ∧ Real.sin α < 0)) : π / 2 < α ∧ α ≤ 3 * π / 2 := by
  constructor
  · by_contra hα
    push Not at hα
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    rcases h with h | ⟨-, h⟩ <;> linarith
  · by_contra hα
    push Not at hα
    have hc : 0 < Real.cos α := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rcases h with h | ⟨h, -⟩ <;> linarith

/-- A horizontal ray is unbounded. -/
private theorem not_isBounded_ray (p : ℂ) (a : ℝ) :
    ¬ Bornology.IsBounded ((fun t : ℝ => p + t) '' Ici a) := by
  intro hb
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨a, le_rfl, rfl⟩)
  set t : ℝ := max a 0 + C + ‖p‖ + 1
  have hta : a ≤ t := by
    have := le_max_left a 0
    have := norm_nonneg p
    linarith
  have h1 := hC (p + t) ⟨t, hta, rfl⟩
  have h2 : ‖(t : ℂ)‖ ≤ ‖p + t‖ + ‖p‖ := by
    calc ‖(t : ℂ)‖ = ‖(p + t) - p‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_real, Real.norm_of_nonneg (by positivity)] at h2
  linarith [le_max_right a 0]

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] {D : G.PlaneDrawing}

/-- In a regular drawing of a cactus with at least two vertices, the vertex `v₀` whose point is
lexicographically greatest is the head of a dart `T.dart k` of the outer face walk whose gap
contains the direction `1`. This gap is more than a half turn, the direction `1` is at an angle
between `π / 2` and `γ − π / 2` from the direction of the dart, and the drawing lies in the closed
half-plane left of the point of `v₀`. -/
theorem exists_extreme_dart [Nontrivial V] (hG : G.IsCactus) (T : D.OuterTour) :
    ∃ k : ZMod T.len, π < D.gapAngle (T.dart k).2 (T.dart k).1 ∧
      (∃ θ₁ : ℝ, π / 2 ≤ θ₁ ∧ θ₁ ≤ D.gapAngle (T.dart k).2 (T.dart k).1 - π / 2 ∧
        D.udir (T.dart k).2 (T.dart k).1 * exp (θ₁ * I) = 1) ∧
      ∀ x ∈ D.image, x.re ≤ (D.pos (T.dart k).2).re := by
  obtain ⟨v₀, hv₀⟩ := Finite.exists_max fun v => toLex ((D.pos v).re, (D.pos v).im)
  set p₀ := D.pos v₀ with hp₀
  -- The points of the other vertices are lexicographically smaller.
  have hlex : ∀ v, v ≠ v₀ →
      (D.pos v).re < p₀.re ∨ ((D.pos v).re = p₀.re ∧ (D.pos v).im < p₀.im) := by
    intro v hv
    have hlt : toLex ((D.pos v).re, (D.pos v).im) < toLex (p₀.re, p₀.im) := by
      refine lt_of_le_of_ne (hv₀ v) fun h => hv (D.injective ?_)
      have h' := congrArg ofLex h
      simp only [ofLex_toLex, Prod.mk.injEq] at h'
      exact Complex.ext h'.1 h'.2
    exact Prod.Lex.toLex_lt_toLex.1 hlt
  have hre_pos : ∀ v, (D.pos v).re ≤ p₀.re := fun v => by
    by_cases hv : v = v₀
    · rw [hv]
    · rcases hlex v hv with h | ⟨h, -⟩ <;> linarith
  have himage : ∀ x ∈ D.image, x.re ≤ p₀.re := by
    intro x hx
    rcases D.mem_image.1 hx with ⟨v, rfl⟩ | ⟨e, he, hxe⟩
    · exact hre_pos v
    induction e using Sym2.ind with | _ a b => ?_
    rw [seg_mk, segment_eq_image] at hxe
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hxe
    simp only [add_re, real_smul, re_ofReal_mul]
    nlinarith [hre_pos a, hre_pos b]
  -- The directions of the neighbours of `v₀` lie in the left half-plane, not straight up.
  have hdir : ∀ u, G.Adj v₀ u →
      (D.udir v₀ u).re < 0 ∨ ((D.udir v₀ u).re = 0 ∧ (D.udir v₀ u).im < 0) := by
    intro u hu
    have hn := D.norm_dir_pos hu.ne
    have hd : D.udir v₀ u = (‖D.dir v₀ u‖⁻¹ : ℝ) * D.dir v₀ u := by
      rw [udir, ofReal_inv]
      ring
    rw [hd, re_ofReal_mul, im_ofReal_mul]
    simp only [dir, sub_re, sub_im]
    have hi : 0 < ‖D.dir v₀ u‖⁻¹ := inv_pos.2 hn
    rcases hlex u hu.ne' with h | ⟨h1, h2⟩
    · left
      exact mul_neg_of_pos_of_neg hi (by linarith)
    · right
      exact ⟨by rw [h1, sub_self, mul_zero], mul_neg_of_pos_of_neg hi (by linarith)⟩
  obtain ⟨u₁, hu₁⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v₀
  -- The neighbour `u₀` from which the direction `1` is reached first counterclockwise.
  have : Nonempty {u // G.Adj v₀ u} := ⟨⟨u₁, hu₁⟩⟩
  obtain ⟨⟨u₀, hu₀⟩, hmin⟩ := Finite.exists_min fun u : {u // G.Adj v₀ u} =>
    ccwAngle (D.dir v₀ u.val) 1
  have hnot1 : ∀ u, G.Adj v₀ u → ccwAngle (D.dir v₀ u) 1 ≠ 0 := by
    intro u hu h
    obtain ⟨t, ht, h1⟩ := (ccwAngle_eq_zero_iff (D.dir_ne_zero hu.ne) one_ne_zero).1 h
    have hre := congrArg re h1
    simp only [one_re, re_ofReal_mul] at hre
    have hd : (D.dir v₀ u).re ≤ 0 := by
      simp only [dir, sub_re]
      linarith [hre_pos u]
    nlinarith
  set θ₁ := ccwAngle (D.dir v₀ u₀) 1 with hθ₁
  have hθ₁0 : 0 < θ₁ := lt_of_le_of_ne (ccwAngle_nonneg _ _) (Ne.symm (hnot1 u₀ hu₀))
  have hθ₁γ : θ₁ < D.gapAngle v₀ u₀ := by
    have ha := D.dir_ne_zero hu₀.ne
    have hnext := D.adj_nextCCW hu₀
    have hb := D.dir_ne_zero hnext.ne
    rw [D.gapAngle_eq hu₀]
    split_ifs with h0
    · exact ccwAngle_lt_two_pi _ _
    by_contra hle
    push Not at hle
    have hne : ccwAngle (D.dir v₀ u₀) (D.dir v₀ (D.nextCCW v₀ u₀)) ≠ θ₁ := by
      intro h
      have := ccwAngle_sub ha hb one_ne_zero
      rw [← hθ₁, h, sub_self, toIcoMod_apply_left] at this
      exact hnot1 _ hnext this
    have hlt := lt_of_le_of_ne hle hne
    have h1 := ccwAngle_sub ha hb one_ne_zero
    rw [Real.toIcoMod_two_pi_sub_of_mem_Ico (ccwAngle_mem_Ico _ _) (ccwAngle_mem_Ico _ _),
      ite_eq_left hlt.le] at h1
    have h2 := hmin ⟨_, hnext⟩
    simp only at h2
    rw [h1] at h2
    have := lt_of_le_of_ne (ccwAngle_nonneg (D.dir v₀ u₀) (D.dir v₀ (D.nextCCW v₀ u₀))) (Ne.symm h0)
    linarith
  -- The direction `1` in polar coordinates from the direction of `u₀`.
  have he1 : D.udir v₀ u₀ * exp (θ₁ * I) = 1 := by
    have h := eq_mul_exp_ccwAngle (D.dir_ne_zero hu₀.ne) 1
    rw [norm_one, ← hθ₁] at h
    rw [udir]
    calc D.dir v₀ u₀ / ↑‖D.dir v₀ u₀‖ * exp (θ₁ * I) =
        ↑(1 / ‖D.dir v₀ u₀‖) * D.dir v₀ u₀ * exp (θ₁ * I) := by
          push_cast
          ring
      _ = 1 := h.symm
  -- The gap is not inside a cycle: the horizontal ray from `v₀` is unbounded, off the drawing.
  have hray : ∀ t : ℝ, 0 < t → p₀ + t ∉ D.image := fun t ht hx => by
    have := himage _ hx
    simp only [add_re, ofReal_re] at this
    linarith
  have houter : D.IsOuterDart u₀ v₀ := by
    rintro ⟨w, c, hc, -, r', hr', hsub⟩
    have hin : p₀ + (r' / 2 : ℝ) ∈ D.inside c := by
      refine hsub ?_
      have := D.mem_gap hu₀ (r := r') (s := r' / 2) (by positivity) (by linarith) hθ₁0 hθ₁γ
      rwa [mul_left_comm, he1, mul_one] at this
    have hconn : IsPreconnected ((fun t : ℝ => p₀ + t) '' Ici (r' / 2)) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have hdisj : Disjoint ((fun t : ℝ => p₀ + t) '' Ici (r' / 2)) (D.polygon c) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hp
      exact hray t (by simp only [mem_Ici] at ht; linarith) (D.polygon_subset_image c hp)
    have hsub' := hconn.subset_inside hdisj ⟨r' / 2, le_rfl, rfl⟩ hin
    exact not_isBounded_ray p₀ (r' / 2) ((D.isBounded_inside hc).subset hsub')
  obtain ⟨k, hk⟩ := T.surj u₀ v₀ hu₀.symm houter
  have hk1 : (T.dart k).1 = u₀ := by rw [hk]
  have hk2 : (T.dart k).2 = v₀ := by rw [hk]
  refine ⟨k, ?_⟩
  rw [hk1, hk2]
  -- The angles of the two edges of the gap from the direction `1`.
  set γ := D.gapAngle v₀ u₀
  have hγ2 := D.gapAngle_le v₀ u₀
  have heexp : D.udir v₀ u₀ = exp ((-θ₁ : ℝ) * I) := by
    calc D.udir v₀ u₀ = D.udir v₀ u₀ * (exp (θ₁ * I) * exp ((-θ₁ : ℝ) * I)) := by
          rw [← exp_add, ofReal_neg, neg_mul, add_neg_cancel, exp_zero, mul_one]
      _ = exp ((-θ₁ : ℝ) * I) := by rw [← mul_assoc, he1, one_mul]
  have he2exp : D.udir v₀ (D.nextCCW v₀ u₀) = exp ((γ - θ₁ : ℝ) * I) := by
    rw [D.udir_nextCCW hu₀, heexp, ← exp_add]
    congr 1
    push_cast
    ring
  have hA := angle_mem_of_left (α := 2 * π - θ₁) (by linarith) (by linarith) (by
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    have h := hdir u₀ hu₀
    rw [heexp, exp_mul_I_eq] at h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, mul_im, zero_add, add_zero, Real.cos_neg, Real.sin_neg] at h
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by linarith⟩)
  have hB := angle_mem_of_left (α := γ - θ₁) (by linarith) (by linarith) (by
    have h := hdir _ (D.adj_nextCCW hu₀)
    rw [he2exp, exp_mul_I_eq] at h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, mul_im, zero_add, add_zero] at h
    exact h)
  refine ⟨by linarith [hA.2, hB.1], ⟨θ₁, by linarith [hA.2], by linarith [hB.1], he1⟩, himage⟩

variable {T : D.OuterTour} {ε r δ : ℝ} (hs : D.IsContourScale r δ ε)
include hs

/-- Every point of the contour is within `ε` of the drawing. -/
theorem IsContourScale.exists_image_near {z : ℂ} (hz : z ∈ D.contour T ε) :
    ∃ x ∈ D.image, ‖z - x‖ ≤ ε := by
  rw [contour_eq_iUnion, mem_iUnion] at hz
  obtain ⟨k, hz | hz⟩ := hz
  · obtain ⟨t, ht1, ht2, rfl⟩ := hs.mem_offsetSeg_head hz
    have h1 := mul_nonneg hs.eps_pos.le (cornerCot_nonneg (D.gapAngle (T.dart k).2 (T.dart k).1))
    have h2 := mul_nonneg hs.eps_pos.le
      (cornerCot_nonneg (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1))
    obtain ⟨hf, hfz⟩ := hs.foot_mem (k := k) (t := t) (by linarith) (by linarith)
    exact ⟨_, D.seg_subset_image (T.adj k) hf, hfz.le⟩
  · exact ⟨D.pos (T.dart k).2, D.pos_mem_image _, (hs.norm_cornerArc (T.ne k).symm hz).le⟩

omit hs in
theorem norm_polar_dart (k : ZMod T.len) (s θ : ℝ) (hs0 : 0 ≤ s) :
    ‖D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (s * exp (θ * I)) -
      D.pos (T.dart k).2‖ = s := by
  rw [add_sub_cancel_left, norm_mul, D.norm_udir (T.ne k).symm, one_mul, norm_mul, norm_real,
    norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hs0]

/-- A point at an angle between `π / 2` and `γ − π / 2` in the gap of a dart, near its head, lies
on the contour only at the distance `ε` from the head. -/
theorem IsContourScale.polar_notMem_contour (k : ZMod T.len) {s θ : ℝ} (hs0 : 0 < s)
    (hsr : s < r / 2) (hsε : s ≠ ε) (hθ1 : π / 2 ≤ θ)
    (hθ2 : θ ≤ D.gapAngle (T.dart k).2 (T.dart k).1 - π / 2) :
    D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (s * exp (θ * I)) ∉
      D.contour T ε := by
  intro hz
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  have hε := hs.eps_pos
  have hγ2 := D.gapAngle_le (T.dart k).2 (T.dart k).1
  set γ := D.gapAngle (T.dart k).2 (T.dart k).1
  have hball : D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (s * exp (θ * I)) ∈
      ball (D.pos (T.dart k).2) (r / 2) := by
    rw [mem_ball, dist_eq, norm_polar_dart k s θ hs0.le]
    exact hsr
  have hgap := D.mem_gap hadj hs0 (by linarith [hs.pos] : s < r) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos] : θ < γ)
  have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 (by linarith)
  have hcos' : Real.cos (θ - γ) ≤ 0 := by
    rw [← Real.cos_neg, neg_sub]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  have he := D.udir_ne_zero hadj.ne
  rcases hs.mem_contour_gap hz hball hgap with ⟨t, ht, h⟩ | h | ⟨s', hs', h⟩
  · have h' := mul_left_cancel₀ he (add_left_cancel h)
    rw [exp_mul_I_eq] at h'
    have hre := congrArg re h'
    have him := congrArg im h'
    simp only [mul_add, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_zero, zero_mul, add_zero, zero_add, add_re, add_im, sub_self] at hre him
    have ht0 : 0 ≤ t := le_trans (mul_nonneg hε.le (cornerCot_nonneg _)) ht
    have hc0 : Real.cos θ = 0 := by nlinarith
    have hsin : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsq : s ^ 2 = ε ^ 2 := by
      calc s ^ 2 = s ^ 2 * Real.sin θ ^ 2 := by rw [hsin, mul_one]
        _ = (s * Real.sin θ) ^ 2 := by ring
        _ = ε ^ 2 := by rw [him]
    exact hsε (by nlinarith)
  · have hn := hs.norm_cornerArc hadj.ne h
    rw [norm_polar_dart k s θ hs0.le] at hn
    exact hsε hn
  · have h' := mul_left_cancel₀ he (add_left_cancel h)
    have h'' : (s : ℂ) * exp (((θ - γ : ℝ) : ℂ) * I) = s' - ε * I := by
      calc (s : ℂ) * exp (((θ - γ : ℝ) : ℂ) * I) = s * exp (θ * I) * exp (-(γ * I)) := by
            rw [mul_assoc, ← exp_add]
            congr 2
            push_cast
            ring
        _ = exp (γ * I) * (s' - ε * I) * exp (-(γ * I)) := by rw [h']
        _ = s' - ε * I := by
            rw [mul_comm (exp _), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [exp_mul_I_eq] at h''
    have hre := congrArg re h''
    have him := congrArg im h''
    simp only [mul_add, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_zero, zero_mul, add_zero, zero_add, add_re, add_im, sub_self, sub_re, sub_im,
      zero_sub] at hre him
    have hs0' : 0 ≤ s' := le_trans (mul_nonneg hε.le (cornerCot_nonneg _)) hs'
    have hc0 : Real.cos (θ - γ) = 0 := by nlinarith
    have hsin : Real.sin (θ - γ) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (θ - γ)]
    have hsq : s ^ 2 = ε ^ 2 := by
      calc s ^ 2 = s ^ 2 * Real.sin (θ - γ) ^ 2 := by rw [hsin, mul_one]
        _ = (s * Real.sin (θ - γ)) ^ 2 := by ring
        _ = ε ^ 2 := by rw [him]; ring
    exact hsε (by nlinarith)

/-- From a point at an angle between `π / 2` and `γ − π / 2` in the gap of a dart whose head has
the drawing on its left, at a distance from `ε` to `r / 4`, a connected unbounded set leads to
infinity: radially to the circle of radius `r / 4`, along it to the direction `1`, and along the
horizontal ray. It misses the drawing, and also the contour when the distance exceeds `ε`. -/
theorem IsContourScale.exists_path_out (k : ZMod T.len)
    (hext : ∀ x ∈ D.image, x.re ≤ (D.pos (T.dart k).2).re) {θ₁ : ℝ} (hθ₁ : π / 2 ≤ θ₁)
    (hθ₁' : θ₁ ≤ D.gapAngle (T.dart k).2 (T.dart k).1 - π / 2)
    (he1 : D.udir (T.dart k).2 (T.dart k).1 * exp (θ₁ * I) = 1) {s θ : ℝ} (hs1 : ε ≤ s)
    (hs2 : s ≤ r / 4) (hθ1 : π / 2 ≤ θ) (hθ2 : θ ≤ D.gapAngle (T.dart k).2 (T.dart k).1 - π / 2) :
    ∃ P : Set ℂ, IsConnected P ∧ ¬ Bornology.IsBounded P ∧
      D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (s * exp (θ * I)) ∈ P ∧
      Disjoint P D.image ∧ (ε < s → Disjoint P (D.contour T ε)) := by
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  have hε := hs.eps_pos
  have hr := hs.pos
  have hεr := hs.eps_lt
  set p := D.pos (T.dart k).2
  set e := D.udir (T.dart k).2 (T.dart k).1
  set γ := D.gapAngle (T.dart k).2 (T.dart k).1
  set R := r / 4 with hR
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRr : R < r / 2 := by rw [hR]; linarith
  set radial := (fun s' : ℝ => p + e * (s' * exp (θ * I))) '' Icc s R
  set circ := (fun θ' : ℝ => p + e * (R * exp (θ' * I))) '' uIcc θ θ₁
  set ray := (fun t : ℝ => p + t) '' Ici R
  have hRe : p + e * (R * exp (θ₁ * I)) = p + R := by
    rw [mul_left_comm, he1, mul_one]
  have hθ' : ∀ θ' ∈ uIcc θ θ₁, π / 2 ≤ θ' ∧ θ' ≤ γ - π / 2 := by
    intro θ' h
    rcases mem_uIcc.1 h with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hconn : IsConnected (radial ∪ circ ∪ ray) := by
    refine IsConnected.union ⟨p + R, Or.inr ⟨θ₁, right_mem_uIcc, hRe⟩, ⟨R, mem_Ici.2 le_rfl, rfl⟩⟩
      (IsConnected.union ⟨p + e * (R * exp (θ * I)), ⟨R, ⟨hs2, le_rfl⟩, rfl⟩,
        ⟨θ, left_mem_uIcc, rfl⟩⟩ ((isConnected_Icc hs2).image _ (by fun_prop))
        (⟨⟨_, ⟨θ, left_mem_uIcc, rfl⟩⟩, isPreconnected_uIcc.image _ (by fun_prop)⟩))
      (isConnected_Ici.image _ (by fun_prop))
  refine ⟨radial ∪ circ ∪ ray, hconn, fun hb => not_isBounded_ray p R (hb.subset
    subset_union_right), Or.inl (Or.inl ⟨s, ⟨le_rfl, hs2⟩, rfl⟩), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z ((⟨s', ⟨h1, h2⟩, rfl⟩ | ⟨θ', h, rfl⟩) | ⟨t, ht, rfl⟩) hz
    · exact Set.disjoint_left.1 (hs.disjoint_gap hadj) (D.mem_gap hadj (by linarith)
        (by linarith) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hz
    · exact Set.disjoint_left.1 (hs.disjoint_gap hadj) (D.mem_gap hadj (by linarith)
        (by linarith) (by linarith [Real.pi_pos, (hθ' θ' h).1])
        (by linarith [Real.pi_pos, (hθ' θ' h).2])) hz
    · have := hext _ hz
      simp only [mem_Ici] at ht
      simp only [add_re, ofReal_re] at this
      linarith
  · intro hsε
    rw [Set.disjoint_left]
    rintro z ((⟨s', ⟨h1, h2⟩, rfl⟩ | ⟨θ', h, rfl⟩) | ⟨t, ht, rfl⟩) hz
    · exact hs.polar_notMem_contour k (by linarith) (by linarith) (by linarith) hθ1 hθ2 hz
    · exact hs.polar_notMem_contour k (by linarith) (by linarith) (by linarith) (hθ' θ' h).1
        (hθ' θ' h).2 hz
    · obtain ⟨x, hx, hzx⟩ := hs.exists_image_near hz
      have h1 := hext x hx
      have h2 : (p + t - x).re ≤ ε := (re_le_norm _).trans hzx
      simp only [mem_Ici] at ht
      simp only [sub_re, add_re, ofReal_re] at h2
      linarith

omit [Finite V] hs in
/-- The arc of a corner in polar coordinates. -/
theorem cornerArc_polar (v u : V) (φ : ℝ) :
    D.pos v + ε * D.udir v u * (I * exp (φ * I)) =
      D.pos v + D.udir v u * (ε * exp ((φ + π / 2 : ℝ) * I)) := by
  have hI : exp ((π / 2 : ℝ) * I) = I := by
    rw [exp_mul_I_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [ofReal_add, add_mul, exp_add, hI]
  ring

/-- Near the middle of the arc of a corner of more than a half turn, the points are in polar
coordinates at a distance near `ε` and an angle between `π / 2` and `γ − π / 2`. -/
theorem IsContourScale.exists_ball_polar (k : ZMod T.len)
    (hγ : π < D.gapAngle (T.dart k).2 (T.dart k).1) :
    ∃ ρ > 0, ∀ z ∈ ball (D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
        (ε * exp ((D.gapAngle (T.dart k).2 (T.dart k).1 / 2 : ℝ) * I))) ρ,
      ∃ s θ : ℝ, ε / 2 < s ∧ s < r / 4 ∧ π / 2 ≤ θ ∧
        θ ≤ D.gapAngle (T.dart k).2 (T.dart k).1 - π / 2 ∧
        z = D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (s * exp (θ * I)) := by
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  have hε := hs.eps_pos
  have hεr := hs.eps_lt
  set p := D.pos (T.dart k).2
  set e := D.udir (T.dart k).2 (T.dart k).1
  set γ := D.gapAngle (T.dart k).2 (T.dart k).1
  set f := e * exp ((γ / 2 : ℝ) * I) with hf
  have he : e ≠ 0 := D.udir_ne_zero hadj.ne
  have hf0 : f ≠ 0 := mul_ne_zero he (exp_ne_zero _)
  have hfn : ‖f‖ = 1 := by
    rw [hf, norm_mul, D.norm_udir hadj.ne, norm_exp_ofReal_mul_I, one_mul]
  set w : ℂ → ℂ := fun z => (z - p) / f with hw
  set m := p + e * (ε * exp ((γ / 2 : ℝ) * I))
  have hwm : w m = ε := by
    simp only [hw, m, add_sub_cancel_left, hf]
    field_simp
  have hwc : Continuous w := by fun_prop
  have harg : ContinuousAt (fun z => arg (w z)) m := by
    refine ContinuousAt.comp (g := arg) ?_ hwc.continuousAt
    rw [hwm]
    exact continuousAt_arg (ofReal_mem_slitPlane.2 hε)
  have hnorm : ContinuousAt (fun z => ‖w z‖) m := hwc.norm.continuousAt
  set c := γ / 2 - π / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set ρ₀ := min (ε / 2) (r / 4 - ε) with hρ₀def
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (by linarith)
  have hρ₁ : ρ₀ ≤ ε / 2 := min_le_left _ _
  have hρ₂ : ρ₀ ≤ r / 4 - ε := min_le_right _ _
  have h1 : ∀ᶠ z in 𝓝 m, |arg (w z)| < c := by
    have := harg.tendsto
    rw [hwm, arg_ofReal_of_nonneg hε.le] at this
    filter_upwards [this.eventually (Metric.ball_mem_nhds 0 hc)] with z hz
    rwa [Real.dist_eq, sub_zero] at hz
  have h2 : ∀ᶠ z in 𝓝 m, |‖w z‖ - ε| < ρ₀ := by
    have := hnorm.tendsto
    rw [hwm, norm_real, Real.norm_of_nonneg hε.le] at this
    filter_upwards [this.eventually (Metric.ball_mem_nhds ε hρ₀)] with z hz
    rwa [Real.dist_eq] at hz
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  obtain ⟨ha, hn⟩ := hball hz
  rw [abs_lt] at ha hn
  refine ⟨‖w z‖, γ / 2 + arg (w z), by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hz' : z = p + f * w z := by
    simp only [hw]
    field_simp
    ring
  calc z = p + f * w z := hz'
    _ = p + f * (‖w z‖ * exp (arg (w z) * I)) := by rw [norm_mul_exp_arg_mul_I]
    _ = _ := by
      rw [hf]
      push_cast
      rw [add_mul, exp_add]
      ring

/-- The drawing lies inside the contour. -/
theorem IsContourScale.image_subset_inside [Nontrivial V] (hG : G.IsCactus) :
    D.image ⊆ (D.contour T ε).inside := by
  obtain ⟨k, hγ, ⟨θ₁, hθ₁, hθ₁', he1⟩, hext⟩ := exists_extreme_dart hG T
  have hJ := hs.isSimpleClosedCurve (T := T)
  have hε := hs.eps_pos
  have hεr := hs.eps_lt
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  have hγ2 := D.gapAngle_le (T.dart k).2 (T.dart k).1
  set p := D.pos (T.dart k).2
  set e := D.udir (T.dart k).2 (T.dart k).1
  set γ := D.gapAngle (T.dart k).2 (T.dart k).1
  -- The middle of the arc is a point of the contour.
  have harc : ∀ θ, π / 2 ≤ θ → θ ≤ γ - π / 2 → p + e * (ε * exp (θ * I)) ∈ D.contour T ε := by
    intro θ h1 h2
    rw [contour_eq_iUnion, mem_iUnion]
    refine ⟨k, Or.inr ⟨θ - π / 2, ⟨by linarith, by linarith⟩, ?_⟩⟩
    simp only
    rw [cornerArc_polar]
    congr 4
    push_cast
    ring
  have hm := harc (γ / 2) (by linarith) (by linarith)
  obtain ⟨ρ, hρ, hball⟩ := hs.exists_ball_polar k hγ
  have hfr : p + e * (ε * exp ((γ / 2 : ℝ) * I)) ∈ closure (D.contour T ε).inside := by
    rw [← frontier_inside_of_isSimpleClosedCurve hJ] at hm
    exact frontier_subset_closure hm
  obtain ⟨z, hzin, hzd⟩ := Metric.mem_closure_iff.1 hfr ρ hρ
  obtain ⟨s, θ, hs1, hs2, hθ1, hθ2, rfl⟩ := hball z (by rw [mem_ball, dist_comm]; exact hzd)
  have hpin : p ∈ (D.contour T ε).inside := by
    rcases lt_trichotomy s ε with hsε | hsε | hsε
    · -- Just before the arc: the segment to the vertex misses the contour.
      have hdisj : Disjoint (segment ℝ p (p + e * (s * exp (θ * I)))) (D.contour T ε) := by
        rw [Set.disjoint_left]
        intro y hy hyc
        rw [segment_eq_image'] at hy
        obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hy
        have hpt : p + l • (p + e * (s * exp (θ * I)) - p) =
            p + e * (((l * s : ℝ) : ℂ) * exp (θ * I)) := by
          rw [add_sub_cancel_left, real_smul]
          push_cast
          ring
        dsimp only at hyc
        rw [hpt] at hyc
        rcases hl0.eq_or_lt with rfl | hl0
        · simp only [zero_mul, ofReal_zero, mul_zero, add_zero] at hyc
          exact Set.disjoint_left.1 hs.disjoint_image hyc (D.pos_mem_image _)
        · exact hs.polar_notMem_contour k (by nlinarith) (by nlinarith) (by nlinarith) hθ1 hθ2 hyc
      exact (convex_segment _ _).isPreconnected.subset_inside hdisj (right_mem_segment ℝ _ _)
        hzin (left_mem_segment ℝ _ _)
    · rw [hsε] at hzin
      exact absurd (harc θ hθ1 hθ2) (Set.disjoint_left.1 (D.contour T ε).disjoint_inside.symm hzin)
    · -- Just beyond the arc: the point is outside the contour.
      exfalso
      obtain ⟨P, hP, hPb, hzP, -, hPM⟩ := hs.exists_path_out k hext hθ₁ hθ₁' he1 hsε.le hs2.le
        hθ1 hθ2
      have hout : p + e * (s * exp (θ * I)) ∈ (D.contour T ε).outside := by
        refine ⟨hzin.1, fun hb => hPb (hb.subset ?_)⟩
        exact hP.isPreconnected.subset_connectedComponentIn hzP
          (fun y hy hyM => Set.disjoint_left.1 (hPM hsε) hy hyM)
      exact Set.disjoint_left.1 (D.contour T ε).disjoint_inside_outside hzin hout
  exact (D.isConnected_image hG.connected).isPreconnected.subset_inside hs.disjoint_image.symm
    (D.pos_mem_image _) hpin

/-- The contour is connected. -/
theorem IsContourScale.isConnected_contour : IsConnected (D.contour T ε) := by
  obtain ⟨p, q, A, B, hA, hB, -, hU⟩ := hs.isSimpleClosedCurve (T := T)
  rw [← hU]
  exact IsConnected.union ⟨p, hA.left_mem, hB.left_mem⟩ hA.isConnected hB.isConnected

/-- The contour lies outside every cycle. -/
theorem IsContourScale.contour_subset_outside [Nontrivial V] (hG : G.IsCactus) {w : V}
    (c : G.Walk w w) : D.contour T ε ⊆ D.outside c := by
  obtain ⟨k, hγ, ⟨θ₁, hθ₁, hθ₁', he1⟩, hext⟩ := exists_extreme_dart hG T
  have hε := hs.eps_pos
  have hεr := hs.eps_lt
  have hγ2 := D.gapAngle_le (T.dart k).2 (T.dart k).1
  obtain ⟨P, hP, hPb, hmP, hPi, -⟩ := hs.exists_path_out k hext hθ₁ hθ₁' he1 (s := ε)
    (θ := D.gapAngle (T.dart k).2 (T.dart k).1 / 2) le_rfl hεr.le (by linarith) (by linarith)
  have hdisj : Disjoint P (D.polygon c) := hPi.mono_right (D.polygon_subset_image c)
  have hmout : D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
      (ε * exp ((D.gapAngle (T.dart k).2 (T.dart k).1 / 2 : ℝ) * I)) ∈ D.outside c := by
    refine ⟨Set.disjoint_left.1 hdisj hmP, fun hb => hPb (hb.subset ?_)⟩
    exact hP.isPreconnected.subset_connectedComponentIn hmP
      (fun y hy hyc => Set.disjoint_left.1 hdisj hy hyc)
  have hm : D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
      (ε * exp ((D.gapAngle (T.dart k).2 (T.dart k).1 / 2 : ℝ) * I)) ∈ D.contour T ε := by
    rw [contour_eq_iUnion, mem_iUnion]
    refine ⟨k, Or.inr ⟨D.gapAngle (T.dart k).2 (T.dart k).1 / 2 - π / 2,
      ⟨by linarith, by linarith⟩, ?_⟩⟩
    simp only
    rw [cornerArc_polar]
    congr 4
    push_cast
    ring
  exact hs.isConnected_contour.isPreconnected.subset_outside
    (hs.disjoint_image.mono_right (D.polygon_subset_image c)) hm hmout

/-- The inside of every cycle lies inside the contour. -/
theorem IsContourScale.inside_subset_inside [Nontrivial V] (hG : G.IsCactus) {w : V}
    {c : G.Walk w w} (hc : c.IsCycle) : D.inside c ⊆ (D.contour T ε).inside := by
  have hout := hs.contour_subset_outside (T := T) hG c
  have hK : IsPreconnected (closure (D.inside c)) :=
    (D.isConnected_inside hc).isPreconnected.closure
  have hcl : closure (D.inside c) = D.inside c ∪ D.polygon c := by
    rw [closure_eq_self_union_frontier, D.frontier_inside hc]
  have hdisj : Disjoint (closure (D.inside c)) (D.contour T ε) := by
    rw [hcl, Set.disjoint_union_left]
    exact ⟨(D.disjoint_inside_outside c).mono_right hout,
      (D.disjoint_polygon_outside c).mono_right hout⟩
  have hw : D.pos w ∈ D.polygon c := (D.pos_mem_polygon_iff hc.not_nil).2 c.start_mem_support
  have hwin := hs.image_subset_inside (T := T) hG (D.polygon_subset_image c hw)
  exact subset_closure.trans
    (hK.subset_inside hdisj (hcl ▸ Or.inr hw) hwin)

end SimpleGraph.PlaneDrawing
