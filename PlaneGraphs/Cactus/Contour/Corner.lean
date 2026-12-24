module

public import PlaneGraphs.Cactus.Contour.Defs

/-! # The corners of the contour: computations in `ℂ`

Near the point of a vertex `v`, the pieces of the contour in the gap after the edge to `u` are
described in the frame of the unit direction `e` of that edge: the end of the offset segment of the
dart `(u, v)` is `pos v + e (t + ε i)` with `t ≥ ε κ`, the arc is `pos v + ε e i e^{iφ}`, and the
start of the offset segment of the next dart is `pos v + e e^{iγ} (t − ε i)` with `t ≥ ε κ`, where
`γ` is the angle of the gap and `κ = cornerCot γ`. These pieces lie in the gap, and two of them meet
only at the corner points.

* `SimpleGraph.PlaneDrawing.udir_nextCCW`: the direction of the next neighbour is that of the
  neighbour turned by the angle of the gap.
* `SimpleGraph.PlaneDrawing.mem_gap`: a point in polar coordinates lies in the gap.
* `SimpleGraph.PlaneDrawing.disjoint_gap`: the gaps at a vertex are pairwise disjoint.
* `SimpleGraph.PlaneDrawing.cornerIn_eq_cornerOut`: the offset lines meet on the bisector when the
  gap is at most a half turn.
* `SimpleGraph.PlaneDrawing.corner_eq_of_head_eq_tail`, `corner_eq_of_arc_eq_tail`: the pieces of a
  corner meet only at its corner points.
-/

@[expose] public section

open Set Metric Complex
open scoped Real

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing) {u u' v w : V}

/-! ### Unit directions -/

theorem norm_dir_pos (h : v ≠ w) : 0 < ‖D.dir v w‖ := norm_pos_iff.2 (D.dir_ne_zero h)

theorem norm_udir (h : v ≠ w) : ‖D.udir v w‖ = 1 := by
  rw [udir, norm_div, norm_real, norm_norm, div_self (D.norm_dir_pos h).ne']

theorem udir_ne_zero (h : v ≠ w) : D.udir v w ≠ 0 := by
  rw [← norm_ne_zero_iff, D.norm_udir h]
  exact one_ne_zero

theorem dir_eq_norm_mul_udir (h : v ≠ w) : D.dir v w = ‖D.dir v w‖ * D.udir v w := by
  rw [udir, mul_div_cancel₀ _ (ofReal_ne_zero.2 (D.norm_dir_pos h).ne')]

theorem pos_eq_add_udir (h : v ≠ w) : D.pos w = D.pos v + ‖D.dir v w‖ * D.udir v w := by
  rw [← D.dir_eq_norm_mul_udir h, dir, add_sub_cancel]

theorem dir_swap (v w : V) : D.dir w v = -D.dir v w := by
  simp only [dir, neg_sub]

theorem norm_dir_swap (v w : V) : ‖D.dir w v‖ = ‖D.dir v w‖ := by
  rw [dir_swap, norm_neg]

theorem udir_swap (v w : V) : D.udir w v = -D.udir v w := by
  rw [udir, udir, dir_swap, norm_neg, neg_div]

/-! ### Corner coordinates -/

theorem cornerCot_nonneg (γ : ℝ) : 0 ≤ cornerCot γ := le_max_left _ _

private theorem cos_half_nonneg {γ : ℝ} (h0 : 0 < γ) (h : γ ≤ π) : 0 ≤ Real.cos (γ / 2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

private theorem sin_half_pos {γ : ℝ} (h0 : 0 < γ) (h : γ < 2 * π) : 0 < Real.sin (γ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private theorem sin_half_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h : γ ≤ 2 * π) : 0 ≤ Real.sin (γ / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

theorem cornerCot_of_le {γ : ℝ} (h0 : 0 < γ) (h : γ ≤ π) :
    cornerCot γ = Real.cos (γ / 2) / Real.sin (γ / 2) :=
  max_eq_right (div_nonneg (cos_half_nonneg h0 h) (sin_half_pos h0 (by linarith)).le)

theorem cornerCot_of_ge {γ : ℝ} (h : π ≤ γ) (h2 : γ ≤ 2 * π) : cornerCot γ = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
    (sin_half_nonneg (by linarith [Real.pi_pos]) h2))

/-- The signed distance of `t + ε i` from the bisector of a gap of angle `γ`: it is never positive
from `t = ε cornerCot γ` on. -/
theorem corner_height_nonpos {γ ε t : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2 * π) (hε : 0 < ε)
    (ht : ε * cornerCot γ ≤ t) : ε * Real.cos (γ / 2) - t * Real.sin (γ / 2) ≤ 0 := by
  rcases le_or_gt γ π with h | h
  · have hs := sin_half_pos h0 (by linarith)
    rw [cornerCot_of_le h0 h] at ht
    have : ε * Real.cos (γ / 2) ≤ t * Real.sin (γ / 2) :=
      (div_le_iff₀ hs).1 (by rwa [mul_div_assoc])
    linarith
  · have hc : Real.cos (γ / 2) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have ht0 : 0 ≤ t := le_trans (mul_nonneg hε.le (cornerCot_nonneg γ)) ht
    nlinarith [sin_half_nonneg h0.le h2]

theorem corner_height_eq_zero {γ ε t : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2 * π) (hε : 0 < ε)
    (ht : ε * cornerCot γ ≤ t) (h : ε * Real.cos (γ / 2) - t * Real.sin (γ / 2) = 0) :
    γ ≤ π ∧ t = ε * cornerCot γ := by
  rcases le_or_gt γ π with hγ | hγ
  · refine ⟨hγ, ?_⟩
    have hs := sin_half_pos h0 (by linarith)
    rw [cornerCot_of_le h0 hγ, ← mul_div_assoc, eq_div_iff hs.ne']
    linarith
  · have hc : Real.cos (γ / 2) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have ht0 : 0 ≤ t := le_trans (mul_nonneg hε.le (cornerCot_nonneg γ)) ht
    nlinarith [sin_half_nonneg h0.le h2]

theorem exp_mul_I_eq (θ : ℝ) : exp (θ * I) = Real.cos θ + Real.sin θ * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

theorem exp_gap_eq (γ : ℝ) :
    exp (γ * I) = (Real.cos (γ / 2) + Real.sin (γ / 2) * I) ^ 2 := by
  rw [← exp_mul_I_eq, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- When the gap is at most a half turn, `κ + i = e^{iγ} (κ − i)`: the end of the offset of the
incoming dart is the start of the offset of the outgoing one. -/
theorem cornerCot_add_I {γ : ℝ} (h0 : 0 < γ) (h : γ ≤ π) :
    (cornerCot γ : ℂ) + I = exp (γ * I) * (cornerCot γ - I) := by
  have hs := sin_half_pos h0 (by linarith)
  have hcs := Real.cos_sq_add_sin_sq (γ / 2)
  rw [cornerCot_of_le h0 h, exp_gap_eq]
  set c := Real.cos (γ / 2)
  set s := Real.sin (γ / 2)
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  push_cast
  field_simp
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  linear_combination ((c : ℂ) * s ^ 2 + s ^ 3 * I) * I_sq + (-(c : ℂ) - s * I) * hcs'

theorem im_corner_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < ((t : ℂ) + ε * I).im := by
  simpa using hε

theorem norm_corner_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < ‖(t : ℂ) + ε * I‖ :=
  norm_pos_iff.2 fun h => (im_corner_pos hε t).ne' (by rw [h, zero_im])

theorem arg_corner_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < arg ((t : ℂ) + ε * I) := by
  refine lt_of_le_of_ne (arg_nonneg_iff.2 (im_corner_pos hε t).le) (Ne.symm fun h => ?_)
  exact (im_corner_pos hε t).ne' (arg_eq_zero_iff.1 h).2

/-- For `t ≥ ε cornerCot γ`, the direction of `t + ε i` lies strictly between `0` and `γ`. -/
theorem arg_corner_lt {γ ε t : ℝ} (h0 : 0 < γ) (hε : 0 < ε)
    (ht : ε * cornerCot γ ≤ t) : arg ((t : ℂ) + ε * I) < γ := by
  have ht0 : 0 ≤ t := le_trans (mul_nonneg hε.le (cornerCot_nonneg γ)) ht
  have hle : arg ((t : ℂ) + ε * I) ≤ π / 2 := arg_le_pi_div_two_iff.2 (Or.inl (by simpa using ht0))
  rcases lt_or_ge (π / 2) γ with hγ | hγ
  · linarith
  -- A gap of at most a quarter turn: compare the tangents.
  have hs := sin_half_pos h0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩ (x := γ / 2)
  have hκ : 0 < cornerCot γ := by
    rw [cornerCot_of_le h0 (by linarith)]
    exact div_pos hc hs
  have ht' : 0 < t := lt_of_lt_of_le (mul_pos hε hκ) ht
  by_contra hlt
  push Not at hlt
  have harg : arg ((t : ℂ) + ε * I) < π / 2 :=
    arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using ht'))
  have h1 : Real.tan (γ / 2) < Real.tan (arg ((t : ℂ) + ε * I)) :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) harg (by linarith)
  rw [tan_arg, Real.tan_eq_sin_div_cos] at h1
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at h1
  rw [cornerCot_of_le h0 (by linarith)] at ht
  rw [div_lt_div_iff₀ hc ht'] at h1
  have : ε * Real.cos (γ / 2) ≤ t * Real.sin (γ / 2) :=
    (div_le_iff₀ hs).1 (by rwa [mul_div_assoc])
  linarith

theorem norm_corner_le {ε t : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) : ‖(t : ℂ) + ε * I‖ ≤ t + ε := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_real, norm_mul, norm_real, norm_I, mul_one, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg hε]

theorem norm_corner_sub (ε t : ℝ) : ‖(t : ℂ) - ε * I‖ = ‖(t : ℂ) + ε * I‖ := by
  rw [← norm_conj]
  congr 1
  simp only [map_sub, map_mul, conj_ofReal, conj_I]
  ring

theorem conj_corner (ε t : ℝ) :
    (t : ℂ) - ε * I = ‖(t : ℂ) + ε * I‖ * exp (-(arg ((t : ℂ) + ε * I)) * I) := by
  have h := congrArg (starRingEnd ℂ) (norm_mul_exp_arg_mul_I ((t : ℂ) + ε * I))
  rw [map_mul, ← exp_conj, conj_ofReal, map_mul, conj_ofReal, conj_I, map_add, conj_ofReal,
    map_mul, conj_ofReal, conj_I] at h
  rw [show (t : ℂ) - ε * I = t + ε * -I by ring, ← h]
  congr 2
  ring

/-! ### Corner analysis -/

/-- The end of the offset segment of the incoming dart and the start of that of the outgoing dart
meet only at the corner point, which exists when the gap is at most a half turn. -/
theorem corner_eq_of_head_eq_tail {γ ε t t' : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2 * π) (hε : 0 < ε)
    (ht : ε * cornerCot γ ≤ t) (ht' : ε * cornerCot γ ≤ t')
    (h : (t : ℂ) + ε * I = exp (γ * I) * (t' - ε * I)) :
    γ ≤ π ∧ t' = ε * cornerCot γ := by
  have hcs := Real.cos_sq_add_sin_sq (γ / 2)
  rw [exp_gap_eq] at h
  set c := Real.cos (γ / 2)
  set s := Real.sin (γ / 2)
  have hre := congrArg re h
  have him := congrArg im h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, sub_re, sub_im, pow_two, zero_sub, mul_neg,
    sub_zero] at hre him
  have key : ε * c - t * s = -(ε * c - t' * s) := by
    linear_combination (-s) * hre + c * him + (s * t' - ε * c) * hcs
  have h1 := corner_height_nonpos h0 h2 hε ht
  have h2' := corner_height_nonpos h0 h2 hε ht'
  exact corner_height_eq_zero h0 h2 hε ht' (by linarith)

/-- The arc of a corner and the start of the offset segment of the outgoing dart meet only at the
foot of that segment. -/
theorem corner_eq_of_arc_eq_tail {γ ε t' φ : ℝ} (hε : 0 < ε) (ht' : ε * cornerCot γ ≤ t')
    (h : ε * (I * exp (φ * I)) = exp (γ * I) * (t' - ε * I)) :
    t' = 0 ∧ cornerCot γ = 0 := by
  have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  simp only [norm_mul, norm_I, norm_exp_ofReal_mul_I, mul_one, one_mul, norm_real,
    Real.norm_of_nonneg hε.le, Complex.sq_norm, normSq_apply, sub_re, ofReal_re, mul_re, I_re,
    mul_zero, ofReal_im, I_im, sub_self, sub_zero, sub_im, mul_im] at hn
  have ht0 : t' = 0 := by nlinarith
  refine ⟨ht0, ?_⟩
  have := mul_nonneg hε.le (cornerCot_nonneg γ)
  rw [ht0] at ht'
  exact (mul_eq_zero.1 (le_antisymm ht' this)).resolve_left hε.ne'

/-- The segment from the vertex to the end of the offset segment of the incoming dart meets the
start of the offset segment of the outgoing dart only at the corner point. -/
theorem corner_eq_of_ray_eq_tail {γ ε s l : ℝ} (h0 : 0 < γ) (h2 : γ ≤ 2 * π) (hε : 0 < ε)
    (hl : 0 ≤ l) (hs : ε * cornerCot γ ≤ s)
    (h : exp (γ * I) * (s - ε * I) = l * ((ε * cornerCot γ : ℝ) + ε * I)) :
    γ ≤ π ∧ s = ε * cornerCot γ := by
  have hcs := Real.cos_sq_add_sin_sq (γ / 2)
  rw [exp_gap_eq] at h
  set c := Real.cos (γ / 2)
  set s₀ := Real.sin (γ / 2)
  have hre := congrArg re h
  have him := congrArg im h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, sub_re, sub_im, pow_two, zero_sub, mul_neg,
    sub_zero] at hre him
  have key : -(ε * c - s * s₀) = l * (ε * c - ε * cornerCot γ * s₀) := by
    linear_combination c * him - s₀ * hre - (s₀ * s - c * ε) * hcs
  have h1 := corner_height_nonpos h0 h2 hε hs
  have h3 := corner_height_nonpos h0 h2 hε le_rfl
  have h4 : l * (ε * c - ε * cornerCot γ * s₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl h3
  exact corner_height_eq_zero h0 h2 hε hs (by linarith)

/-- A point `t + ε i` at distance `ε` from the vertex is the foot `ε i`. -/
theorem eq_zero_of_norm_corner_eq {ε t : ℝ} (h : ‖(t : ℂ) + ε * I‖ = ε) : t = 0 := by
  have hn := congrArg (· ^ 2) h
  simp only [Complex.sq_norm, normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
    I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] at hn
  nlinarith

/-! ### Gaps -/

section Gap

variable [Finite V]

theorem gapAngle_eq (hu : G.Adj v u) : D.gapAngle v u =
    if ccwAngle (D.dir v u) (D.dir v (D.nextCCW v u)) = 0 then 2 * π
    else ccwAngle (D.dir v u) (D.dir v (D.nextCCW v u)) := by
  have ha := D.dir_ne_zero hu.ne
  have hb := D.dir_ne_zero (D.adj_nextCCW hu).ne
  split_ifs with h
  · obtain ⟨t, ht, hbt⟩ := (ccwAngle_eq_zero_iff ha hb).1 h
    rw [gapAngle, hbt, ccwAngle_mul_ofReal_left ht, ccwAngle_self ha, sub_zero]
  · rw [gapAngle, ccwAngle_swap ha hb h]
    ring

theorem gapAngle_pos (v u : V) : 0 < D.gapAngle v u := by
  have := ccwAngle_lt_two_pi (D.dir v (D.nextCCW v u)) (D.dir v u)
  rw [gapAngle]
  linarith

theorem gapAngle_le (v u : V) : D.gapAngle v u ≤ 2 * π := by
  have := ccwAngle_nonneg (D.dir v (D.nextCCW v u)) (D.dir v u)
  rw [gapAngle]
  linarith

/-- The direction of the next neighbour is the direction of the neighbour turned by the angle of
the gap. -/
theorem udir_nextCCW (hu : G.Adj v u) :
    D.udir v (D.nextCCW v u) = D.udir v u * exp (D.gapAngle v u * I) := by
  have ha := D.dir_ne_zero hu.ne
  have hb := D.dir_ne_zero (D.adj_nextCCW hu).ne
  have h1 : exp (D.gapAngle v u * I) =
      exp (ccwAngle (D.dir v u) (D.dir v (D.nextCCW v u)) * I) := by
    rw [D.gapAngle_eq hu]
    split_ifs with h
    · rw [h, ofReal_zero, zero_mul, exp_zero, ← exp_two_pi_mul_I]
      push_cast
      ring_nf
    · rfl
  rw [h1]
  have h2 := eq_mul_exp_ccwAngle ha (D.dir v (D.nextCCW v u))
  have hna : (‖D.dir v u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
  have hnb : (‖D.dir v (D.nextCCW v u)‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
  rw [udir, udir]
  nth_rewrite 1 [h2]
  push_cast
  field_simp

/-- A point in polar coordinates around the point of `v`, at an angle between `0` and the angle of
the gap from the direction of `u`, lies in the gap. -/
theorem mem_gap (hu : G.Adj v u) {r s θ : ℝ} (hs : 0 < s) (hsr : s < r) (hθ : 0 < θ)
    (hθγ : θ < D.gapAngle v u) : D.pos v + D.udir v u * (s * exp (θ * I)) ∈ D.gap v u r := by
  have ha := D.dir_ne_zero hu.ne
  have hb : θ < ccwAngle (D.dir v u) (D.dir v (D.nextCCW v u)) ∨
      ccwAngle (D.dir v u) (D.dir v (D.nextCCW v u)) = 0 := by
    rw [D.gapAngle_eq hu] at hθγ
    split_ifs at hθγ with h0
    exacts [Or.inr h0, Or.inl hθγ]
  have h := polar_mem_diskSector (p := D.pos v) ha hs hsr hθ (hθγ.trans_le (D.gapAngle_le v u)) hb
  have hna : (‖D.dir v u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
  rw [gap]
  convert h using 2
  simp only [udir]
  push_cast
  field_simp

/-- The end of the offset segment of the incoming dart near the vertex lies in the gap. -/
theorem head_mem_gap (hu : G.Adj v u) {r ε t : ℝ} (hε : 0 < ε)
    (ht : ε * cornerCot (D.gapAngle v u) ≤ t) (hr : ‖(t : ℂ) + ε * I‖ < r) :
    D.pos v + D.udir v u * (t + ε * I) ∈ D.gap v u r := by
  have h := D.mem_gap hu (norm_corner_pos hε t) hr (arg_corner_pos hε t)
    (arg_corner_lt (D.gapAngle_pos v u) hε ht)
  rwa [norm_mul_exp_arg_mul_I] at h

/-- The start of the offset segment of the outgoing dart near the vertex lies in the gap. -/
theorem tail_mem_gap (hu : G.Adj v u) {r ε t : ℝ} (hε : 0 < ε)
    (ht : ε * cornerCot (D.gapAngle v u) ≤ t) (hr : ‖(t : ℂ) + ε * I‖ < r) :
    D.pos v + D.udir v u * (exp (D.gapAngle v u * I) * (t - ε * I)) ∈ D.gap v u r := by
  have hlt := arg_corner_lt (D.gapAngle_pos v u) hε ht
  have h := D.mem_gap hu (norm_corner_pos hε t) hr (θ := D.gapAngle v u - arg ((t : ℂ) + ε * I))
    (by linarith) (by linarith [arg_corner_pos hε t])
  convert h using 2
  rw [conj_corner ε t, ofReal_sub, sub_mul, exp_sub, neg_mul, exp_neg]
  field_simp

/-- The arc of the corner lies in the gap. -/
theorem arc_mem_gap (hu : G.Adj v u) {r ε φ : ℝ} (hε : 0 < ε) (hεr : ε < r) (hφ : 0 ≤ φ)
    (hφγ : φ ≤ D.gapAngle v u - π) :
    D.pos v + ε * D.udir v u * (I * exp (φ * I)) ∈ D.gap v u r := by
  have h := D.mem_gap hu hε hεr (θ := φ + π / 2) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  have hI : exp ((π / 2 : ℝ) * I) = I := by
    rw [exp_mul_I_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  convert h using 1
  rw [ofReal_add, add_mul, exp_add, hI]
  ring

/-- The gaps at a vertex are pairwise disjoint. -/
theorem disjoint_gap (hu : G.Adj v u) (hu' : G.Adj v u') (h : u ≠ u') (r : ℝ) :
    Disjoint (D.gap v u r) (D.gap v u' r) := by
  rw [Set.disjoint_left]
  rintro z ⟨-, hzv, hα, hαA⟩ ⟨-, -, hα', hαA'⟩
  have ha := D.dir_ne_zero hu.ne
  have ha' := D.dir_ne_zero hu'.ne
  have hw : z - D.pos v ≠ 0 := sub_ne_zero.2 hzv
  have hA := D.ccwAngle_nextCCW_le (w := u) hu' (Ne.symm h)
  have hA0 : ccwAngle (D.dir v u) (D.dir v (D.nextCCW v u)) ≠ 0 :=
    (D.ccwAngle_dir_pos hu (D.adj_nextCCW hu) (D.nextCCW_ne_self hu' (Ne.symm h)).symm).ne'
  have hαβ := (hαA.resolve_right hA0).trans_le hA
  have h1 := ccwAngle_sub ha ha' hw
  rw [Real.toIcoMod_two_pi_sub_of_mem_Ico (ccwAngle_mem_Ico _ _) (ccwAngle_mem_Ico _ _),
    ite_eq_right (not_le.2 hαβ)] at h1
  have hA' := D.ccwAngle_nextCCW_le (w := u') hu h
  have hA0' : ccwAngle (D.dir v u') (D.dir v (D.nextCCW v u')) ≠ 0 :=
    (D.ccwAngle_dir_pos hu' (D.adj_nextCCW hu') (D.nextCCW_ne_self hu h).symm).ne'
  have hswap := ccwAngle_swap ha ha' (D.ccwAngle_dir_pos hu hu' h).ne'
  have h2 := (hαA'.resolve_right hA0').trans_le hA'
  rw [h1, hswap] at h2
  linarith

/-- When the gap is at most a half turn, the corner point ends the offset segment of the incoming
dart and starts that of the outgoing one. -/
theorem cornerIn_eq_cornerOut (hu : G.Adj v u) (ε : ℝ) (h : D.gapAngle v u ≤ π) :
    D.cornerIn ε v u = D.cornerOut ε v u := by
  rw [cornerIn, cornerOut, D.udir_nextCCW hu, cornerCot_add_I (D.gapAngle_pos v u) h]
  ring

theorem cornerOut_eq (hu : G.Adj v u) (ε : ℝ) :
    D.cornerOut ε v u = D.pos v + D.udir v u *
      (exp (D.gapAngle v u * I) * ((ε * cornerCot (D.gapAngle v u) : ℝ) - ε * I)) := by
  rw [cornerOut, D.udir_nextCCW hu]
  push_cast
  ring

theorem cornerIn_eq (ε : ℝ) (v u : V) :
    D.cornerIn ε v u = D.pos v + D.udir v u * (ε * cornerCot (D.gapAngle v u) + ε * I) := by
  rw [cornerIn]
  ring

end Gap

end SimpleGraph.PlaneDrawing
