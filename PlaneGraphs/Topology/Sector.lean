module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Convex.Segment

/-! # Counterclockwise angles and open sectors of a disk

* `Complex.ccwAngle a b`: the counterclockwise angle from the direction of `a` to the direction of
  `b`, in `[0, 2π)`; `Complex.ccwAngle_eq_iff` characterizes it by `arg b - arg a` modulo `2π`, and
  `Complex.eq_mul_exp_ccwAngle` writes `b` as a positive multiple of `a` turned by it.
* `Complex.ray p a`: the closed ray from `p` in the direction of `a`.
* `Complex.sector p r a b`: the open sector of the disk of radius `r` at `p` swept counterclockwise
  from the direction of `a` to the direction of `b`.
* `Complex.sector_eq_image`: a sector in polar coordinates.
* `Complex.isOpen_sector`, `Complex.isConnected_sector`: a sector is open and connected.
* `Complex.ball_diff_ray_union_ray`: two rays in different directions cut the disk into the two
  sectors between them.
-/

@[expose] public noncomputable section

open Set Metric Real

namespace Complex

/-- The counterclockwise angle from the direction of `a` to the direction of `b`, in `[0, 2π)`. -/
def ccwAngle (a b : ℂ) : ℝ := toIcoMod two_pi_pos 0 (arg (b / a))

variable {a b c p : ℂ} {r s θ : ℝ}

/-- Two reals in `[0, 2π)` equal modulo `2π` are equal. -/
theorem eq_of_mem_Ico_of_coe_eq {x y : ℝ} (hx : x ∈ Ico 0 (2 * π)) (hy : y ∈ Ico 0 (2 * π))
    (h : (x : Real.Angle) = y) : x = y := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hx' := (toIcoMod_eq_self two_pi_pos (a := 0) (b := x)).2 (by rwa [zero_add])
  have hy' := (toIcoMod_eq_self two_pi_pos (a := 0) (b := y)).2 (by rwa [zero_add])
  rw [← hx', ← hy', toIcoMod_eq_toIcoMod]
  exact ⟨-k, by rw [zsmul_eq_mul]; push_cast; linarith⟩

theorem ccwAngle_mem_Ico (a b : ℂ) : ccwAngle a b ∈ Ico 0 (2 * π) := by
  have h := toIcoMod_mem_Ico two_pi_pos 0 (arg (b / a))
  rwa [zero_add] at h

theorem ccwAngle_nonneg (a b : ℂ) : 0 ≤ ccwAngle a b := (ccwAngle_mem_Ico a b).1

theorem ccwAngle_lt_two_pi (a b : ℂ) : ccwAngle a b < 2 * π := (ccwAngle_mem_Ico a b).2

theorem coe_ccwAngle (ha : a ≠ 0) (hb : b ≠ 0) :
    (ccwAngle a b : Real.Angle) = arg b - arg a := by
  rw [ccwAngle, Real.Angle.coe_toIcoMod, arg_div_coe_angle hb ha]

/-- The counterclockwise angle from `a` to `b` is the angle in `[0, 2π)` equal to `arg b - arg a`
modulo `2π`. -/
theorem ccwAngle_eq_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    ccwAngle a b = θ ↔ θ ∈ Ico 0 (2 * π) ∧ (θ : Real.Angle) = arg b - arg a := by
  refine ⟨fun h => h ▸ ⟨ccwAngle_mem_Ico a b, coe_ccwAngle ha hb⟩, fun h =>
    eq_of_mem_Ico_of_coe_eq (ccwAngle_mem_Ico a b) h.1 ((coe_ccwAngle ha hb).trans h.2.symm)⟩

/-- `exp (θ * I)` depends only on `θ` modulo `2π`. -/
theorem exp_toIcoMod_mul_I (θ : ℝ) : exp (↑(toIcoMod two_pi_pos 0 θ) * I) = exp (↑θ * I) := by
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  push_cast
  exact exp_mul_I_periodic.sub_int_mul_eq _

/-- The counterclockwise angle from `a` to `t a exp (θ I)`, for `t > 0`, is `θ` modulo `2π`. -/
theorem ccwAngle_mul_exp (ha : a ≠ 0) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ccwAngle a (t * a * exp (θ * I)) = toIcoMod two_pi_pos 0 θ := by
  have h : (t : ℂ) * a * exp (θ * I) / a = t * exp (θ * I) := by
    rw [mul_right_comm, mul_div_assoc, div_self ha, mul_one]
  rw [ccwAngle, h, arg_ofReal_mul ht, arg_exp_mul_I, toIcoMod_toIocMod]

/-- Every `b` is `‖b‖ / ‖a‖` times `a` turned by the counterclockwise angle from `a` to `b`. -/
theorem eq_mul_exp_ccwAngle (ha : a ≠ 0) (b : ℂ) :
    b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * a * exp (ccwAngle a b * I) := by
  rw [ccwAngle, exp_toIcoMod_mul_I]
  have h := norm_mul_exp_arg_mul_I (b / a)
  rw [norm_div] at h
  calc b = b / a * a := (div_mul_cancel₀ b ha).symm
    _ = _ := by
      conv_lhs => rw [← h]
      ring

/-- Two nonzero numbers have counterclockwise angle `0` exactly when they have the same
direction. -/
theorem ccwAngle_eq_zero_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    ccwAngle a b = 0 ↔ ∃ t : ℝ, 0 < t ∧ b = t * a := by
  constructor
  · intro h
    refine ⟨‖b‖ / ‖a‖, div_pos (norm_pos_iff.2 hb) (norm_pos_iff.2 ha), ?_⟩
    have := eq_mul_exp_ccwAngle ha b
    rwa [h, ofReal_zero, zero_mul, exp_zero, mul_one] at this
  · rintro ⟨t, ht, rfl⟩
    have := ccwAngle_mul_exp ha ht 0
    rwa [ofReal_zero, zero_mul, exp_zero, mul_one, toIcoMod_apply_left] at this

theorem ccwAngle_self (ha : a ≠ 0) : ccwAngle a a = 0 :=
  (ccwAngle_eq_zero_iff ha ha).2 ⟨1, one_pos, by rw [ofReal_one, one_mul]⟩

theorem ccwAngle_mul_ofReal_left {t : ℝ} (ht : 0 < t) : ccwAngle (t * a) b = ccwAngle a b := by
  rw [ccwAngle, ccwAngle, show b / (↑t * a) = b / a / ↑t by rw [div_div, mul_comm],
    arg_div_ofReal _ ht]

theorem ccwAngle_mul_ofReal_right {t : ℝ} (ht : 0 < t) : ccwAngle a (t * b) = ccwAngle a b := by
  rw [ccwAngle, ccwAngle, mul_div_assoc, arg_ofReal_mul ht]

/-- Counterclockwise angles add up modulo `2π`. -/
theorem ccwAngle_add (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ccwAngle a c = toIcoMod two_pi_pos 0 (ccwAngle a b + ccwAngle b c) := by
  refine (ccwAngle_eq_iff ha hc).2
    ⟨by simpa only [zero_add] using toIcoMod_mem_Ico two_pi_pos 0 _, ?_⟩
  rw [Real.Angle.coe_toIcoMod, Real.Angle.coe_add, coe_ccwAngle ha hb, coe_ccwAngle hb hc]
  abel

/-- The counterclockwise angle from `b` to `a` in terms of the angle from `a` to `b`. -/
theorem ccwAngle_sub (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ccwAngle b c = toIcoMod two_pi_pos 0 (ccwAngle a c - ccwAngle a b) := by
  refine (ccwAngle_eq_iff hb hc).2
    ⟨by simpa only [zero_add] using toIcoMod_mem_Ico two_pi_pos 0 _, ?_⟩
  rw [Real.Angle.coe_toIcoMod, Real.Angle.coe_sub, coe_ccwAngle ha hb, coe_ccwAngle ha hc]
  abel

theorem ccwAngle_swap (ha : a ≠ 0) (hb : b ≠ 0) (h : ccwAngle a b ≠ 0) :
    ccwAngle b a = 2 * π - ccwAngle a b := by
  have h0 := ccwAngle_nonneg a b
  have h1 := ccwAngle_lt_two_pi a b
  refine (ccwAngle_eq_iff hb ha).2 ⟨⟨by linarith, by
    have := lt_of_le_of_ne h0 (Ne.symm h); linarith⟩, ?_⟩
  rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, coe_ccwAngle ha hb]
  abel

/-- The angle `θ - α` reduced to `[0, 2π)`, for `θ` and `α` in `[0, 2π)`. -/
theorem toIcoMod_sub_of_mem_Ico {x y : ℝ} (hx : x ∈ Ico 0 (2 * π)) (hy : y ∈ Ico 0 (2 * π)) :
    toIcoMod two_pi_pos 0 (x - y) = if y ≤ x then x - y else x - y + 2 * π := by
  split_ifs with h
  · exact (toIcoMod_eq_self two_pi_pos).2 ⟨by linarith, by linarith [hx.2, hy.1]⟩
  · rw [← toIcoMod_add_right]
    exact (toIcoMod_eq_self two_pi_pos).2 ⟨by linarith [hx.1, hy.2], by linarith⟩

/-- The closed ray from `p` in the direction of `a`. -/
def ray (p a : ℂ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = p + t * a}

theorem center_mem_ray (p a : ℂ) : p ∈ ray p a := ⟨0, le_rfl, by rw [ofReal_zero, zero_mul,
  add_zero]⟩

/-- A point other than `p` lies on the ray from `p` in the direction of `a` exactly when its
direction from `p` has counterclockwise angle `0` with `a`. -/
theorem mem_ray_iff (ha : a ≠ 0) {z : ℂ} (hz : z ≠ p) : z ∈ ray p a ↔ ccwAngle a (z - p) = 0 := by
  rw [ccwAngle_eq_zero_iff ha (sub_ne_zero.2 hz)]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, lt_of_le_of_ne ht ?_, by ring⟩
    rintro rfl
    exact hz (by rw [ofReal_zero, zero_mul, add_zero])
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht.le, by rw [← h]; ring⟩

/-- A segment from `p` lies on the ray from `p` towards its other end. -/
theorem segment_subset_ray (p q : ℂ) : segment ℝ p q ⊆ ray p (q - p) := by
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ht.1, by simp only [real_smul]⟩

/-- The open sector of the disk of radius `r` at `p` swept counterclockwise from the direction of
`a` to the direction of `b`. When `a` and `b` have the same direction, it is the punctured disk
without the ray of `a`. -/
def sector (p : ℂ) (r : ℝ) (a b : ℂ) : Set ℂ :=
  {z | dist z p < r ∧ z ≠ p ∧ 0 < ccwAngle a (z - p) ∧
    (ccwAngle a (z - p) < ccwAngle a b ∨ ccwAngle a b = 0)}

theorem sector_subset_ball : sector p r a b ⊆ ball p r := fun _ h => h.1

theorem center_notMem_sector : p ∉ sector p r a b := fun h => h.2.1 rfl

theorem sector_mono (h : r ≤ s) : sector p r a b ⊆ sector p s a b :=
  fun _ hz => ⟨hz.1.trans_le h, hz.2⟩

theorem disjoint_ray_sector (ha : a ≠ 0) : Disjoint (ray p a) (sector p r a b) := by
  rw [disjoint_left]
  intro z hz hz'
  exact hz'.2.2.1.ne' ((mem_ray_iff ha hz'.2.1).1 hz)

theorem norm_polar (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖((ρ / ‖a‖ : ℝ) : ℂ) * a * exp (θ * I)‖ = ρ := by
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg a)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 ha)]

/-- A point of the sector of the disk of radius `r` at `p` from `a` to `b`, in polar
coordinates. -/
theorem polar_mem_sector (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hθ : 0 < θ)
    (hθ' : θ < 2 * π) (hθb : θ < ccwAngle a b ∨ ccwAngle a b = 0) :
    p + ((ρ / ‖a‖ : ℝ) : ℂ) * a * exp (θ * I) ∈ sector p r a b := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hρa : 0 < ρ / ‖a‖ := div_pos hρ hna
  have hang : ccwAngle a (p + ((ρ / ‖a‖ : ℝ) : ℂ) * a * exp (θ * I) - p) = θ := by
    rw [add_sub_cancel_left, ccwAngle_mul_exp ha hρa,
      (toIcoMod_eq_self two_pi_pos).2 ⟨hθ.le, by rwa [zero_add]⟩]
  have hnorm := norm_polar (θ := θ) ha hρ.le
  refine ⟨?_, ?_, by rw [hang]; exact hθ, by rw [hang]; exact hθb⟩
  · rw [dist_eq, add_sub_cancel_left, hnorm]
    exact hρr
  · intro h
    have h' : ((ρ / ‖a‖ : ℝ) : ℂ) * a * exp (θ * I) = 0 := by
      rw [← add_sub_cancel_left p (((ρ / ‖a‖ : ℝ) : ℂ) * a * exp (θ * I)), h, sub_self]
    rw [← norm_eq_zero, hnorm] at h'
    exact hρ.ne' h'

/-- The sector in polar coordinates: the image of a product of two open intervals. -/
theorem sector_eq_image (ha : a ≠ 0) :
    sector p r a b = (fun q : ℝ × ℝ => p + ((q.1 / ‖a‖ : ℝ) : ℂ) * a * exp (q.2 * I)) ''
      (Ioo 0 r ×ˢ Ioo 0 (if ccwAngle a b = 0 then 2 * π else ccwAngle a b)) := by
  ext z
  constructor
  · intro hz
    refine ⟨(dist z p, ccwAngle a (z - p)), ⟨⟨dist_pos.2 hz.2.1, hz.1⟩, hz.2.2.1, ?_⟩, ?_⟩
    · split_ifs with h
      · exact ccwAngle_lt_two_pi _ _
      · exact hz.2.2.2.resolve_right h
    · simp only
      rw [dist_eq, ← eq_mul_exp_ccwAngle ha, add_sub_cancel]
  · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ, hρr⟩, hθ, hθb⟩, rfl⟩
    split_ifs at hθb with h
    · exact polar_mem_sector ha hρ hρr hθ hθb (Or.inr h)
    · exact polar_mem_sector ha hρ hρr hθ (hθb.trans (ccwAngle_lt_two_pi a b)) (Or.inl hθb)

theorem isConnected_sector (ha : a ≠ 0) (hr : 0 < r) : IsConnected (sector p r a b) := by
  rw [sector_eq_image ha]
  have hΘ : 0 < if ccwAngle a b = 0 then 2 * π else ccwAngle a b := by
    split_ifs with h
    · exact two_pi_pos
    · exact lt_of_le_of_ne (ccwAngle_nonneg a b) (Ne.symm h)
  exact ((isConnected_Ioo hr).prod (isConnected_Ioo hΘ)).image _ (by fun_prop)

theorem center_mem_closure_sector (ha : a ≠ 0) (hr : 0 < r) : p ∈ closure (sector p r a b) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hρ : 0 < min (ε / 2) (r / 2) := lt_min (half_pos hε) (half_pos hr)
  have hρr : min (ε / 2) (r / 2) < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  obtain ⟨θ, hθ, hθ', hθb⟩ :
      ∃ θ : ℝ, 0 < θ ∧ θ < 2 * π ∧ (θ < ccwAngle a b ∨ ccwAngle a b = 0) := by
    by_cases h : ccwAngle a b = 0
    · exact ⟨π, pi_pos, by linarith [pi_pos], Or.inr h⟩
    · have h0 := lt_of_le_of_ne (ccwAngle_nonneg a b) (Ne.symm h)
      exact ⟨ccwAngle a b / 2, half_pos h0, by linarith [ccwAngle_lt_two_pi a b],
        Or.inl (half_lt_self h0)⟩
  refine ⟨_, polar_mem_sector ha hρ hρr hθ hθ' hθb, ?_⟩
  rw [dist_comm, dist_eq, add_sub_cancel_left, norm_polar ha hρ.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- Off the ray of `a`, the counterclockwise angle from `a` is a continuous function of the
argument of a point of the slit plane. -/
theorem ccwAngle_eq_arg_neg_add_pi (ha : a ≠ 0) {w : ℂ} (hw : -(w / a) ∈ slitPlane) :
    ccwAngle a w = arg (-(w / a)) + π := by
  have harg := mem_slitPlane_iff_arg.1 hw
  have h1 : -π < arg (-(w / a)) := neg_pi_lt_arg _
  have h2 : arg (-(w / a)) < π := lt_of_le_of_ne (arg_le_pi _) harg.1
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact harg.2 (by rw [zero_div, neg_zero])
  have h := norm_mul_exp_arg_mul_I (-(w / a))
  rw [norm_neg, norm_div] at h
  set A := arg (-(w / a))
  have hrep : w = ((‖w‖ / ‖a‖ : ℝ) : ℂ) * a * exp (↑(A + π) * I) := by
    calc w = -(-(w / a)) * a := by field_simp
      _ = _ := by
        rw [← h]
        push_cast
        rw [add_mul, exp_add, exp_pi_mul_I]
        ring
  calc ccwAngle a w = ccwAngle a (((‖w‖ / ‖a‖ : ℝ) : ℂ) * a * exp (↑(A + π) * I)) :=
        congrArg (ccwAngle a) hrep
    _ = A + π := by
      rw [ccwAngle_mul_exp ha (div_pos (norm_pos_iff.2 hw0) (norm_pos_iff.2 ha)),
        (toIcoMod_eq_self two_pi_pos).2 ⟨by linarith, by linarith⟩]

/-- A point lies in the slit plane turned to the ray of `a` exactly when it is nonzero with a
positive counterclockwise angle from `a`. -/
theorem neg_div_mem_slitPlane_iff (ha : a ≠ 0) {w : ℂ} :
    -(w / a) ∈ slitPlane ↔ w ≠ 0 ∧ 0 < ccwAngle a w := by
  constructor
  · intro hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact zero_notMem_slitPlane (by rwa [zero_div, neg_zero] at hw)
    refine ⟨hw0, ?_⟩
    rw [ccwAngle_eq_arg_neg_add_pi ha hw]
    linarith [neg_pi_lt_arg (-(w / a))]
  · rintro ⟨hw0, hpos⟩
    by_contra hw
    rw [mem_slitPlane_iff, not_or, not_lt, not_not, neg_re, neg_im, neg_nonpos, neg_eq_zero] at hw
    have hx : w / a = ((w / a).re : ℂ) := ext rfl (by rw [ofReal_im, hw.2])
    have hre : 0 < (w / a).re := lt_of_le_of_ne hw.1 fun h => by
      rw [← h, ofReal_zero, div_eq_zero_iff] at hx
      exact hx.elim hw0 ha
    refine hpos.ne' ((ccwAngle_eq_zero_iff ha hw0).2 ⟨_, hre, ?_⟩)
    rw [← hx, div_mul_cancel₀ _ ha]

theorem isOpen_sector (ha : a ≠ 0) : IsOpen (sector p r a b) := by
  set g : ℂ → ℂ := fun z => -((z - p) / a) with hg
  have hgc : Continuous g := by fun_prop
  have hO : IsOpen (g ⁻¹' slitPlane) := isOpen_slitPlane.preimage hgc
  have hcont : ContinuousOn (fun z => arg (g z) + π) (g ⁻¹' slitPlane) :=
    (continuousOn_arg.comp hgc.continuousOn (mapsTo_preimage _ _)).add continuousOn_const
  have hsec : sector p r a b = ball p r ∩ (g ⁻¹' slitPlane ∩ (fun z => arg (g z) + π) ⁻¹'
      {x | x < ccwAngle a b ∨ ccwAngle a b = 0}) := by
    ext z
    simp only [sector, mem_inter_iff, mem_preimage, mem_ball, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hmem : g z ∈ slitPlane := (neg_div_mem_slitPlane_iff ha).2 ⟨sub_ne_zero.2 h2, h3⟩
      exact ⟨h1, hmem, (ccwAngle_eq_arg_neg_add_pi ha hmem) ▸ h4⟩
    · rintro ⟨h1, hmem, h4⟩
      obtain ⟨h2, h3⟩ := (neg_div_mem_slitPlane_iff ha).1 hmem
      exact ⟨h1, sub_ne_zero.1 h2, h3, (ccwAngle_eq_arg_neg_add_pi ha hmem).symm ▸ h4⟩
  rw [hsec]
  refine isOpen_ball.inter (hcont.isOpen_inter_preimage hO ?_)
  by_cases h : ccwAngle a b = 0
  · simp only [h, or_true, ofPred_true, isOpen_univ]
  · simp only [h, or_false]
    exact isOpen_Iio

/-- The counterclockwise angle from `b` of a point in the sector from `a` to `b` or from `b` to
`a`, when `a` and `b` have different directions. -/
private theorem ccwAngle_of_sector (ha : a ≠ 0) (hb : b ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    ccwAngle b w = if ccwAngle a b ≤ ccwAngle a w then ccwAngle a w - ccwAngle a b
      else ccwAngle a w - ccwAngle a b + 2 * π := by
  rw [ccwAngle_sub ha hb hw, toIcoMod_sub_of_mem_Ico (ccwAngle_mem_Ico _ _) (ccwAngle_mem_Ico _ _)]

/-- Two rays from `p` in different directions cut the disk at `p` into the two sectors between
them. -/
theorem ball_diff_ray_union_ray (ha : a ≠ 0) (hb : b ≠ 0) (hab : ccwAngle a b ≠ 0) :
    ball p r \ (ray p a ∪ ray p b) = sector p r a b ∪ sector p r b a := by
  have hα0 : 0 < ccwAngle a b := lt_of_le_of_ne (ccwAngle_nonneg a b) (Ne.symm hab)
  have hα := ccwAngle_lt_two_pi a b
  have hba := ccwAngle_swap ha hb hab
  have hba0 : ccwAngle b a ≠ 0 := by rw [hba]; linarith
  ext z
  by_cases hz : z = p
  · subst hz
    exact iff_of_false (fun h => h.2 (Or.inl (center_mem_ray _ _)))
      (fun h => h.elim center_notMem_sector center_notMem_sector)
  have hθ := ccwAngle_mem_Ico a (z - p)
  have hb' := ccwAngle_of_sector ha hb (sub_ne_zero.2 hz)
  rw [mem_sdiff, mem_union, mem_ray_iff ha hz, mem_ray_iff hb hz, mem_union]
  simp only [sector, mem_ofPred_eq, hab, or_false, hba0, mem_ball]
  rw [hba, hb']
  split_ifs with h
  · constructor
    · rintro ⟨hd, hn⟩
      have hlt : ccwAngle a b < ccwAngle a (z - p) :=
        lt_of_le_of_ne h fun h' => hn (Or.inr (by rw [h', sub_self]))
      exact Or.inr ⟨hd, hz, by linarith, by linarith [hθ.2]⟩
    · rintro (⟨hd, -, -, h2⟩ | ⟨hd, -, h1, -⟩)
      · exact absurd h (not_le.2 h2)
      · refine ⟨hd, ?_⟩
        rintro (h' | h') <;> linarith
  · rw [not_le] at h
    constructor
    · rintro ⟨hd, hn⟩
      exact Or.inl ⟨hd, hz, lt_of_le_of_ne hθ.1 fun h' => hn (Or.inl h'.symm), h⟩
    · rintro (⟨hd, -, h1, -⟩ | ⟨hd, -, -, h2⟩)
      · refine ⟨hd, ?_⟩
        rintro (h' | h') <;> linarith
      · exfalso
        linarith [hθ.1]

theorem disjoint_sector_sector (ha : a ≠ 0) (hb : b ≠ 0) (hab : ccwAngle a b ≠ 0) :
    Disjoint (sector p r a b) (sector p r b a) := by
  rw [disjoint_left]
  rintro z ⟨-, hz, h1, h2⟩ ⟨-, -, h3, h4⟩
  have hb' := ccwAngle_of_sector ha hb (sub_ne_zero.2 hz)
  rw [ccwAngle_swap ha hb hab] at h4
  have h2' := h2.resolve_right hab
  have h4' := h4.resolve_right (by linarith [ccwAngle_lt_two_pi a b])
  rw [ite_eq_right (not_le.2 h2')] at hb'
  linarith

end Complex
