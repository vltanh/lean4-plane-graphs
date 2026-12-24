module

public import PlaneGraphs.Drawing.Local
public import Mathlib.Topology.MetricSpace.Thickening

/-! # The rotation at a vertex and the two sides of an edge

In a straight-line plane drawing of a finite graph, iterating the next neighbour counterclockwise
from one neighbour of a vertex reaches every neighbour: the rotation at a vertex is a single cycle.
Near an edge from `v` to `b`, the right side of the edge near `v` is the gap at `v` that ends at the
direction of `b`, and near `b` it is the gap at `b` after the edge to `v`. A segment parallel to the
edge, close to it on its right, joins the two gaps without meeting the drawing, so the two gaps lie
inside a closed set of the drawing together.

* `Complex.diskSector_subset_diskSector`: a sector lies in a wider sector with the same first side.
* `SimpleGraph.PlaneDrawing.gap_subset_diskSector`: the gap after an edge lies in the sector from it
  to any other edge.
* `SimpleGraph.PlaneDrawing.exists_iterate_nextCCW_eq`: the rotation at a vertex is a single cycle.
* `SimpleGraph.PlaneDrawing.exists_segment_gap_gap`: a segment off the drawing joins the gaps on
  the right side of an edge at its two ends.
* `SimpleGraph.PlaneDrawing.gap_subset_inside_iff`: for a part `J` of the drawing, the gaps on the
  right side of an edge at its two ends lie inside `J` together.
-/

@[expose] public noncomputable section

open Set Metric Complex Real

namespace Complex

/-- A sector lies in a wider sector with the same first side. -/
theorem diskSector_subset_diskSector {p a b b' : ℂ} {r : ℝ} (h₀ : 0 < ccwAngle a b)
    (h : ccwAngle a b ≤ ccwAngle a b') : diskSector p r a b ⊆ diskSector p r a b' := by
  rintro z ⟨h₁, h₂, h₃, h₄ | h₄⟩
  · exact ⟨h₁, h₂, h₃, Or.inl (h₄.trans_le h)⟩
  · exact absurd h₄ h₀.ne'

private theorem toIcoMod_two_pi_eq_self {t : ℝ} (h₀ : 0 ≤ t) (h : t < 2 * π) :
    toIcoMod two_pi_pos 0 t = t :=
  (toIcoMod_eq_self two_pi_pos).2 ⟨h₀, by rwa [zero_add]⟩

private theorem toIcoMod_two_pi_eq_sub {t : ℝ} (h₀ : 2 * π ≤ t) (h : t < 4 * π) :
    toIcoMod two_pi_pos 0 t = t - 2 * π := by
  rw [← toIcoMod_sub two_pi_pos 0 t, toIcoMod_two_pi_eq_self (by linarith) (by linarith)]

/-- The counterclockwise angle from `a` to `a * w` is the argument of `w`, taken in `[0, 2π)`. -/
theorem ccwAngle_mul_self_left {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    ccwAngle a (a * w) = toIcoMod two_pi_pos 0 (arg w) := by
  rw [ccwAngle, mul_div_cancel_left₀ w ha]

end Complex

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] (D : G.PlaneDrawing) {u v w x a b : V}

theorem iterate_nextCCW_adj (hw : G.Adj v w) (n : ℕ) : G.Adj v ((D.nextCCW v)^[n] w) := by
  induction n with
  | zero => exact hw
  | succ n ih => rw [Function.iterate_succ_apply']; exact D.adj_nextCCW ih

/-- The gap after the edge to `w` lies in the sector from the direction of `w` to that of any other
neighbour. -/
theorem gap_subset_diskSector (hw : G.Adj v w) (hx : G.Adj v x) (hxw : x ≠ w) (r : ℝ) :
    D.gap v w r ⊆ diskSector (D.pos v) r (D.dir v w) (D.dir v x) :=
  diskSector_subset_diskSector
    (D.ccwAngle_dir_pos hw (D.adj_nextCCW hw) (D.nextCCW_ne_self hx hxw).symm)
    (D.ccwAngle_nextCCW_le hx hxw)

/-- The rotation at a vertex is a single cycle: iterating the next neighbour counterclockwise from
one neighbour reaches every neighbour. The neighbour of greatest angle from `w` that the iteration
reaches before `x` would otherwise be followed by a neighbour between it and `x`. -/
theorem exists_iterate_nextCCW_eq (hw : G.Adj v w) (hx : G.Adj v x) :
    ∃ n : ℕ, (D.nextCCW v)^[n] w = x := by
  by_contra! hne
  have hxw : x ≠ w := fun h => hne 0 h.symm
  set A : V → ℝ := fun y => ccwAngle (D.dir v w) (D.dir v y) with hA
  have hAx : 0 < A x := D.ccwAngle_dir_pos hw hx hxw.symm
  have hAw : A w = 0 := ccwAngle_self (D.dir_ne_zero hw.ne)
  obtain ⟨y, ⟨n, rfl, hyx⟩, hmax⟩ := Set.Finite.exists_maximalFor A
    {y | ∃ n, (D.nextCCW v)^[n] w = y ∧ A y < A x} (Set.toFinite _)
    ⟨w, 0, rfl, by rw [hAw]; exact hAx⟩
  set y := (D.nextCCW v)^[n] w with hy
  have hvy : G.Adj v y := D.iterate_nextCCW_adj hw n
  have hyx' : y ≠ x := hne n
  set z := D.nextCCW v y with hz
  have hvz : G.Adj v z := D.adj_nextCCW hvy
  have hzy : z ≠ y := D.nextCCW_ne_self hx hyx'.symm
  have hzx : z ≠ x := by
    intro h
    apply hne (n + 1)
    rw [Function.iterate_succ_apply', ← hy, ← hz, h]
  have hβ' : 0 < ccwAngle (D.dir v y) (D.dir v z) := D.ccwAngle_dir_pos hvy hvz hzy.symm
  have hle : ccwAngle (D.dir v y) (D.dir v z) ≤ ccwAngle (D.dir v y) (D.dir v x) :=
    D.ccwAngle_nextCCW_le hx hyx'.symm
  have hw0 := D.dir_ne_zero hw.ne
  have hy0 := D.dir_ne_zero hvy.ne
  have hz0 := D.dir_ne_zero hvz.ne
  have hx0 := D.dir_ne_zero hx.ne
  have hαβ := ccwAngle_add hw0 hy0 hx0
  have hαβ' := ccwAngle_add hw0 hy0 hz0
  have hα0 := ccwAngle_nonneg (D.dir v w) (D.dir v y)
  have hβ2 := ccwAngle_lt_two_pi (D.dir v y) (D.dir v x)
  have hγ2 := ccwAngle_lt_two_pi (D.dir v w) (D.dir v x)
  have hyx'' : ccwAngle (D.dir v w) (D.dir v y) < ccwAngle (D.dir v w) (D.dir v x) := hyx
  -- the angles from `w` to `y` and from `y` to `x` add up to the angle from `w` to `x`
  have hsum : ccwAngle (D.dir v w) (D.dir v y) + ccwAngle (D.dir v y) (D.dir v x) < 2 * π := by
    by_contra! h
    rw [toIcoMod_two_pi_eq_sub h (by linarith)] at hαβ
    linarith
  rw [toIcoMod_two_pi_eq_self (by linarith [ccwAngle_nonneg (D.dir v y) (D.dir v x)]) hsum]
    at hαβ
  rw [toIcoMod_two_pi_eq_self (by linarith) (by linarith)] at hαβ'
  rcases hle.lt_or_eq with hlt | heq
  · -- `z` is reached before `x` at a greater angle than `y`
    have hzS : z ∈ {y | ∃ n, (D.nextCCW v)^[n] w = y ∧ A y < A x} :=
      ⟨n + 1, by rw [Function.iterate_succ_apply'], by
        change ccwAngle (D.dir v w) (D.dir v z) < ccwAngle (D.dir v w) (D.dir v x)
        linarith⟩
    have := hmax hzS (by
      change ccwAngle (D.dir v w) (D.dir v y) ≤ ccwAngle (D.dir v w) (D.dir v z)
      linarith)
    change ccwAngle (D.dir v w) (D.dir v z) ≤ ccwAngle (D.dir v w) (D.dir v y) at this
    linarith
  · -- `z` and `x` have the same direction
    have hzx' := D.ccwAngle_dir_pos hvz hx hzx
    have h2π : toIcoMod two_pi_pos (0 : ℝ) (2 * π) = 0 := by
      have := toIcoMod_add_right two_pi_pos (0 : ℝ) 0
      rwa [zero_add, toIcoMod_apply_left] at this
    rw [ccwAngle_add hz0 hy0 hx0, ccwAngle_swap hy0 hz0 hβ'.ne', ← heq, sub_add_cancel, h2π]
      at hzx'
    exact lt_irrefl _ hzx'

/-- A segment off the drawing, parallel to the edge from `v` to `b = nextCCW v a` and close to it on
its right, joins the gap at `v` after `a` to the gap at `b` after `v`, for any radius. -/
theorem exists_segment_gap_gap (ha : G.Adj v a) (hb : D.nextCCW v a = b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z₁ ∈ D.gap v a ρ, ∃ z₂ ∈ D.gap b v ρ, Disjoint (segment ℝ z₁ z₂) D.image := by
  classical
  have hvb : G.Adj v b := hb ▸ D.adj_nextCCW ha
  set p := D.pos v with hp
  set q := D.pos b with hq
  set d := D.dir v b with hd_def
  have hd : d ≠ 0 := D.dir_ne_zero hvb.ne
  have hdq : q = p + d := by rw [hd_def, dir]; ring
  have hdbv : D.dir b v = -d := by rw [hd_def, dir, dir]; ring
  have hnd : 0 < ‖d‖ := norm_pos_iff.2 hd
  -- an angle smaller than the positive angles of the two gaps
  set x := D.nextCCW b v with hx
  obtain ⟨μ, hμ, hμ₁, hμ₂⟩ : ∃ μ > 0, (a ≠ b → μ ≤ ccwAngle (D.dir v a) d) ∧
      (x ≠ v → μ ≤ ccwAngle (D.dir b v) (D.dir b x)) := by
    refine ⟨min (if a = b then 1 else ccwAngle (D.dir v a) d)
      (if x = v then 1 else ccwAngle (D.dir b v) (D.dir b x)), lt_min ?_ ?_, fun h => ?_,
      fun h => ?_⟩
    · split_ifs with h
      · exact one_pos
      · exact D.ccwAngle_dir_pos ha hvb h
    · split_ifs with h
      · exact one_pos
      · exact D.ccwAngle_dir_pos hvb.symm (D.adj_nextCCW hvb.symm) (Ne.symm h)
    · exact (min_le_left _ _).trans (by simp [h])
    · exact (min_le_right _ _).trans (by simp [h])
  -- the distance `t * ‖d‖` from the ends of the edge
  set t : ℝ := min (1 / 4) (ρ / (4 * ‖d‖)) with ht_def
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht4 : t ≤ 1 / 4 := min_le_left _ _
  have htd : t * ‖d‖ ≤ ρ / 4 := by
    calc t * ‖d‖ ≤ ρ / (4 * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hnd.le
      _ = ρ / 4 := by field_simp
  -- the middle part `K` of the edge lies at a positive distance from the rest `Y` of the drawing
  set K := (fun r : ℝ => p + r * d) '' Icc t (1 - t) with hK_def
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  set Y := range D.pos ∪ ⋃ e ∈ {e ∈ G.edgeSet | e ≠ s(v, b)}, D.seg e with hY_def
  have hY : IsClosed Y := (Set.finite_range _).isClosed.union
    (Set.Finite.isClosed_biUnion (Set.toFinite _) fun e _ => (D.isCompact_seg e).isClosed)
  have hmid : ∀ r : ℝ, t ≤ r → r ≤ 1 - t → ∀ u ∈ s(v, b), p + r * d ≠ D.pos u := by
    intro r hr₁ hr₂ u hu heq
    rcases Sym2.mem_iff.1 hu with hu | hu
    · rw [hu] at heq
      have : (r : ℂ) * d = 0 := by linear_combination heq
      rcases mul_eq_zero.1 this with h | h
      · have := Complex.ofReal_eq_zero.1 h
        linarith
      · exact hd h
    · rw [hu] at heq
      have : ((r : ℂ) - 1) * d = 0 := by linear_combination heq + hdq
      rcases mul_eq_zero.1 this with h | h
      · have : r = 1 := by exact_mod_cast sub_eq_zero.1 h
        linarith
      · exact hd h
  have hmem : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → p + r * d ∈ D.seg s(v, b) := by
    intro r hr₀ hr₁
    rw [seg_mk, segment_eq_image']
    refine ⟨r, ⟨hr₀, hr₁⟩, ?_⟩
    change D.pos v + r • (D.pos b - D.pos v) = _
    rw [Complex.real_smul]
    rfl
  have hKY : K ⊆ Yᶜ := by
    rintro _ ⟨r, ⟨hr₁, hr₂⟩, rfl⟩ hY'
    have hseg := hmem r (by linarith) (by linarith)
    rcases hY' with ⟨u, hu⟩ | hY'
    · exact hmid r hr₁ hr₂ u ((D.pos_mem_seg_iff hvb).1 (hu ▸ hseg)) hu.symm
    · simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hY'
      obtain ⟨e, ⟨he, hne⟩, hz⟩ := hY'
      obtain ⟨u, ⟨-, hu⟩, hu'⟩ := D.seg_inter_seg_subset he hvb hne ⟨hz, hseg⟩
      exact hmid r hr₁ hr₂ u hu hu'.symm
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_thickening_subset_open hY.isOpen_compl hKY
  -- the slope `s` of the offset, small enough
  have hcont : ContinuousAt (fun r : ℝ => arg (1 + r * I)) 0 :=
    (continuousAt_arg (by simp)).comp
      (by fun_prop : Continuous fun r : ℝ => (1 : ℂ) + r * I).continuousAt
  obtain ⟨η, hη, hημ⟩ := Metric.continuousAt_iff.1 hcont μ hμ
  set s : ℝ := min (η / 2) (min 1 (δ / (2 * t * ‖d‖))) with hs_def
  have hs : 0 < s := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htsd : t * s * ‖d‖ < δ := by
    have h₁ : s ≤ δ / (2 * t * ‖d‖) := (min_le_right _ _).trans (min_le_right _ _)
    have h₂ : 0 < t * ‖d‖ := by positivity
    calc t * s * ‖d‖ = s * (t * ‖d‖) := by ring
      _ ≤ δ / (2 * t * ‖d‖) * (t * ‖d‖) := mul_le_mul_of_nonneg_right h₁ h₂.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  set φ := arg (1 + s * I) with hφ_def
  have hφμ : φ < μ := by
    have := hημ (x := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]
      exact (min_le_left _ _).trans_lt (half_lt_self hη))
    simpa [Real.dist_eq] using (le_abs_self _).trans_lt this
  have hφ₀ : 0 < φ := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 (by simp [hs.le])) (Ne.symm ?_)
    intro h
    have := (arg_eq_zero_iff.1 h).2
    simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add] at this
    exact hs.ne' this
  have hφπ : φ ≤ π := arg_le_pi _
  have hconj : arg (1 - s * I) = -φ := by
    have h : (1 : ℂ) - s * I = (starRingEnd ℂ) (1 + s * I) := by
      apply Complex.ext <;> simp
    have hπ : arg (1 + s * I) ≠ π := by
      intro h'
      rw [arg_eq_pi_iff] at h'
      simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, one_im, mul_im, zero_add] at h'
      linarith [h'.1]
    rw [h, arg_conj, ite_eq_right hπ]
  have hnorm₁ : ‖(1 : ℂ) + s * I‖ ≤ 2 :=
    calc ‖(1 : ℂ) + s * I‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
      _ ≤ 2 := by simp [abs_of_pos hs]; linarith
  have hnorm₂ : ‖(1 : ℂ) - s * I‖ ≤ 2 :=
    calc ‖(1 : ℂ) - s * I‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_sub_le _ _
      _ ≤ 2 := by simp [abs_of_pos hs]; linarith
  have hne₁ : (1 : ℂ) - s * I ≠ 0 := fun h => by simpa using congrArg re h
  have hne₂ : (1 : ℂ) + s * I ≠ 0 := fun h => by simpa using congrArg re h
  -- the two ends of the segment
  set z₁ := p + t * (d * (1 - s * I)) with hz₁_def
  set z₂ := q - t * (d * (1 + s * I)) with hz₂_def
  have hz₁p : z₁ - p = t * (d * (1 - s * I)) := by rw [hz₁_def]; ring
  have hz₂q : z₂ - q = t * (-d * (1 + s * I)) := by rw [hz₂_def]; ring
  have hz₁p0 : z₁ - p ≠ 0 := by
    rw [hz₁p]
    exact mul_ne_zero (ofReal_ne_zero.2 ht.ne') (mul_ne_zero hd hne₁)
  have hz₂q0 : z₂ - q ≠ 0 := by
    rw [hz₂q]
    exact mul_ne_zero (ofReal_ne_zero.2 ht.ne') (mul_ne_zero (neg_ne_zero.2 hd) hne₂)
  refine ⟨z₁, ?_, z₂, ?_, ?_⟩
  · -- `z₁` lies in the gap at `v` after `a`
    change z₁ ∈ diskSector (D.pos v) ρ (D.dir v a) (D.dir v (D.nextCCW v a))
    rw [hb, ← hd_def]
    have hangle : ccwAngle d (z₁ - p) = 2 * π - φ := by
      rw [hz₁p, ccwAngle_mul_ofReal_right ht, ccwAngle_mul_self_left hd, hconj,
        ← toIcoMod_add_right, toIcoMod_two_pi_eq_self (by linarith) (by linarith)]
      ring
    refine ⟨?_, sub_ne_zero.1 hz₁p0, ?_⟩
    · rw [dist_eq_norm, hz₁p, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      calc t * (‖d‖ * ‖1 - s * I‖) ≤ t * (‖d‖ * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm₂ (norm_nonneg d)) ht.le
        _ < ρ := by linarith
    · by_cases hab : a = b
      · rw [hab, ← hd_def, hangle, ccwAngle_self hd]
        exact ⟨by linarith, Or.inr rfl⟩
      · have hθ := D.ccwAngle_dir_pos ha hvb hab
        rw [← hd_def] at hθ
        have hθ₂ := ccwAngle_lt_two_pi (D.dir v a) d
        have hμθ := hμ₁ hab
        rw [ccwAngle_add (D.dir_ne_zero ha.ne) hd hz₁p0, hangle,
          toIcoMod_two_pi_eq_sub (by linarith) (by linarith)]
        exact ⟨by linarith, Or.inl (by linarith)⟩
  · -- `z₂` lies in the gap at `b` after `v`
    change z₂ ∈ diskSector (D.pos b) ρ (D.dir b v) (D.dir b x)
    have hangle : ccwAngle (-d) (z₂ - q) = φ := by
      rw [hz₂q, ccwAngle_mul_ofReal_right ht, ccwAngle_mul_self_left (neg_ne_zero.2 hd),
        toIcoMod_two_pi_eq_self hφ₀.le (by linarith [pi_pos])]
    refine ⟨?_, sub_ne_zero.1 hz₂q0, ?_⟩
    · rw [dist_eq_norm, hz₂q, norm_mul, norm_mul, norm_neg, norm_real,
        Real.norm_of_nonneg ht.le]
      calc t * (‖d‖ * ‖1 + s * I‖) ≤ t * (‖d‖ * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm₁ (norm_nonneg d)) ht.le
        _ < ρ := by linarith
    · rw [hdbv, hangle]
      by_cases hxv : x = v
      · rw [hxv, hdbv, ccwAngle_self (neg_ne_zero.2 hd)]
        exact ⟨hφ₀, Or.inr rfl⟩
      · have := hμ₂ hxv
        rw [hdbv] at this
        exact ⟨hφ₀, Or.inl (by linarith)⟩
  · -- the segment stays close to the middle part of the edge, off it
    rw [Set.disjoint_left]
    intro z hz hzim
    rw [segment_eq_image'] at hz
    obtain ⟨l, ⟨hl₀, hl₁⟩, rfl⟩ := hz
    set r := t + l * (1 - 2 * t) with hr_def
    have hr₁ : t ≤ r := by nlinarith
    have hr₂ : r ≤ 1 - t := by nlinarith
    have hz : z₁ + l • (z₂ - z₁) = p + r * d - (t * s : ℝ) * d * I := by
      rw [Complex.real_smul, hz₁_def, hz₂_def, hdq, hr_def]
      push_cast
      ring
    have hzY : z₁ + l • (z₂ - z₁) ∈ Yᶜ := by
      apply hKδ
      rw [Metric.mem_thickening_iff]
      refine ⟨p + r * d, ⟨r, ⟨hr₁, hr₂⟩, rfl⟩, ?_⟩
      rw [hz, dist_eq_norm, show p + r * d - (t * s : ℝ) * d * I - (p + r * d) =
        -((t * s : ℝ) * d * I) by ring, norm_neg, norm_mul, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_of_nonneg (by positivity)]
      exact htsd
    rcases (D.mem_image).1 hzim with ⟨u, hu⟩ | ⟨e, he, hze⟩
    · exact hzY (Or.inl ⟨u, hu⟩)
    · by_cases hev : e = s(v, b)
      · rw [hev, seg_mk, segment_eq_image'] at hze
        obtain ⟨l', -, hl'⟩ := hze
        beta_reduce at hl'
        rw [hz, Complex.real_smul, ← hp, ← hq, hdq] at hl'
        have h0 : (((l' - r : ℝ) : ℂ) + (t * s : ℝ) * I) * d = 0 := by
          push_cast at hl' ⊢
          linear_combination hl'
        rcases mul_eq_zero.1 h0 with h | h
        · have := congrArg im h
          simp only [ofReal_sub, ofReal_mul, add_im, sub_im, ofReal_im, sub_self, mul_im,
            mul_re, ofReal_re, mul_zero, sub_zero, I_im, mul_one, zero_mul, add_zero, I_re,
            zero_add, zero_im, mul_eq_zero] at this
          rcases this with h' | h'
          · exact ht.ne' h'
          · exact hs.ne' h'
        · exact hd h
      · exact hzY (Or.inr (mem_biUnion (x := e) ⟨he, hev⟩ hze))

/-- For a part `J` of the drawing, the gap at `v` after `a` and the gap at `b = nextCCW v a` after
`v`, which lie on the right side of the edge from `v` to `b` at its two ends, lie inside `J`
together. -/
theorem gap_subset_inside_iff {J : Set ℂ} (hJ : J ⊆ D.image) (ha : G.Adj v a)
    (hb : D.nextCCW v a = b) :
    (∃ r > 0, D.gap v a r ⊆ J.inside) ↔ ∃ r > 0, D.gap b v r ⊆ J.inside := by
  have hvb : G.Adj v b := hb ▸ D.adj_nextCCW ha
  constructor
  · rintro ⟨r₀, hr₀, h₀⟩
    obtain ⟨r₁, hr₁, h₁⟩ := D.exists_disjoint_gap_image b
    obtain ⟨z₁, hz₁, z₂, hz₂, hseg⟩ := D.exists_segment_gap_gap ha hb (lt_min hr₀ hr₁)
    have hz₁' : z₁ ∈ J.inside := h₀ (diskSector_mono (min_le_left _ _) hz₁)
    have hz₂' : z₂ ∈ J.inside := (convex_segment z₁ z₂).isPreconnected.subset_inside
      (hseg.mono_right hJ) (left_mem_segment ℝ z₁ z₂) hz₁' (right_mem_segment ℝ z₁ z₂)
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
    exact (D.isConnected_gap hvb.symm (lt_min hr₀ hr₁)).isPreconnected.subset_inside
      (((h₁ v hvb.symm).mono_left (diskSector_mono (min_le_right _ _))).mono_right hJ) hz₂ hz₂'
  · rintro ⟨r₀, hr₀, h₀⟩
    obtain ⟨r₁, hr₁, h₁⟩ := D.exists_disjoint_gap_image v
    obtain ⟨z₁, hz₁, z₂, hz₂, hseg⟩ := D.exists_segment_gap_gap ha hb (lt_min hr₀ hr₁)
    have hz₂' : z₂ ∈ J.inside := h₀ (diskSector_mono (min_le_left _ _) hz₂)
    have hz₁' : z₁ ∈ J.inside := (convex_segment z₁ z₂).isPreconnected.subset_inside
      (hseg.mono_right hJ) (right_mem_segment ℝ z₁ z₂) hz₂' (left_mem_segment ℝ z₁ z₂)
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
    exact (D.isConnected_gap ha (lt_min hr₀ hr₁)).isPreconnected.subset_inside
      (((h₁ a ha).mono_left (diskSector_mono (min_le_right _ _))).mono_right hJ) hz₁ hz₁'

end SimpleGraph.PlaneDrawing
