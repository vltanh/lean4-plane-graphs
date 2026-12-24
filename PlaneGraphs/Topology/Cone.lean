module

public import PlaneGraphs.Topology.Inside
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.TwoDim

/-! # Cross products, open cones, coordinates and rays in the plane

The cross product of two complex numbers, seen as vectors of the plane, is positive when the second
points to the left of the first. Open cones, the position of a point on a segment and the
coordinates of a point in a frame are described by cross products, and statements about them
reduce to linear inequalities in the coordinates.

* `Complex.cross u v`: the cross product `u.re * v.im - u.im * v.re`, and its linear rules;
  `Complex.cross_eq_areaForm`: it is the area form of the plane `ℂ` with its standard orientation.
* `Complex.eq_add_of_cross_ne_zero`: the coordinates of a vector in a basis, by Cramer's rule.
* `Complex.segment_union_segment`: a segment is the union of the two segments cut by one of its
  points.
* `Complex.openCone p a b`: the points `z` with `z - p` to the left of `a` and to the right of `b`;
  for `0 < cross a b` it is the open sector of the directions from `a` counterclockwise to `b`.
  `Complex.isOpen_openCone`, `Complex.convex_openCone`.
* `Complex.ofCoords p e₁ e₂ α β`: the point `p + α e₁ + β e₂`; `Complex.exists_eq_ofCoords`: every
  point has coordinates in a frame with independent basis vectors; the cross products of
  differences of such points, and the tactic `simp_coords` (scoped in `PlaneGraphs`) that rewrites
  them.
* `Set.notMem_inside_of_ray`: a point from which a ray avoids a set is not inside the set.
-/

@[expose] public section

open Set Metric

namespace Complex

/-- The cross product of two complex numbers seen as vectors of the plane: the signed area of the
parallelogram that they span. It is Mathlib's area form `Complex.orientation.areaForm`
(`Complex.cross_eq_areaForm`), written out in coordinates. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

variable {p q a b u v w z : ℂ} {s t : ℝ}

attribute [local instance] Complex.finrank_real_complex_fact in
/-- The cross product is the area form of `ℂ` with its standard orientation. -/
theorem cross_eq_areaForm (u v : ℂ) : cross u v = Complex.orientation.areaForm u v := by
  rw [Complex.areaForm, mul_im, conj_re, conj_im, cross]
  ring

@[simp]
theorem cross_self (u : ℂ) : cross u u = 0 := by
  simp only [cross]; ring

theorem cross_swap (u v : ℂ) : cross u v = -cross v u := by
  simp only [cross]; ring

@[simp]
theorem cross_zero_right (u : ℂ) : cross u 0 = 0 := by
  simp only [cross, zero_re, zero_im]; ring

@[simp]
theorem cross_zero_left (u : ℂ) : cross 0 u = 0 := by
  simp only [cross, zero_re, zero_im]; ring

theorem cross_add_left (u v w : ℂ) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, add_re, add_im]; ring

theorem cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, add_re, add_im]; ring

theorem cross_sub_left (u v w : ℂ) : cross (u - v) w = cross u w - cross v w := by
  simp only [cross, sub_re, sub_im]; ring

theorem cross_sub_right (u v w : ℂ) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, sub_re, sub_im]; ring

theorem cross_neg_left (u v : ℂ) : cross (-u) v = -cross u v := by
  simp only [cross, neg_re, neg_im]; ring

theorem cross_neg_right (u v : ℂ) : cross u (-v) = -cross u v := by
  simp only [cross, neg_re, neg_im]; ring

theorem cross_ofReal_mul_left (t : ℝ) (u v : ℂ) : cross (t * u) v = t * cross u v := by
  simp only [cross, re_ofReal_mul, im_ofReal_mul]; ring

theorem cross_ofReal_mul_right (t : ℝ) (u v : ℂ) : cross u (t * v) = t * cross u v := by
  simp only [cross, re_ofReal_mul, im_ofReal_mul]; ring

/-- The cross product of a vector with the vector turned by a right angle counterclockwise is the
square of its length. -/
theorem cross_I_mul_self (u : ℂ) : cross u (I * u) = normSq u := by
  simp only [cross, I_mul_re, I_mul_im, normSq_apply]; ring

theorem cross_mul_mul (d u v : ℂ) : cross (d * u) (d * v) = normSq d * cross u v := by
  simp only [cross, mul_re, mul_im, normSq_apply]; ring

theorem continuous_cross_sub (a p : ℂ) : Continuous fun z => cross a (z - p) := by
  simp only [cross, sub_re, sub_im]
  fun_prop

theorem continuous_sub_cross (a p : ℂ) : Continuous fun z => cross (z - p) a := by
  simp only [cross, sub_re, sub_im]
  fun_prop

/-- Cramer's rule: the coordinates of a vector `z` in a basis `v`, `w` of the plane. -/
theorem eq_add_of_cross_ne_zero (h : cross v w ≠ 0) (z : ℂ) :
    z = (cross z w / cross v w : ℝ) * v + (cross v z / cross v w : ℝ) * w := by
  have hK : ((cross v w : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  rw [ofReal_div, ofReal_div]
  field_simp
  apply Complex.ext <;>
  · simp only [cross, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring

/-! ### Segments -/

private theorem mem_segment_iff_exists :
    z ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = p + t * (q - p) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    exact ⟨t, ht₀, ht₁, by simp only [real_smul]⟩
  · rintro ⟨t, ht₀, ht₁, rfl⟩
    exact ⟨t, ⟨ht₀, ht₁⟩, by simp only [real_smul]⟩

/-- A segment is the union of the two segments cut by one of its points. -/
theorem segment_union_segment (h : u ∈ segment ℝ p q) :
    segment ℝ p u ∪ segment ℝ u q = segment ℝ p q := by
  refine Subset.antisymm (union_subset
    ((convex_segment p q).segment_subset (left_mem_segment ℝ p q) h)
    ((convex_segment p q).segment_subset h (right_mem_segment ℝ p q))) ?_
  obtain ⟨μ, hμ₀, hμ₁, rfl⟩ := mem_segment_iff_exists.1 h
  intro z hz
  obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_iff_exists.1 hz
  rcases le_or_gt t μ with htμ | htμ
  · left
    rcases hμ₀.eq_or_lt with hμ | hμ
    · subst hμ
      have : t = 0 := le_antisymm htμ ht₀
      subst this
      simp only [ofReal_zero, zero_mul, add_zero]
      exact left_mem_segment ℝ p _
    · refine mem_segment_iff_exists.2 ⟨t / μ, div_nonneg ht₀ hμ.le, (div_le_one hμ).2 htμ, ?_⟩
      have : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
      push_cast
      field_simp
      ring
  · right
    have hμ1 : μ < 1 := htμ.trans_le ht₁
    have h1 : (1 - μ : ℝ) ≠ 0 := (sub_pos.2 hμ1).ne'
    refine mem_segment_iff_exists.2 ⟨(t - μ) / (1 - μ), div_nonneg (sub_nonneg.2 htμ.le)
      (sub_pos.2 hμ1).le, (div_le_one (sub_pos.2 hμ1)).2 (by linarith), ?_⟩
    have : ((1 - μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1
    push_cast at this ⊢
    field_simp
    ring

/-! ### Open cones -/

/-- The open cone at `p` of the points `z` with `z - p` to the left of `a` and to the right of `b`.
For `0 < cross a b` it is the open sector of the directions from that of `a` counterclockwise to
that of `b`, of opening angle less than `π`. -/
def openCone (p a b : ℂ) : Set ℂ := {z | 0 < cross a (z - p) ∧ 0 < cross (z - p) b}

theorem mem_openCone : z ∈ openCone p a b ↔ 0 < cross a (z - p) ∧ 0 < cross (z - p) b := Iff.rfl

theorem isOpen_openCone : IsOpen (openCone p a b) :=
  (isOpen_lt continuous_const (continuous_cross_sub a p)).inter
    (isOpen_lt continuous_const (continuous_sub_cross b p))

/-- The cone is convex. -/
theorem convex_openCone : Convex ℝ (openCone p a b) := by
  intro z hz z' hz' s t hs ht hst
  have e : s • z + t • z' - p = (s : ℂ) * (z - p) + (t : ℂ) * (z' - p) := by
    have ht' : (t : ℂ) = 1 - s := by rw [show t = 1 - s by linarith]; push_cast; ring
    rw [real_smul, real_smul, ht']
    ring
  rw [mem_openCone, e, cross_add_right, cross_add_left, cross_ofReal_mul_right,
    cross_ofReal_mul_right, cross_ofReal_mul_left, cross_ofReal_mul_left]
  obtain ⟨h₁, h₂⟩ := hz
  obtain ⟨h₁', h₂'⟩ := hz'
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst
    subst hst
    constructor <;> linarith
  · constructor <;> nlinarith

/-- The points of a segment from the apex to a point of the cone, other than the apex, lie in the
cone. -/
theorem mem_openCone_of_mem_segment (hq : q ∈ openCone p a b) (hz : z ∈ segment ℝ p q)
    (hzp : z ≠ p) :
    z ∈ openCone p a b := by
  obtain ⟨t, ht₀, -, rfl⟩ := mem_segment_iff_exists.1 hz
  have ht : 0 < t := by
    rcases ht₀.eq_or_lt with rfl | ht
    · simp at hzp
    · exact ht
  obtain ⟨h₁, h₂⟩ := hq
  rw [mem_openCone, add_sub_cancel_left, cross_ofReal_mul_right, cross_ofReal_mul_left]
  constructor <;> positivity

theorem openCone_subset_openCone_add_right : openCone p a (a + b) ⊆ openCone p a b := by
  rintro z ⟨h₁, h₂⟩
  rw [cross_add_right, cross_swap _ a] at h₂
  exact ⟨h₁, by linarith⟩

theorem openCone_add_subset_openCone : openCone p (a + b) b ⊆ openCone p a b := by
  rintro z ⟨h₁, h₂⟩
  rw [cross_add_left, cross_swap b (z - p)] at h₁
  exact ⟨by linarith, h₂⟩

/-! ### Coordinates in a frame -/

/-- The point of coordinates `α`, `β` in the frame of origin `p` and basis `e₁`, `e₂`. -/
def ofCoords (p e₁ e₂ : ℂ) (α β : ℝ) : ℂ := p + α * e₁ + β * e₂

variable {e₁ e₂ : ℂ} {α β α' β' : ℝ}

@[simp]
theorem ofCoords_zero_zero (p e₁ e₂ : ℂ) : ofCoords p e₁ e₂ 0 0 = p := by
  simp [ofCoords]

theorem ofCoords_sub_ofCoords :
    ofCoords p e₁ e₂ α β - ofCoords p e₁ e₂ α' β' = ↑(α - α') * e₁ + ↑(β - β') * e₂ := by
  simp only [ofCoords]; push_cast; ring

theorem ofCoords_sub_self : ofCoords p e₁ e₂ α β - p = ↑α * e₁ + ↑β * e₂ := by
  simp only [ofCoords]; ring

theorem self_sub_ofCoords : p - ofCoords p e₁ e₂ α β = ↑(-α) * e₁ + ↑(-β) * e₂ := by
  simp only [ofCoords]; push_cast; ring

theorem ofCoords_add_mul (t a b : ℝ) :
    ofCoords p e₁ e₂ α β + ↑t * (↑a * e₁ + ↑b * e₂) = ofCoords p e₁ e₂ (α + t * a) (β + t * b) := by
  simp only [ofCoords]; push_cast; ring

theorem cross_comb_comb (a b c d : ℝ) :
    cross (↑a * e₁ + ↑b * e₂) (↑c * e₁ + ↑d * e₂) = (a * d - b * c) * cross e₁ e₂ := by
  simp only [cross_add_left, cross_add_right, cross_ofReal_mul_left, cross_ofReal_mul_right,
    cross_self, cross_swap e₂ e₁]
  ring

theorem cross_left_comb (c d : ℝ) : cross e₁ (↑c * e₁ + ↑d * e₂) = d * cross e₁ e₂ := by
  simp only [cross_add_right, cross_ofReal_mul_right, cross_self]
  ring

theorem cross_comb_right (c d : ℝ) : cross (↑c * e₁ + ↑d * e₂) e₂ = c * cross e₁ e₂ := by
  simp only [cross_add_left, cross_ofReal_mul_left, cross_self]
  ring

theorem cross_right_comb (c d : ℝ) : cross e₂ (↑c * e₁ + ↑d * e₂) = -c * cross e₁ e₂ := by
  simp only [cross_add_right, cross_ofReal_mul_right, cross_self, cross_swap e₂ e₁]
  ring

theorem cross_comb_left (c d : ℝ) : cross (↑c * e₁ + ↑d * e₂) e₁ = -d * cross e₁ e₂ := by
  simp only [cross_add_left, cross_ofReal_mul_left, cross_self, cross_swap e₂ e₁]
  ring

theorem cross_add_comb (c d : ℝ) : cross (e₁ + e₂) (↑c * e₁ + ↑d * e₂) = (d - c) * cross e₁ e₂ := by
  simp only [cross_add_left, cross_add_right, cross_ofReal_mul_right, cross_self,
    cross_swap e₂ e₁]
  ring

theorem cross_comb_add (c d : ℝ) : cross (↑c * e₁ + ↑d * e₂) (e₁ + e₂) = (c - d) * cross e₁ e₂ := by
  simp only [cross_add_left, cross_add_right, cross_ofReal_mul_left, cross_self,
    cross_swap e₂ e₁]
  ring

/-- Every point has coordinates in a frame whose basis vectors are independent. -/
theorem exists_eq_ofCoords (h : cross e₁ e₂ ≠ 0) (p z : ℂ) :
    ∃ α β : ℝ, z = ofCoords p e₁ e₂ α β := by
  refine ⟨cross (z - p) e₂ / cross e₁ e₂, cross e₁ (z - p) / cross e₁ e₂, ?_⟩
  rw [ofCoords, add_assoc, ← eq_add_of_cross_ne_zero h (z - p)]
  ring

theorem comb_ne_zero (h : cross e₁ e₂ ≠ 0) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ↑a * e₁ + ↑b * e₂ ≠ 0 := by
  intro h0
  have h1 := congrArg (cross e₁) h0
  have h2 := congrArg (fun w => cross w e₂) h0
  simp only [cross_left_comb, cross_comb_right, cross_zero_right, cross_zero_left] at h1 h2
  rcases hab with hab | hab
  · exact hab ((mul_eq_zero.1 h2).resolve_right h)
  · exact hab ((mul_eq_zero.1 h1).resolve_right h)

theorem ofCoords_eq_ofCoords_iff (h : cross e₁ e₂ ≠ 0) :
    ofCoords p e₁ e₂ α β = ofCoords p e₁ e₂ α' β' ↔ α = α' ∧ β = β' := by
  refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h0 := sub_eq_zero.2 heq
  rw [ofCoords_sub_ofCoords] at h0
  by_contra hne
  refine comb_ne_zero h ?_ h0
  rw [sub_ne_zero, sub_ne_zero]
  tauto

theorem ofCoords_eq_self_iff (h : cross e₁ e₂ ≠ 0) :
    ofCoords p e₁ e₂ α β = p ↔ α = 0 ∧ β = 0 := by
  have := ofCoords_eq_ofCoords_iff (p := p) (α := α) (β := β) (α' := 0) (β' := 0) h
  rwa [ofCoords_zero_zero] at this

theorem mem_segment_ofCoords {z : ℂ}
    (hz : z ∈ segment ℝ (ofCoords p e₁ e₂ α β) (ofCoords p e₁ e₂ α' β')) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ofCoords p e₁ e₂ (α + t * (α' - α)) (β + t * (β' - β)) := by
  obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_iff_exists.1 hz
  exact ⟨t, ht₀, ht₁, by rw [ofCoords_sub_ofCoords, ofCoords_add_mul]⟩

theorem mem_segment_self_ofCoords {z : ℂ} (hz : z ∈ segment ℝ p (ofCoords p e₁ e₂ α' β')) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ofCoords p e₁ e₂ (t * α') (t * β') := by
  have hz' : z ∈ segment ℝ (ofCoords p e₁ e₂ 0 0) (ofCoords p e₁ e₂ α' β') := by
    rwa [ofCoords_zero_zero]
  obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_ofCoords hz'
  exact ⟨t, ht₀, ht₁, by simp only [sub_zero, zero_add]⟩

theorem ofCoords_mem_segment_self {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ofCoords p e₁ e₂ (t * α') (t * β') ∈ segment ℝ p (ofCoords p e₁ e₂ α' β') :=
  mem_segment_iff_exists.2 ⟨t, ht₀, ht₁, by simp only [ofCoords]; push_cast; ring⟩

end Complex

namespace PlaneGraphs

/-- Rewrites the membership of points given by coordinates in cones, and the cross products of
their differences, into expressions in the coordinates. -/
scoped macro "simp_coords" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Complex.mem_openCone, Complex.ofCoords_sub_ofCoords,
    Complex.ofCoords_sub_self, Complex.self_sub_ofCoords, Complex.cross_comb_comb,
    Complex.cross_left_comb, Complex.cross_comb_right, Complex.cross_right_comb,
    Complex.cross_comb_left, Complex.cross_add_comb, Complex.cross_comb_add,
    Complex.cross_ofReal_mul_left, Complex.cross_ofReal_mul_right] $[$loc]?)

end PlaneGraphs

namespace Set

/-- A point from which a ray avoids `J` is not inside `J`: its component in the complement of `J`
contains the ray, and so is unbounded. -/
theorem notMem_inside_of_ray {J : Set ℂ} {z w : ℂ} (hw : w ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → z + t * w ∉ J) : z ∉ J.inside := by
  rintro ⟨-, hb⟩
  have hsub : (fun t : ℝ => z + t * w) '' Ici 0 ⊆ connectedComponentIn Jᶜ z := by
    refine (isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
      ).subset_connectedComponentIn ⟨0, mem_Ici.2 le_rfl, by simp⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  obtain ⟨C, hC⟩ := (hb.subset hsub).subset_closedBall z
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have ht : 0 ≤ (|C| + 1) / ‖w‖ := by positivity
  have hm := hC ⟨_, ht, rfl⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ hw'.ne'] at hm
  linarith [le_abs_self C]

end Set
