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

* `Complex.sector_subset_sector`: a sector lies in a wider sector with the same first side.
* `SimpleGraph.PlaneDrawing.gap_subset_sector`: the gap after an edge lies in the sector from it to
  any other edge.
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
theorem sector_subset_sector {p a b b' : ℂ} {r : ℝ} (h₀ : 0 < ccwAngle a b)
    (h : ccwAngle a b ≤ ccwAngle a b') : sector p r a b ⊆ sector p r a b' := by
  rintro z ⟨h₁, h₂, h₃, h₄ | h₄⟩
  · exact ⟨h₁, h₂, h₃, Or.inl (h₄.trans_le h)⟩
  · exact absurd h₄ h₀.ne'

theorem toIcoMod_two_pi_eq_self {t : ℝ} (h₀ : 0 ≤ t) (h : t < 2 * π) :
    toIcoMod two_pi_pos 0 t = t :=
  (toIcoMod_eq_self two_pi_pos).2 ⟨h₀, by rwa [zero_add]⟩

theorem toIcoMod_two_pi_eq_sub {t : ℝ} (h₀ : 2 * π ≤ t) (h : t < 4 * π) :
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
theorem gap_subset_sector (hw : G.Adj v w) (hx : G.Adj v x) (hxw : x ≠ w) (r : ℝ) :
    D.gap v w r ⊆ sector (D.pos v) r (D.dir v w) (D.dir v x) :=
  sector_subset_sector
    (D.ccwAngle_dir_pos hw (D.adj_nextCCW hw) (D.nextCCW_ne_self hw hx hxw).symm)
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
  have hzy : z ≠ y := D.nextCCW_ne_self hvy hx hyx'.symm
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
  sorry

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
    have hz₁' : z₁ ∈ J.inside := h₀ (sector_mono (min_le_left _ _) hz₁)
    have hz₂' : z₂ ∈ J.inside := (convex_segment z₁ z₂).isPreconnected.subset_inside
      (hseg.mono_right hJ) (left_mem_segment ℝ z₁ z₂) hz₁' (right_mem_segment ℝ z₁ z₂)
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
    exact (D.isConnected_gap hvb.symm (lt_min hr₀ hr₁)).isPreconnected.subset_inside
      (((h₁ v hvb.symm).mono_left (sector_mono (min_le_right _ _))).mono_right hJ) hz₂ hz₂'
  · rintro ⟨r₀, hr₀, h₀⟩
    obtain ⟨r₁, hr₁, h₁⟩ := D.exists_disjoint_gap_image v
    obtain ⟨z₁, hz₁, z₂, hz₂, hseg⟩ := D.exists_segment_gap_gap ha hb (lt_min hr₀ hr₁)
    have hz₂' : z₂ ∈ J.inside := h₀ (sector_mono (min_le_left _ _) hz₂)
    have hz₁' : z₁ ∈ J.inside := (convex_segment z₁ z₂).isPreconnected.subset_inside
      (hseg.mono_right hJ) (right_mem_segment ℝ z₁ z₂) hz₂' (left_mem_segment ℝ z₁ z₂)
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
    exact (D.isConnected_gap ha (lt_min hr₀ hr₁)).isPreconnected.subset_inside
      (((h₁ a ha).mono_left (sector_mono (min_le_right _ _))).mono_right hJ) hz₁ hz₁'

end SimpleGraph.PlaneDrawing
