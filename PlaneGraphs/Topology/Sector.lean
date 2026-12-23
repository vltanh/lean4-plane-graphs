module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Convex.Segment

/-! # Counterclockwise angles and open sectors of a disk

* `Complex.ccwAngle a b`: the counterclockwise angle from the direction of `a` to the direction of
  `b`, in `[0, 2π)`.
* `Complex.ray p a`: the closed ray from `p` in the direction of `a`.
* `Complex.sector p r a b`: the open sector of the disk of radius `r` at `p` swept counterclockwise
  from the direction of `a` to the direction of `b`.
* `Complex.isOpen_sector`, `Complex.isConnected_sector`: a sector is open and connected.
* `Complex.ball_diff_ray_union_ray`: two rays in different directions cut the disk into the two
  sectors between them.
-/

@[expose] public noncomputable section

open Set Metric Real

namespace Complex

/-- The counterclockwise angle from the direction of `a` to the direction of `b`, in `[0, 2π)`. -/
noncomputable def ccwAngle (a b : ℂ) : ℝ := toIcoMod two_pi_pos 0 (arg (b / a))

theorem ccwAngle_mem_Ico (a b : ℂ) : ccwAngle a b ∈ Ico 0 (2 * π) := by
  sorry

theorem ccwAngle_nonneg (a b : ℂ) : 0 ≤ ccwAngle a b := (ccwAngle_mem_Ico a b).1

theorem ccwAngle_lt_two_pi (a b : ℂ) : ccwAngle a b < 2 * π := (ccwAngle_mem_Ico a b).2

/-- Two nonzero numbers have counterclockwise angle `0` exactly when they have the same
direction. -/
theorem ccwAngle_eq_zero_iff {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ccwAngle a b = 0 ↔ ∃ t : ℝ, 0 < t ∧ b = t * a := by
  sorry

theorem ccwAngle_self {a : ℂ} (ha : a ≠ 0) : ccwAngle a a = 0 := by
  sorry

theorem ccwAngle_mul_ofReal_left {a b : ℂ} {t : ℝ} (ht : 0 < t) :
    ccwAngle (t * a) b = ccwAngle a b := by
  sorry

theorem ccwAngle_mul_ofReal_right {a b : ℂ} {t : ℝ} (ht : 0 < t) :
    ccwAngle a (t * b) = ccwAngle a b := by
  sorry

/-- Counterclockwise angles add up modulo `2π`. -/
theorem ccwAngle_add {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ccwAngle a c = toIcoMod two_pi_pos 0 (ccwAngle a b + ccwAngle b c) := by
  sorry

theorem ccwAngle_swap {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ccwAngle a b ≠ 0) :
    ccwAngle b a = 2 * π - ccwAngle a b := by
  sorry

/-- The closed ray from `p` in the direction of `a`. -/
def ray (p a : ℂ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = p + t * a}

/-- A segment from `p` lies on the ray from `p` towards its other end. -/
theorem segment_subset_ray (p q : ℂ) : segment ℝ p q ⊆ ray p (q - p) := by
  sorry

/-- The open sector of the disk of radius `r` at `p` swept counterclockwise from the direction of
`a` to the direction of `b`. When `a` and `b` have the same direction, it is the punctured disk
without the ray of `a`. -/
def sector (p : ℂ) (r : ℝ) (a b : ℂ) : Set ℂ :=
  {z | dist z p < r ∧ z ≠ p ∧ 0 < ccwAngle a (z - p) ∧
    (ccwAngle a (z - p) < ccwAngle a b ∨ ccwAngle a b = 0)}

variable {p a b : ℂ} {r s : ℝ}

theorem sector_subset_ball : sector p r a b ⊆ ball p r := fun _ h => h.1

theorem center_notMem_sector : p ∉ sector p r a b := fun h => h.2.1 rfl

theorem sector_mono (h : r ≤ s) : sector p r a b ⊆ sector p s a b :=
  fun _ hz => ⟨hz.1.trans_le h, hz.2⟩

theorem disjoint_ray_sector (ha : a ≠ 0) : Disjoint (ray p a) (sector p r a b) := by
  sorry

theorem isOpen_sector (ha : a ≠ 0) : IsOpen (sector p r a b) := by
  sorry

theorem isConnected_sector (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < r) :
    IsConnected (sector p r a b) := by
  sorry

theorem center_mem_closure_sector (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < r) :
    p ∈ closure (sector p r a b) := by
  sorry

/-- Two rays from `p` in different directions cut the disk at `p` into the two sectors between
them. -/
theorem ball_diff_ray_union_ray (ha : a ≠ 0) (hb : b ≠ 0) (hab : ccwAngle a b ≠ 0) :
    ball p r \ (ray p a ∪ ray p b) = sector p r a b ∪ sector p r b a := by
  sorry

theorem disjoint_sector_sector (ha : a ≠ 0) (hb : b ≠ 0) (hab : ccwAngle a b ≠ 0) :
    Disjoint (sector p r a b) (sector p r b a) := by
  sorry

end Complex
