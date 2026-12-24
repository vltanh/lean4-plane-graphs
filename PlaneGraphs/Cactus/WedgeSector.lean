module

public import PlaneGraphs.Cactus.Wedge
public import PlaneGraphs.Topology.Sector

/-! # Wedges inside a sector

An open sector of a disk with a positive angle contains a wedge at its center: the wedge around the
bisecting direction whose opening angle is the angle of the sector, at most `1`.

* `Complex.exists_openWedge_subset_diskSector`.
-/

@[expose] public section

open Set Real

namespace Complex

/-- An open sector of a disk with a positive angle contains, for every radius up to that of the
disk, a wedge at its center around a fixed direction, of a fixed opening angle in `(0, π)`. -/
theorem exists_openWedge_subset_diskSector {p a b : ℂ} {r : ℝ} (ha : a ≠ 0)
    (hab : 0 < ccwAngle a b) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ θ : ℝ, 0 < θ ∧ θ < π ∧ ∀ δ ≤ r, openWedge p d θ δ ⊆ diskSector p r a b := by
  set φ := ccwAngle a b with hφ
  have hφ2 : φ < 2 * π := by
    have := toIcoMod_mem_Ico two_pi_pos 0 (arg (b / a))
    rw [zero_add] at this
    exact this.2
  set t := φ / 2 with ht
  have ht0 : 0 < t := half_pos hab
  have htπ : t < π := by linarith
  have hexp : exp (t * I) ≠ 0 := exp_ne_zero _
  refine ⟨a * exp (t * I), mul_ne_zero ha hexp, min φ 1, lt_min hab one_pos,
    (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]), fun δ hδ z hz => ?_⟩
  obtain ⟨hzp, hzδ, hψ⟩ := hz
  set w := (z - p) / (a * exp (t * I)) with hw
  have hzp' : z - p ≠ 0 := sub_ne_zero.2 hzp
  have hw0 : w ≠ 0 := div_ne_zero hzp' (mul_ne_zero ha hexp)
  set ψ := arg w with hψdef
  have hψθ : |ψ| < t := hψ.trans_le (by rw [ht]; linarith [min_le_left φ 1])
  have hψ' := abs_lt.1 hψθ
  have hdiv : (z - p) / a = w * exp (t * I) := by
    rw [hw]
    field_simp
  have hangle : (arg ((z - p) / a) : Angle) = (ψ + t : ℝ) := by
    rw [hdiv, arg_mul_coe_angle hw0 hexp, arg_exp_mul_I,
      (toIocMod_eq_self two_pi_pos).2 ⟨by linarith, by linarith⟩, Angle.coe_add]
  have hccw : ccwAngle a (z - p) = ψ + t := by
    obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 hangle
    rw [ccwAngle, toIcoMod_eq_iff]
    refine ⟨⟨by linarith, by linarith⟩, k, ?_⟩
    rw [zsmul_eq_mul]
    linarith
  refine ⟨hzδ.trans_le hδ, hzp, ?_, Or.inl ?_⟩ <;> rw [hccw] <;> linarith

end Complex
