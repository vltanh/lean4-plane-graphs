module

public import PlaneGraphs.Topology.Inside
public import PlaneGraphs.Topology.Sector
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The complement and the closure of a sector

The complement of an open sector of a disk, together with its center, is connected and
unbounded: each of its points inside the disk lies on a ray from the center that stays in it and
leaves the disk. So a set contained in a sector with its center has its inside there too. The
closure of a sector contains the points of its first boundary ray inside the disk.

* `Set.inside_subset_of_compl`: a set and its inside lie in every set that contains it and whose
  complement is connected and unbounded.
* `Complex.isPreconnected_compl_ball`: the complement of a disk is connected.
* `Complex.isPreconnected_compl_insert_sector`, `Complex.not_isBounded_compl_insert_sector`: the
  complement of a sector with its center is connected and unbounded.
* `Complex.inside_subset_insert_sector`: the inside of a set contained in a sector with its center
  lies in the sector with its center.
* `Complex.add_mul_mem_closure_sector`: the points of the first boundary ray of a sector inside the
  disk are in the closure of the sector.
-/

@[expose] public section

open Set Metric Filter Topology Real

section Inside

variable {X : Type*} [TopologicalSpace X] [Bornology X] {J K : Set X}

/-- The inside of `J` lies in every set `K` that contains `J` and whose complement is connected and
unbounded: the complement of `K` lies in the component, in the complement of `J`, of each of its
points. -/
theorem Set.inside_subset_of_compl (hJK : J ⊆ K) (hK : IsPreconnected Kᶜ)
    (hKb : ¬ Bornology.IsBounded Kᶜ) : J.inside ⊆ K := by
  intro z hz
  by_contra hzK
  exact hKb (hz.2.subset (hK.subset_connectedComponentIn hzK (compl_subset_compl.2 hJK)))

end Inside

namespace Complex

variable {p a b : ℂ} {r : ℝ}

private theorem ccwAngle_ofReal_mul {t : ℝ} (ht : 0 < t) (a b : ℂ) :
    ccwAngle a (t * b) = ccwAngle a b := by
  simp only [ccwAngle, mul_div_assoc, arg_ofReal_mul ht]

private theorem one_lt_rank : 1 < Module.rank ℝ ℂ := by
  rw [rank_real_complex]
  norm_num

/-- The complement of a disk in the plane is connected. -/
theorem isPreconnected_compl_ball (p : ℂ) (r : ℝ) : IsPreconnected (ball p r)ᶜ := by
  have hray : (fun s : ℝ => p + s) '' Ici r ⊆ (ball p r)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    simp only [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real,
      Real.norm_eq_abs, not_lt]
    exact hs.trans (le_abs_self s)
  have hrayc : IsPreconnected ((fun s : ℝ => p + s) '' Ici r) :=
    isPreconnected_Ici.image _ (by fun_prop)
  refine isPreconnected_of_forall (p + r) fun y hy => ?_
  have hyr : r ≤ dist y p := not_lt.1 hy
  refine ⟨sphere p (dist y p) ∪ (fun s : ℝ => p + s) '' Ici r, union_subset ?_ hray,
    Or.inr ⟨r, le_refl _, rfl⟩, Or.inl (mem_sphere.2 rfl), ?_⟩
  · intro z hz
    simp only [mem_compl_iff, mem_ball, not_lt, mem_sphere.1 hz]
    exact hyr
  · refine IsPreconnected.union (p + (dist y p : ℝ)) ?_ ⟨dist y p, hyr, rfl⟩
      (isPreconnected_sphere one_lt_rank p _) hrayc
    simp only [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
      abs_norm]

/-- The complement of a disk in the plane is unbounded. -/
theorem not_isBounded_compl_ball (p : ℂ) (r : ℝ) : ¬ Bornology.IsBounded (ball p r)ᶜ := fun h =>
  NormedSpace.unbounded_univ ℝ ℂ (by simpa using (isBounded_ball (x := p) (r := r)).union h)

/-- The complement of an open sector of a disk, together with its center, is connected. -/
theorem isPreconnected_compl_insert_sector (hr : 0 < r) :
    IsPreconnected (insert p (sector p r a b))ᶜ := by
  have hE : (ball p r)ᶜ ⊆ (insert p (sector p r a b))ᶜ :=
    compl_subset_compl.2 (insert_subset (mem_ball_self hr) sector_subset_ball)
  refine isPreconnected_of_forall (p + r) fun y hy => ?_
  have hp : p + r ∈ (ball p r)ᶜ := by
    simp [dist_eq_norm, abs_of_pos hr]
  by_cases hyb : y ∈ ball p r
  · have hyp : y ≠ p := fun h => hy (h ▸ mem_insert _ _)
    have hyp' : y - p ≠ 0 := sub_ne_zero.2 hyp
    have hnorm : 0 < ‖y - p‖ := norm_pos_iff.2 hyp'
    let L : Set ℂ := (fun t : ℝ => p + t * (y - p)) '' Ici 1
    have hL : L ⊆ (insert p (sector p r a b))ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
      simp only [mem_compl_iff, mem_insert_iff, not_or]
      refine ⟨fun h => ?_, fun h => hy ?_⟩
      · have : (t : ℂ) * (y - p) = 0 := by linear_combination h
        exact mul_ne_zero (ofReal_ne_zero.2 ht0.ne') hyp' this
      · obtain ⟨-, -, h₁, h₂⟩ := h
        simp only [add_sub_cancel_left, ccwAngle_ofReal_mul ht0] at h₁ h₂
        exact Or.inr ⟨hyb, hyp, h₁, h₂⟩
    have hLc : IsPreconnected L := isPreconnected_Ici.image _ (by fun_prop)
    have hmeet : p + ((r / ‖y - p‖ : ℝ) : ℂ) * (y - p) ∈ L ∩ (ball p r)ᶜ := by
      refine ⟨⟨r / ‖y - p‖, (one_le_div hnorm).2 (le_of_lt (mem_ball_iff_norm.1 hyb)), rfl⟩, ?_⟩
      simp only [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos hr, not_lt]
      rw [div_mul_cancel₀ _ hnorm.ne']
    refine ⟨(ball p r)ᶜ ∪ L, union_subset hE hL, Or.inl hp, Or.inr ⟨1, le_refl _, by simp⟩,
      IsPreconnected.union _ hmeet.2 hmeet.1 (isPreconnected_compl_ball p r) hLc⟩
  · exact ⟨(ball p r)ᶜ, hE, hp, hyb, isPreconnected_compl_ball p r⟩

/-- The complement of an open sector of a disk, together with its center, is unbounded. -/
theorem not_isBounded_compl_insert_sector (hr : 0 < r) :
    ¬ Bornology.IsBounded (insert p (sector p r a b))ᶜ := fun h =>
  not_isBounded_compl_ball p r
    (h.subset (compl_subset_compl.2 (insert_subset (mem_ball_self hr) sector_subset_ball)))

/-- The inside of a set contained in an open sector of a disk together with its center lies in the
sector with its center. -/
theorem inside_subset_insert_sector {J : Set ℂ} (hr : 0 < r) (hJ : J ⊆ insert p (sector p r a b)) :
    J.inside ⊆ insert p (sector p r a b) :=
  Set.inside_subset_of_compl hJ (isPreconnected_compl_insert_sector hr)
    (not_isBounded_compl_insert_sector hr)

/-- The points of the first boundary ray of a sector, at distance less than the radius from the
center, are in the closure of the sector: they are limits of the points obtained by a small
counterclockwise rotation about the center. -/
theorem add_mul_mem_closure_sector (ha : a ≠ 0) {s : ℝ} (hs : 0 < s) (hsr : ‖(s : ℂ) * a‖ < r) :
    p + s * a ∈ closure (sector p r a b) := by
  have hcont : Tendsto (fun ε : ℝ => p + s * a * exp (ε * I)) (𝓝[>] 0) (𝓝 (p + s * a)) := by
    have hc : Continuous fun ε : ℝ => p + s * a * exp (ε * I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < π ∧ (ε < ccwAngle a b ∨ ccwAngle a b = 0) := by
    rcases (ccwAngle_nonneg a b).lt_or_eq with h | h
    · filter_upwards [Ioo_mem_nhdsGT (lt_min pi_pos h)] with ε hε
      exact ⟨hε.2.trans_le (min_le_left _ _), Or.inl (hε.2.trans_le (min_le_right _ _))⟩
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with ε hε
      exact ⟨hε.2, Or.inr h.symm⟩
  refine mem_closure_of_tendsto hcont ?_
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : (0 : ℝ) < ε := hε0
  have hsa : (s : ℂ) * a ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hs.ne') ha
  have hccw : ccwAngle a (p + s * a * exp (ε * I) - p) = ε := by
    have hdiv : (p + s * a * exp (ε * I) - p) / a = s * exp (ε * I) := by
      field_simp
      ring
    rw [ccwAngle, hdiv, arg_ofReal_mul hs, arg_exp_mul_I,
      (toIocMod_eq_self two_pi_pos).2 ⟨by linarith, by linarith [hε.1]⟩,
      (toIcoMod_eq_self two_pi_pos).2 ⟨hε0.le, by linarith [hε.1, pi_pos]⟩]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one]
    exact hsr
  · intro h
    have : (s : ℂ) * a * exp (ε * I) = 0 := by linear_combination h
    exact mul_ne_zero hsa (exp_ne_zero _) this
  · rw [hccw]
    exact hε0
  · rw [hccw]
    exact hε.2

end Complex
