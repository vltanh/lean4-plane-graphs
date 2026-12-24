module

public import PlaneGraphs.Topology.Inside
public import ContinuumTheory.Plane.Sphere.CrossCut

/-! # Cross-cuts of the inside of a simple closed curve in the plane

A cross-cut of the inside of a simple closed curve `J` in the plane is an arc `L` whose ends lie on
`J` and whose other points lie inside `J`. By the theorem on theta curves, `L` splits the inside of
`J` into two Jordan domains, bounded by `L` and one or the other of the two arcs of `J` between the
ends of `L`. The theorem is proved in the sphere, the one-point compactification of `ℂ`, which is a
Janiszewski space; the inside of `J` is a Jordan domain of the sphere, as it is bounded.

* `OnePoint.closure_image_coe`, `OnePoint.frontier_image_coe`: the closure and the frontier in the
  one-point compactification of a set with compact closure.
* `Set.exists_split_inside_of_isSimpleClosedCurve`: the theorem on theta curves in the plane.
* `Complex.halfDisk_subset_or`: where a set `L` that parts an open set into two open sets is, near a
  point of the frontier of both, a straight line through the point, the two open half-disks at the
  point lie in different parts.

## References

* ContinuumTheory: `Janiszewski.IsCut.exists_isSplit` (the theorem on theta curves in a Janiszewski
  space) and `isJaniszewskiSpace_onePoint_complex` (the sphere is a Janiszewski space).
-/

@[expose] public section

open Set Metric Topology ComplexConjugate

namespace OnePoint

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- The closure in the one-point compactification of a set with compact closure is the image of its
closure. -/
theorem closure_image_coe (hU : IsCompact (closure U)) :
    closure (((↑) : X → OnePoint X) '' U) = (↑) '' closure U := by
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_)
    (image_closure_subset_closure_image continuous_coe)
  rw [isClosed_image_coe]
  exact ⟨isClosed_closure, hU⟩

/-- The frontier in the one-point compactification of an open set with compact closure is the
image of its frontier. -/
theorem frontier_image_coe (hU : IsCompact (closure U)) (hUo : IsOpen U) :
    frontier (((↑) : X → OnePoint X) '' U) = (↑) '' frontier U := by
  rw [frontier, frontier, closure_image_coe hU, (isOpenMap_coe U hUo).interior_eq,
    hUo.interior_eq, image_sdiff coe_injective]

end OnePoint

namespace Set

open Janiszewski

variable {J : Set ℂ}

/-- **The theorem on theta curves in the plane.** Let `L` be an arc from `p` to `q` across the
inside of a simple closed curve `J`: its ends lie on `J` and its other points inside `J`. Then `J`
is the union of two arcs `A₁` and `A₂` from `p` to `q` that meet only in their ends, and the inside
of `J` without `L` is the union of two disjoint connected open sets, bounded by `L ∪ A₁` and by
`L ∪ A₂`. -/
theorem exists_split_inside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) {L : Set ℂ}
    {p q : ℂ} (hp : p ∈ J) (hq : q ∈ J) (hL : IsArc L p q) (hLJ : L \ {p, q} ⊆ J.inside) :
    ∃ A₁ A₂ D₁ D₂ : Set ℂ, IsArc A₁ p q ∧ IsArc A₂ p q ∧ A₁ ∩ A₂ = {p, q} ∧ A₁ ∪ A₂ = J ∧
      IsOpen D₁ ∧ IsConnected D₁ ∧ IsOpen D₂ ∧ IsConnected D₂ ∧ Disjoint D₁ D₂ ∧
      D₁ ∪ D₂ = J.inside \ L ∧ frontier D₁ = L ∪ A₁ ∧ frontier D₂ = L ∪ A₂ := by
  let c : ℂ → OnePoint ℂ := (↑)
  have hc : IsOpenEmbedding c := OnePoint.isOpenEmbedding_coe
  have hX := isJaniszewskiSpace_onePoint_complex
  have := hX.metrizable
  have := hX.locallyConnected
  let := TopologicalSpace.metrizableSpaceMetric (OnePoint ℂ)
  obtain ⟨A₁, A₂, h₁, h₂, hI, hU⟩ := hJ.exists_arcs hp hq hL.ne
  have hcl : IsCompact (closure J.inside) :=
    (isBounded_inside_of_isSimpleClosedCurve hJ).isCompact_closure
  -- The inside of `J` is a Jordan domain of the sphere, with frontier `J`.
  have hfr : frontier (c '' J.inside) = c '' J := by
    rw [OnePoint.frontier_image_coe hcl (isOpen_inside_of_isSimpleClosedCurve hJ),
      frontier_inside_of_isSimpleClosedCurve hJ]
  have hD : IsJordanDomain (c '' J.inside) := by
    refine ⟨hc.isOpenMap _ (isOpen_inside_of_isSimpleClosedCurve hJ),
      (isConnected_inside_of_isSimpleClosedCurve hJ).image _ hc.continuous.continuousOn, ?_⟩
    rw [hfr]
    obtain ⟨f, hf, hi, hfJ⟩ := exists_circle_of_isSimpleClosedCurve hJ
    rw [← hfJ, ← range_comp]
    exact isSimpleClosedCurve_range (hc.continuous.comp hf) (hc.injective.comp hi)
  have hcut : IsCut (c '' J.inside) (c '' L) (c '' A₁) (c '' A₂) (c p) (c q) := by
    refine ⟨isArc_image h₁ hc.continuous.continuousOn hc.injective.injOn,
      isArc_image h₂ hc.continuous.continuousOn hc.injective.injOn, ?_, ?_,
      isArc_image hL hc.continuous.continuousOn hc.injective.injOn, ?_⟩
    · rw [← image_inter hc.injective, hI, image_pair]
    · rw [← image_union, hU, hfr]
    · rw [← image_pair, ← image_sdiff hc.injective]
      exact image_mono hLJ
  obtain ⟨D₁, D₂, hs⟩ := hcut.exists_isSplit hX hD
  have hsub₁ : D₁ ⊆ range c :=
    ((hs.union_eq ▸ subset_union_left : D₁ ⊆ _).trans sdiff_subset).trans (image_subset_range _ _)
  have hsub₂ : D₂ ⊆ range c :=
    ((hs.union_eq ▸ subset_union_right : D₂ ⊆ _).trans sdiff_subset).trans
      (image_subset_range _ _)
  have hfr' : ∀ E : Set (OnePoint ℂ), frontier (c ⁻¹' E) = c ⁻¹' frontier E := fun E =>
    (hc.isOpenMap.preimage_frontier_eq_frontier_preimage hc.continuous E).symm
  refine ⟨A₁, A₂, c ⁻¹' D₁, c ⁻¹' D₂, h₁, h₂, hI, hU, hs.left.isOpen.preimage hc.continuous,
    hs.left.isConnected.preimage_of_isOpenMap hc.injective hc.isOpenMap hsub₁,
    hs.right.isOpen.preimage hc.continuous,
    hs.right.isConnected.preimage_of_isOpenMap hc.injective hc.isOpenMap hsub₂,
    hs.disjoint.preimage c, ?_, ?_, ?_⟩
  · rw [← preimage_union, hs.union_eq, preimage_sdiff, preimage_image_eq _ hc.injective,
      preimage_image_eq _ hc.injective]
  · rw [hfr', hs.frontier_left, ← image_union, preimage_image_eq _ hc.injective]
  · rw [hfr', hs.frontier_right, ← image_union, preimage_image_eq _ hc.injective]

end Set

namespace Complex

/-- Let the open set `U` without `L` be the union of the disjoint open sets `D₁` and `D₂`, and let
`m` be a point of the closure of both, near which `L` is the line through `m` perpendicular to `d`.
Then near `m` the two open half-planes bounded by this line lie in different parts. -/
theorem halfDisk_subset_or {U L D₁ D₂ : Set ℂ} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hdisj : Disjoint D₁ D₂) (hU : D₁ ∪ D₂ = U \ L) {m d : ℂ} (h₁ : m ∈ closure D₁)
    (h₂ : m ∈ closure D₂) {ρ : ℝ} (hρ : 0 < ρ) (hball : ball m ρ ⊆ U)
    (hL : ∀ z ∈ ball m ρ, z ∈ L ↔ ((z - m) * conj d).re = 0) :
    (ball m ρ ∩ {z | 0 < ((z - m) * conj d).re} ⊆ D₁ ∧
        ball m ρ ∩ {z | ((z - m) * conj d).re < 0} ⊆ D₂) ∨
      (ball m ρ ∩ {z | 0 < ((z - m) * conj d).re} ⊆ D₂ ∧
        ball m ρ ∩ {z | ((z - m) * conj d).re < 0} ⊆ D₁) := by
  set P := ball m ρ ∩ {z | 0 < ((z - m) * conj d).re}
  set N := ball m ρ ∩ {z | ((z - m) * conj d).re < 0}
  have hlin : IsLinearMap ℝ fun z : ℂ => (z * conj d).re :=
    ⟨fun x y => by simp only [add_mul, add_re], fun r x => by
      simp only [Complex.real_smul, mul_assoc, re_ofReal_mul, smul_eq_mul]⟩
  have hre : ∀ z, ((z - m) * conj d).re = (z * conj d).re - (m * conj d).re := fun z => by
    rw [sub_mul, sub_re]
  -- Each half-disk is convex, off `L` and in `U`, so it lies in one part.
  have hpart : ∀ H : Set ℂ, Convex ℝ H → (∀ z ∈ H, ((z - m) * conj d).re ≠ 0) →
      ball m ρ ∩ H ⊆ D₁ ∨ ball m ρ ∩ H ⊆ D₂ := by
    intro H hH hH0
    refine ((convex_ball m ρ).inter hH).isPreconnected.subset_or_subset hD₁ hD₂ hdisj ?_
    rintro z ⟨hzb, hzH⟩
    rw [hU]
    exact ⟨hball hzb, fun hzL => hH0 z hzH ((hL z hzb).1 hzL)⟩
  have hcP : Convex ℝ {z : ℂ | 0 < ((z - m) * conj d).re} := by
    convert convex_halfSpace_gt hlin (m * conj d).re using 2
    ext z
    rw [hre, sub_pos]
  have hcN : Convex ℝ {z : ℂ | ((z - m) * conj d).re < 0} := by
    convert convex_halfSpace_lt hlin (m * conj d).re using 2
    ext z
    rw [hre, sub_neg]
  have hP := hpart _ hcP fun z (hz : 0 < _) => hz.ne'
  have hN := hpart _ hcN fun z (hz : _ < 0) => hz.ne
  -- The two half-disks cannot lie in the same part, as `m` is in the closure of the other one.
  have hcover : ∀ z ∈ ball m ρ, z ∉ L → z ∈ P ∨ z ∈ N := by
    intro z hz hzL
    rcases lt_trichotomy ((z - m) * conj d).re 0 with h | h | h
    · exact Or.inr ⟨hz, h⟩
    · exact absurd ((hL z hz).2 h) hzL
    · exact Or.inl ⟨hz, h⟩
  have hnot : ∀ {E F : Set ℂ}, E ∪ F = U \ L → Disjoint E F → m ∈ closure F →
      ¬ (P ⊆ E ∧ N ⊆ E) := by
    rintro E F hEF hEFd hF ⟨hPE, hNE⟩
    obtain ⟨z, hzb, hzF⟩ := mem_closure_iff.1 hF _ isOpen_ball (mem_ball_self hρ)
    have hzL : z ∉ L := ((hEF ▸ (subset_union_right : F ⊆ E ∪ F)) hzF).2
    rcases hcover z hzb hzL with h | h
    · exact hEFd.ne_of_mem (hPE h) hzF rfl
    · exact hEFd.ne_of_mem (hNE h) hzF rfl
  rcases hP with hP | hP <;> rcases hN with hN | hN
  · exact absurd ⟨hP, hN⟩ (hnot hU hdisj h₂)
  · exact Or.inl ⟨hP, hN⟩
  · exact Or.inr ⟨hP, hN⟩
  · exact absurd ⟨hP, hN⟩ (hnot (union_comm D₁ D₂ ▸ hU) hdisj.symm h₁)

end Complex
