module

public import ContinuumTheory.Plane.JordanCurve
public import ContinuumTheory.Arc.Circle
public import ContinuumTheory.Arc.Subtype

/-! # The inside and the outside of a set

The *inside* of a set `J` is the set of the points off `J` whose connected component in the
complement of `J` is bounded, and its *outside* the set of the points off `J` whose component is
unbounded. Both are defined without choice. For a simple closed curve in the plane they are the two
domains of the Jordan curve theorem.

* `Set.inside`, `Set.outside`.
* `IsPreconnected.subset_inside`, `IsPreconnected.subset_outside`: a connected set off `J` that
  meets the inside (the outside) lies in it.
* `Set.exists_circle_of_isSimpleClosedCurve`: a simple closed curve is the image of the circle
  under an injective continuous map.
* `Set.isOpen_inside_of_isSimpleClosedCurve`, `Set.isConnected_inside_of_isSimpleClosedCurve`,
  `Set.isBounded_inside_of_isSimpleClosedCurve`, `Set.frontier_inside_of_isSimpleClosedCurve`, and
  the same for the outside, which is unbounded: the Jordan curve theorem in terms of the inside and
  the outside, together in `Set.inside_outside_of_isSimpleClosedCurve`.

## References

* The definitions follow J. Harrison's `inside` and `outside` in the HOL Light library
  `Multivariate/paths.ml`.
* The Jordan curve theorem is ContinuumTheory's `exists_compl_range_circle_eq_union`.
-/

@[expose] public section

open Set Topology

namespace Set

variable {X : Type*} [TopologicalSpace X] [Bornology X]

/-- The inside of `J`: the points off `J` whose connected component in the complement of `J` is
bounded. -/
def inside (J : Set X) : Set X := {z | z ∉ J ∧ Bornology.IsBounded (connectedComponentIn Jᶜ z)}

/-- The outside of `J`: the points off `J` whose connected component in the complement of `J` is
unbounded. -/
def outside (J : Set X) : Set X := {z | z ∉ J ∧ ¬ Bornology.IsBounded (connectedComponentIn Jᶜ z)}

theorem inside_subset_compl (J : Set X) : J.inside ⊆ Jᶜ := fun _ h => h.1

theorem outside_subset_compl (J : Set X) : J.outside ⊆ Jᶜ := fun _ h => h.1

theorem disjoint_inside (J : Set X) : Disjoint J J.inside :=
  disjoint_compl_right.mono_right J.inside_subset_compl

theorem disjoint_outside (J : Set X) : Disjoint J J.outside :=
  disjoint_compl_right.mono_right J.outside_subset_compl

theorem disjoint_inside_outside (J : Set X) : Disjoint J.inside J.outside :=
  disjoint_left.2 fun _ h h' => h'.2 h.2

theorem inside_union_outside (J : Set X) : J.inside ∪ J.outside = Jᶜ := by
  ext z
  simp only [inside, outside, mem_union, mem_ofPred_eq, mem_compl_iff]
  tauto

end Set

variable {X : Type*} [TopologicalSpace X] [Bornology X] {J K : Set X} {z : X}

omit [Bornology X] in
/-- Every point of a preconnected set off `J` has the same component in the complement of `J`. -/
theorem IsPreconnected.connectedComponentIn_compl_eq (hK : IsPreconnected K) (hKJ : Disjoint K J)
    (hz : z ∈ K) {w : X} (hw : w ∈ K) :
    _root_.connectedComponentIn Jᶜ w = _root_.connectedComponentIn Jᶜ z :=
  (connectedComponentIn_eq (hK.subset_connectedComponentIn hz hKJ.subset_compl_right hw)).symm

/-- A preconnected set off `J` that meets the inside of `J` lies in it. -/
theorem IsPreconnected.subset_inside (hK : IsPreconnected K) (hKJ : Disjoint K J) (hz : z ∈ K)
    (hzi : z ∈ J.inside) : K ⊆ J.inside := fun _ hw =>
  ⟨hKJ.subset_compl_right hw, (hK.connectedComponentIn_compl_eq hKJ hz hw).symm ▸ hzi.2⟩

/-- A preconnected set off `J` that meets the outside of `J` lies in it. -/
theorem IsPreconnected.subset_outside (hK : IsPreconnected K) (hKJ : Disjoint K J) (hz : z ∈ K)
    (hzo : z ∈ J.outside) : K ⊆ J.outside := fun _ hw =>
  ⟨hKJ.subset_compl_right hw, (hK.connectedComponentIn_compl_eq hKJ hz hw).symm ▸ hzo.2⟩

namespace Set

open Janiszewski

variable {J : Set ℂ}

/-- A simple closed curve is the image of the circle under an injective continuous map. -/
theorem exists_circle_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧ range f = J := by
  obtain ⟨p, q, A, B, hA, hB, hAB, rfl⟩ := hJ
  have hA' := hA.preimage_val (M := A ∪ B) subset_union_left
  have hB' := hB.preimage_val (M := A ∪ B) subset_union_right
  obtain ⟨e⟩ := nonempty_homeomorph_circle_of_isArc hA' hB'
    (fun x hx => by
      have : (x : ℂ) ∈ ({p, q} : Set ℂ) := hAB ▸ hx
      rcases this with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h))
    (eq_univ_of_forall fun x => x.property)
  refine ⟨Subtype.val ∘ e.symm, continuous_subtypeVal.comp e.symm.continuous,
    Subtype.val_injective.comp e.symm.injective, ?_⟩
  rw [range_comp, e.symm.range_coe, image_univ, Subtype.range_coe]

/-- The inside and the outside of a simple closed curve are the two domains of the Jordan curve
theorem: the component in the complement of a point off the curve is the domain that contains it. -/
theorem inside_outside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    IsOpen J.inside ∧ IsConnected J.inside ∧ IsOpen J.outside ∧ IsConnected J.outside ∧
      frontier J.inside = J ∧ frontier J.outside = J ∧ Bornology.IsBounded J.inside ∧
      ¬ Bornology.IsBounded J.outside := by
  obtain ⟨f, hf, hi, rfl⟩ := exists_circle_of_isSimpleClosedCurve hJ
  obtain ⟨U, V, hUo, hUc, hVo, hVc, hUV, hUVc, hUf, hVf, hUb, hVb⟩ :=
    exists_compl_range_circle_eq_union hf hi
  -- The component of a point of `U` (of `V`) in the complement of the curve is `U` (is `V`).
  have hcomp : ∀ {S T : Set ℂ}, IsOpen S → IsConnected S → IsOpen T → Disjoint S T →
      S ∪ T = (range f)ᶜ → ∀ z ∈ S, connectedComponentIn (range f)ᶜ z = S := by
    intro S T hSo hSc hTo hST hSTc z hz
    refine Subset.antisymm ?_ (hSc.isPreconnected.subset_connectedComponentIn hz
      (hSTc ▸ subset_union_left))
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hSo hTo hST
      (hSTc ▸ connectedComponentIn_subset _ _)
      ⟨z, mem_connectedComponentIn (hSTc ▸ Or.inl hz), hz⟩
  have hU : ∀ z ∈ U, connectedComponentIn (range f)ᶜ z = U :=
    hcomp hUo hUc hVo hUV hUVc
  have hV : ∀ z ∈ V, connectedComponentIn (range f)ᶜ z = V :=
    hcomp hVo hVc hUo hUV.symm (union_comm U V ▸ hUVc)
  have hin : (range f).inside = U := by
    ext z
    refine ⟨fun ⟨hz, hb⟩ => ?_, fun hz =>
      ⟨show z ∈ (range f)ᶜ from hUVc ▸ Or.inl hz, (hU z hz).symm ▸ hUb⟩⟩
    rcases (hUVc ▸ hz : z ∈ U ∪ V) with h | h
    · exact h
    · exact absurd ((hV z h) ▸ hb) hVb
  have hout : (range f).outside = V := by
    ext z
    refine ⟨fun ⟨hz, hb⟩ => ?_, fun hz =>
      ⟨show z ∈ (range f)ᶜ from hUVc ▸ Or.inr hz, (hV z hz).symm ▸ hVb⟩⟩
    rcases (hUVc ▸ hz : z ∈ U ∪ V) with h | h
    · exact absurd ((hU z h) ▸ hUb) hb
    · exact h
  rw [hin, hout]
  exact ⟨hUo, hUc, hVo, hVc, hUf, hVf, hUb, hVb⟩

theorem isOpen_inside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) : IsOpen J.inside :=
  (inside_outside_of_isSimpleClosedCurve hJ).1

theorem isConnected_inside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    IsConnected J.inside :=
  (inside_outside_of_isSimpleClosedCurve hJ).2.1

theorem isBounded_inside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    Bornology.IsBounded J.inside :=
  (inside_outside_of_isSimpleClosedCurve hJ).2.2.2.2.2.2.1

theorem frontier_inside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    frontier J.inside = J :=
  (inside_outside_of_isSimpleClosedCurve hJ).2.2.2.2.1

theorem isOpen_outside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) : IsOpen J.outside :=
  (inside_outside_of_isSimpleClosedCurve hJ).2.2.1

theorem isConnected_outside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    IsConnected J.outside :=
  (inside_outside_of_isSimpleClosedCurve hJ).2.2.2.1

theorem not_isBounded_outside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    ¬ Bornology.IsBounded J.outside :=
  (inside_outside_of_isSimpleClosedCurve hJ).2.2.2.2.2.2.2

theorem frontier_outside_of_isSimpleClosedCurve (hJ : IsSimpleClosedCurve J) :
    frontier J.outside = J :=
  (inside_outside_of_isSimpleClosedCurve hJ).2.2.2.2.2.1

end Set
