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
* `Janiszewski.IsSimpleClosedCurve.exists_circle`: a simple closed curve is the image of the circle
  under an injective continuous map.
* `Janiszewski.IsSimpleClosedCurve.isOpen_inside`, `isConnected_inside`, `isBounded_inside`,
  `frontier_inside`, and the same for the outside, which is unbounded: the Jordan curve theorem in
  terms of the inside and the outside.

## References

* The definitions follow J. Harrison's `inside` and `outside` in the HOL Light library
  `Multivariate/topology.ml`.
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

/-- A preconnected set off `J` that meets the inside of `J` lies in it. -/
theorem IsPreconnected.subset_inside (hK : IsPreconnected K) (hKJ : Disjoint K J) (hz : z ∈ K)
    (hzi : z ∈ J.inside) : K ⊆ J.inside := by
  sorry

/-- A preconnected set off `J` that meets the outside of `J` lies in it. -/
theorem IsPreconnected.subset_outside (hK : IsPreconnected K) (hKJ : Disjoint K J) (hz : z ∈ K)
    (hzo : z ∈ J.outside) : K ⊆ J.outside := by
  sorry

namespace Janiszewski.IsSimpleClosedCurve

variable {J : Set ℂ}

/-- A simple closed curve is the image of the circle under an injective continuous map. -/
theorem exists_circle (hJ : IsSimpleClosedCurve J) :
    ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧ range f = J := by
  sorry

theorem isOpen_inside (hJ : IsSimpleClosedCurve J) : IsOpen J.inside := by
  sorry

theorem isConnected_inside (hJ : IsSimpleClosedCurve J) : IsConnected J.inside := by
  sorry

theorem isBounded_inside (hJ : IsSimpleClosedCurve J) : Bornology.IsBounded J.inside := by
  sorry

theorem frontier_inside (hJ : IsSimpleClosedCurve J) : frontier J.inside = J := by
  sorry

theorem isOpen_outside (hJ : IsSimpleClosedCurve J) : IsOpen J.outside := by
  sorry

theorem isConnected_outside (hJ : IsSimpleClosedCurve J) : IsConnected J.outside := by
  sorry

theorem not_isBounded_outside (hJ : IsSimpleClosedCurve J) : ¬ Bornology.IsBounded J.outside := by
  sorry

theorem frontier_outside (hJ : IsSimpleClosedCurve J) : frontier J.outside = J := by
  sorry

end Janiszewski.IsSimpleClosedCurve
