module

public import PlaneGraphs.Drawing.Basic
public import PlaneGraphs.Topology.Inside
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # The polygon of a cycle, its inside and its outside

In a straight-line plane drawing, the segments of the edges of a path form an arc, and those of a
cycle a simple closed curve, the polygon of the cycle. By the Jordan curve theorem its complement
is the disjoint union of its inside, a bounded connected open set, and its outside, an unbounded
connected open set, each with the polygon as frontier.

* `SimpleGraph.PlaneDrawing.polygon`: the union of the segments of the edges of a walk.
* `SimpleGraph.PlaneDrawing.isArc_polygon`: the polygon of a path is an arc between the points of
  its ends.
* `SimpleGraph.PlaneDrawing.isSimpleClosedCurve_polygon`,
  `SimpleGraph.PlaneDrawing.exists_circle_polygon`: the polygon of a cycle is a simple closed curve,
  the image of the circle under an injective continuous map.
* `SimpleGraph.PlaneDrawing.inside`, `SimpleGraph.PlaneDrawing.outside`: the inside and the outside
  of the polygon of a walk, and the Jordan curve theorem for cycles.
* `SimpleGraph.PlaneDrawing.IsRegular`: no point of the drawing lies inside a cycle.

## References

* The Jordan curve theorem is ContinuumTheory's `exists_compl_range_circle_eq_union`.
-/

@[expose] public noncomputable section

open Set

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)

variable {u v w : V}

/-- The point of a vertex lies on the polygon of a walk with an edge exactly when the vertex lies
on the walk. -/
theorem pos_mem_polygon_iff {p : G.Walk u v} (hp : ¬ p.Nil) :
    D.pos w ∈ D.polygon p ↔ w ∈ p.support := by
  sorry

/-- The polygon of a path between distinct vertices is an arc between their points. -/
theorem isArc_polygon {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    IsArc (D.polygon p) (D.pos u) (D.pos v) := by
  sorry

/-- The polygon of a cycle is a simple closed curve. -/
theorem isSimpleClosedCurve_polygon {c : G.Walk u u} (hc : c.IsCycle) :
    Janiszewski.IsSimpleClosedCurve (D.polygon c) := by
  sorry

/-- The polygon of a cycle is the image of the circle under an injective continuous map. -/
theorem exists_circle_polygon {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧ range f = D.polygon c :=
  (D.isSimpleClosedCurve_polygon hc).exists_circle

/-! ### The inside and the outside of a cycle -/

/-- The inside of the polygon of a walk: the points off the polygon whose component in its
complement is bounded. -/
def inside {u v : V} (p : G.Walk u v) : Set ℂ := (D.polygon p).inside

/-- The outside of the polygon of a walk: the points off the polygon whose component in its
complement is unbounded. -/
def outside {u v : V} (p : G.Walk u v) : Set ℂ := (D.polygon p).outside

theorem disjoint_polygon_inside (p : G.Walk u v) : Disjoint (D.polygon p) (D.inside p) :=
  Set.disjoint_inside _

theorem disjoint_polygon_outside (p : G.Walk u v) : Disjoint (D.polygon p) (D.outside p) :=
  Set.disjoint_outside _

theorem disjoint_inside_outside (p : G.Walk u v) : Disjoint (D.inside p) (D.outside p) :=
  Set.disjoint_inside_outside _

theorem inside_union_outside (p : G.Walk u v) : D.inside p ∪ D.outside p = (D.polygon p)ᶜ :=
  Set.inside_union_outside _

variable {c : G.Walk u u}

theorem isOpen_inside (hc : c.IsCycle) : IsOpen (D.inside c) :=
  (D.isSimpleClosedCurve_polygon hc).isOpen_inside

theorem isConnected_inside (hc : c.IsCycle) : IsConnected (D.inside c) :=
  (D.isSimpleClosedCurve_polygon hc).isConnected_inside

theorem isBounded_inside (hc : c.IsCycle) : Bornology.IsBounded (D.inside c) :=
  (D.isSimpleClosedCurve_polygon hc).isBounded_inside

theorem frontier_inside (hc : c.IsCycle) : frontier (D.inside c) = D.polygon c :=
  (D.isSimpleClosedCurve_polygon hc).frontier_inside

theorem isOpen_outside (hc : c.IsCycle) : IsOpen (D.outside c) :=
  (D.isSimpleClosedCurve_polygon hc).isOpen_outside

theorem isConnected_outside (hc : c.IsCycle) : IsConnected (D.outside c) :=
  (D.isSimpleClosedCurve_polygon hc).isConnected_outside

theorem not_isBounded_outside (hc : c.IsCycle) : ¬ Bornology.IsBounded (D.outside c) :=
  (D.isSimpleClosedCurve_polygon hc).not_isBounded_outside

theorem frontier_outside (hc : c.IsCycle) : frontier (D.outside c) = D.polygon c :=
  (D.isSimpleClosedCurve_polygon hc).frontier_outside

/-! ### Regular drawings -/

/-- A drawing is regular when no point of it lies inside a cycle. -/
def IsRegular : Prop := ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → Disjoint D.image (D.inside c)

end SimpleGraph.PlaneDrawing
