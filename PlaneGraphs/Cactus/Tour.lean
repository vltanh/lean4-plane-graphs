module

public import PlaneGraphs.Cactus.Defs
public import Mathlib.Data.ZMod.Defs

/-! # The outer face walk of a regular drawing of a cactus

A dart of a graph is an ordered pair of adjacent vertices. In a straight-line plane drawing, the
face permutation maps the dart `(u, v)` to `(v, w)`, where `w` is the neighbour of `v` after `u`
counterclockwise: it follows the boundary of a face, keeping the face on the right. A dart is inner
when its right side near its head lies inside a cycle through its edge, and outer otherwise.

In a regular drawing of a finite connected cactus, the inner darts of a cycle run around it in one
direction, and the outer darts form a single orbit of the face permutation: the outer face walk,
which passes along every bridge twice, once in each direction, and along every edge of a cycle
once, on the outer side.

* `SimpleGraph.PlaneDrawing.IsInnerDart`, `SimpleGraph.PlaneDrawing.IsOuterDart`.
* `SimpleGraph.PlaneDrawing.OuterTour`: the outer darts listed once each in the order of the face
  permutation.
* `SimpleGraph.PlaneDrawing.IsRegular.nonempty_outerTour`: a regular drawing of a finite connected
  cactus with at least two vertices has an outer face walk.
-/

@[expose] public section

open Set

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] (D : G.PlaneDrawing)

/-- The dart `(u, v)` is inner when its right side near its head lies inside a cycle through its
edge: for some radius, the gap at `v` after the edge to `u` lies inside a cycle that contains the
edge `s(u, v)`. -/
def IsInnerDart (u v : V) : Prop :=
  ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ s(u, v) ∈ c.edges ∧ ∃ r > 0, D.gap v u r ⊆ D.inside c

/-- The dart `(u, v)` is outer when it is not inner. -/
def IsOuterDart (u v : V) : Prop := ¬ D.IsInnerDart u v

/-- The outer face walk of a regular drawing of a cactus: the outer darts, listed once each in the
order of the face permutation. -/
structure OuterTour where
  /-- The number of outer darts. -/
  len : ℕ
  len_pos : 0 < len
  /-- The outer darts, in the order of the face permutation. -/
  dart : ZMod len → V × V
  adj : ∀ i, G.Adj (dart i).1 (dart i).2
  succ : ∀ i, dart (i + 1) = ((dart i).2, D.nextCCW (dart i).2 (dart i).1)
  injective : Function.Injective dart
  outer : ∀ i, D.IsOuterDart (dart i).1 (dart i).2
  surj : ∀ u v, G.Adj u v → D.IsOuterDart u v → ∃ i, dart i = (u, v)

variable {D}

/-- A regular drawing of a finite connected cactus with at least two vertices has an outer face
walk: the outer darts form a single orbit of the face permutation. -/
theorem IsRegular.nonempty_outerTour (hG : G.IsCactus) (hD : D.IsRegular) [Nontrivial V] :
    Nonempty (OuterTour D) := by
  sorry

end SimpleGraph.PlaneDrawing
