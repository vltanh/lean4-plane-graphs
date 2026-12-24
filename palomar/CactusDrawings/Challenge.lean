module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.ZMod.Basic

/-!
# Challenge: straight-line drawings of cactus graphs and their outer contours

A *cactus* is a connected graph in which every edge lies on at most one cycle.

## Conventions

* The plane is `ℂ`. A straight-line plane drawing `D : G.PlaneDrawing` places the vertices at
  distinct points `D.pos v` and draws each edge as the segment between the points of its ends; a
  segment contains no other vertex, and two segments meet at most in the point of a common end.
  `D.image` is the union of the points and the segments.
* The inside (outside) of a set `J` is the set of the points off `J` whose component in the
  complement of `J` is bounded (unbounded). `D.inside c` and `D.outside c` are those of the polygon
  of a cycle `c`. A drawing is regular (`IsRegular`) when no point of it lies inside a cycle.
* `ccwAngle a b ∈ [0, 2π)` is the counterclockwise angle from the direction of `a` to that of `b`,
  and `diskSector p r a b` the open sector of the disk of radius `r` at `p` from the direction of
  `a` counterclockwise to that of `b`. `D.nextCCW v u` is the neighbour of `v` after `u`
  counterclockwise, and `D.gap v u r` the sector at `v` between the edges to `u` and to it.
* A dart `(u, v)` is inner when, for a small radius, the gap at `v` after the edge to `u` lies
  inside a cycle through the edge, and outer otherwise. Keeping a face on the right, the dart
  `(u, v)` is followed by `(v, D.nextCCW v u)`. An outer face walk (`OuterTour`) lists the outer
  darts, each once, in a cyclic order in which each dart is followed in this way by the next.
* The open wedge at `p` around the direction of `d ≠ 0`, of opening angle `θ` and radius `δ`, is the
  set of the points `z ≠ p` with `dist z p < δ` and `|arg ((z - p) / d)| < θ / 2`. `Circle` is the
  unit circle of `ℂ`.

## Statements

* `isCactus_iff_subsingleton_inter`: a connected graph is a cactus exactly when two cycles with
  distinct subgraphs share at most one vertex.
* `exists_isRegular_image_subset_wedge`: a finite cactus has a regular drawing with a given vertex
  at a given point `p` and every other point inside a given open wedge at `p` of angle less than
  `π`.
* `isOuterDart_of_isBridge`, `isOuterDart_iff_not_isOuterDart`: both darts of a bridge are outer;
  in a regular drawing of a cactus, exactly one dart of an edge of a cycle is outer.
* `nonempty_outerTour`: a regular drawing of a finite cactus with at least two vertices has an outer
  face walk.
* `exists_contour`: for such a drawing and every `ε > 0`, the image of the circle under some
  injective continuous map misses the drawing, lies within `ε` of it and outside every cycle, and
  has the drawing and the inside of every cycle in its inside.

The definitions are copied word for word from the library `PlaneGraphs` by
`scripts/sync_challenge_defs.py`; the proofs are in `palomar/CactusDrawings/Solution.lean`.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS

section -- PlaneGraphs/Topology/Sector.lean
open Set Metric Real
namespace Complex

/-- The counterclockwise angle from the direction of `a` to the direction of `b`, in `[0, 2π)`. -/
def ccwAngle (a b : ℂ) : ℝ := toIcoMod two_pi_pos 0 (arg (b / a))

variable {a b c p : ℂ} {r s θ : ℝ}

/-- The open sector of the disk of radius `r` at `p` swept counterclockwise from the direction of
`a` to the direction of `b`. When `a` and `b` have the same direction, it is the punctured disk
without the ray of `a`. -/
def diskSector (p : ℂ) (r : ℝ) (a b : ℂ) : Set ℂ :=
  {z | dist z p < r ∧ z ≠ p ∧ 0 < ccwAngle a (z - p) ∧
    (ccwAngle a (z - p) < ccwAngle a b ∨ ccwAngle a b = 0)}

end Complex
end

section -- PlaneGraphs/Drawing/Straight.lean
open Set
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {f g : V → ℂ} {s s₁ s₂ : Set V} {u v w : V}

/-- The segment of an edge for a placement `f` of the vertices. -/
def straightSeg (f : V → ℂ) : Sym2 V → Set ℂ :=
  Sym2.lift ⟨fun u v => segment ℝ (f u) (f v), fun _ _ => segment_symm ℝ _ _⟩

/-- The points of the vertices of `s` and the segments of the edges of `G` inside `s`, for the
placement `f`. -/
def straightImageOn (G : SimpleGraph V) (f : V → ℂ) (s : Set V) : Set ℂ :=
  f '' s ∪ {z | ∃ u v, u ∈ s ∧ v ∈ s ∧ G.Adj u v ∧ z ∈ segment ℝ (f u) (f v)}

namespace Walk

/-- The union of the segments of the edges of a walk, for the placement `f`. -/
def straightPolygon (p : G.Walk u v) (f : V → ℂ) : Set ℂ := ⋃ e ∈ p.edges, straightSeg f e

end Walk
end SimpleGraph
end

section -- PlaneGraphs/Drawing/Defs.lean
namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- A straight-line plane drawing of `G`. -/
structure PlaneDrawing where
  /-- The point of a vertex. -/
  pos : V → ℂ
  injective : Function.Injective pos
  notMem_segment : ∀ ⦃u v w : V⦄, G.Adj u v → w ≠ u → w ≠ v → pos w ∉ segment ℝ (pos u) (pos v)
  segment_inter_subset : ∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
    segment ℝ (pos u) (pos v) ∩ segment ℝ (pos u') (pos v') ⊆ pos '' ({u, v} ∩ {u', v'})

end SimpleGraph
end

section -- PlaneGraphs/Drawing/Basic.lean
open Set
namespace SimpleGraph.PlaneDrawing
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (D : G.PlaneDrawing)

/-- The segment of an edge: for `s(u, v)`, the segment between the points of `u` and `v`. -/
def seg : Sym2 V → Set ℂ := straightSeg D.pos

/-- The image of the drawing: the points of the vertices and the segments of the edges. -/
protected def image : Set ℂ := G.straightImageOn D.pos univ

/-- The union of the segments of the edges of a walk; for a cycle, its polygon. -/
def polygon {u v : V} (p : G.Walk u v) : Set ℂ := p.straightPolygon D.pos

end SimpleGraph.PlaneDrawing
end

section -- PlaneGraphs/Topology/Inside.lean
open Set Topology
namespace Set
variable {X : Type*} [TopologicalSpace X] [Bornology X]

/-- The inside of `J`: the points off `J` whose connected component in the complement of `J` is
bounded. -/
def inside (J : Set X) : Set X := {z | z ∉ J ∧ Bornology.IsBounded (connectedComponentIn Jᶜ z)}

/-- The outside of `J`: the points off `J` whose connected component in the complement of `J` is
unbounded. -/
def outside (J : Set X) : Set X := {z | z ∉ J ∧ ¬ Bornology.IsBounded (connectedComponentIn Jᶜ z)}

end Set
end

section -- PlaneGraphs/Drawing/Cycle.lean
open Set
namespace SimpleGraph.PlaneDrawing
variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)
variable {u v w : V}

/-- The inside of the polygon of a walk: the points off the polygon whose component in its
complement is bounded. -/
def inside {u v : V} (p : G.Walk u v) : Set ℂ := (D.polygon p).inside

/-- The outside of the polygon of a walk: the points off the polygon whose component in its
complement is unbounded. -/
def outside {u v : V} (p : G.Walk u v) : Set ℂ := (D.polygon p).outside

variable {c : G.Walk u u}

/-- A drawing is regular when no point of it lies inside a cycle. -/
def IsRegular : Prop := ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → Disjoint D.image (D.inside c)

end SimpleGraph.PlaneDrawing
end

section -- PlaneGraphs/Drawing/Local.lean
open Set Metric Complex
namespace SimpleGraph.PlaneDrawing
variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing) {u v w x y a b : V}

/-- The direction of the edge from `v` to `w`. -/
def dir (v w : V) : ℂ := D.pos w - D.pos v

section Order
variable [Finite V]

/-- The next neighbour of `v` after `w` in the counterclockwise order: the neighbour other than `w`
whose direction makes the least counterclockwise angle with the direction of `w`, or `w` itself
when it is the only neighbour. -/
def nextCCW (v w : V) : V :=
  open Classical in if h : (G.neighborSet v \ {w}).Nonempty then
    (Set.Finite.exists_minimalFor (fun x => ccwAngle (D.dir v w) (D.dir v x)) _ (Set.toFinite _)
      h).choose
  else w

/-- The gap after the edge from `v` to `w`: the open sector of the disk of radius `r` at the point
of `v` between the directions of `w` and of the next neighbour counterclockwise. When `w` is the
only neighbour of `v`, it is the punctured disk without the segment of the edge. -/
def gap (v w : V) (r : ℝ) : Set ℂ := diskSector (D.pos v) r (D.dir v w) (D.dir v (D.nextCCW v w))

end Order
end SimpleGraph.PlaneDrawing
end

section -- PlaneGraphs/Cactus/Defs.lean
open Set
namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- A cactus: a connected graph in which every edge lies on at most one cycle, that is, two cycles
through a common edge have the same subgraph. -/
def IsCactus (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃u v : V⦄ (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle → c'.IsCycle →
    ∀ e ∈ c.edges, e ∈ c'.edges → c.toSubgraph = c'.toSubgraph

end SimpleGraph
end

section -- PlaneGraphs/Cactus/Tour.lean
open Set Complex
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

end SimpleGraph.PlaneDrawing
end

-- END SHARED DEFINITIONS

namespace CactusDrawingsChallenge

open Set SimpleGraph

theorem isCactus_iff_subsingleton_inter {V : Type*} {G : SimpleGraph V} :
    G.IsCactus ↔ G.Connected ∧ ∀ ⦃u v : V⦄ (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle →
      c'.IsCycle → c.toSubgraph ≠ c'.toSubgraph →
        (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  sorry

theorem exists_isRegular_image_subset_wedge {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) (r : V) (p d : ℂ) (hd : d ≠ 0) {θ δ : ℝ} (hθ : 0 < θ)
    (hθπ : θ < Real.pi) (hδ : 0 < δ) :
    ∃ D : G.PlaneDrawing, D.IsRegular ∧ D.pos r = p ∧
      D.image ⊆ insert p {z | z ≠ p ∧ dist z p < δ ∧ |Complex.arg ((z - p) / d)| < θ / 2} := by
  sorry

theorem isOuterDart_of_isBridge {V : Type*} [Finite V] {G : SimpleGraph V} (D : G.PlaneDrawing)
    {u v : V} (h : G.IsBridge s(u, v)) : D.IsOuterDart u v := by
  sorry

theorem isOuterDart_iff_not_isOuterDart {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) {D : G.PlaneDrawing} (hD : D.IsRegular) {w u v : V} {c : G.Walk w w}
    (hc : c.IsCycle) (he : s(u, v) ∈ c.edges) : D.IsOuterDart u v ↔ ¬ D.IsOuterDart v u := by
  sorry

theorem nonempty_outerTour {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsCactus) {D : G.PlaneDrawing} (hD : D.IsRegular) : Nonempty D.OuterTour := by
  sorry

theorem exists_contour {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsCactus) {D : G.PlaneDrawing} (hD : D.IsRegular) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧ Disjoint (range f) D.image ∧
      (∀ z ∈ range f, ∃ x ∈ D.image, dist z x ≤ ε) ∧ D.image ⊆ (range f).inside ∧
      ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle →
        D.inside c ⊆ (range f).inside ∧ range f ⊆ D.outside c := by
  sorry

end CactusDrawingsChallenge
