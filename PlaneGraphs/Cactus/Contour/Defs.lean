module

public import PlaneGraphs.Cactus.Tour
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The contour at distance `ε` of a regular drawing of a cactus

Let `D` be a regular straight-line drawing of a finite connected cactus, with its outer face walk
`T`. The contour at distance `ε` follows the outer face walk at distance `ε` on the outer side: for
each outer dart, the offset segment parallel to its edge at distance `ε` on its right, then the
corner at its head, in the gap after the edge.

At a gap of angle `γ` at `v`, between the directions `e₁` of the incoming edge and `e₂ = e₁ e^{iγ}`
of the outgoing one, the offset lines meet on the bisector at `pos v + ε e₁ (cot (γ/2) + i)` when
`γ < π`; when `γ ≥ π` the offset segments end at the feet `pos v + ε i e₁` and `pos v − ε i e₂`,
joined by the arc of radius `ε` around `pos v`.

* `SimpleGraph.PlaneDrawing.udir`: the unit direction of an edge.
* `SimpleGraph.PlaneDrawing.gapAngle`: the angle of the gap after an edge, in `(0, 2π]`.
* `SimpleGraph.PlaneDrawing.cornerIn`, `cornerOut`, `cornerArc`: the end of the offset segment of
  the incoming dart, the start of that of the outgoing dart, and the arc between them.
* `SimpleGraph.PlaneDrawing.offsetSeg`: the offset segment of a dart of the outer face walk.
* `SimpleGraph.PlaneDrawing.contour`: the contour at distance `ε`.
* `SimpleGraph.PlaneDrawing.markPoint`: a point of the contour at the corner of a gap of each
  vertex.
* `SimpleGraph.PlaneDrawing.offsetMid`: the point at distance `ε` on the right of the middle of a
  dart.

## References

* E. A. Dinitz, A. V. Karzanov, M. V. Lomonosov, *On the structure of the system of minimum edge
  cuts of a graph*, in *Studies in Discrete Optimization* (A. A. Fridman, ed.), Nauka, Moscow, 1976,
  290-306 (in Russian), Section 7: the contour of a regular drawing of a cactus, the curve that
  bounds the drawing thickened and with the insides of its cycles filled, with one side for each
  edge of a cycle and two for each other edge. The construction and the proofs here are the
  package's own.
-/

@[expose] public noncomputable section

open Set Complex

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] (D : G.PlaneDrawing)

/-- The unit vector in the direction of the edge from `v` to `w`. -/
def udir (v w : V) : ℂ := D.dir v w / (‖D.dir v w‖ : ℂ)

/-- The angle of the gap at `v` after the edge to `u`: the counterclockwise angle from the
direction of `u` to the direction of the next neighbour, and `2π` when `u` is the only
neighbour. -/
def gapAngle (v u : V) : ℝ := 2 * Real.pi - ccwAngle (D.dir v (D.nextCCW v u)) (D.dir v u)

/-- The distance along the edges, in units of `ε`, from a vertex to the corner of a gap of angle
`γ`: `cot (γ / 2)` when `γ < π`, and `0` otherwise. -/
def cornerCot (γ : ℝ) : ℝ := max 0 (Real.cos (γ / 2) / Real.sin (γ / 2))

/-- The end at `v` of the offset segment at distance `ε` of the dart `(u, v)`. -/
def cornerIn (ε : ℝ) (v u : V) : ℂ :=
  D.pos v + ε * D.udir v u * (cornerCot (D.gapAngle v u) + I)

/-- The start at `v` of the offset segment at distance `ε` of the dart `(v, nextCCW v u)`. -/
def cornerOut (ε : ℝ) (v u : V) : ℂ :=
  D.pos v + ε * D.udir v (D.nextCCW v u) * (cornerCot (D.gapAngle v u) - I)

/-- The arc of radius `ε` around the point of `v` in the gap after the edge to `u`, from the foot
`pos v + ε i e₁` counterclockwise through the angle `γ − π`. It is empty when `γ < π`, and a point
when `γ = π`. -/
def cornerArc (ε : ℝ) (v u : V) : Set ℂ :=
  (fun φ : ℝ => D.pos v + ε * D.udir v u * (I * exp (φ * I))) '' Icc 0 (D.gapAngle v u - Real.pi)

/-- The offset segment at distance `ε` of the dart `T.dart k` of the outer face walk: from the
corner at its tail, in the gap after the previous dart, to the corner at its head. -/
def offsetSeg (T : D.OuterTour) (ε : ℝ) (k : ZMod T.len) : Set ℂ :=
  segment ℝ (D.cornerOut ε (T.dart (k - 1)).2 (T.dart (k - 1)).1)
    (D.cornerIn ε (T.dart k).2 (T.dart k).1)

/-- The contour at distance `ε`: the offset segments of the darts of the outer face walk, and the
arcs at the corners of the gaps that they pass. -/
def contour (T : D.OuterTour) (ε : ℝ) : Set ℂ :=
  ⋃ k, (D.offsetSeg T ε k ∪ D.cornerArc ε (T.dart k).2 (T.dart k).1)

/-- A point of the contour for each vertex `v`: the end of the offset segment of a dart of the
outer face walk with head `v`. -/
def markPoint (T : D.OuterTour) (ε : ℝ) (v : V) : ℂ :=
  open Classical in
  if h : ∃ k, (T.dart k).2 = v then D.cornerIn ε v (T.dart h.choose).1 else D.pos v

/-- The point at distance `ε` on the right of the middle of the dart `(u, v)`. -/
def offsetMid (ε : ℝ) (u v : V) : ℂ :=
  midpoint ℝ (D.pos u) (D.pos v) - ε * I * D.udir u v

end SimpleGraph.PlaneDrawing
