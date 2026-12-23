module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Straight-line plane drawings

A straight-line plane drawing of a simple graph places its vertices at distinct points of `ℂ` and
draws each edge as the segment between the points of its ends, so that a segment contains no other
vertex and two segments meet at most in the point of a common end.

* `SimpleGraph.PlaneDrawing G`.
-/

@[expose] public section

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
