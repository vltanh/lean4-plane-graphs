module

public import PlaneGraphs.Cactus.Defs

/-! # Drawings of a cactus inside a wedge

Every finite cactus has a regular straight-line plane drawing with a given vertex at a given point
and every other point of the drawing inside a given open wedge at that point, of any opening angle
less than `π` and any radius.

* `Complex.wedge p d θ δ`: the open wedge at `p` around the direction `d`, of opening angle `θ` and
  radius `δ`.
* `SimpleGraph.IsCactus.exists_isRegular_image_subset_wedge`: the drawing inside a wedge.
* `SimpleGraph.IsCactus.exists_isRegular`: every finite cactus has a regular drawing.
-/

@[expose] public section

open Set Real

namespace Complex

/-- The open wedge at `p` around the direction of `d`, of opening angle `θ` and radius `δ`: the
points `z ≠ p` at distance less than `δ` from `p` whose direction from `p` makes an angle less than
`θ / 2` with the direction of `d`. -/
def wedge (p d : ℂ) (θ δ : ℝ) : Set ℂ :=
  {z | z ≠ p ∧ dist z p < δ ∧ |arg ((z - p) / d)| < θ / 2}

end Complex

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A finite cactus has a regular drawing with the vertex `r` at the point `p` and every other point
of the drawing in the open wedge at `p` around the direction `d`, of opening angle `θ < π` and
radius `δ`. -/
theorem IsCactus.exists_isRegular_image_subset_wedge [Finite V] (hG : G.IsCactus) (r : V)
    (p d : ℂ) (hd : d ≠ 0) {θ δ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) (hδ : 0 < δ) :
    ∃ D : G.PlaneDrawing, D.IsRegular ∧ D.pos r = p ∧
      D.image ⊆ insert p (Complex.wedge p d θ δ) := by
  sorry

/-- Every finite cactus has a regular drawing. -/
theorem IsCactus.exists_isRegular [Finite V] (hG : G.IsCactus) :
    ∃ D : G.PlaneDrawing, D.IsRegular := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨D, hD, -⟩ := hG.exists_isRegular_image_subset_wedge r 0 1 one_ne_zero
    (div_pos pi_pos two_pos) (half_lt_self pi_pos) one_pos
  exact ⟨D, hD⟩

end SimpleGraph
