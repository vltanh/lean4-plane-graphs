module

public import PlaneGraphs.Drawing.Cycle
public import PlaneGraphs.Topology.Sector

/-! # The drawing near a vertex

Near the point of a vertex, a straight-line plane drawing of a finite graph is the union of the
initial pieces of the segments of the edges at the vertex. The neighbours of a vertex are ordered
counterclockwise by the directions of these edges, and two consecutive edges bound an open sector
of a small disk, a gap, that no edge enters. The two edges of a cycle at one of its vertices cut a
small disk into two open sectors, one inside the cycle and the other outside it.

* `SimpleGraph.PlaneDrawing.exists_ball_inter_image_eq`: near a vertex the drawing is the union of
  the segments of the edges at the vertex.
* `SimpleGraph.PlaneDrawing.dir`: the direction of an edge at a vertex.
* `SimpleGraph.PlaneDrawing.nextCCW`: the next neighbour counterclockwise.
* `SimpleGraph.PlaneDrawing.bijOn_nextCCW`: it permutes the neighbours.
* `SimpleGraph.PlaneDrawing.gap`: the open sector between an edge and the next one
  counterclockwise, and `SimpleGraph.PlaneDrawing.exists_disjoint_gap_image`: a small gap meets no
  point of the drawing.
* `SimpleGraph.PlaneDrawing.exists_ball_diff_polygon_eq`: near a vertex of a cycle, the complement
  of the polygon is the union of the two sectors between the edges of the cycle at the vertex.
* `SimpleGraph.PlaneDrawing.exists_sector_subset_inside`: one of these sectors lies inside the
  cycle, the other outside it.
-/

@[expose] public noncomputable section

open Set Metric Complex

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing) {u v w x a b : V}

/-- The direction of the edge from `v` to `w`. -/
def dir (v w : V) : ℂ := D.pos w - D.pos v

theorem dir_ne_zero (h : v ≠ w) : D.dir v w ≠ 0 :=
  sub_ne_zero.2 fun h' => h (D.injective h'.symm)

/-- The segment of an edge at `v` lies on the ray from the point of `v` in the direction of the
edge. -/
theorem seg_subset_ray (v w : V) : D.seg s(v, w) ⊆ ray (D.pos v) (D.dir v w) :=
  segment_subset_ray _ _

/-- Distinct neighbours of `v` lie in distinct directions from `v`. -/
theorem ccwAngle_dir_pos (hw : G.Adj v w) (hx : G.Adj v x) (hwx : w ≠ x) :
    0 < ccwAngle (D.dir v w) (D.dir v x) := by
  sorry

/-- Near the point of a vertex, the drawing of a finite graph is the union of the segments of the
edges at the vertex. -/
theorem exists_ball_inter_image_eq [Finite V] (v : V) :
    ∃ r > 0, ball (D.pos v) r ∩ D.image =
      ball (D.pos v) r ∩ ({D.pos v} ∪ ⋃ w ∈ G.neighborSet v, D.seg s(v, w)) := by
  sorry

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

theorem adj_nextCCW (h : G.Adj v w) : G.Adj v (D.nextCCW v w) := by
  sorry

theorem nextCCW_eq_self_iff (h : G.Adj v w) : D.nextCCW v w = w ↔ G.neighborSet v = {w} := by
  sorry

theorem nextCCW_ne_self (hw : G.Adj v w) (hx : G.Adj v x) (hxw : x ≠ w) : D.nextCCW v w ≠ w := by
  sorry

/-- No neighbour of `v` lies strictly between `w` and `nextCCW v w` in the counterclockwise
order. -/
theorem ccwAngle_nextCCW_le (hx : G.Adj v x) (hxw : x ≠ w) :
    ccwAngle (D.dir v w) (D.dir v (D.nextCCW v w)) ≤ ccwAngle (D.dir v w) (D.dir v x) := by
  sorry

/-- `nextCCW v w` is the neighbour `x ≠ w` of `v` with no neighbour strictly between `w` and `x`
counterclockwise. -/
theorem nextCCW_eq_iff (hw : G.Adj v w) (hx : G.Adj v x) (hxw : x ≠ w) :
    D.nextCCW v w = x ↔ ∀ y, G.Adj v y → y ≠ w →
      ccwAngle (D.dir v w) (D.dir v x) ≤ ccwAngle (D.dir v w) (D.dir v y) := by
  sorry

/-- The next neighbour counterclockwise permutes the neighbours. -/
theorem bijOn_nextCCW (v : V) : BijOn (D.nextCCW v) (G.neighborSet v) (G.neighborSet v) := by
  sorry

/-- The gap after the edge from `v` to `w`: the open sector of the disk of radius `r` at the point
of `v` between the directions of `w` and of the next neighbour counterclockwise. When `w` is the
only neighbour of `v`, it is the punctured disk without the segment of the edge. -/
def gap (v w : V) (r : ℝ) : Set ℂ := sector (D.pos v) r (D.dir v w) (D.dir v (D.nextCCW v w))

theorem isOpen_gap (hw : G.Adj v w) (r : ℝ) : IsOpen (D.gap v w r) :=
  isOpen_sector (D.dir_ne_zero hw.ne)

theorem isConnected_gap (hw : G.Adj v w) {r : ℝ} (hr : 0 < r) : IsConnected (D.gap v w r) :=
  isConnected_sector (D.dir_ne_zero hw.ne) (D.dir_ne_zero (D.adj_nextCCW hw).ne) hr

/-- A small gap at `v` meets no point of the drawing. -/
theorem exists_disjoint_gap_image (v : V) :
    ∃ r > 0, ∀ w, G.Adj v w → Disjoint (D.gap v w r) D.image := by
  sorry

end Order

/-! ### The sectors of a cycle at a vertex -/

variable {c : G.Walk u u}

/-- Near a vertex `v` of a cycle, with neighbours `a` and `b` on the cycle, the complement of the
polygon is the union of the two open sectors between the directions of `a` and `b`. -/
theorem exists_ball_diff_polygon_eq (hc : c.IsCycle) (ha : s(v, a) ∈ c.edges)
    (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) :
    ∃ r > 0, ball (D.pos v) r \ D.polygon c =
      sector (D.pos v) r (D.dir v a) (D.dir v b) ∪ sector (D.pos v) r (D.dir v b) (D.dir v a) := by
  sorry

/-- Near a vertex `v` of a cycle, with neighbours `a` and `b` on the cycle, one of the two open
sectors between the directions of `a` and `b` lies inside the cycle and the other outside it. -/
theorem exists_sector_subset_inside (hc : c.IsCycle) (ha : s(v, a) ∈ c.edges)
    (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) :
    ∃ r > 0,
      (sector (D.pos v) r (D.dir v a) (D.dir v b) ⊆ D.inside c ∧
        sector (D.pos v) r (D.dir v b) (D.dir v a) ⊆ D.outside c) ∨
      (sector (D.pos v) r (D.dir v a) (D.dir v b) ⊆ D.outside c ∧
        sector (D.pos v) r (D.dir v b) (D.dir v a) ⊆ D.inside c) := by
  sorry

end SimpleGraph.PlaneDrawing
