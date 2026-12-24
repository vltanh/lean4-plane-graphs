module

public import PlaneGraphs.Drawing.Basic
public import PlaneGraphs.Topology.Inside
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # The polygon of a cycle, its inside and its outside

In a straight-line plane drawing, the segments of the edges of a path form an arc, and those of a
cycle a simple closed curve, the polygon of the cycle (`SimpleGraph.PlaneDrawing.polygon`, in
`PlaneGraphs/Drawing/Basic.lean`). By the Jordan curve theorem its complement
is the disjoint union of its inside, a bounded connected open set, and its outside, an unbounded
connected open set, each with the polygon as frontier.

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
* E. A. Dinitz, A. V. Karzanov, M. V. Lomonosov, *On the structure of the system of minimum edge
  cuts of a graph*, in *Studies in Discrete Optimization* (A. A. Fridman, ed.), Nauka, Moscow, 1976,
  290-306 (in Russian), Section 7: regular drawings, those with no point inside a cycle. The proofs
  here are the package's own.
-/

@[expose] public noncomputable section

open Set

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)

variable {u v w : V}

omit D in
private theorem mem_support_of_mem_edges {p : G.Walk v w} {e : Sym2 V} (he : e ∈ p.edges) {y : V}
    (hy : y ∈ e) : y ∈ p.support := by
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact p.fst_mem_support_of_mem_edges he
    · exact p.snd_mem_support_of_mem_edges he

/-- The point of a vertex lies on the polygon of a walk with an edge exactly when the vertex lies
on the walk. -/
theorem pos_mem_polygon_iff {p : G.Walk u v} (hp : ¬ p.Nil) :
    D.pos w ∈ D.polygon p ↔ w ∈ p.support := by
  rw [mem_polygon, Walk.mem_support_iff_exists_mem_edges_of_not_nil hp]
  exact exists_congr fun e => and_congr_right fun he =>
    D.pos_mem_seg_iff (p.edges_subset_edgeSet he)

/-- The segment of an edge between distinct vertices is an arc between their points. -/
theorem isArc_seg {a b : V} (hab : a ≠ b) : IsArc (D.seg s(a, b)) (D.pos a) (D.pos b) := by
  rw [seg_mk, ← Path.range_segment]
  exact (Path.segment _ _).isArc_range (Path.segment_injective_of_ne (D.injective.ne hab))

/-- A point of the segment of an edge `s(a, b)` on the polygon of a walk with an edge that does
not pass through `a` is the point of `b`. -/
theorem seg_inter_polygon_subset {a b : V} (h : G.Adj a b) {p : G.Walk v w}
    (ha : a ∉ p.support) : D.seg s(a, b) ∩ D.polygon p ⊆ {D.pos b} := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨e, he, hze⟩ := D.mem_polygon.1 hz'
  have hne : s(a, b) ≠ e := by
    rintro rfl
    exact ha (p.fst_mem_support_of_mem_edges he)
  obtain ⟨y, ⟨hy, hye⟩, rfl⟩ := D.seg_inter_seg_subset h (p.edges_subset_edgeSet he) hne ⟨hz, hze⟩
  rcases Sym2.mem_iff.1 hy with rfl | rfl
  · exact absurd (mem_support_of_mem_edges he hye) ha
  · rfl

/-- The polygon of a path between distinct vertices is an arc between their points. -/
theorem isArc_polygon {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    IsArc (D.polygon p) (D.pos u) (D.pos v) := by
  induction p with
  | nil => exact absurd rfl huv
  | @cons a b c h q ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [polygon_cons]
    by_cases hbc : b = c
    · subst hbc
      have hq : q = Walk.nil := (hp.1.nil_iff_eq.2 rfl).eq_nil
      subst hq
      rw [polygon_nil, union_empty]
      exact D.isArc_seg h.ne
    · have hqn : ¬ q.Nil := Walk.not_nil_of_ne hbc
      refine (D.isArc_seg h.ne).union (ih hp.1 hbc) (Subset.antisymm
        (D.seg_inter_polygon_subset h hp.2) ?_)
      rw [singleton_subset_iff]
      exact ⟨D.pos_mem_seg (Sym2.mem_mk_right a b),
        (D.pos_mem_polygon_iff hqn).2 q.start_mem_support⟩

/-- The polygon of a cycle is a simple closed curve: the segment of its first edge and the polygon
of the rest, a path, are two arcs between the same points that meet only in these points. -/
theorem isSimpleClosedCurve_polygon {c : G.Walk u u} (hc : c.IsCycle) :
    Janiszewski.IsSimpleClosedCurve (D.polygon c) := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ x _ h p =>
    rw [Walk.cons_isCycle_iff] at hc
    have hxu : x ≠ u := h.ne.symm
    have hpn : ¬ p.Nil := Walk.not_nil_of_ne hxu
    refine ⟨D.pos u, D.pos x, D.seg s(u, x), D.polygon p, D.isArc_seg h.ne,
      (D.isArc_polygon hc.1 hxu).symm, Subset.antisymm ?_ ?_, (D.polygon_cons h p).symm⟩
    · rintro z ⟨hz, hz'⟩
      obtain ⟨e, he, hze⟩ := D.mem_polygon.1 hz'
      have hne : s(u, x) ≠ e := by
        rintro rfl
        exact hc.2 he
      obtain ⟨y, ⟨hy, -⟩, rfl⟩ :=
        D.seg_inter_seg_subset h (p.edges_subset_edgeSet he) hne ⟨hz, hze⟩
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨⟨D.pos_mem_seg (Sym2.mem_mk_left u x),
          (D.pos_mem_polygon_iff hpn).2 p.end_mem_support⟩,
        ⟨D.pos_mem_seg (Sym2.mem_mk_right u x),
          (D.pos_mem_polygon_iff hpn).2 p.start_mem_support⟩⟩

/-- The polygon of a cycle is the image of the circle under an injective continuous map. -/
theorem exists_circle_polygon {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧ range f = D.polygon c :=
  exists_circle_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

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
  isOpen_inside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

theorem isConnected_inside (hc : c.IsCycle) : IsConnected (D.inside c) :=
  isConnected_inside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

theorem isBounded_inside (hc : c.IsCycle) : Bornology.IsBounded (D.inside c) :=
  isBounded_inside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

theorem frontier_inside (hc : c.IsCycle) : frontier (D.inside c) = D.polygon c :=
  frontier_inside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

theorem isOpen_outside (hc : c.IsCycle) : IsOpen (D.outside c) :=
  isOpen_outside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

theorem isConnected_outside (hc : c.IsCycle) : IsConnected (D.outside c) :=
  isConnected_outside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

theorem not_isBounded_outside (hc : c.IsCycle) : ¬ Bornology.IsBounded (D.outside c) :=
  not_isBounded_outside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

theorem frontier_outside (hc : c.IsCycle) : frontier (D.outside c) = D.polygon c :=
  frontier_outside_of_isSimpleClosedCurve (D.isSimpleClosedCurve_polygon hc)

/-! ### Regular drawings -/

/-- A drawing is regular when no point of it lies inside a cycle. -/
def IsRegular : Prop := ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → Disjoint D.image (D.inside c)

end SimpleGraph.PlaneDrawing
