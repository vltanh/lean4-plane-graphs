module

public import PlaneGraphs.Drawing.Defs
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Segments and the image of a straight-line plane drawing

* `SimpleGraph.PlaneDrawing.seg`: the segment of an edge.
* `SimpleGraph.PlaneDrawing.image`: the points of the vertices and the segments of the edges.
* `SimpleGraph.PlaneDrawing.isCompact_seg`, `isConnected_seg`: segments are compact and connected.
* `SimpleGraph.PlaneDrawing.seg_inter_seg_subset`: the segments of two distinct edges meet only in
  the point of a common end.
* `SimpleGraph.PlaneDrawing.isCompact_image`: the image of a drawing of a finite graph is compact.
* `SimpleGraph.PlaneDrawing.isConnected_image`: the image of a drawing of a connected graph is
  connected.
* `SimpleGraph.PlaneDrawing.comap`, `restrict`, `induce`, `subgraph`: the drawing of a copy of a
  graph, of a subgraph on the same vertices, of an induced subgraph and of a subgraph.
-/

@[expose] public noncomputable section

open Set

namespace SimpleGraph.PlaneDrawing

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (D : G.PlaneDrawing)

/-- The segment of an edge: for `s(u, v)`, the segment between the points of `u` and `v`. -/
def seg : Sym2 V → Set ℂ :=
  Sym2.lift ⟨fun u v => segment ℝ (D.pos u) (D.pos v), fun _ _ => segment_symm ℝ _ _⟩

@[simp]
theorem seg_mk (u v : V) : D.seg s(u, v) = segment ℝ (D.pos u) (D.pos v) := rfl

/-- The image of the drawing: the points of the vertices and the segments of the edges. -/
def image : Set ℂ := range D.pos ∪ ⋃ e ∈ G.edgeSet, D.seg e

theorem mem_image {z : ℂ} : z ∈ D.image ↔ (∃ v, D.pos v = z) ∨ ∃ e ∈ G.edgeSet, z ∈ D.seg e := by
  simp only [image, mem_union, mem_range, mem_iUnion, exists_prop]

theorem pos_mem_image (v : V) : D.pos v ∈ D.image := Or.inl (mem_range_self v)

theorem seg_subset_image {e : Sym2 V} (he : e ∈ G.edgeSet) : D.seg e ⊆ D.image :=
  fun _ hz => Or.inr (mem_biUnion he hz)

theorem convex_seg (e : Sym2 V) : Convex ℝ (D.seg e) := by
  sorry

theorem isCompact_seg (e : Sym2 V) : IsCompact (D.seg e) := by
  sorry

theorem isPathConnected_seg (e : Sym2 V) : IsPathConnected (D.seg e) := by
  sorry

theorem isConnected_seg (e : Sym2 V) : IsConnected (D.seg e) :=
  (D.isPathConnected_seg e).isConnected

theorem pos_mem_seg {e : Sym2 V} {v : V} (h : v ∈ e) : D.pos v ∈ D.seg e := by
  sorry

/-- The point of a vertex lies on the segment of an edge only when it is an end of the edge. -/
theorem pos_mem_seg_iff {e : Sym2 V} (he : e ∈ G.edgeSet) {w : V} : D.pos w ∈ D.seg e ↔ w ∈ e := by
  sorry

/-- The segments of two distinct edges meet only in the point of a common end. -/
theorem seg_inter_seg_subset {e e' : Sym2 V} (he : e ∈ G.edgeSet) (he' : e' ∈ G.edgeSet)
    (hne : e ≠ e') : D.seg e ∩ D.seg e' ⊆ D.pos '' {v | v ∈ e ∧ v ∈ e'} := by
  sorry

/-- The segments of two distinct edges at `v` meet only in the point of `v`. -/
theorem seg_inter_seg_of_adj {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    D.seg s(v, a) ∩ D.seg s(v, b) = {D.pos v} := by
  sorry

/-- The segments of two edges with no common end are disjoint. -/
theorem disjoint_seg_seg {e e' : Sym2 V} (he : e ∈ G.edgeSet) (he' : e' ∈ G.edgeSet)
    (h : ∀ v, v ∈ e → v ∉ e') : Disjoint (D.seg e) (D.seg e') := by
  sorry

theorem isCompact_image [Finite V] : IsCompact D.image := by
  sorry

theorem isClosed_image [Finite V] : IsClosed D.image :=
  D.isCompact_image.isClosed

theorem isConnected_image (hG : G.Connected) : IsConnected D.image := by
  sorry

/-! ### Drawings of subgraphs -/

/-- The drawing of `H` given by a copy of `H` in `G`: each vertex at the point of its image. -/
def comap (f : Copy H G) : H.PlaneDrawing where
  pos := D.pos ∘ f
  injective := D.injective.comp f.injective
  notMem_segment := fun _ _ _ h hwu hwv =>
    D.notMem_segment (f.toHom.map_adj h) (f.injective.ne hwu) (f.injective.ne hwv)
  segment_inter_subset := fun u v u' v' h h' hne => by
    have hne' : s(f u, f v) ≠ s(f u', f v') := fun h'' => hne <| by
      rw [← Sym2.map_mk, ← Sym2.map_mk] at h''
      exact Sym2.map.injective f.injective h''
    refine (D.segment_inter_subset (f.toHom.map_adj h) (f.toHom.map_adj h') hne').trans ?_
    rw [← image_pair, ← image_pair, ← image_inter f.injective, image_image]
    exact Subset.rfl

@[simp]
theorem comap_pos (f : Copy H G) (w : W) : (D.comap f).pos w = D.pos (f w) := rfl

theorem comap_seg (f : Copy H G) (e : Sym2 W) : (D.comap f).seg e = D.seg (e.map f) := by
  sorry

theorem image_comap_subset (f : Copy H G) : (D.comap f).image ⊆ D.image := by
  sorry

/-- The drawing of a subgraph of `G` on the same vertices. -/
def restrict {G' : SimpleGraph V} (h : G' ≤ G) : G'.PlaneDrawing := D.comap (Copy.ofLE G' G h)

@[simp]
theorem restrict_pos {G' : SimpleGraph V} (h : G' ≤ G) : (D.restrict h).pos = D.pos := rfl

@[simp]
theorem restrict_seg {G' : SimpleGraph V} (h : G' ≤ G) : (D.restrict h).seg = D.seg := rfl

theorem image_restrict_subset {G' : SimpleGraph V} (h : G' ≤ G) : (D.restrict h).image ⊆ D.image :=
  D.image_comap_subset _

/-- The drawing of the subgraph induced by `s`. -/
def induce (s : Set V) : (G.induce s).PlaneDrawing := D.comap (Copy.induce G s)

@[simp]
theorem induce_pos (s : Set V) (v : s) : (D.induce s).pos v = D.pos v := rfl

/-- The drawing of a subgraph. -/
def subgraph (G' : G.Subgraph) : G'.coe.PlaneDrawing := D.comap G'.coeCopy

@[simp]
theorem subgraph_pos (G' : G.Subgraph) (v : G'.verts) : (D.subgraph G').pos v = D.pos v := rfl

end SimpleGraph.PlaneDrawing
