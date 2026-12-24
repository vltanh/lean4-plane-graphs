module

public import PlaneGraphs.Drawing.Defs
public import PlaneGraphs.Drawing.Straight
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Segments, polygons and the image of a straight-line plane drawing

The segments, the image and the polygons of a drawing are those of its placement of the vertices
(`PlaneGraphs/Drawing/Straight.lean`).

* `SimpleGraph.PlaneDrawing.seg`: the segment of an edge.
* `SimpleGraph.PlaneDrawing.image`: the points of the vertices and the segments of the edges;
  `SimpleGraph.PlaneDrawing.mem_image`, `SimpleGraph.PlaneDrawing.image_eq`: its points.
* `SimpleGraph.PlaneDrawing.polygon`: the union of the segments of the edges of a walk.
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
def seg : Sym2 V → Set ℂ := straightSeg D.pos

@[simp]
theorem seg_mk (u v : V) : D.seg s(u, v) = segment ℝ (D.pos u) (D.pos v) := rfl

/-- The image of the drawing: the points of the vertices and the segments of the edges. -/
protected def image : Set ℂ := G.straightImageOn D.pos univ

theorem mem_image {z : ℂ} : z ∈ D.image ↔ (∃ v, D.pos v = z) ∨ ∃ e ∈ G.edgeSet, z ∈ D.seg e := by
  simp only [PlaneDrawing.image, straightImageOn, mem_union, Set.mem_image, mem_univ, true_and,
    mem_ofPred_eq]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨a, b, hab, hz⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨s(a, b), hab, hz⟩
  · rintro (⟨v, rfl⟩ | ⟨e, he, hz⟩)
    · exact Or.inl ⟨v, rfl⟩
    · induction e using Sym2.ind with
      | _ a b => exact Or.inr ⟨a, b, he, hz⟩

/-- The image is the union of the points of the vertices and of the segments of the edges. -/
theorem image_eq : D.image = range D.pos ∪ ⋃ e ∈ G.edgeSet, D.seg e := by
  ext z
  simp only [D.mem_image, mem_union, mem_range, mem_iUnion, exists_prop]

theorem pos_mem_image (v : V) : D.pos v ∈ D.image := apply_mem_straightImageOn (mem_univ v)

theorem seg_subset_image {e : Sym2 V} (he : e ∈ G.edgeSet) : D.seg e ⊆ D.image := by
  induction e using Sym2.ind with
  | _ a b => exact segment_subset_straightImageOn (mem_univ a) (mem_univ b) he

theorem convex_seg (e : Sym2 V) : Convex ℝ (D.seg e) := by
  induction e using Sym2.ind with
  | h u v => exact convex_segment _ _

theorem isCompact_seg (e : Sym2 V) : IsCompact (D.seg e) := by
  induction e using Sym2.ind with
  | h u v =>
    rw [seg_mk, ← Path.range_segment]
    exact isCompact_range (Path.segment _ _).continuous

theorem seg_nonempty (e : Sym2 V) : (D.seg e).Nonempty := by
  induction e using Sym2.ind with
  | h u v => exact ⟨_, left_mem_segment ℝ _ _⟩

theorem isPathConnected_seg (e : Sym2 V) : IsPathConnected (D.seg e) :=
  (D.convex_seg e).isPathConnected (D.seg_nonempty e)

theorem isConnected_seg (e : Sym2 V) : IsConnected (D.seg e) :=
  (D.isPathConnected_seg e).isConnected

theorem pos_mem_seg {e : Sym2 V} {v : V} (h : v ∈ e) : D.pos v ∈ D.seg e := by
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.1 h with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- The point of a vertex lies on the segment of an edge only when it is an end of the edge. -/
theorem pos_mem_seg_iff {e : Sym2 V} (he : e ∈ G.edgeSet) {w : V} :
    D.pos w ∈ D.seg e ↔ w ∈ e := by
  refine ⟨fun h => ?_, D.pos_mem_seg⟩
  induction e using Sym2.ind with
  | h a b =>
    by_contra hw
    rw [Sym2.mem_iff, not_or] at hw
    exact D.notMem_segment he hw.1 hw.2 h

/-- The segments of two distinct edges meet only in the point of a common end. -/
theorem seg_inter_seg_subset {e e' : Sym2 V} (he : e ∈ G.edgeSet) (he' : e' ∈ G.edgeSet)
    (hne : e ≠ e') : D.seg e ∩ D.seg e' ⊆ D.pos '' {v | v ∈ e ∧ v ∈ e'} := by
  induction e using Sym2.ind with
  | h a b =>
    induction e' using Sym2.ind with
    | h a' b' =>
      refine (D.segment_inter_subset he he' hne).trans (image_mono fun x hx => ?_)
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hx
      simp only [mem_ofPred_eq, Sym2.mem_iff]
      exact hx

/-- The segments of two distinct edges at `v` meet only in the point of `v`. -/
theorem seg_inter_seg_of_adj {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    D.seg s(v, a) ∩ D.seg s(v, b) = {D.pos v} := by
  refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
    ⟨D.pos_mem_seg (Sym2.mem_mk_left _ _), D.pos_mem_seg (Sym2.mem_mk_left _ _)⟩)
  have hne : s(v, a) ≠ s(v, b) := fun h => hab (Sym2.congr_right.1 h)
  obtain ⟨x, ⟨hxa, hxb⟩, rfl⟩ := D.seg_inter_seg_subset ha hb hne hz
  rw [Sym2.mem_iff] at hxa hxb
  rcases hxa with rfl | rfl
  · rfl
  · rcases hxb with h | h
    · exact absurd h.symm ha.ne
    · exact absurd h hab

/-- The segments of two edges with no common end are disjoint. -/
theorem disjoint_seg_seg {e e' : Sym2 V} (he : e ∈ G.edgeSet) (he' : e' ∈ G.edgeSet)
    (h : ∀ v, v ∈ e → v ∉ e') : Disjoint (D.seg e) (D.seg e') := by
  have hne : e ≠ e' := by
    rintro rfl
    exact h _ (Sym2.out_fst_mem e) (Sym2.out_fst_mem e)
  rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := D.seg_inter_seg_subset he he' hne hz
  exact h x hx hx'

theorem isCompact_image [Finite V] : IsCompact D.image :=
  D.image_eq ▸ (finite_range D.pos).isCompact.union
    ((Set.toFinite G.edgeSet).isCompact_biUnion fun e _ => D.isCompact_seg e)

theorem isClosed_image [Finite V] : IsClosed D.image :=
  D.isCompact_image.isClosed

/-! ### The polygon of a walk -/

/-- The union of the segments of the edges of a walk; for a cycle, its polygon. -/
def polygon {u v : V} (p : G.Walk u v) : Set ℂ := p.straightPolygon D.pos

variable {u v w : V}

@[simp]
theorem polygon_nil : D.polygon (Walk.nil : G.Walk u u) = ∅ := Walk.straightPolygon_nil

theorem polygon_cons (h : G.Adj u v) (p : G.Walk v w) :
    D.polygon (Walk.cons h p) = D.seg s(u, v) ∪ D.polygon p :=
  Walk.straightPolygon_cons h p

theorem mem_polygon {p : G.Walk u v} {z : ℂ} : z ∈ D.polygon p ↔ ∃ e ∈ p.edges, z ∈ D.seg e :=
  Walk.mem_straightPolygon

/-- Two walks with the same edges have the same polygon. -/
theorem polygon_congr {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (h : ∀ e, e ∈ p.edges ↔ e ∈ q.edges) : D.polygon p = D.polygon q :=
  Walk.straightPolygon_congr h

theorem polygon_append (p : G.Walk u v) (q : G.Walk v w) :
    D.polygon (p.append q) = D.polygon p ∪ D.polygon q :=
  Walk.straightPolygon_append p q

theorem polygon_reverse (p : G.Walk u v) : D.polygon p.reverse = D.polygon p :=
  D.polygon_congr fun _ => by rw [Walk.edges_reverse, List.mem_reverse]

theorem polygon_rotate [DecidableEq V] {c : G.Walk u u} (h : v ∈ c.support) :
    D.polygon (c.rotate v h) = D.polygon c :=
  D.polygon_congr fun _ => (c.rotate_edges v h).mem_iff

theorem polygon_subset_image (p : G.Walk u v) : D.polygon p ⊆ D.image :=
  iUnion₂_subset fun _ he => D.seg_subset_image (p.edges_subset_edgeSet he)

theorem seg_subset_polygon {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) :
    D.seg e ⊆ D.polygon p :=
  fun _ hz => D.mem_polygon.2 ⟨e, he, hz⟩

theorem isCompact_polygon (p : G.Walk u v) : IsCompact (D.polygon p) :=
  (List.finite_toSet p.edges).isCompact_biUnion fun e _ => D.isCompact_seg e

theorem isClosed_polygon (p : G.Walk u v) : IsClosed (D.polygon p) :=
  (D.isCompact_polygon p).isClosed

/-- The polygon of a walk together with the point of its start is connected. -/
theorem isConnected_insert_polygon (p : G.Walk u v) :
    IsConnected (insert (D.pos u) (D.polygon p)) := by
  induction p with
  | nil => simpa only [polygon_nil, insert_empty_eq] using isConnected_singleton
  | @cons a b c h p ih =>
    have ha := D.pos_mem_seg (Sym2.mem_mk_left a b)
    have hb := D.pos_mem_seg (Sym2.mem_mk_right a b)
    rw [polygon_cons, ← insert_union, insert_eq_of_mem ha, ← insert_eq_of_mem (mem_union_left _ hb),
      ← union_insert]
    exact (D.isConnected_seg _).union ⟨D.pos b, hb, mem_insert _ _⟩ ih

/-- The point of the end of a walk lies on its polygon or is the point of its start. -/
theorem pos_mem_insert_polygon (p : G.Walk u v) : D.pos v ∈ insert (D.pos u) (D.polygon p) := by
  induction p with
  | nil => exact mem_insert _ _
  | @cons a b c h p ih =>
    rw [polygon_cons]
    rcases ih with h' | h'
    · exact mem_insert_of_mem _ (Or.inl (h' ▸ D.pos_mem_seg (Sym2.mem_mk_right a b)))
    · exact mem_insert_of_mem _ (Or.inr h')

theorem insert_polygon_subset_image (p : G.Walk u v) :
    insert (D.pos u) (D.polygon p) ⊆ D.image :=
  insert_subset (D.pos_mem_image u) (D.polygon_subset_image p)

theorem isConnected_image (hG : G.Connected) : IsConnected D.image := by
  obtain ⟨v₀⟩ := hG.nonempty
  refine ⟨⟨_, D.pos_mem_image v₀⟩, isPreconnected_of_forall (D.pos v₀) fun y hy => ?_⟩
  rcases D.mem_image.1 hy with ⟨w, rfl⟩ | ⟨e, he, hye⟩
  · obtain ⟨p⟩ := hG.preconnected v₀ w
    exact ⟨_, D.insert_polygon_subset_image p, mem_insert _ _, D.pos_mem_insert_polygon p,
      (D.isConnected_insert_polygon p).isPreconnected⟩
  · induction e using Sym2.ind with
    | h a b =>
      obtain ⟨p⟩ := hG.preconnected v₀ a
      refine ⟨_, union_subset (D.insert_polygon_subset_image p) (D.seg_subset_image he),
        Or.inl (mem_insert _ _), Or.inr hye, ((D.isConnected_insert_polygon p).union
          ⟨D.pos a, D.pos_mem_insert_polygon p, D.pos_mem_seg (Sym2.mem_mk_left a b)⟩
          (D.isConnected_seg _)).isPreconnected⟩

/-! ### Drawings of subgraphs -/

/-- The drawing of `H` given by a copy of `H` in `G`: each vertex at the point of its image. -/
protected def comap (f : Copy H G) : H.PlaneDrawing where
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
  induction e using Sym2.ind with
  | h a b => rfl

theorem image_comap_subset (f : Copy H G) : (D.comap f).image ⊆ D.image := by
  intro z hz
  rcases (D.comap f).mem_image.1 hz with ⟨w, rfl⟩ | ⟨e, he, hze⟩
  · exact D.pos_mem_image _
  · rw [comap_seg] at hze
    exact D.seg_subset_image (f.toHom.map_mem_edgeSet he) hze

/-- The drawing of a subgraph of `G` on the same vertices. -/
protected def restrict {G' : SimpleGraph V} (h : G' ≤ G) : G'.PlaneDrawing :=
  D.comap (Copy.ofLE G' G h)

@[simp]
theorem restrict_pos {G' : SimpleGraph V} (h : G' ≤ G) : (D.restrict h).pos = D.pos := rfl

@[simp]
theorem restrict_seg {G' : SimpleGraph V} (h : G' ≤ G) : (D.restrict h).seg = D.seg := rfl

theorem image_restrict_subset {G' : SimpleGraph V} (h : G' ≤ G) :
    (D.restrict h).image ⊆ D.image :=
  D.image_comap_subset _

/-- The drawing of the subgraph induced by `s`. -/
protected def induce (s : Set V) : (G.induce s).PlaneDrawing := D.comap (Copy.induce G s)

@[simp]
theorem induce_pos (s : Set V) (v : s) : (D.induce s).pos v = D.pos v := rfl

/-- The drawing of a subgraph. -/
protected def subgraph (G' : G.Subgraph) : G'.coe.PlaneDrawing := D.comap G'.coeCopy

@[simp]
theorem subgraph_pos (G' : G.Subgraph) (v : G'.verts) : (D.subgraph G').pos v = D.pos v := rfl

end SimpleGraph.PlaneDrawing
