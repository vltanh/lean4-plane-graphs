module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Straight-line placements of the vertices of a graph

A map `f : V → ℂ` places the vertices of a graph in the plane, and each edge is drawn as the segment
between the points of its ends. The definitions take any placement, injective or not; a
straight-line plane drawing (`SimpleGraph.PlaneDrawing`) is a placement with the conditions of a
plane drawing, and its segments, image and polygons are those defined here.

* `SimpleGraph.straightSeg f`: the segment of an edge.
* `SimpleGraph.straightImageOn G f s`: the points of the vertices of `s` and the segments of the
  edges inside `s`.
* `SimpleGraph.Walk.straightPolygon p f`: the union of the segments of the edges of a walk.
-/

@[expose] public noncomputable section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {f g : V → ℂ} {s s₁ s₂ : Set V} {u v w : V}

/-- The segment of an edge for a placement `f` of the vertices. -/
def straightSeg (f : V → ℂ) : Sym2 V → Set ℂ :=
  Sym2.lift ⟨fun u v => segment ℝ (f u) (f v), fun _ _ => segment_symm ℝ _ _⟩

@[simp]
theorem straightSeg_mk (f : V → ℂ) (u v : V) : straightSeg f s(u, v) = segment ℝ (f u) (f v) := rfl

/-- The points of the vertices of `s` and the segments of the edges of `G` inside `s`, for the
placement `f`. -/
def straightImageOn (G : SimpleGraph V) (f : V → ℂ) (s : Set V) : Set ℂ :=
  f '' s ∪ {z | ∃ u v, u ∈ s ∧ v ∈ s ∧ G.Adj u v ∧ z ∈ segment ℝ (f u) (f v)}

theorem apply_mem_straightImageOn (hu : u ∈ s) : f u ∈ G.straightImageOn f s := Or.inl ⟨u, hu, rfl⟩

theorem segment_subset_straightImageOn (hu : u ∈ s) (hv : v ∈ s) (h : G.Adj u v) :
    segment ℝ (f u) (f v) ⊆ G.straightImageOn f s :=
  fun _ hz => Or.inr ⟨u, v, hu, hv, h, hz⟩

theorem straightImageOn_congr (h : EqOn f g s) : G.straightImageOn f s = G.straightImageOn g s := by
  simp only [straightImageOn]
  rw [h.image_eq]
  congr 1
  ext z
  constructor
  · rintro ⟨a, b, ha, hb, hab, hz⟩
    exact ⟨a, b, ha, hb, hab, by rwa [← h ha, ← h hb]⟩
  · rintro ⟨a, b, ha, hb, hab, hz⟩
    exact ⟨a, b, ha, hb, hab, by rwa [h ha, h hb]⟩

/-- A point of the image of a union lies in the image of one part, or on a segment between the
parts. -/
theorem mem_straightImageOn_union {z : ℂ} (hz : z ∈ G.straightImageOn f (s₁ ∪ s₂)) :
    z ∈ G.straightImageOn f s₁ ∨ z ∈ G.straightImageOn f s₂ ∨
      ∃ u v, u ∈ s₁ ∧ v ∈ s₂ ∧ G.Adj u v ∧ z ∈ segment ℝ (f u) (f v) := by
  rcases hz with ⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, huv, hz⟩
  · rcases hu with hu | hu
    · exact Or.inl (apply_mem_straightImageOn hu)
    · exact Or.inr (Or.inl (apply_mem_straightImageOn hu))
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl (segment_subset_straightImageOn hu hv huv hz)
    · exact Or.inr (Or.inr ⟨u, v, hu, hv, huv, hz⟩)
    · exact Or.inr (Or.inr ⟨v, u, hv, hu, huv.symm, by rwa [segment_symm]⟩)
    · exact Or.inr (Or.inl (segment_subset_straightImageOn hu hv huv hz))

/-- The image on a single vertex is its point. -/
theorem straightImageOn_singleton : G.straightImageOn f {u} = {f u} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 (apply_mem_straightImageOn rfl))
  rintro z (⟨a, rfl, rfl⟩ | ⟨a, b, rfl, rfl, h, -⟩)
  · rfl
  · exact (h.ne rfl).elim

namespace Walk

/-- The union of the segments of the edges of a walk, for the placement `f`. -/
def straightPolygon (p : G.Walk u v) (f : V → ℂ) : Set ℂ := ⋃ e ∈ p.edges, straightSeg f e

theorem mem_straightPolygon {p : G.Walk u v} {z : ℂ} :
    z ∈ p.straightPolygon f ↔ ∃ e ∈ p.edges, z ∈ straightSeg f e := by
  simp only [straightPolygon, mem_iUnion, exists_prop]

theorem straightPolygon_congr {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (h : ∀ e, e ∈ p.edges ↔ e ∈ q.edges) : p.straightPolygon f = q.straightPolygon f := by
  simp only [straightPolygon, h]

theorem straightPolygon_eq_of_edges_eq_cons {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    {e : Sym2 V} (h : p.edges = e :: q.edges) :
    p.straightPolygon f = straightSeg f e ∪ q.straightPolygon f := by
  simp only [straightPolygon, h, List.mem_cons, iUnion_iUnion_eq_or_left]

theorem straightPolygon_cons (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).straightPolygon f = segment ℝ (f u) (f v) ∪ p.straightPolygon f :=
  straightPolygon_eq_of_edges_eq_cons (edges_cons h p)

@[simp]
theorem straightPolygon_nil : (nil : G.Walk u u).straightPolygon f = ∅ := by
  simp only [straightPolygon, edges_nil, List.not_mem_nil, iUnion_of_empty, iUnion_empty]

theorem straightPolygon_append (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).straightPolygon f = p.straightPolygon f ∪ q.straightPolygon f := by
  simp only [straightPolygon, edges_append, List.mem_append, iUnion_or, iUnion_union_distrib]

theorem straightPolygon_concat (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).straightPolygon f = p.straightPolygon f ∪ segment ℝ (f v) (f w) := by
  ext z
  simp only [mem_union, mem_straightPolygon, edges_concat, List.concat_eq_append, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨e, he | rfl, hz⟩
    · exact Or.inl ⟨e, he, hz⟩
    · exact Or.inr hz
  · rintro (⟨e, he, hz⟩ | hz)
    · exact ⟨e, Or.inl he, hz⟩
    · exact ⟨_, Or.inr rfl, hz⟩

theorem straightPolygon_subset_straightImageOn {p : G.Walk u v} (hp : ∀ w ∈ p.support, w ∈ s) :
    p.straightPolygon f ⊆ G.straightImageOn f s := by
  intro z hz
  obtain ⟨e, he, hz⟩ := mem_straightPolygon.1 hz
  induction e using Sym2.ind with
  | _ a b =>
    exact segment_subset_straightImageOn (hp _ (p.fst_mem_support_of_mem_edges he))
      (hp _ (p.snd_mem_support_of_mem_edges he)) (p.adj_of_mem_edges he) hz

theorem straightPolygon_congr_fun {p : G.Walk u v} (h : ∀ w ∈ p.support, f w = g w) :
    p.straightPolygon f = p.straightPolygon g := by
  simp only [straightPolygon]
  refine iUnion₂_congr fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [straightSeg_mk, straightSeg_mk, h a (p.fst_mem_support_of_mem_edges he),
      h b (p.snd_mem_support_of_mem_edges he)]

end Walk

end SimpleGraph
