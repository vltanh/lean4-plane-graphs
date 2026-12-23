module

public import PlaneGraphs.Drawing.Cycle
public import PlaneGraphs.Topology.Cone

/-! # Drawings of the edges inside a set of vertices

A map `f : V → ℂ` draws the edges of `G` inside a set `s` of vertices when it places the vertices
of `s` at distinct points, and the segments of the edges with both ends in `s` meet no other vertex
of `s` and each other only in common ends. Such a drawing is regular when no point of it lies inside
the polygon of a cycle inside `s`.

Two drawings of disjoint sets with images in disjoint regions, joined by segments that meet each
region only at their ends, glue to a drawing of the union. The glued drawing is regular when each
cycle lies in one of the sets, or is handled separately, and each point of the drawing off one part
can leave the image of that part along a ray, which shows that the point is not inside a cycle of
that part.

* `SimpleGraph.imageOn G f s`: the points of the vertices of `s` and the segments of the edges
  inside `s`.
* `SimpleGraph.Walk.polygonOf`: the union of the segments of the edges of a walk.
* `SimpleGraph.IsPlaneOn G f s`, `SimpleGraph.IsRegularOn G f s`.
* `SimpleGraph.IsPlaneOn.union`, `SimpleGraph.IsRegularOn.union`: the gluing.
* `SimpleGraph.IsPlaneOn.toPlaneDrawing`: a drawing of the edges inside the set of all vertices is a
  straight-line plane drawing, regular when it is regular on that set.
-/

@[expose] public noncomputable section

open Set Complex

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {f g : V → ℂ} {s t s₁ s₂ : Set V} {u v w : V}

/-- The segment of an edge for a placement `f` of the vertices. -/
def segOf (f : V → ℂ) : Sym2 V → Set ℂ :=
  Sym2.lift ⟨fun u v => segment ℝ (f u) (f v), fun _ _ => segment_symm ℝ _ _⟩

@[simp]
theorem segOf_mk (f : V → ℂ) (u v : V) : segOf f s(u, v) = segment ℝ (f u) (f v) := rfl

variable (G) in
/-- The points of the vertices of `s` and the segments of the edges of `G` inside `s`, for the
placement `f`. -/
def imageOn (f : V → ℂ) (s : Set V) : Set ℂ :=
  f '' s ∪ {z | ∃ u v, u ∈ s ∧ v ∈ s ∧ G.Adj u v ∧ z ∈ segment ℝ (f u) (f v)}

theorem apply_mem_imageOn (hu : u ∈ s) : f u ∈ G.imageOn f s := Or.inl ⟨u, hu, rfl⟩

theorem segment_subset_imageOn (hu : u ∈ s) (hv : v ∈ s) (h : G.Adj u v) :
    segment ℝ (f u) (f v) ⊆ G.imageOn f s :=
  fun _ hz => Or.inr ⟨u, v, hu, hv, h, hz⟩

theorem imageOn_congr (h : EqOn f g s) : G.imageOn f s = G.imageOn g s := by
  simp only [imageOn]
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
theorem mem_imageOn_union {z : ℂ} (hz : z ∈ G.imageOn f (s₁ ∪ s₂)) :
    z ∈ G.imageOn f s₁ ∨ z ∈ G.imageOn f s₂ ∨
      ∃ u v, u ∈ s₁ ∧ v ∈ s₂ ∧ G.Adj u v ∧ z ∈ segment ℝ (f u) (f v) := by
  rcases hz with ⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, huv, hz⟩
  · rcases hu with hu | hu
    · exact Or.inl (apply_mem_imageOn hu)
    · exact Or.inr (Or.inl (apply_mem_imageOn hu))
  · rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl (segment_subset_imageOn hu hv huv hz)
    · exact Or.inr (Or.inr ⟨u, v, hu, hv, huv, hz⟩)
    · exact Or.inr (Or.inr ⟨v, u, hv, hu, huv.symm, by rwa [segment_symm]⟩)
    · exact Or.inr (Or.inl (segment_subset_imageOn hu hv huv hz))

/-- The image on a single vertex is its point. -/
theorem imageOn_singleton : G.imageOn f {u} = {f u} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 (apply_mem_imageOn rfl))
  rintro z (⟨a, rfl, rfl⟩ | ⟨a, b, rfl, rfl, h, -⟩)
  · rfl
  · exact (h.ne rfl).elim

namespace Walk

/-- The union of the segments of the edges of a walk, for the placement `f`. -/
def polygonOf (p : G.Walk u v) (f : V → ℂ) : Set ℂ := ⋃ e ∈ p.edges, segOf f e

theorem mem_polygonOf {p : G.Walk u v} {z : ℂ} :
    z ∈ p.polygonOf f ↔ ∃ e ∈ p.edges, z ∈ segOf f e := by
  simp only [polygonOf, mem_iUnion, exists_prop]

theorem polygonOf_congr {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (h : ∀ e, e ∈ p.edges ↔ e ∈ q.edges) : p.polygonOf f = q.polygonOf f := by
  simp only [polygonOf, h]

theorem polygonOf_eq_of_edges_eq_cons {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    {e : Sym2 V} (h : p.edges = e :: q.edges) : p.polygonOf f = segOf f e ∪ q.polygonOf f := by
  simp only [polygonOf, h, List.mem_cons, iUnion_iUnion_eq_or_left]

theorem polygonOf_cons (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).polygonOf f = segment ℝ (f u) (f v) ∪ p.polygonOf f :=
  polygonOf_eq_of_edges_eq_cons (edges_cons h p)

@[simp]
theorem polygonOf_nil : (nil : G.Walk u u).polygonOf f = ∅ := by
  simp only [polygonOf, edges_nil, List.not_mem_nil, iUnion_of_empty, iUnion_empty]

theorem polygonOf_concat (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).polygonOf f = p.polygonOf f ∪ segment ℝ (f v) (f w) := by
  ext z
  simp only [mem_union, mem_polygonOf, edges_concat, List.concat_eq_append, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨e, he | rfl, hz⟩
    · exact Or.inl ⟨e, he, hz⟩
    · exact Or.inr hz
  · rintro (⟨e, he, hz⟩ | hz)
    · exact ⟨e, Or.inl he, hz⟩
    · exact ⟨_, Or.inr rfl, hz⟩

theorem polygonOf_subset_imageOn {p : G.Walk u v} (hp : ∀ w ∈ p.support, w ∈ s) :
    p.polygonOf f ⊆ G.imageOn f s := by
  intro z hz
  obtain ⟨e, he, hz⟩ := mem_polygonOf.1 hz
  induction e using Sym2.ind with
  | _ a b =>
    exact segment_subset_imageOn (hp _ (p.fst_mem_support_of_mem_edges he))
      (hp _ (p.snd_mem_support_of_mem_edges he)) (p.adj_of_mem_edges he) hz

theorem polygonOf_congr_fun {p : G.Walk u v} (h : ∀ w ∈ p.support, f w = g w) :
    p.polygonOf f = p.polygonOf g := by
  simp only [polygonOf]
  refine iUnion₂_congr fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    rw [segOf_mk, segOf_mk, h a (p.fst_mem_support_of_mem_edges he),
      h b (p.snd_mem_support_of_mem_edges he)]

end Walk

variable (G) in
/-- The placement `f` draws the edges of `G` inside `s`: it is injective on `s`, the segment of an
edge inside `s` contains the point of no other vertex of `s`, and the segments of two distinct
edges inside `s` meet only in the point of a common end. -/
structure IsPlaneOn (f : V → ℂ) (s : Set V) : Prop where
  injOn : InjOn f s
  notMem_segment : ∀ ⦃u v w⦄, u ∈ s → v ∈ s → w ∈ s → G.Adj u v → w ≠ u → w ≠ v →
    f w ∉ segment ℝ (f u) (f v)
  segment_inter_subset : ∀ ⦃u v u' v'⦄, u ∈ s → v ∈ s → u' ∈ s → v' ∈ s → G.Adj u v →
    G.Adj u' v' → s(u, v) ≠ s(u', v') →
    segment ℝ (f u) (f v) ∩ segment ℝ (f u') (f v') ⊆ f '' ({u, v} ∩ {u', v'})

variable (G) in
/-- The drawing `f` of the edges inside `s` is regular: no point of it lies inside the polygon of a
cycle of `G` inside `s`. -/
def IsRegularOn (f : V → ℂ) (s : Set V) : Prop :=
  ∀ ⦃u⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ s) →
    Disjoint (G.imageOn f s) (c.polygonOf f).inside

theorem IsPlaneOn.congr (h : G.IsPlaneOn f s) (hfg : EqOn f g s) : G.IsPlaneOn g s := by
  refine ⟨h.injOn.congr hfg, fun u v w hu hv hw huv hwu hwv => ?_,
    fun u v u' v' hu hv hu' hv' h1 h2 hne => ?_⟩
  · rw [← hfg hu, ← hfg hv, ← hfg hw]
    exact h.notMem_segment hu hv hw huv hwu hwv
  · rw [← hfg hu, ← hfg hv, ← hfg hu', ← hfg hv']
    refine (h.segment_inter_subset hu hv hu' hv' h1 h2 hne).trans ?_
    rintro _ ⟨a, ha, rfl⟩
    have has : a ∈ s := by
      rcases ha.1 with rfl | rfl
      · exact hu
      · exact hv
    exact ⟨a, ha, (hfg has).symm⟩

theorem IsRegularOn.congr (h : G.IsRegularOn f s) (hfg : EqOn f g s) : G.IsRegularOn g s := by
  intro u c hc hcs
  rw [← imageOn_congr hfg, ← c.polygonOf_congr_fun fun w hw => hfg (hcs w hw)]
  exact h c hc hcs

/-- On a single vertex, every placement is a regular drawing. -/
theorem isPlaneOn_singleton : G.IsPlaneOn f {u} :=
  ⟨injOn_singleton f u, fun a b _ ha hb _ h => by
    rw [mem_singleton_iff] at ha hb; subst ha hb; exact (h.ne rfl).elim,
    fun a b _ _ ha hb _ _ h => by
      rw [mem_singleton_iff] at ha hb; subst ha hb; exact (h.ne rfl).elim⟩

theorem isRegularOn_singleton : G.IsRegularOn f {u} := by
  intro w c hc hcs
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h c' =>
    have h1 := hcs _ (Walk.start_mem_support _)
    have h2 := hcs _ (List.mem_cons_of_mem _ c'.start_mem_support)
    rw [mem_singleton_iff] at h1 h2
    subst h1 h2
    exact (h.ne rfl).elim

/-! ### Gluing -/

/-- Two drawings with images in disjoint regions glue to a drawing of the union, when the segments
of the edges between the two sets meet each region only at their ends and each other only in
common ends. -/
theorem IsPlaneOn.union (h₁ : G.IsPlaneOn f s₁) (h₂ : G.IsPlaneOn f s₂) {R₁ R₂ : Set ℂ}
    (hR₁ : G.imageOn f s₁ ⊆ R₁) (hR₂ : G.imageOn f s₂ ⊆ R₂) (hR : Disjoint R₁ R₂)
    (hc₁ : ∀ ⦃u v⦄, u ∈ s₁ → v ∈ s₂ → G.Adj u v → ∀ z ∈ segment ℝ (f u) (f v), z ∈ R₁ → z = f u)
    (hc₂ : ∀ ⦃u v⦄, u ∈ s₁ → v ∈ s₂ → G.Adj u v → ∀ z ∈ segment ℝ (f u) (f v), z ∈ R₂ → z = f v)
    (hcc : ∀ ⦃u v u' v'⦄, u ∈ s₁ → v ∈ s₂ → u' ∈ s₁ → v' ∈ s₂ → G.Adj u v → G.Adj u' v' →
      s(u, v) ≠ s(u', v') →
      segment ℝ (f u) (f v) ∩ segment ℝ (f u') (f v') ⊆ f '' ({u, v} ∩ {u', v'})) :
    G.IsPlaneOn f (s₁ ∪ s₂) := by
  have hf₁ : ∀ ⦃u⦄, u ∈ s₁ → f u ∈ R₁ := fun u hu => hR₁ (apply_mem_imageOn hu)
  have hf₂ : ∀ ⦃u⦄, u ∈ s₂ → f u ∈ R₂ := fun u hu => hR₂ (apply_mem_imageOn hu)
  have hs₁ : ∀ ⦃u v⦄, u ∈ s₁ → v ∈ s₁ → G.Adj u v → segment ℝ (f u) (f v) ⊆ R₁ :=
    fun u v hu hv h => (segment_subset_imageOn hu hv h).trans hR₁
  have hs₂ : ∀ ⦃u v⦄, u ∈ s₂ → v ∈ s₂ → G.Adj u v → segment ℝ (f u) (f v) ⊆ R₂ :=
    fun u v hu hv h => (segment_subset_imageOn hu hv h).trans hR₂
  have hnot : ∀ {z : ℂ}, z ∈ R₁ → z ∈ R₂ → False := fun h₁ h₂ => Set.disjoint_left.1 hR h₁ h₂
  -- the vertices on the segment of an edge are its ends
  have hvert : ∀ ⦃u v w⦄, u ∈ s₁ ∪ s₂ → v ∈ s₁ ∪ s₂ → w ∈ s₁ ∪ s₂ → G.Adj u v →
      f w ∈ segment ℝ (f u) (f v) → w = u ∨ w = v := by
    have hcw : ∀ ⦃u v w⦄, u ∈ s₁ → v ∈ s₂ → w ∈ s₁ ∪ s₂ → G.Adj u v →
        f w ∈ segment ℝ (f u) (f v) → w = u ∨ w = v := by
      intro u v w hu hv hw h hm
      rcases hw with hw | hw
      · exact Or.inl (h₁.injOn hw hu (hc₁ hu hv h _ hm (hf₁ hw)))
      · exact Or.inr (h₂.injOn hw hv (hc₂ hu hv h _ hm (hf₂ hw)))
    intro u v w hu hv hw h hm
    by_contra hne
    push Not at hne
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rcases hw with hw | hw
      · exact h₁.notMem_segment hu hv hw h hne.1 hne.2 hm
      · exact hnot (hs₁ hu hv h hm) (hf₂ hw)
    · rcases hcw hu hv hw h hm with h' | h'
      exacts [hne.1 h', hne.2 h']
    · rw [segment_symm] at hm
      rcases hcw hv hu hw h.symm hm with h' | h'
      exacts [hne.2 h', hne.1 h']
    · rcases hw with hw | hw
      · exact hnot (hf₁ hw) (hs₂ hu hv h hm)
      · exact h₂.notMem_segment hu hv hw h hne.1 hne.2 hm
  refine ⟨?_, fun u v w hu hv hw h hwu hwv hm => ?_, ?_⟩
  · intro u hu w hw huw
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · exact h₁.injOn hu hw huw
    · exact (hnot (hf₁ hu) (huw ▸ hf₂ hw)).elim
    · exact (hnot (huw ▸ hf₁ hw) (hf₂ hu)).elim
    · exact h₂.injOn hu hw huw
  · rcases hvert hu hv hw h hm with h' | h'
    exacts [hwu h', hwv h']
  -- the edges, oriented from `s₁` to `s₂` when they go between the two sets
  let typ : V → V → Prop := fun a b => (a ∈ s₁ ∧ b ∈ s₁) ∨ (a ∈ s₂ ∧ b ∈ s₂) ∨ (a ∈ s₁ ∧ b ∈ s₂)
  have hmem : ∀ ⦃a b⦄, typ a b → a ∈ s₁ ∪ s₂ ∧ b ∈ s₁ ∪ s₂ := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    exacts [⟨Or.inl ha, Or.inl hb⟩, ⟨Or.inr ha, Or.inr hb⟩, ⟨Or.inl ha, Or.inr hb⟩]
  have key : ∀ ⦃u v u' v'⦄, typ u v → typ u' v' → G.Adj u v → G.Adj u' v' →
      s(u, v) ≠ s(u', v') →
      segment ℝ (f u) (f v) ∩ segment ℝ (f u') (f v') ⊆ f '' ({u, v} ∩ {u', v'}) := by
    intro u v u' v' t t' h h' hne z ⟨hz, hz'⟩
    have hm := hmem t
    have hm' := hmem t'
    -- the point is the point of an end `w` of the second edge that lies on the first segment
    have end₁ : ∀ w, z = f w → (w = u' ∨ w = v') → w ∈ s₁ ∪ s₂ → z ∈ f '' ({u, v} ∩ {u', v'}) := by
      intro w hzw hw hws
      rw [hzw] at hz
      exact ⟨w, ⟨hvert hm.1 hm.2 hws h hz, hw⟩, hzw.symm⟩
    have end₂ : ∀ w, z = f w → (w = u ∨ w = v) → w ∈ s₁ ∪ s₂ → z ∈ f '' ({u, v} ∩ {u', v'}) := by
      intro w hzw hw hws
      rw [hzw] at hz'
      exact ⟨w, ⟨hw, hvert hm'.1 hm'.2 hws h' hz'⟩, hzw.symm⟩
    rcases t with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases t' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · exact h₁.segment_inter_subset hu hv hu' hv' h h' hne ⟨hz, hz'⟩
    · exact (hnot (hs₁ hu hv h hz) (hs₂ hu' hv' h' hz')).elim
    · exact end₁ u' (hc₁ hu' hv' h' z hz' (hs₁ hu hv h hz)) (Or.inl rfl) (Or.inl hu')
    · exact (hnot (hs₁ hu' hv' h' hz') (hs₂ hu hv h hz)).elim
    · exact h₂.segment_inter_subset hu hv hu' hv' h h' hne ⟨hz, hz'⟩
    · exact end₁ v' (hc₂ hu' hv' h' z hz' (hs₂ hu hv h hz)) (Or.inr rfl) (Or.inr hv')
    · exact end₂ u (hc₁ hu hv h z hz (hs₁ hu' hv' h' hz')) (Or.inl rfl) (Or.inl hu)
    · exact end₂ v (hc₂ hu hv h z hz (hs₂ hu' hv' h' hz')) (Or.inr rfl) (Or.inr hv)
    · exact hcc hu hv hu' hv' h h' hne ⟨hz, hz'⟩
  have hty : ∀ ⦃a b⦄, a ∈ s₁ ∪ s₂ → b ∈ s₁ ∪ s₂ → typ a b ∨ typ b a := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hb, ha⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨ha, hb⟩))
  intro u v u' v' hu hv hu' hv' h h' hne
  rcases hty hu hv with t | t <;> rcases hty hu' hv' with t' | t'
  · exact key t t' h h' hne
  · rw [segment_symm ℝ (f u'), pair_comm u' v']
    exact key t t' h h'.symm (by rwa [Sym2.eq_swap (a := v')])
  · rw [segment_symm ℝ (f u), pair_comm u v]
    exact key t t' h.symm h' (by rwa [Sym2.eq_swap (a := v)])
  · rw [segment_symm ℝ (f u), pair_comm u v, segment_symm ℝ (f u'), pair_comm u' v']
    exact key t t' h.symm h'.symm (by rwa [Sym2.eq_swap (a := v), Sym2.eq_swap (a := v')])

/-- Two regular drawings glue to a regular drawing of the union, when every cycle inside the union
lies in one of the sets or has no point of the drawing inside it, and every point of the drawing off
the image of one part can leave that image along a ray. -/
theorem IsRegularOn.union (h₁ : G.IsRegularOn f s₁) (h₂ : G.IsRegularOn f s₂)
    (hcyc : ∀ ⦃u⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ s₁ ∪ s₂) →
      (∀ w ∈ c.support, w ∈ s₁) ∨ (∀ w ∈ c.support, w ∈ s₂) ∨
        Disjoint (G.imageOn f (s₁ ∪ s₂)) (c.polygonOf f).inside)
    (he₁ : ∀ z ∈ G.imageOn f (s₁ ∪ s₂), z ∉ G.imageOn f s₁ →
      ∃ w : ℂ, w ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → z + t * w ∉ G.imageOn f s₁)
    (he₂ : ∀ z ∈ G.imageOn f (s₁ ∪ s₂), z ∉ G.imageOn f s₂ →
      ∃ w : ℂ, w ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → z + t * w ∉ G.imageOn f s₂) :
    G.IsRegularOn f (s₁ ∪ s₂) := by
  intro u c hc hcs
  have key : ∀ {t : Set V}, G.IsRegularOn f t → (∀ w ∈ c.support, w ∈ t) →
      (∀ z ∈ G.imageOn f (s₁ ∪ s₂), z ∉ G.imageOn f t →
        ∃ w : ℂ, w ≠ 0 ∧ ∀ t' : ℝ, 0 ≤ t' → z + t' * w ∉ G.imageOn f t) →
      Disjoint (G.imageOn f (s₁ ∪ s₂)) (c.polygonOf f).inside := by
    intro t ht hct he
    rw [Set.disjoint_left]
    intro z hz hzi
    by_cases hzt : z ∈ G.imageOn f t
    · exact Set.disjoint_left.1 (ht c hc hct) hzt hzi
    · obtain ⟨w, hw, hray⟩ := he z hz hzt
      exact Set.notMem_inside_of_ray hw
        (fun t' ht' hm => hray t' ht' (c.polygonOf_subset_imageOn hct hm)) hzi
  rcases hcyc c hc hcs with h | h | h
  · exact key h₁ h he₁
  · exact key h₂ h he₂
  · exact h

/-! ### Plane drawings -/

/-- A drawing of the edges inside the set of all vertices is a straight-line plane drawing. -/
def IsPlaneOn.toPlaneDrawing (h : G.IsPlaneOn f univ) : G.PlaneDrawing where
  pos := f
  injective := fun _ _ huv => h.injOn (mem_univ _) (mem_univ _) huv
  notMem_segment := fun _ _ _ huv hwu hwv =>
    h.notMem_segment trivial trivial trivial huv hwu hwv
  segment_inter_subset := fun _ _ _ _ huv hu'v' hne =>
    h.segment_inter_subset trivial trivial trivial trivial huv hu'v' hne

@[simp]
theorem IsPlaneOn.pos_toPlaneDrawing (h : G.IsPlaneOn f univ) : h.toPlaneDrawing.pos = f := rfl

theorem IsPlaneOn.image_toPlaneDrawing (h : G.IsPlaneOn f univ) :
    h.toPlaneDrawing.image = G.imageOn f univ := by
  ext z
  rw [PlaneDrawing.mem_image]
  simp only [imageOn, mem_union, mem_image, mem_univ, true_and, mem_ofPred_eq,
    pos_toPlaneDrawing]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨e, he, hz⟩)
    · exact Or.inl ⟨v, rfl⟩
    · induction e using Sym2.ind with
      | _ a b => exact Or.inr ⟨a, b, he, hz⟩
  · rintro (⟨v, rfl⟩ | ⟨a, b, hab, hz⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨s(a, b), hab, hz⟩

theorem IsPlaneOn.polygon_toPlaneDrawing (h : G.IsPlaneOn f univ) (p : G.Walk u v) :
    h.toPlaneDrawing.polygon p = p.polygonOf f := rfl

theorem IsPlaneOn.isRegular_toPlaneDrawing (h : G.IsPlaneOn f univ) (hr : G.IsRegularOn f univ) :
    h.toPlaneDrawing.IsRegular := by
  intro u c hc
  rw [h.image_toPlaneDrawing, PlaneDrawing.inside, h.polygon_toPlaneDrawing]
  exact hr c hc fun _ _ => mem_univ _

end SimpleGraph
