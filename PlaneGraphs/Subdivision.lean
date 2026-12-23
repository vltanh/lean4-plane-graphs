module

public import PlaneGraphs.Cactus.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Subdivisions of a graph

A subdivision of `H` in `G` (a topological minor) maps the vertices of `H` injectively to vertices
of `G`, its branch vertices, and each edge of `H` to a path of `G` between the branch vertices of
its ends, so that the paths of distinct edges meet only in common ends, and no path passes through
another branch vertex.

* `SimpleGraph.Subdivision H G`.
* `SimpleGraph.Subdivision.mapWalk`: the walk of `G` through the paths of the edges of a walk of
  `H`; `SimpleGraph.Subdivision.isPath_mapWalk`, `SimpleGraph.Subdivision.isCycle_mapWalk`: it maps
  paths to paths and cycles to cycles.
* `SimpleGraph.Subdivision.exists_isCycle`: two cycles of `H` with distinct subgraphs and two common
  vertices give two such cycles of `G`.
* `SimpleGraph.Subdivision.exists_isCycle_of_complete_or_bipartite`: a graph with a subdivision of
  `K₅` or of `K₃,₃` has two cycles with distinct subgraphs and two common vertices.
* `SimpleGraph.IsCactus.isEmpty_subdivision_complete`,
  `SimpleGraph.IsCactus.isEmpty_subdivision_bipartite`: a cactus has no subdivision of `K₅` or of
  `K₃,₃`.

## References

* K. Kuratowski, *Sur le problème des courbes gauches en topologie*, Fund. Math. 15 (1930),
  271-283: subdivisions of `K₅` and `K₃,₃`.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subdivision of `H` in `G`: an injective map of the vertices of `H` to vertices of `G` and, for
each edge of `H`, a path of `G` between the images of its ends, avoiding the images of the other
vertices, such that the paths of distinct edges meet only in images of vertices. -/
structure Subdivision (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- The branch vertex of each vertex of `H`. -/
  toEmbedding : W ↪ V
  /-- The path of an edge of `H`. -/
  path : ∀ ⦃a b : W⦄, H.Adj a b → G.Walk (toEmbedding a) (toEmbedding b)
  isPath : ∀ ⦃a b : W⦄ (h : H.Adj a b), (path h).IsPath
  path_symm : ∀ ⦃a b : W⦄ (h : H.Adj a b), path h.symm = (path h).reverse
  notMem_support : ∀ ⦃a b : W⦄ (h : H.Adj a b) (c : W), c ≠ a → c ≠ b →
    toEmbedding c ∉ (path h).support
  mem_range_of_mem_support : ∀ ⦃a b a' b' : W⦄ (h : H.Adj a b) (h' : H.Adj a' b'),
    s(a, b) ≠ s(a', b') → ∀ x ∈ (path h).support, x ∈ (path h').support → x ∈ range toEmbedding

namespace Subdivision

variable (f : Subdivision H G)

omit f in
private theorem support_eq_cons {u v : V} (p : G.Walk u v) : p.support = u :: p.support.tail := by
  cases p <;> rfl

omit f in
private theorem start_notMem_support_tail {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [support_eq_cons, List.nodup_cons] at h
  exact h.1

/-- The paths of two distinct edges of `H` meet only in the branch vertices of common ends. -/
theorem exists_eq_of_mem_support {a b a' b' : W} (h : H.Adj a b) (h' : H.Adj a' b')
    (hne : s(a, b) ≠ s(a', b')) {x : V} (hx : x ∈ (f.path h).support)
    (hx' : x ∈ (f.path h').support) :
    ∃ c, x = f.toEmbedding c ∧ (c = a ∨ c = b) ∧ (c = a' ∨ c = b') := by
  obtain ⟨c, rfl⟩ := f.mem_range_of_mem_support h h' hne x hx hx'
  refine ⟨c, rfl, ?_, ?_⟩
  · by_contra hc
    rw [not_or] at hc
    exact f.notMem_support h c hc.1 hc.2 hx
  · by_contra hc
    rw [not_or] at hc
    exact f.notMem_support h' c hc.1 hc.2 hx'

/-- The walk of `G` through the paths of the edges of a walk of `H`. -/
def mapWalk : ∀ {a b : W}, H.Walk a b → G.Walk (f.toEmbedding a) (f.toEmbedding b)
  | _, _, .nil => .nil
  | _, _, .cons h p => (f.path h).append (mapWalk p)

@[simp]
theorem mapWalk_nil {a : W} : f.mapWalk (Walk.nil : H.Walk a a) = Walk.nil := rfl

@[simp]
theorem mapWalk_cons {a b c : W} (h : H.Adj a b) (p : H.Walk b c) :
    f.mapWalk (Walk.cons h p) = (f.path h).append (f.mapWalk p) := rfl

theorem length_le_length_mapWalk {a b : W} (p : H.Walk a b) :
    p.length ≤ (f.mapWalk p).length := by
  induction p with
  | nil => exact le_rfl
  | @cons a b c h p ih =>
    rw [mapWalk_cons, Walk.length_append, Walk.length_cons]
    have : 1 ≤ (f.path h).length := by
      rcases Nat.eq_zero_or_pos (f.path h).length with h0 | h0
      · exact absurd (f.toEmbedding.injective (Walk.eq_of_length_eq_zero h0)) h.ne
      · exact h0
    omega

theorem apply_mem_support_mapWalk {a b c : W} (p : H.Walk a b) (hc : c ∈ p.support) :
    f.toEmbedding c ∈ (f.mapWalk p).support := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hc
    rw [hc]
    exact Walk.start_mem_support _
  | @cons a b d h p ih =>
    rw [Walk.support_cons, List.mem_cons] at hc
    rw [mapWalk_cons, Walk.mem_support_append_iff]
    rcases hc with rfl | hc
    · exact Or.inl (Walk.start_mem_support _)
    · exact Or.inr (ih hc)

theorem exists_of_mem_support_mapWalk {a b : W} (p : H.Walk a b) {x : V}
    (hx : x ∈ (f.mapWalk p).support) : x = f.toEmbedding a ∨
      ∃ (a' b' : W) (h : H.Adj a' b'), s(a', b') ∈ p.edges ∧ x ∈ (f.path h).support := by
  induction p with
  | nil =>
    rw [mapWalk_nil, Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl hx
  | @cons a b d h p ih =>
    rw [mapWalk_cons, Walk.mem_support_append_iff] at hx
    refine Or.inr ?_
    rcases hx with hx | hx
    · exact ⟨a, b, h, by rw [Walk.edges_cons]; exact List.mem_cons_self, hx⟩
    · rcases ih hx with rfl | ⟨a', b', h', he, hx'⟩
      · exact ⟨a, b, h, by rw [Walk.edges_cons]; exact List.mem_cons_self,
          Walk.end_mem_support _⟩
      · exact ⟨a', b', h', by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he, hx'⟩

theorem exists_of_mem_edges_mapWalk {a b : W} (p : H.Walk a b) {g : Sym2 V}
    (hg : g ∈ (f.mapWalk p).edges) :
    ∃ (a' b' : W) (h : H.Adj a' b'), s(a', b') ∈ p.edges ∧ g ∈ (f.path h).edges := by
  induction p with
  | nil => simp at hg
  | @cons a b d h p ih =>
    rw [mapWalk_cons, Walk.edges_append, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ⟨a, b, h, by rw [Walk.edges_cons]; exact List.mem_cons_self, hg⟩
    · obtain ⟨a', b', h', he, hg'⟩ := ih hg
      exact ⟨a', b', h', by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he, hg'⟩

theorem edges_path_subset_edges_mapWalk {a b a' b' : W} (p : H.Walk a b) (h : H.Adj a' b')
    (he : s(a', b') ∈ p.edges) : (f.path h).edges ⊆ (f.mapWalk p).edges := by
  induction p with
  | nil => simp at he
  | @cons a b d h₀ p ih =>
    rw [mapWalk_cons, Walk.edges_append]
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.subset_append_left _ _
      · intro g hg
        refine List.mem_append_left _ ?_
        rw [show h = h₀.symm from rfl, f.path_symm, Walk.edges_reverse, List.mem_reverse] at hg
        exact hg
    · exact fun g hg => List.mem_append_right _ (ih he hg)

/-- The walk through the paths of the edges of a path is a path. -/
theorem isPath_mapWalk {a b : W} {p : H.Walk a b} (hp : p.IsPath) : (f.mapWalk p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons a b d h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [mapWalk_cons, Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(f.isPath h).support_nodup, (ih hp.1).support_nodup.tail, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxb : x ≠ f.toEmbedding b := fun h' =>
      start_notMem_support_tail (ih hp.1) (h' ▸ hy)
    rcases f.exists_of_mem_support_mapWalk p (List.mem_of_mem_tail hy) with
      h' | ⟨a', b', h', he, hx'⟩
    · exact hxb h'
    have hne : s(a, b) ≠ s(a', b') := by
      rintro heq
      exact hp.2 (p.fst_mem_support_of_mem_edges (by rw [heq]; exact he))
    obtain ⟨c, rfl, hc, hc'⟩ := f.exists_eq_of_mem_support h h' hne hx hx'
    rcases hc with rfl | rfl
    · rcases hc' with rfl | rfl
      · exact hp.2 (p.fst_mem_support_of_mem_edges he)
      · exact hp.2 (p.snd_mem_support_of_mem_edges he)
    · exact hxb rfl

/-- The walk through the paths of the edges of a cycle is a cycle. -/
theorem isCycle_mapWalk {a : W} {C : H.Walk a a} (hC : C.IsCycle) : (f.mapWalk C).IsCycle := by
  cases C with
  | nil => exact absurd hC Walk.not_isCycle_nil
  | @cons _ b _ h p =>
    have h3 := hC.three_le_length
    rw [Walk.cons_isCycle_iff] at hC
    rw [mapWalk_cons]
    refine (f.isPath h).isCycle_append (f.isPath_mapWalk hC.1) ?_ (Or.inr ?_)
    · intro x hx hy
      have hxa : x ≠ f.toEmbedding a := fun h' =>
        start_notMem_support_tail (f.isPath h) (h' ▸ hx)
      have hxb : x ≠ f.toEmbedding b := fun h' =>
        start_notMem_support_tail (f.isPath_mapWalk hC.1) (h' ▸ hy)
      rcases f.exists_of_mem_support_mapWalk p (List.mem_of_mem_tail hy) with
        h' | ⟨a', b', h', he, hx'⟩
      · exact hxb h'
      have hne : s(a, b) ≠ s(a', b') := fun heq => hC.2 (by rw [heq]; exact he)
      obtain ⟨c, rfl, hc, -⟩ :=
        f.exists_eq_of_mem_support h h' hne (List.mem_of_mem_tail hx) hx'
      rcases hc with rfl | rfl
      · exact hxa rfl
      · exact hxb rfl
    · rw [Walk.length_cons] at h3
      exact lt_of_lt_of_le (by omega) (f.length_le_length_mapWalk p)

/-- An edge of a walk of `H` that is not on another walk gives an edge of `G` on the walk through
its paths and not on the walk through the paths of the other: the first edge of its path. -/
theorem exists_mem_edges_mapWalk_notMem {a b c d : W} (p : H.Walk a b) (q : H.Walk c d)
    {e : Sym2 W} (he : e ∈ p.edges) (he' : e ∉ q.edges) :
    ∃ g ∈ (f.mapWalk p).edges, g ∉ (f.mapWalk q).edges := by
  induction e using Sym2.ind with
  | h a' b' =>
    have h : H.Adj a' b' := p.adj_of_mem_edges he
    have hne : f.toEmbedding a' ≠ f.toEmbedding b' := f.toEmbedding.injective.ne h.ne
    obtain ⟨x, h₁, r, hr⟩ := Walk.not_nil_iff.1 (Walk.not_nil_of_ne (p := f.path h) hne)
    have hg : s(f.toEmbedding a', x) ∈ (f.path h).edges := by
      rw [hr, Walk.edges_cons]; exact List.mem_cons_self
    refine ⟨_, f.edges_path_subset_edges_mapWalk p h he hg, fun hg' => ?_⟩
    obtain ⟨a'', b'', h'', he'', hg''⟩ := f.exists_of_mem_edges_mapWalk q hg'
    have hne' : s(a', b') ≠ s(a'', b'') := fun heq => he' (heq ▸ he'')
    obtain ⟨c₁, hc₁, hc₁', hc₁''⟩ := f.exists_eq_of_mem_support h h'' hne'
      ((f.path h).fst_mem_support_of_mem_edges hg) ((f.path h'').fst_mem_support_of_mem_edges hg'')
    obtain ⟨c₂, hc₂, hc₂', hc₂''⟩ := f.exists_eq_of_mem_support h h'' hne'
      ((f.path h).snd_mem_support_of_mem_edges hg) ((f.path h'').snd_mem_support_of_mem_edges hg'')
    have hc₁a : c₁ = a' := f.toEmbedding.injective hc₁.symm
    have hc₂b : c₂ = b' := by
      rcases hc₂' with rfl | rfl
      · exact absurd (hc₂ ▸ h₁.ne.symm) (by simp)
      · rfl
    subst hc₁a hc₂b
    refine hne' ((Sym2.mem_and_mem_iff h.ne).1 ⟨?_, ?_⟩).symm
    · rcases hc₁'' with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    · rcases hc₂'' with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _

omit f in
/-- Two cycles with the same edges have the same subgraph. -/
private theorem toSubgraph_eq_of_edges {X : Type*} {K : SimpleGraph X} {u v : X} {C : K.Walk u u}
    {D : K.Walk v v} (hC : C.IsCycle) (hD : D.IsCycle) (h : ∀ e, e ∈ C.edges ↔ e ∈ D.edges) :
    C.toSubgraph = D.toSubgraph := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext w
    rw [Walk.mem_verts_toSubgraph, Walk.mem_verts_toSubgraph,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil hC.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil hD.not_nil]
    simp only [h]
  · ext a b
    rw [← SimpleGraph.Subgraph.mem_edgeSet, ← SimpleGraph.Subgraph.mem_edgeSet,
      Walk.mem_edges_toSubgraph, Walk.mem_edges_toSubgraph, h]

include f in
/-- If `H` has two cycles with distinct subgraphs and two common vertices, so has every graph with
a subdivision of `H`: the walks through the paths of their edges. -/
theorem exists_isCycle {a b : W} (C : H.Walk a a) (C' : H.Walk b b)
    (hC : C.IsCycle) (hC' : C'.IsCycle) (hne : C.toSubgraph ≠ C'.toSubgraph)
    (hint : ¬ (C.toSubgraph.verts ∩ C'.toSubgraph.verts).Subsingleton) :
    ∃ (u v : V) (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle ∧ c'.IsCycle ∧
      c.toSubgraph ≠ c'.toSubgraph ∧ ¬ (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  refine ⟨_, _, f.mapWalk C, f.mapWalk C', f.isCycle_mapWalk hC, f.isCycle_mapWalk hC', ?_, ?_⟩
  · -- An edge on one cycle of `H` and not on the other.
    have hedge : ∃ e, (e ∈ C.edges ∧ e ∉ C'.edges) ∨ (e ∈ C'.edges ∧ e ∉ C.edges) := by
      by_contra hno
      push Not at hno
      exact hne (toSubgraph_eq_of_edges hC hC' fun e => ⟨(hno e).1, (hno e).2⟩)
    intro heq
    obtain ⟨e, ⟨he, he'⟩ | ⟨he, he'⟩⟩ := hedge
    · obtain ⟨g, hg, hg'⟩ := f.exists_mem_edges_mapWalk_notMem C C' he he'
      exact hg' (by rwa [← Walk.mem_edges_toSubgraph, ← heq, Walk.mem_edges_toSubgraph])
    · obtain ⟨g, hg, hg'⟩ := f.exists_mem_edges_mapWalk_notMem C' C he he'
      exact hg' (by rwa [← Walk.mem_edges_toSubgraph, heq, Walk.mem_edges_toSubgraph])
  · intro hsub
    refine hint fun x hx y hy => f.toEmbedding.injective (hsub ?_ ?_)
    · simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph] at hx ⊢
      exact ⟨f.apply_mem_support_mapWalk C hx.1, f.apply_mem_support_mapWalk C' hx.2⟩
    · simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph] at hy ⊢
      exact ⟨f.apply_mem_support_mapWalk C hy.1, f.apply_mem_support_mapWalk C' hy.2⟩

end Subdivision

/-- A graph with a subdivision of `K₅` or of `K₃,₃` has two cycles with distinct subgraphs and two
common vertices: two triangles of `K₅` with a common edge, or two `4`-cycles of `K₃,₃` with a
common edge. -/
theorem Subdivision.exists_isCycle_of_complete_or_bipartite
    (h : Nonempty (Subdivision (completeGraph (Fin 5)) G) ∨
      Nonempty (Subdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G)) :
    ∃ (u v : V) (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle ∧ c'.IsCycle ∧
      c.toSubgraph ≠ c'.toSubgraph ∧ ¬ (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · -- The triangles `0 1 2` and `0 1 3`.
    have hadj : ∀ i j : Fin 5, i ≠ j → (completeGraph (Fin 5)).Adj i j := fun i j h => h
    let C : (completeGraph (Fin 5)).Walk 0 0 := .cons (hadj 0 1 (by decide))
      (.cons (hadj 1 2 (by decide)) (.cons (hadj 2 0 (by decide)) .nil))
    let C' : (completeGraph (Fin 5)).Walk 0 0 := .cons (hadj 0 1 (by decide))
      (.cons (hadj 1 3 (by decide)) (.cons (hadj 3 0 (by decide)) .nil))
    refine f.exists_isCycle C C' ?_ ?_ ?_ ?_
    · simp only [C, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.isPath_iff_nil,
        Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
      decide
    · simp only [C', Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.isPath_iff_nil,
        Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
      decide
    · intro heq
      have h2 : (2 : Fin 5) ∈ C.toSubgraph.verts := by
        rw [Walk.mem_verts_toSubgraph]
        simp only [C, Walk.support_cons, Walk.support_nil]
        decide
      rw [heq, Walk.mem_verts_toSubgraph] at h2
      simp only [C', Walk.support_cons, Walk.support_nil] at h2
      revert h2
      decide
    · intro hsub
      have h01 := hsub (x := 0) (y := 1)
        (by simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, C, C', Walk.support_cons,
          Walk.support_nil]; decide)
        (by simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, C, C', Walk.support_cons,
          Walk.support_nil]; decide)
      exact absurd h01 (by decide)
  · -- The `4`-cycles `a₀ b₀ a₁ b₁` and `a₀ b₀ a₁ b₂`.
    have hadj : ∀ i j : Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) :=
      fun i j => Or.inl ⟨rfl, rfl⟩
    let C : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (.inl 0) (.inl 0) :=
      .cons (hadj 0 0) (.cons (hadj 1 0).symm (.cons (hadj 1 1) (.cons (hadj 0 1).symm .nil)))
    let C' : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (.inl 0) (.inl 0) :=
      .cons (hadj 0 0) (.cons (hadj 1 0).symm (.cons (hadj 1 2) (.cons (hadj 0 2).symm .nil)))
    refine f.exists_isCycle C C' ?_ ?_ ?_ ?_
    · simp only [C, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.isPath_iff_nil,
        Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
      decide
    · simp only [C', Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.isPath_iff_nil,
        Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]
      decide
    · intro heq
      have h2 : (Sum.inr 1 : Fin 3 ⊕ Fin 3) ∈ C.toSubgraph.verts := by
        rw [Walk.mem_verts_toSubgraph]
        simp only [C, Walk.support_cons, Walk.support_nil]
        decide
      rw [heq, Walk.mem_verts_toSubgraph] at h2
      simp only [C', Walk.support_cons, Walk.support_nil] at h2
      revert h2
      decide
    · intro hsub
      have h01 := hsub (x := .inl 0) (y := .inr 0)
        (by simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, C, C', Walk.support_cons,
          Walk.support_nil]; decide)
        (by simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, C, C', Walk.support_cons,
          Walk.support_nil]; decide)
      exact absurd h01 (by decide)

/-- A cactus has no subdivision of `K₅`. -/
theorem IsCactus.isEmpty_subdivision_complete (hG : G.IsCactus) :
    IsEmpty (Subdivision (completeGraph (Fin 5)) G) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨u, v, c, c', hc, hc', hne, hint⟩ :=
    Subdivision.exists_isCycle_of_complete_or_bipartite (G := G) (Or.inl ⟨f⟩)
  exact hint (hG.subsingleton_inter hc hc' hne)

/-- A cactus has no subdivision of `K₃,₃`. -/
theorem IsCactus.isEmpty_subdivision_bipartite (hG : G.IsCactus) :
    IsEmpty (Subdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨u, v, c, c', hc, hc', hne, hint⟩ :=
    Subdivision.exists_isCycle_of_complete_or_bipartite (G := G) (Or.inr ⟨f⟩)
  exact hint (hG.subsingleton_inter hc hc' hne)

end SimpleGraph
