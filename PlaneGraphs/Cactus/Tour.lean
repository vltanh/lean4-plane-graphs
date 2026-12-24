module

public import PlaneGraphs.Cactus.Defs
public import PlaneGraphs.Drawing.Rotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # The outer face walk of a regular drawing of a cactus

A dart of a graph is an ordered pair of adjacent vertices. In a straight-line plane drawing, the
face permutation maps the dart `(u, v)` to `(v, w)`, where `w` is the neighbour of `v` after `u`
counterclockwise: it follows the boundary of a face, keeping the face on the right. A dart is inner
when its right side near its head lies inside a cycle through its edge, and outer otherwise.

In a regular drawing of a finite connected cactus, the inner darts of a cycle run around it in one
direction, and the outer darts form a single orbit of the face permutation: the outer face walk,
which passes along every bridge twice, once in each direction, and along every edge of a cycle
once, on the outer side.

* `SimpleGraph.PlaneDrawing.IsInnerDart`, `SimpleGraph.PlaneDrawing.IsOuterDart`.
* `SimpleGraph.PlaneDrawing.facePerm`: the face permutation of the darts.
* `SimpleGraph.PlaneDrawing.IsRegular.isInnerDart_facePerm_iff`: in a regular drawing of a finite
  graph, the face permutation maps inner darts to inner darts and outer darts to outer darts.
* `SimpleGraph.PlaneDrawing.isOuterDart_of_isBridge`,
  `SimpleGraph.PlaneDrawing.IsRegular.isOuterDart_iff_isInnerDart`,
  `SimpleGraph.PlaneDrawing.IsRegular.isOuterDart_or_isOuterDart`: both darts of a bridge are outer,
  and every edge of a cycle has exactly one outer dart.
* `SimpleGraph.IsCactus.not_reachable_deleteEdges`: deleting the two edges of a cycle at a vertex
  of a cactus separates the vertex from its neighbours on the cycle.
* `SimpleGraph.PlaneDrawing.IsRegular.sameCycle_of_isOuterDart`: the outer darts form one orbit of
  the face permutation.
* `SimpleGraph.PlaneDrawing.OuterTour`: the outer darts listed once each in the order of the face
  permutation.
* `SimpleGraph.PlaneDrawing.IsRegular.nonempty_outerTour`: a regular drawing of a finite connected
  cactus with at least two vertices has an outer face walk.

## References

* J. Edmonds, *A combinatorial representation for polyhedral surfaces*, Notices Amer. Math. Soc.
  7 (1960), 646: the faces of an embedded graph as the orbits of the face permutation of a rotation
  system.
* B. Mohar, C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001: rotation
  systems and the face traversal procedure.
-/

@[expose] public noncomputable section

open Set Complex

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] (D : G.PlaneDrawing)

/-- The dart `(u, v)` is inner when its right side near its head lies inside a cycle through its
edge: for some radius, the gap at `v` after the edge to `u` lies inside a cycle that contains the
edge `s(u, v)`. -/
def IsInnerDart (u v : V) : Prop :=
  ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ s(u, v) ∈ c.edges ∧ ∃ r > 0, D.gap v u r ⊆ D.inside c

/-- The dart `(u, v)` is outer when it is not inner. -/
def IsOuterDart (u v : V) : Prop := ¬ D.IsInnerDart u v

/-- The outer face walk of a regular drawing of a cactus: the outer darts, listed once each in the
order of the face permutation. -/
structure OuterTour where
  /-- The number of outer darts. -/
  len : ℕ
  len_pos : 0 < len
  /-- The outer darts, in the order of the face permutation. -/
  dart : ZMod len → V × V
  adj : ∀ i, G.Adj (dart i).1 (dart i).2
  succ : ∀ i, dart (i + 1) = ((dart i).2, D.nextCCW (dart i).2 (dart i).1)
  injective : Function.Injective dart
  outer : ∀ i, D.IsOuterDart (dart i).1 (dart i).2
  surj : ∀ u v, G.Adj u v → D.IsOuterDart u v → ∃ i, dart i = (u, v)

/-- The face permutation of the darts: the dart `(u, v)` goes to `(v, w)`, where `w` is the
neighbour of `v` after `u` counterclockwise. -/
def facePerm : Equiv.Perm G.Dart :=
  Equiv.ofBijective (fun d => ⟨(d.snd, D.nextCCW d.snd d.fst), D.adj_nextCCW d.adj.symm⟩) <| by
    constructor
    · intro d d' h
      simp only [Dart.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      have hfst : d.fst = d'.fst := (D.bijOn_nextCCW d.snd).injOn d.adj.symm
        (h₁ ▸ d'.adj.symm) (by rw [h₂, h₁])
      exact Dart.ext _ _ (Prod.ext hfst h₁)
    · intro d
      obtain ⟨u, hu, hu'⟩ := (D.bijOn_nextCCW d.fst).surjOn d.adj
      exact ⟨⟨(u, d.fst), (show G.Adj d.fst u from hu).symm⟩, Dart.ext _ _ (Prod.ext rfl hu')⟩

@[simp]
theorem facePerm_toProd (d : G.Dart) :
    (D.facePerm d).toProd = (d.snd, D.nextCCW d.snd d.fst) := rfl

theorem facePerm_fst (d : G.Dart) : (D.facePerm d).fst = d.snd := rfl

theorem facePerm_snd (d : G.Dart) : (D.facePerm d).snd = D.nextCCW d.snd d.fst := rfl

end SimpleGraph.PlaneDrawing

/-! ### Cycles of a cactus -/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w a b : V}

/-- A vertex of an edge of a cycle has a second neighbour on the cycle. -/
theorem Walk.IsCycle.exists_ne_mem_edges {c : G.Walk u u} (hc : c.IsCycle)
    (h : s(v, a) ∈ c.edges) : ∃ b, b ≠ a ∧ s(v, b) ∈ c.edges := by
  have hmem : ∀ x, x ∈ c.toSubgraph.neighborSet v ↔ s(v, x) ∈ c.edges := fun x => by
    rw [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
  obtain ⟨x, y, hxy, hs⟩ :=
    Set.ncard_eq_two.1 (hc.ncard_neighborSet_toSubgraph_eq_two (c.fst_mem_support_of_mem_edges h))
  have ha : a ∈ c.toSubgraph.neighborSet v := (hmem a).2 h
  rw [hs, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, hxy.symm, (hmem y).1 (by rw [hs]; exact Or.inr rfl)⟩
  · exact ⟨x, hxy, (hmem x).1 (by rw [hs]; exact Or.inl rfl)⟩

/-- In a cactus, two cycles with a common edge have the same edges. -/
theorem IsCactus.mem_edges_iff (hG : G.IsCactus) {c : G.Walk u u} {c' : G.Walk w w}
    (hc : c.IsCycle) (hc' : c'.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) (he' : e ∈ c'.edges)
    (e' : Sym2 V) : e' ∈ c.edges ↔ e' ∈ c'.edges := by
  rw [← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph, hG.2 c c' hc hc' e he he']

/-- In a cactus, deleting the two edges of a cycle at a vertex `w`, to `a` and to `b`, leaves `b`
unreachable from `w`: the edge to `b` is a bridge once the edge to `a` is deleted, since a cycle
through it would be a second cycle through an edge of the first. -/
theorem IsCactus.not_reachable_deleteEdges (hG : G.IsCactus) {c : G.Walk u u} (hc : c.IsCycle)
    (ha : s(w, a) ∈ c.edges) (hb : s(w, b) ∈ c.edges) (hab : a ≠ b) :
    ¬ (G.deleteEdges {s(w, a), s(w, b)}).Reachable w b := by
  have hbr : (G.deleteEdges {s(w, a)}).IsBridge s(w, b) := by
    have hmem : s(w, b) ∈ (G.deleteEdges {s(w, a)}).edgeSet := by
      rw [edgeSet_deleteEdges]
      exact ⟨c.edges_subset_edgeSet hb, fun h => hab (Sym2.congr_right.1 h).symm⟩
    rw [isBridge_iff_forall_cycle_notMem hmem]
    intro x p hp hbp
    have hp' := hp.mapLe (deleteEdges_le {s(w, a)})
    have h := (hG.mem_edges_iff hc hp' hb (by rwa [Walk.edges_mapLe_eq_edges]) s(w, a)).1 ha
    rw [Walk.edges_mapLe_eq_edges] at h
    have h' := p.edges_subset_edgeSet h
    rw [edgeSet_deleteEdges] at h'
    exact h'.2 rfl
  have h := isBridge_iff.1 hbr
  rwa [deleteEdges_deleteEdges, Set.singleton_union] at h

end SimpleGraph

/-! ### Inner and outer darts of a regular drawing of a cactus -/

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] {D : G.PlaneDrawing} {u v w x y a b : V}
  {c : G.Walk w w}

/-- In a cactus, a dart of a cycle is inner exactly when the gap at its head after its tail lies
inside that cycle. -/
theorem _root_.SimpleGraph.IsCactus.isInnerDart_iff (hG : G.IsCactus) (hc : c.IsCycle)
    (he : s(u, v) ∈ c.edges) :
    D.IsInnerDart u v ↔ ∃ r > 0, D.gap v u r ⊆ D.inside c := by
  constructor
  · rintro ⟨w', c', hc', he', r, hr, h⟩
    refine ⟨r, hr, h.trans_eq ?_⟩
    simp only [inside]
    rw [D.polygon_congr (hG.mem_edges_iff hc' hc he' he)]
  · rintro ⟨r, hr, h⟩
    exact ⟨w, c, hc, he, r, hr, h⟩

/-- In a regular drawing, if the gap at a vertex `v` of a cycle after its neighbour `a` on the cycle
lies inside the cycle, the next neighbour of `v` after `a` is its other neighbour `b` on the
cycle. -/
theorem IsRegular.nextCCW_eq_of_gap_subset_inside (hD : D.IsRegular) (hc : c.IsCycle)
    (ha : s(v, a) ∈ c.edges) (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) {r : ℝ} (hr : 0 < r)
    (h : D.gap v a r ⊆ D.inside c) : D.nextCCW v a = b := by
  have hva := c.adj_of_mem_edges ha
  have hvb := c.adj_of_mem_edges hb
  obtain ⟨r₁, hr₁, ⟨hn, -⟩ | ⟨hn, h₁, -⟩⟩ := hD.exists_gap_subset_inside hc ha hb hab
  · exact hn
  exfalso
  obtain ⟨r₂, hr₂, ⟨-, h₂⟩ | ⟨h₂, -⟩⟩ := D.exists_diskSector_subset_inside hc ha hb hab
  · -- the gap after `b` is both inside and outside
    obtain ⟨z, hz⟩ := (D.isConnected_gap hvb (lt_min hr₁ hr₂)).nonempty
    have hz₁ : z ∈ D.inside c := h₁ (diskSector_mono (min_le_left _ _) hz)
    have hz₂ : z ∈ D.outside c := h₂ (by
      have := diskSector_mono (min_le_right _ _) hz
      rwa [hn] at this)
    exact (D.disjoint_inside_outside c).le_bot ⟨hz₁, hz₂⟩
  · -- the gap after `a` is both inside and outside
    obtain ⟨z, hz⟩ := (D.isConnected_gap hva (lt_min hr hr₂)).nonempty
    have hz₁ : z ∈ D.inside c := h (diskSector_mono (min_le_left _ _) hz)
    have hz₂ : z ∈ D.outside c :=
      h₂ (D.gap_subset_diskSector hva hvb hab.symm _ (diskSector_mono (min_le_right _ _) hz))
    exact (D.disjoint_inside_outside c).le_bot ⟨hz₁, hz₂⟩

/-- In a regular drawing, the two gaps at a vertex of a cycle between its two edges on the cycle do
not both lie inside the cycle. -/
theorem IsRegular.not_gap_subset_inside_and (hD : D.IsRegular) (hc : c.IsCycle)
    (ha : s(v, a) ∈ c.edges) (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : D.gap v a r ⊆ D.inside c) (h' : D.gap v b r' ⊆ D.inside c) : False := by
  have hna := hD.nextCCW_eq_of_gap_subset_inside hc ha hb hab hr h
  have hnb := hD.nextCCW_eq_of_gap_subset_inside hc hb ha hab.symm hr' h'
  obtain ⟨r₂, hr₂, ⟨-, h₂⟩ | ⟨h₂, -⟩⟩ := D.exists_diskSector_subset_inside hc ha hb hab
  · obtain ⟨z, hz⟩ := (D.isConnected_gap (c.adj_of_mem_edges hb) (lt_min hr' hr₂)).nonempty
    have hz₁ : z ∈ D.inside c := h' (diskSector_mono (min_le_left _ _) hz)
    have hz₂ : z ∈ D.outside c := h₂ (by
      have := diskSector_mono (min_le_right _ _) hz
      rwa [hnb] at this)
    exact (D.disjoint_inside_outside c).le_bot ⟨hz₁, hz₂⟩
  · obtain ⟨z, hz⟩ := (D.isConnected_gap (c.adj_of_mem_edges ha) (lt_min hr hr₂)).nonempty
    have hz₁ : z ∈ D.inside c := h (diskSector_mono (min_le_left _ _) hz)
    have hz₂ : z ∈ D.outside c := h₂ (by
      have := diskSector_mono (min_le_right _ _) hz
      rwa [hna] at this)
    exact (D.disjoint_inside_outside c).le_bot ⟨hz₁, hz₂⟩

/-- In a regular drawing, the edge after an inner dart at its head lies on the same cycle: if the
gap at `v` after `a` lies inside a cycle through the edge `s(a, v)`, the edge from `v` to the next
neighbour after `a` lies on the cycle. -/
theorem IsRegular.mem_edges_nextCCW (hD : D.IsRegular) (hc : c.IsCycle) (ha : s(a, v) ∈ c.edges)
    {r : ℝ} (hr : 0 < r) (h : D.gap v a r ⊆ D.inside c) : s(v, D.nextCCW v a) ∈ c.edges := by
  rw [Sym2.eq_swap] at ha
  obtain ⟨b, hba, hb⟩ := hc.exists_ne_mem_edges ha
  rwa [hD.nextCCW_eq_of_gap_subset_inside hc ha hb hba.symm hr h]

/-- In a regular drawing of a cactus, the face permutation maps inner darts to inner darts: the
inside of the cycle on the right of an inner dart near its head is carried along the next edge of
the cycle to its other end. -/
theorem IsRegular.isInnerDart_nextCCW (hD : D.IsRegular) (h : D.IsInnerDart a v) :
    D.IsInnerDart v (D.nextCCW v a) := by
  obtain ⟨w', c', hc', he, r, hr, hsub⟩ := h
  have hva : G.Adj v a := (c'.adj_of_mem_edges he).symm
  refine ⟨w', c', hc', hD.mem_edges_nextCCW hc' he hr hsub, ?_⟩
  exact (D.gap_subset_inside_iff (D.polygon_subset_image c') hva rfl).1 ⟨r, hr, hsub⟩

/-- The face permutation maps inner darts to inner darts. -/
private theorem isInnerDart_facePerm_of (hD : D.IsRegular) {d : G.Dart}
    (h : D.IsInnerDart d.fst d.snd) : D.IsInnerDart (D.facePerm d).fst (D.facePerm d).snd :=
  hD.isInnerDart_nextCCW h

/-- In a regular drawing of a finite graph, the face permutation preserves inner darts, in both
directions: it maps the finite set of inner darts into itself injectively, hence onto itself. -/
theorem IsRegular.isInnerDart_facePerm_iff (hD : D.IsRegular) (d : G.Dart) :
    D.IsInnerDart (D.facePerm d).fst (D.facePerm d).snd ↔ D.IsInnerDart d.fst d.snd := by
  refine ⟨fun h => ?_, isInnerDart_facePerm_of hD⟩
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  have hpow : ∀ n : ℕ, ∀ d' : G.Dart, D.IsInnerDart d'.fst d'.snd →
      D.IsInnerDart ((D.facePerm ^ n) d').fst ((D.facePerm ^ n) d').snd := by
    intro n
    induction n with
    | zero => exact fun d' h => h
    | succ n ih =>
      intro d' h'
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact isInnerDart_facePerm_of hD (ih d' h')
  have hN := orderOf_pos D.facePerm
  have := hpow (orderOf D.facePerm - 1) _ h
  rwa [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hN, pow_orderOf_eq_one,
    Equiv.Perm.one_apply] at this

theorem IsRegular.isOuterDart_facePerm_iff (hD : D.IsRegular) (d : G.Dart) :
    D.IsOuterDart (D.facePerm d).fst (D.facePerm d).snd ↔ D.IsOuterDart d.fst d.snd :=
  (hD.isInnerDart_facePerm_iff d).not

/-- Both darts of a bridge are outer. -/
theorem isOuterDart_of_isBridge (h : G.IsBridge s(u, v)) : D.IsOuterDart u v :=
  fun ⟨_, _, hc, he, _⟩ => h.notMem_edges_of_isCycle hc he

/-- In a regular drawing of a cactus, one of the two darts of an edge of a cycle is inner. -/
theorem IsRegular.isInnerDart_or_isInnerDart (hG : G.IsCactus) (hD : D.IsRegular)
    (hc : c.IsCycle) (he : s(u, v) ∈ c.edges) : D.IsInnerDart u v ∨ D.IsInnerDart v u := by
  have he' : s(v, u) ∈ c.edges := by rwa [Sym2.eq_swap]
  obtain ⟨b, hbu, hb⟩ := hc.exists_ne_mem_edges he'
  obtain ⟨r, hr, ⟨-, h, -⟩ | ⟨hn, h, -⟩⟩ := hD.exists_gap_subset_inside hc he' hb hbu.symm
  · exact Or.inl ((hG.isInnerDart_iff hc he).2 ⟨r, hr, h⟩)
  · have hb' : s(b, v) ∈ c.edges := by rwa [Sym2.eq_swap]
    have := hD.isInnerDart_nextCCW ((hG.isInnerDart_iff hc hb').2 ⟨r, hr, h⟩)
    rw [hn] at this
    exact Or.inr this

/-- In a regular drawing of a cactus, the two darts of an edge are not both inner. If `(u, v)` and
`(v, u)` were, the dart `(x, v)` that the face permutation maps to `(v, u)` would be inner, and the
two gaps at `v` after `x` and after `u` would both lie inside the cycle of the edge. -/
theorem IsRegular.not_isInnerDart_and (hG : G.IsCactus) (hD : D.IsRegular) (huv : G.Adj u v) :
    ¬ (D.IsInnerDart u v ∧ D.IsInnerDart v u) := by
  rintro ⟨⟨w', c, hc, he, r, hr, h⟩, h'⟩
  have he' : s(v, u) ∈ c.edges := by rwa [Sym2.eq_swap]
  obtain ⟨b, hbu, hb⟩ := hc.exists_ne_mem_edges he'
  have hnu : D.nextCCW v u = b := hD.nextCCW_eq_of_gap_subset_inside hc he' hb hbu.symm hr h
  -- the dart before `(v, u)`
  set d : G.Dart := ⟨(v, u), huv.symm⟩
  set d' := D.facePerm.symm d
  have hd' : D.facePerm d' = d := D.facePerm.apply_symm_apply d
  have hv : d'.snd = v := by rw [← facePerm_fst, hd']
  have hx : D.nextCCW v d'.fst = u := by rw [← hv, ← facePerm_snd, hd']
  have hin : D.IsInnerDart d'.fst d'.snd := (hD.isInnerDart_facePerm_iff d').1 (by rwa [hd'])
  rw [hv] at hin
  obtain ⟨w'', c'', hc'', he'', r'', hr'', h''⟩ := hin
  have hvu'' : s(v, u) ∈ c''.edges := by
    have := hD.mem_edges_nextCCW hc'' he'' hr'' h''
    rwa [hx] at this
  have hxc : s(v, d'.fst) ∈ c.edges := by
    rw [Sym2.eq_swap]
    exact (hG.mem_edges_iff hc'' hc hvu'' he' _).1 he''
  have h''c : D.gap v d'.fst r'' ⊆ D.inside c := by
    refine h''.trans_eq ?_
    simp only [inside]
    rw [D.polygon_congr (hG.mem_edges_iff hc'' hc hvu'' he')]
  have hxu : d'.fst ≠ u := by
    intro hxu
    rw [hxu, hnu] at hx
    exact hbu hx
  exact hD.not_gap_subset_inside_and hc hxc he' hxu hr'' hr h''c h

/-- In a regular drawing of a cactus, a dart of an edge of a cycle is outer exactly when the
opposite dart is inner: every edge of a cycle has exactly one outer dart. -/
theorem IsRegular.isOuterDart_iff_isInnerDart (hG : G.IsCactus) (hD : D.IsRegular)
    (hc : c.IsCycle) (he : s(u, v) ∈ c.edges) : D.IsOuterDart u v ↔ D.IsInnerDart v u := by
  constructor
  · intro h
    exact (hD.isInnerDart_or_isInnerDart hG hc he).resolve_left h
  · intro h h'
    exact hD.not_isInnerDart_and hG (c.adj_of_mem_edges he) ⟨h', h⟩

/-- In a regular drawing of a cactus, every edge has an outer dart: both darts of a bridge are
outer, and exactly one dart of an edge of a cycle is. -/
theorem IsRegular.isOuterDart_or_isOuterDart (hG : G.IsCactus) (hD : D.IsRegular)
    (huv : G.Adj u v) : D.IsOuterDart u v ∨ D.IsOuterDart v u :=
  not_and_or.1 (hD.not_isInnerDart_and hG huv)

/-! ### The orbit of the outer darts -/

/-- A dart from outside a set of vertices into it is followed, in its orbit under the face
permutation, by a dart from the set out of it. -/
theorem exists_sameCycle_fst_mem_snd_notMem (D : G.PlaneDrawing) (S : Set V) {d : G.Dart}
    (h₁ : d.fst ∉ S) (h₂ : d.snd ∈ S) :
    ∃ d', D.facePerm.SameCycle d d' ∧ d'.fst ∈ S ∧ d'.snd ∉ S := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  set σ := D.facePerm
  have hex : ∃ n, 0 < n ∧ ((σ ^ n) d).fst ∉ S :=
    ⟨orderOf σ, orderOf_pos σ, by rwa [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  classical
  obtain ⟨m, ⟨hm, hmS⟩, hmin⟩ : ∃ m, (0 < m ∧ ((σ ^ m) d).fst ∉ S) ∧
      ∀ k < m, ¬ (0 < k ∧ ((σ ^ k) d).fst ∉ S) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [pow_one] at hmS
    exact hmS h₂
  have hS : ((σ ^ (m - 1)) d).fst ∈ S := by
    by_contra h
    exact hmin (m - 1) (by omega) ⟨by omega, h⟩
  refine ⟨(σ ^ (m - 1)) d, ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, hS, ?_⟩
  rw [← facePerm_fst, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm]
  exact hmS

/-- Darts in one orbit of the face permutation of a regular drawing of a cactus are both outer or
both inner. -/
theorem IsRegular.isOuterDart_of_sameCycle (hD : D.IsRegular) {d d' : G.Dart}
    (h : D.facePerm.SameCycle d d') (hd : D.IsOuterDart d.fst d.snd) :
    D.IsOuterDart d'.fst d'.snd := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (hD.isOuterDart_facePerm_iff _).2 ih

/-- The two darts of a bridge lie in one orbit of the face permutation: the orbit of the dart into
the side of the head must leave that side, and only the opposite dart does. -/
theorem sameCycle_symm_of_isBridge (D : G.PlaneDrawing) (d : G.Dart)
    (h : G.IsBridge s(d.fst, d.snd)) : D.facePerm.SameCycle d d.symm := by
  set S := {x | (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd x}
  have h₁ : d.fst ∉ S := fun hr => isBridge_iff.1 h hr.symm
  obtain ⟨d', hsc, hd₁, hd₂⟩ := exists_sameCycle_fst_mem_snd_notMem D S h₁ (Reachable.refl _)
  have he : s(d'.fst, d'.snd) = s(d.fst, d.snd) := by
    by_contra hne
    exact hd₂ (hd₁.trans (Adj.reachable (deleteEdges_adj.2 ⟨d'.adj, by simpa using hne⟩)))
  rcases Sym2.eq_iff.1 he with ⟨h', -⟩ | ⟨h', h''⟩
  · exact absurd (h' ▸ hd₁) h₁
  · convert hsc using 1
    exact Dart.ext _ _ (Prod.ext h'.symm h''.symm)

/-- In a cactus, the orbit under the face permutation of the dart from `x` to its neighbour `a` on
a cycle comes back to `x` along an edge of the cycle at `x`: deleting the two edges of the cycle at
`x` separates `x` from its two neighbours on it. -/
theorem _root_.SimpleGraph.IsCactus.exists_sameCycle_mem_edges (D : G.PlaneDrawing)
    (hG : G.IsCactus) (hc : c.IsCycle) (ha : s(x, a) ∈ c.edges) (hb : s(x, b) ∈ c.edges)
    (hab : a ≠ b) {d : G.Dart} (hd : d.toProd = (x, a)) :
    ∃ d', D.facePerm.SameCycle d d' ∧ d'.snd = x ∧ (d'.fst = a ∨ d'.fst = b) := by
  set S := {y | (G.deleteEdges {s(x, a), s(x, b)}).Reachable x y}
  have haS : a ∉ S := by
    have := hG.not_reachable_deleteEdges hc hb ha hab.symm
    rwa [Set.pair_comm] at this
  have hbS : b ∉ S := hG.not_reachable_deleteEdges hc ha hb hab
  have h₁ : d.fst ∉ Sᶜ := by
    rw [show d.fst = x from congrArg Prod.fst hd]
    exact not_not.2 (Reachable.refl x)
  have h₂ : d.snd ∈ Sᶜ := by
    rw [show d.snd = a from congrArg Prod.snd hd]
    exact haS
  obtain ⟨d', hsc, hd₁, hd₂⟩ := exists_sameCycle_fst_mem_snd_notMem D Sᶜ h₁ h₂
  rw [Set.notMem_compl_iff] at hd₂
  have he : s(d'.fst, d'.snd) = s(x, a) ∨ s(d'.fst, d'.snd) = s(x, b) := by
    by_contra hne
    exact hd₁ (hd₂.trans (Adj.reachable (deleteEdges_adj.2 ⟨d'.adj.symm, by
      rw [show s(d'.snd, d'.fst) = s(d'.fst, d'.snd) from Sym2.eq_swap, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact hne⟩)))
  refine ⟨d', hsc, ?_⟩
  rcases he with he | he <;> rcases Sym2.eq_iff.1 he with ⟨h', -⟩ | ⟨h', h''⟩
  · exact absurd (h' ▸ Reachable.refl x) hd₁
  · exact ⟨h'', Or.inl h'⟩
  · exact absurd (h' ▸ Reachable.refl x) hd₁
  · exact ⟨h'', Or.inr h'⟩

/-- The orbit of an outer dart `(x, v)` comes back to `v` along the next edge `(y, v)`, where `y`
follows `x` counterclockwise at `v`, or, when the dart `(y, v)` is inner, along the edge after
it. -/
theorem IsRegular.sameCycle_nextCCW (hG : G.IsCactus) (hD : D.IsRegular) {d : G.Dart}
    (hd : D.IsOuterDart d.fst d.snd) :
    (∃ e : G.Dart, e.toProd = (D.nextCCW d.snd d.fst, d.snd) ∧ D.facePerm.SameCycle d e) ∨
      (D.IsInnerDart (D.nextCCW d.snd d.fst) d.snd ∧
        ∃ e : G.Dart, e.toProd = (D.nextCCW d.snd (D.nextCCW d.snd d.fst), d.snd) ∧
          D.facePerm.SameCycle d e) := by
  set v := d.snd
  set y := D.nextCCW v d.fst
  set e₀ := D.facePerm d
  have he₀ : e₀.toProd = (v, y) := rfl
  have hsc₀ : D.facePerm.SameCycle d e₀ := ⟨1, by simp [e₀]⟩
  have ho₀ : D.IsOuterDart v y := (hD.isOuterDart_facePerm_iff d).2 hd
  by_cases hbr : G.IsBridge s(v, y)
  · exact Or.inl ⟨e₀.symm, rfl, hsc₀.trans (sameCycle_symm_of_isBridge D e₀ hbr)⟩
  · rw [isBridge_iff_forall_cycle_notMem e₀.adj] at hbr
    push Not at hbr
    obtain ⟨w', c, hc, hvy⟩ := hbr
    obtain ⟨z, hzy, hvz⟩ := hc.exists_ne_mem_edges hvy
    have hyv : s(y, v) ∈ c.edges := by rwa [Sym2.eq_swap]
    have hin : D.IsInnerDart y v := (hD.isOuterDart_iff_isInnerDart hG hc hvy).1 ho₀
    obtain ⟨r, hr, hsub⟩ := (hG.isInnerDart_iff hc hyv).1 hin
    have hnz : D.nextCCW v y = z := hD.nextCCW_eq_of_gap_subset_inside hc hvy hvz hzy.symm hr hsub
    obtain ⟨d', hsc, hd'v, hd'y | hd'z⟩ := hG.exists_sameCycle_mem_edges D hc hvy hvz hzy.symm he₀
    · have := hD.isOuterDart_of_sameCycle hsc ho₀
      rw [hd'v, hd'y] at this
      exact absurd hin this
    · refine Or.inr ⟨hin, d', ?_, hsc₀.trans hsc⟩
      rw [hnz, ← hd'z, ← hd'v]

/-- In a regular drawing of a cactus, the outer darts with the same head lie in one orbit of the
face permutation: going counterclockwise around the head, the orbit passes from each outer dart
into it to the next one. -/
theorem IsRegular.sameCycle_of_snd_eq (hG : G.IsCactus) (hD : D.IsRegular) {d e : G.Dart}
    (hd : D.IsOuterDart d.fst d.snd) (he : D.IsOuterDart e.fst e.snd) (h : d.snd = e.snd) :
    D.facePerm.SameCycle d e := by
  set v := d.snd
  let R : V → Prop := fun x =>
    (∃ e' : G.Dart, e'.toProd = (x, v) ∧ D.facePerm.SameCycle d e') ∨
      (D.IsInnerDart x v ∧ ∃ e' : G.Dart, e'.toProd = (D.nextCCW v x, v) ∧
        D.facePerm.SameCycle d e')
  have hR : ∀ n, R ((D.nextCCW v)^[n] d.fst) := by
    intro n
    induction n with
    | zero => exact Or.inl ⟨d, rfl, Equiv.Perm.SameCycle.refl _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨e', he', hsc⟩ | ⟨-, e', he', hsc⟩
      · have ho := hD.isOuterDart_of_sameCycle hsc hd
        have h₁ : e'.fst = (D.nextCCW v)^[n] d.fst := (Prod.ext_iff.1 he').1
        have h₂ : e'.snd = v := (Prod.ext_iff.1 he').2
        rcases hD.sameCycle_nextCCW hG ho with ⟨e'', he'', hsc'⟩ | ⟨hin, e'', he'', hsc'⟩
        · rw [h₁, h₂] at he''
          exact Or.inl ⟨e'', he'', hsc.trans hsc'⟩
        · rw [h₁, h₂] at he'' hin
          exact Or.inr ⟨hin, e'', he'', hsc.trans hsc'⟩
      · exact Or.inl ⟨e', he', hsc⟩
  have hev : G.Adj v e.fst := by rw [h]; exact e.adj.symm
  obtain ⟨n, hn⟩ := D.exists_iterate_nextCCW_eq d.adj.symm hev
  rcases hn ▸ hR n with ⟨e', he', hsc⟩ | ⟨hin, -⟩
  · convert hsc using 1
    exact Dart.ext _ _ (by rw [he', h])
  · exact absurd (h ▸ hin) he

/-- In a regular drawing of a cactus, if the orbit of an outer dart passes through an outer dart
into `v`, it passes through an outer dart into every neighbour `w` of `v`: along the dart `(v, w)`
when it is outer, and otherwise around the cycle of the edge, whose outer dart `(w, v)` it
contains, back to `w` along the other edge of the cycle at `w`. -/
theorem IsRegular.exists_sameCycle_snd_eq_of_adj (hG : G.IsCactus) (hD : D.IsRegular)
    {d : G.Dart} (hd : D.IsOuterDart d.fst d.snd) (hw : G.Adj d.snd w) :
    ∃ e : G.Dart, D.IsOuterDart e.fst e.snd ∧ e.snd = w ∧ D.facePerm.SameCycle d e := by
  set v := d.snd
  by_cases ho : D.IsOuterDart v w
  · set e : G.Dart := ⟨(v, w), hw⟩
    set e'' := D.facePerm.symm e
    have he'' : D.facePerm e'' = e := D.facePerm.apply_symm_apply e
    have hv : e''.snd = v := by rw [← facePerm_fst, he'']
    have ho'' : D.IsOuterDart e''.fst e''.snd := (hD.isOuterDart_facePerm_iff e'').1 (by rwa [he''])
    have hsc := hD.sameCycle_of_snd_eq hG hd ho'' hv.symm
    refine ⟨e, ho, rfl, ?_⟩
    rw [← he'']
    exact Equiv.Perm.sameCycle_apply_right.2 hsc
  · have hin : D.IsInnerDart v w := not_not.1 ho
    obtain ⟨w', c, hc, hvw, -⟩ := id hin
    have hwv : s(w, v) ∈ c.edges := by rwa [Sym2.eq_swap]
    set ewv : G.Dart := ⟨(w, v), hw.symm⟩
    have howv : D.IsOuterDart w v := (hD.isOuterDart_iff_isInnerDart hG hc hwv).2 hin
    have hsc := hD.sameCycle_of_snd_eq hG hd (e := ewv) howv rfl
    obtain ⟨b, hbv, hwb⟩ := hc.exists_ne_mem_edges hwv
    obtain ⟨d', hsc', hd'w, hd'v | hd'b⟩ :=
      hG.exists_sameCycle_mem_edges D hc hwv hwb hbv.symm (d := ewv) rfl
    · have := hD.isOuterDart_of_sameCycle hsc' howv
      rw [hd'v, hd'w] at this
      exact absurd hin this
    · exact ⟨d', hD.isOuterDart_of_sameCycle hsc' howv, hd'w, hsc.trans hsc'⟩

/-- In a regular drawing of a cactus, the outer darts form one orbit of the face permutation. -/
theorem IsRegular.sameCycle_of_isOuterDart (hG : G.IsCactus) (hD : D.IsRegular) {d e : G.Dart}
    (hd : D.IsOuterDart d.fst d.snd) (he : D.IsOuterDart e.fst e.snd) :
    D.facePerm.SameCycle d e := by
  have hwalk : ∀ {x y : V} (p : G.Walk x y),
      (∃ e' : G.Dart, D.IsOuterDart e'.fst e'.snd ∧ e'.snd = x ∧ D.facePerm.SameCycle d e') →
      ∃ e' : G.Dart, D.IsOuterDart e'.fst e'.snd ∧ e'.snd = y ∧ D.facePerm.SameCycle d e' := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h p ih =>
      rintro ⟨e', he', rfl, hsc⟩
      obtain ⟨e'', he'', hsnd, hsc'⟩ := hD.exists_sameCycle_snd_eq_of_adj hG he' h
      exact ih ⟨e'', he'', hsnd, hsc.trans hsc'⟩
  obtain ⟨p⟩ := hG.connected.preconnected d.snd e.snd
  obtain ⟨e', he', hsnd, hsc⟩ := hwalk p ⟨d, hd, rfl, Equiv.Perm.SameCycle.refl _ _⟩
  exact hsc.trans (hD.sameCycle_of_snd_eq hG he' he hsnd)

/-- A regular drawing of a finite connected cactus with at least two vertices has an outer face
walk: the outer darts form a single orbit of the face permutation. -/
theorem IsRegular.nonempty_outerTour (hG : G.IsCactus) (hD : D.IsRegular) [Nontrivial V] :
    Nonempty (OuterTour D) := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  obtain ⟨d₀, hd₀⟩ : ∃ d : G.Dart, D.IsOuterDart d.fst d.snd := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hG.connected.preconnected x y
    cases p with
    | nil => exact absurd rfl hxy
    | @cons _ z _ h p =>
      by_cases ho : D.IsOuterDart x z
      · exact ⟨⟨(x, z), h⟩, ho⟩
      · obtain ⟨w', c, hc, he, -⟩ := not_not.1 ho
        exact ⟨⟨(z, x), h.symm⟩,
          (hD.isOuterDart_iff_isInnerDart hG hc (by rwa [Sym2.eq_swap])).2 (not_not.1 ho)⟩
  set σ := D.facePerm
  have hper : Function.IsPeriodicPt σ (orderOf σ) d₀ := by
    change σ^[orderOf σ] d₀ = d₀
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  set N := Function.minimalPeriod σ d₀
  have hN : 0 < N := hper.minimalPeriod_pos (orderOf_pos σ)
  have : NeZero N := ⟨hN.ne'⟩
  have hout : ∀ n, D.IsOuterDart (σ^[n] d₀).fst (σ^[n] d₀).snd := by
    intro n
    induction n with
    | zero => exact hd₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hD.isOuterDart_facePerm_iff _).2 ih
  refine ⟨⟨N, hN, (fun i => (σ^[i.val] d₀).toProd), (fun i => (σ^[i.val] d₀).adj), ?_, ?_,
    (fun i => hout i.val), ?_⟩⟩
  · intro i
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
      Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    rfl
  · intro i j hij
    exact ZMod.val_injective N (Function.iterate_injOn_Iio_minimalPeriod (ZMod.val_lt i)
      (ZMod.val_lt j) (Dart.ext _ _ hij))
  · intro u v huv hout'
    obtain ⟨n, hn⟩ :=
      (hD.sameCycle_of_isOuterDart hG hd₀ (e := ⟨(u, v), huv⟩) hout').exists_nat_pow_eq
    refine ⟨(n : ZMod N), ?_⟩
    rw [ZMod.val_natCast, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hn]

end SimpleGraph.PlaneDrawing
