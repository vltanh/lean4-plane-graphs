module

public import PlaneGraphs.Cactus.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! # Splitting a set of vertices of a cactus at a bridge and at a cycle

Let `s` be a set of vertices of a graph `G` whose inside edges connect it. Deleting an edge `rx`
that lies on no cycle inside `s` splits `s` into the vertices on the side of `r` and those on the
side of `x`, with `rx` the only edge between them. When `G` is a cactus and `rx` lies on a cycle
inside `s`, deleting the two edges `rx` and `ry` of that cycle at `r` splits `s` into the side of
`r` and the side of `x` and `y`; the rest of the cycle is a path from `x` to `y` on the second side
whose edges lie on no cycle of that side, and every cycle through `rx` or `ry` has the edges of the
cycle.

The edges of `G` with both ends in `s` form, on all the vertices, the graph
`((⊤ : G.Subgraph).induce s).spanningCoe`.

* `SimpleGraph.ConnectedOn G s r`: the edges inside `s` connect `r` to every vertex of `s`.
* `SimpleGraph.NoCycleOn G s e`: the edge `e` lies on no cycle inside `s`.
* `SimpleGraph.componentAvoiding G s E r`: the side of `r`, the vertices that a walk inside `s`
  avoiding the edges of `E` reaches from `r`.
* `SimpleGraph.exists_split_of_noCycleOn`: the split at an edge on no cycle.
* `SimpleGraph.exists_split_of_isPath`: the split at the first edge of a path whose edges lie on no
  cycle.
* `SimpleGraph.IsCactus.exists_split_of_mem_edges`: the split at the two edges of a cycle at a
  vertex.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s : Set V} {E : Set (Sym2 V)} {u v w r x y : V}

/-- The vertex `r` lies in `s`, and the edges of `G` inside `s` connect it to every vertex of
`s`. -/
def ConnectedOn (G : SimpleGraph V) (s : Set V) (r : V) : Prop :=
  r ∈ s ∧ ∀ w ∈ s, ((⊤ : G.Subgraph).induce s).spanningCoe.Reachable r w

/-- The edge `e` lies on no cycle of `G` with all its vertices in `s`. -/
def NoCycleOn (G : SimpleGraph V) (s : Set V) (e : Sym2 V) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ s) → e ∉ c.edges

theorem NoCycleOn.mono {t : Set V} {e : Sym2 V} (h : G.NoCycleOn s e) (hts : t ⊆ s) :
    G.NoCycleOn t e :=
  fun _ c hc hct => h c hc fun w hw => hts (hct w hw)

namespace Walk

/-- The edges of a walk with all its vertices in `s` are edges of the graph of the edges inside
`s`. -/
theorem mem_edgeSet_spanningCoe_induce_top (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s)
    {e : Sym2 V} (he : e ∈ p.edges) : e ∈ ((⊤ : G.Subgraph).induce s).spanningCoe.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    exact ⟨hp _ (p.fst_mem_support_of_mem_edges he), hp _ (p.snd_mem_support_of_mem_edges he),
      p.adj_of_mem_edges he⟩

/-- A walk of `H` from a vertex of a set closed under the adjacency of `H` stays in the set. -/
theorem mem_of_adj_closed {H : SimpleGraph V} {K : Set V} (hK : ∀ ⦃a b⦄, a ∈ K → H.Adj a b → b ∈ K)
    (p : H.Walk u v) : u ∈ K → ∀ w ∈ p.support, w ∈ K := by
  induction p with
  | nil =>
    intro hu w hw
    rw [support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | cons h p ih =>
    intro hu w hw
    rw [support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact ih (hK hu h) w hw

/-- A walk inside `s` that avoids the edges of `E`, from a vertex of a set closed under the
adjacency of `((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E`, stays in the set. -/
theorem mem_of_adj_closed_of_avoid {K : Set V}
    (hK : ∀ ⦃a b⦄, a ∈ K → (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Adj a b →
      b ∈ K) (q : G.Walk u v) (hq : ∀ w ∈ q.support, w ∈ s) (hE : ∀ e ∈ q.edges, e ∉ E)
    (hu : u ∈ K) : ∀ w ∈ q.support, w ∈ K := by
  have h := (q.transfer (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E) fun e he => by
    rw [edgeSet_deleteEdges]
    exact ⟨q.mem_edgeSet_spanningCoe_induce_top hq he, hE e he⟩).mem_of_adj_closed hK hu
  rwa [support_transfer] at h

/-- A walk inside `s` that avoids the edges of `E` connects its ends in
`((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E`. -/
theorem reachable_of_avoid (q : G.Walk u v) (hq : ∀ w ∈ q.support, w ∈ s)
    (hE : ∀ e ∈ q.edges, e ∉ E) :
    (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Reachable u v :=
  ⟨q.transfer _ fun e he => by
    rw [edgeSet_deleteEdges]; exact ⟨q.mem_edgeSet_spanningCoe_induce_top hq he, hE e he⟩⟩

/-- The vertices of a cycle of the graph of the edges inside `s` lie in `s`. -/
theorem IsCycle.mem_of_spanningCoe_induce_top {c : ((⊤ : G.Subgraph).induce s).spanningCoe.Walk u u}
    (hc : c.IsCycle) : ∀ w ∈ c.support, w ∈ s := by
  cases c with
  | nil => exact absurd hc not_isCycle_nil
  | cons h c' =>
    exact (Walk.cons h c').mem_of_adj_closed
      (fun a b _ (h : ((⊤ : G.Subgraph).induce s).spanningCoe.Adj a b) => h.2.1) h.1

end Walk

/-- A walk of `G` with all its vertices in `s` connects its ends inside `s`. -/
theorem reachable_spanningCoe_induce_top_of_walk (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s) :
    ((⊤ : G.Subgraph).induce s).spanningCoe.Reachable u v :=
  ⟨p.transfer _ fun _ he => p.mem_edgeSet_spanningCoe_induce_top hp he⟩

theorem mem_of_reachable_deleteEdges (hu : u ∈ s)
    (h : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Reachable u v) : v ∈ s := by
  obtain ⟨p⟩ := h
  refine p.mem_of_adj_closed (fun a b _ h => ?_) hu v p.end_mem_support
  rw [deleteEdges_adj] at h
  exact h.1.2.1

/-! ### The side of a vertex -/

section Side

variable (G s E r) in
/-- The vertices of the component of `r` in the graph of the edges inside `s` without the edges of
`E`: those reachable from `r` by a walk inside `s` that avoids the edges of `E`. -/
def componentAvoiding : Set V :=
  {w | (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Reachable r w}

theorem self_mem_componentAvoiding : r ∈ G.componentAvoiding s E r := Reachable.refl r

theorem componentAvoiding_subset (hr : r ∈ s) : G.componentAvoiding s E r ⊆ s :=
  fun _ h => mem_of_reachable_deleteEdges hr h

theorem mem_componentAvoiding_of_adj {a b : V} (ha : a ∈ G.componentAvoiding s E r)
    (h : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Adj a b) :
    b ∈ G.componentAvoiding s E r :=
  Reachable.trans ha h.reachable

theorem mem_diff_componentAvoiding_of_adj {a b : V} (ha : a ∈ s \ G.componentAvoiding s E r)
    (h : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Adj a b) :
    b ∈ s \ G.componentAvoiding s E r := by
  refine ⟨?_, fun hb => ha.2 (mem_componentAvoiding_of_adj hb h.symm)⟩
  rw [deleteEdges_adj] at h
  exact h.1.2.1

/-- The only edges between the side of `r` and the rest of `s` are edges of `E`. -/
theorem mem_of_adj_componentAvoiding (hr : r ∈ s) {a b : V} (ha : a ∈ G.componentAvoiding s E r)
    (hb : b ∈ s \ G.componentAvoiding s E r) (h : G.Adj a b) : s(a, b) ∈ E := by
  by_contra he
  exact hb.2 (mem_componentAvoiding_of_adj ha (by
    rw [deleteEdges_adj]; exact ⟨⟨componentAvoiding_subset hr ha, hb.1, h⟩, he⟩))

/-- The side of `r` is connected by its inside edges. -/
theorem connectedOn_componentAvoiding : G.ConnectedOn (G.componentAvoiding s E r) r := by
  refine ⟨self_mem_componentAvoiding, fun w hw => ?_⟩
  obtain ⟨q⟩ := hw
  have hq := q.mem_of_adj_closed (fun _ _ ha h => mem_componentAvoiding_of_adj ha h)
    self_mem_componentAvoiding
  refine reachable_spanningCoe_induce_top_of_walk
    (q.mapLe ((deleteEdges_le _).trans (Subgraph.spanningCoe_le _))) ?_
  rwa [Walk.support_mapLe_eq_support]

/-- A vertex of `s` outside the side of `r` from which every vertex of `s` outside that side can be
reached avoiding `E` connects that part of `s`. -/
theorem connectedOn_diff_componentAvoiding (hx : x ∈ s \ G.componentAvoiding s E r)
    (h : ∀ w ∈ s \ G.componentAvoiding s E r,
      (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Reachable x w) :
    G.ConnectedOn (s \ G.componentAvoiding s E r) x := by
  refine ⟨hx, fun w hw => ?_⟩
  obtain ⟨q⟩ := h w hw
  have hq := q.mem_of_adj_closed (fun _ _ ha h => mem_diff_componentAvoiding_of_adj ha h) hx
  refine reachable_spanningCoe_induce_top_of_walk
    (q.mapLe ((deleteEdges_le _).trans (Subgraph.spanningCoe_le _))) ?_
  rwa [Walk.support_mapLe_eq_support]

/-- Every vertex of `s` can be reached avoiding `E` from `r` or from an end of an edge of `E`. -/
theorem reachable_or_exists (hconn : G.ConnectedOn s r) (hw : w ∈ s) :
    (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Reachable r w ∨
      ∃ e ∈ E, ∃ t ∈ e, (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Reachable t w := by
  obtain ⟨p⟩ := hconn.2 w hw
  set H := ((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E
  suffices ∀ {a b : V} (p : ((⊤ : G.Subgraph).induce s).spanningCoe.Walk a b),
      (H.Reachable r a ∨ ∃ e ∈ E, ∃ t ∈ e, H.Reachable t a) →
      (H.Reachable r b ∨ ∃ e ∈ E, ∃ t ∈ e, H.Reachable t b) from
    this p (Or.inl (Reachable.refl r))
  intro a b p
  induction p with
  | nil => exact id
  | @cons a a' b h p ih =>
    intro ha
    apply ih
    by_cases he : s(a, a') ∈ E
    · exact Or.inr ⟨_, he, a', Sym2.mem_mk_right _ _, Reachable.refl _⟩
    · have hadj : H.Adj a a' := by
        rw [deleteEdges_adj]; exact ⟨h, he⟩
      rcases ha with ha | ⟨e, heE, t, ht, ha⟩
      · exact Or.inl (ha.trans hadj.reachable)
      · exact Or.inr ⟨e, heE, t, ht, ha.trans hadj.reachable⟩

end Side

/-- An edge on no cycle inside `s` is a bridge of the edges inside `s`. -/
theorem NoCycleOn.not_reachable (hno : G.NoCycleOn s s(r, x)) (hrx : G.Adj r x) (hr : r ∈ s)
    (hx : x ∈ s) :
    ¬(((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, x)}).Reachable r x := by
  intro h
  obtain ⟨u, c, hc, he⟩ := (adj_and_reachable_delete_edges_iff_exists_cycle
    (G := ((⊤ : G.Subgraph).induce s).spanningCoe)).1 ⟨⟨hr, hx, hrx⟩, h⟩
  refine hno (c.mapLe (Subgraph.spanningCoe_le _)) (hc.mapLe (Subgraph.spanningCoe_le _)) ?_
    (by rwa [Walk.edges_mapLe_eq_edges])
  rw [Walk.support_mapLe_eq_support]
  exact hc.mem_of_spanningCoe_induce_top

/-- If no vertex of `s` is adjacent to `r`, then `s` is `{r}`. -/
theorem ConnectedOn.eq_singleton (hconn : G.ConnectedOn s r) (h : ∀ x ∈ s, ¬G.Adj r x) :
    s = {r} := by
  refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 hconn.1)
  obtain ⟨p⟩ := hconn.2 w hw
  cases p with
  | nil => rfl
  | cons hp _ => exact absurd hp.2.2 (h _ hp.2.1)

/-! ### The splits -/

/-- Deleting an edge `rx` on no cycle inside `s` splits `s` into the side `A` of `r` and the side
`B` of `x`, each connected by its inside edges, with `rx` the only edge between them; a cycle
inside `s` lies in one side, and so does a walk inside `s` that avoids `rx`. -/
theorem exists_split_of_noCycleOn (hconn : G.ConnectedOn s r) (hxs : x ∈ s) (hrx : G.Adj r x)
    (hno : G.NoCycleOn s s(r, x)) :
    ∃ A B : Set V, s = A ∪ B ∧ Disjoint A B ∧ G.ConnectedOn A r ∧ G.ConnectedOn B x ∧
      (∀ ⦃a b⦄, a ∈ A → b ∈ B → G.Adj a b → a = r ∧ b = x) ∧
      (∀ ⦃u⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ s) →
        (∀ w ∈ c.support, w ∈ A) ∨ (∀ w ∈ c.support, w ∈ B)) ∧
      (∀ ⦃a b⦄ (q : G.Walk a b), (∀ w ∈ q.support, w ∈ s) → s(r, x) ∉ q.edges →
        (a ∈ A → ∀ w ∈ q.support, w ∈ A) ∧ (a ∈ B → ∀ w ∈ q.support, w ∈ B)) := by
  set A := G.componentAvoiding s {s(r, x)} r
  have hAs : A ⊆ s := componentAvoiding_subset hconn.1
  have hxA : x ∉ A := hno.not_reachable hrx hconn.1 hxs
  have hxB : x ∈ s \ A := ⟨hxs, hxA⟩
  have hwalk : ∀ ⦃a b⦄ (q : G.Walk a b), (∀ w ∈ q.support, w ∈ s) → s(r, x) ∉ q.edges →
      (a ∈ A → ∀ w ∈ q.support, w ∈ A) ∧ (a ∈ s \ A → ∀ w ∈ q.support, w ∈ s \ A) := by
    intro a b q hq he
    have hE : ∀ e ∈ q.edges, e ∉ ({s(r, x)} : Set (Sym2 V)) := by
      rintro e hq' rfl; exact he hq'
    exact ⟨q.mem_of_adj_closed_of_avoid (fun _ _ ha h => mem_componentAvoiding_of_adj ha h) hq hE,
      q.mem_of_adj_closed_of_avoid (fun _ _ ha h => mem_diff_componentAvoiding_of_adj ha h) hq hE⟩
  refine ⟨A, s \ A, (union_sdiff_cancel hAs).symm, disjoint_sdiff_right,
    connectedOn_componentAvoiding, connectedOn_diff_componentAvoiding hxB fun w hw => ?_,
    fun a b ha hb h => ?_, fun u c hc hcs => ?_, hwalk⟩
  · rcases reachable_or_exists hconn hw.1 with h | ⟨e, he, t, ht, h⟩
    · exact absurd h hw.2
    · rw [mem_singleton_iff] at he
      subst he
      rcases Sym2.mem_iff.1 ht with rfl | rfl
      · exact absurd h hw.2
      · exact h
  · have := mem_of_adj_componentAvoiding hconn.1 ha hb h
    rw [mem_singleton_iff, Sym2.eq_iff] at this
    rcases this with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd (h2 ▸ self_mem_componentAvoiding) hb.2
  · have hne := hno c hc hcs
    by_cases hu : u ∈ A
    · exact Or.inl ((hwalk c hcs hne).1 hu)
    · exact Or.inr ((hwalk c hcs hne).2 ⟨hcs u c.start_mem_support, hu⟩)

/-- Deleting the first edge `xx'` of a path from `x` to `y` inside `s` whose edges lie on no cycle
inside `s` splits `s` into the side `T` of `x` and the side `B` of `x'`, which contains the rest of
the path; every path from `x` to `y` inside `s` begins with `xx'` and continues in `B`. -/
theorem exists_split_of_isPath (hconn : G.ConnectedOn s x) (P : G.Walk x y) (hxy : x ≠ y)
    (hP : P.IsPath) (hPs : ∀ w ∈ P.support, w ∈ s) (hPno : ∀ e ∈ P.edges, G.NoCycleOn s e) :
    ∃ (x' : V) (_ : G.Adj x x') (P' : G.Walk x' y) (T B : Set V), s = T ∪ B ∧ Disjoint T B ∧
      G.ConnectedOn T x ∧ G.ConnectedOn B x' ∧ P'.IsPath ∧ (∀ w ∈ P'.support, w ∈ B) ∧
      (∀ e ∈ P'.edges, G.NoCycleOn B e) ∧
      (∀ ⦃a b⦄, a ∈ T → b ∈ B → G.Adj a b → a = x ∧ b = x') ∧
      (∀ ⦃u⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ s) →
        (∀ w ∈ c.support, w ∈ T) ∨ (∀ w ∈ c.support, w ∈ B)) ∧
      (∀ Q : G.Walk x y, Q.IsPath → (∀ w ∈ Q.support, w ∈ s) →
        ∃ Q'' : G.Walk x' y, Q''.IsPath ∧ (∀ w ∈ Q''.support, w ∈ B) ∧
          Q.edges = s(x, x') :: Q''.edges) := by
  cases P with
  | nil => exact absurd rfl hxy
  | @cons _ x' _ hxx' P' =>
    rw [Walk.cons_isPath_iff] at hP
    have hx's : x' ∈ s := hPs x' (by simp)
    obtain ⟨T, B, hsTB, hTB, hT, hB, hcross, hcyc, hwalk⟩ :=
      exists_split_of_noCycleOn hconn hx's hxx' (hPno _ (by simp))
    have hsub : ∀ ⦃a b⦄ (q : G.Walk a b), x ∉ q.support → s(x, x') ∉ q.edges :=
      fun _ _ q hq he => hq (q.fst_mem_support_of_mem_edges he)
    have hP's : ∀ w ∈ P'.support, w ∈ s := fun w hw => hPs w (by simp [hw])
    have hP'B := (hwalk P' hP's (hsub P' hP.2)).2 hB.1
    refine ⟨x', hxx', P', T, B, hsTB, hTB, hT, hB, hP.1, hP'B,
      fun e he => (hPno e (by simp [he])).mono (by rw [hsTB]; exact subset_union_right), hcross,
      hcyc,
      fun Q hQ hQs => ?_⟩
    cases Q with
    | nil => exact absurd rfl hxy
    | @cons _ w _ hxw Q₁ =>
      rw [Walk.cons_isPath_iff] at hQ
      have hQ₁s : ∀ z ∈ Q₁.support, z ∈ s := fun z hz => hQs z (by simp [hz])
      by_cases hw : w = x'
      · subst hw
        exact ⟨Q₁, hQ.1, (hwalk Q₁ hQ₁s (hsub Q₁ hQ.2)).2 hB.1, Walk.edges_cons _ _⟩
      · exfalso
        have hne : s(x, x') ∉ (Walk.cons hxw Walk.nil : G.Walk x w).edges := by
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff, true_and]
          rintro (h | ⟨-, h⟩)
          · exact hw h.symm
          · exact hxx'.ne h.symm
        have hwT : w ∈ T := (hwalk (Walk.cons hxw Walk.nil) (by
          intro z hz
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact hconn.1
          · exact hQ₁s _ Q₁.start_mem_support) hne).1 hT.1 w (by simp)
        have hyT := (hwalk Q₁ hQ₁s (hsub Q₁ hQ.2)).1 hwT y Q₁.end_mem_support
        exact Set.disjoint_left.1 hTB hyT (hP'B y P'.end_mem_support)

/-- In a cactus, deleting the two edges `rx` and `ry` at `r` of a cycle inside `s` splits `s` into
the side `A` of `r` and the side `B` of `x` and `y`, each connected by its inside edges, joined only
by `rx` and `ry`. The rest of the cycle is a path `P` from `x` to `y` in `B` whose edges lie on no
cycle inside `B`, and a cycle inside `s` lies in one side or has the edges of the cycle
`r, x, …, y, r`. -/
theorem IsCactus.exists_split_of_mem_edges (hG : G.IsCactus) (hconn : G.ConnectedOn s r)
    (hrx : G.Adj r x) {u : V} (c : G.Walk u u) (hc : c.IsCycle) (hcs : ∀ w ∈ c.support, w ∈ s)
    (he : s(r, x) ∈ c.edges) :
    ∃ (y : V) (hry : G.Adj r y) (P : G.Walk x y) (A B : Set V), x ≠ y ∧ P.IsPath ∧
      s = A ∪ B ∧ Disjoint A B ∧ G.ConnectedOn A r ∧ G.ConnectedOn B x ∧
      (∀ w ∈ P.support, w ∈ B) ∧ (∀ e ∈ P.edges, G.NoCycleOn B e) ∧
      (∀ ⦃a b⦄, a ∈ A → b ∈ B → G.Adj a b → a = r ∧ (b = x ∨ b = y)) ∧
      (∀ ⦃w⦄ (c' : G.Walk w w), c'.IsCycle → (∀ z ∈ c'.support, z ∈ s) →
        (∀ z ∈ c'.support, z ∈ A) ∨ (∀ z ∈ c'.support, z ∈ B) ∨
          ∀ e, e ∈ c'.edges ↔ e ∈ (Walk.cons hrx (P.concat hry.symm)).edges) := by
  classical
  have hr := hconn.1
  have hxs : x ∈ s := hcs x (c.snd_mem_support_of_mem_edges he)
  have hreach : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, x)}).Reachable r x :=
    ((adj_and_reachable_delete_edges_iff_exists_cycle
      (G := ((⊤ : G.Subgraph).induce s).spanningCoe)).2
      ⟨u, c.transfer _ fun _ he => c.mem_edgeSet_spanningCoe_induce_top hcs he, hc.transfer _,
        by rwa [Walk.edges_transfer]⟩).2
  have hle : ((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, x)} ≤ G :=
    (deleteEdges_le _).trans (Subgraph.spanningCoe_le _)
  obtain ⟨W, hW⟩ :
      ∃ W : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, x)}).Walk r x, W.IsPath :=
    ⟨_, hreach.some.bypass_isPath⟩
  obtain ⟨y, hy, Q, hW⟩ : ∃ (y : V)
      (_ : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, x)}).Adj r y)
      (Q : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, x)}).Walk y x),
      Q.IsPath ∧ r ∉ Q.support := by
    cases W with
    | nil => exact absurd rfl hrx.ne
    | cons hy Q =>
      rw [Walk.cons_isPath_iff] at hW
      exact ⟨_, hy, Q, hW⟩
  have hy' := hy
  rw [deleteEdges_adj, Subgraph.spanningCoe_adj, Subgraph.induce_adj, Subgraph.top_adj,
    mem_singleton_iff] at hy'
  obtain ⟨⟨-, hys, hry⟩, hyE⟩ := hy'
  have hxy : x ≠ y := by rintro rfl; exact hyE rfl
  set P : G.Walk x y := (Q.mapLe hle).reverse with hPdef
  have hP : P.IsPath := (hW.1.mapLe hle).reverse
  have hrP : r ∉ P.support := by
    rw [hPdef, Walk.support_reverse, List.mem_reverse, Walk.support_mapLe_eq_support]
    exact hW.2
  have hPs : ∀ w ∈ P.support, w ∈ s := by
    rw [hPdef, Walk.support_reverse]
    intro w hw
    rw [List.mem_reverse, Walk.support_mapLe_eq_support] at hw
    refine Q.mem_of_adj_closed (fun a b _ h => ?_) hys w hw
    rw [deleteEdges_adj] at h
    exact h.1.2.1
  set E : Set (Sym2 V) := {s(r, x), s(r, y)} with hEdef
  set C := Walk.cons hrx (P.concat hry.symm) with hCdef
  have hCedges : C.edges = s(r, x) :: (P.edges ++ [s(y, r)]) := by
    rw [hCdef, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
  have hrxy : s(r, x) ≠ s(y, r) := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hry.ne h
    · exact hxy h
  have hC : C.IsCycle := by
    rw [hCdef, Walk.cons_isCycle_iff, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    refine ⟨hP.concat hrP hry.symm, ?_⟩
    rintro (h | h)
    · exact hrP (P.fst_mem_support_of_mem_edges h)
    · exact hrxy h
  have hrxC : s(r, x) ∈ C.edges := by rw [hCedges]; simp
  have hryC : s(r, y) ∈ C.edges := by
    have h : s(r, y) = s(y, r) := Sym2.eq_swap
    rw [hCedges, h]; simp
  have hPC : ∀ e ∈ P.edges, e ∈ C.edges := by
    intro e he; rw [hCedges]; simp [he]
  have hEC : ∀ e ∈ E, e ∈ C.edges := by
    intro e he
    rw [hEdef, mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact hrxC
    · exact hryC
  have hPE : ∀ e ∈ P.edges, e ∉ E := by
    intro e he heE
    rw [hEdef, mem_insert_iff, mem_singleton_iff] at heE
    rcases heE with rfl | rfl
    · exact hrP (P.fst_mem_support_of_mem_edges he)
    · exact hrP (P.fst_mem_support_of_mem_edges he)
  set A := G.componentAvoiding s E r with hAdef
  have hAs : A ⊆ s := componentAvoiding_subset hr
  have hxA : x ∉ A := by
    intro hx
    have hE : {s(r, y)} ∪ {s(r, x)} = E := by rw [hEdef, singleton_union, pair_comm]
    have h2 : ((((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, y)}).deleteEdges
        {s(r, x)}).Reachable r x := by
      rw [deleteEdges_deleteEdges, hE]; exact hx
    have hne : s(r, x) ≠ s(r, y) := by
      rw [Ne, Sym2.eq_iff]
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hxy h
      · exact hry.ne h
    obtain ⟨w, c', hc', he'⟩ := (adj_and_reachable_delete_edges_iff_exists_cycle
      (G := ((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, y)})).1 ⟨by
        rw [deleteEdges_adj, Subgraph.spanningCoe_adj, Subgraph.induce_adj, Subgraph.top_adj,
          mem_singleton_iff]
        exact ⟨⟨hr, hxs, hrx⟩, hne⟩, h2⟩
    have hle₂ : ((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges {s(r, y)} ≤ G :=
      (deleteEdges_le _).trans (Subgraph.spanningCoe_le _)
    have hsub := hG.2 (c'.mapLe hle₂) C (hc'.mapLe hle₂) hC s(r, x)
      (by rwa [Walk.edges_mapLe_eq_edges]) hrxC
    have hry' : s(r, y) ∈ (c'.mapLe hle₂).edges := by
      rw [← Walk.mem_edges_toSubgraph, hsub, Walk.mem_edges_toSubgraph]; exact hryC
    rw [Walk.edges_mapLe_eq_edges] at hry'
    have := c'.edges_subset_edgeSet hry'
    rw [edgeSet_deleteEdges] at this
    exact this.2 rfl
  have hxB : x ∈ s \ A := ⟨hxs, hxA⟩
  have hPB : ∀ w ∈ P.support, w ∈ s \ A :=
    P.mem_of_adj_closed_of_avoid (fun _ _ ha h => mem_diff_componentAvoiding_of_adj ha h) hPs hPE
      hxB
  have hxy' : (((⊤ : G.Subgraph).induce s).spanningCoe.deleteEdges E).Reachable x y :=
    P.reachable_of_avoid hPs hPE
  have hwalk : ∀ ⦃a b⦄ (q : G.Walk a b), (∀ w ∈ q.support, w ∈ s) → (∀ e ∈ q.edges, e ∉ E) →
      (a ∈ A → ∀ w ∈ q.support, w ∈ A) ∧ (a ∈ s \ A → ∀ w ∈ q.support, w ∈ s \ A) :=
    fun _ _ q hq hE =>
      ⟨q.mem_of_adj_closed_of_avoid (fun _ _ ha h => mem_componentAvoiding_of_adj ha h) hq hE,
        q.mem_of_adj_closed_of_avoid (fun _ _ ha h => mem_diff_componentAvoiding_of_adj ha h) hq
          hE⟩
  refine ⟨y, hry, P, A, s \ A, hxy, hP, (union_sdiff_cancel hAs).symm, disjoint_sdiff_right,
    connectedOn_componentAvoiding, connectedOn_diff_componentAvoiding hxB fun w hw => ?_, hPB, ?_,
    ?_, ?_⟩
  · rcases reachable_or_exists hconn hw.1 with h | ⟨e, he, t, ht, h⟩
    · exact absurd h hw.2
    · rw [hEdef, mem_insert_iff, mem_singleton_iff] at he
      rcases he with rfl | rfl <;> rcases Sym2.mem_iff.1 ht with rfl | rfl
      · exact absurd h hw.2
      · exact h
      · exact absurd h hw.2
      · exact hxy'.trans h
  · intro e he w c' hc' hc'B hec'
    have hsub := hG.2 c' C hc' hC e hec' (hPC e he)
    have hrc' : r ∈ c'.support := by
      rw [← Walk.mem_verts_toSubgraph, hsub, Walk.mem_verts_toSubgraph]
      exact C.start_mem_support
    exact (hc'B r hrc').2 self_mem_componentAvoiding
  · intro a b ha hb h
    have hbr : b ≠ r := fun hbr => hb.2 (hbr ▸ self_mem_componentAvoiding)
    have := mem_of_adj_componentAvoiding hr ha hb h
    rw [hEdef, mem_insert_iff, mem_singleton_iff] at this
    rcases this with h' | h' <;> rw [Sym2.eq_iff] at h'
    · rcases h' with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact absurd h2 hbr
    · rcases h' with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact ⟨h1, Or.inr h2⟩
      · exact absurd h2 hbr
  · intro w c' hc' hc's
    by_cases hE' : ∃ e ∈ c'.edges, e ∈ E
    · obtain ⟨e, hec', heE⟩ := hE'
      have hsub := hG.2 c' C hc' hC e hec' (hEC e heE)
      refine Or.inr (Or.inr fun e' => ?_)
      rw [← Walk.mem_edges_toSubgraph, hsub, Walk.mem_edges_toSubgraph]
    · push Not at hE'
      by_cases hw : w ∈ A
      · exact Or.inl ((hwalk c' hc's hE').1 hw)
      · exact Or.inr (Or.inl ((hwalk c' hc's hE').2 ⟨hc's w c'.start_mem_support, hw⟩))

end SimpleGraph
