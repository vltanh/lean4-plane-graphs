module

public import PlaneGraphs.Drawing.Cycle

/-! # Comparing drawings, edges and cycles, and replacing pieces of a drawing

* `SimpleGraph.PlaneDrawing.polygon_eq_of_forall_pos_eq`: two drawings that place the vertices of a
  walk at the same points give it the same polygon, and so the same inside.
* `SimpleGraph.PlaneDrawing.polygon_induce`: the polygon of a walk in a set of vertices is that of
  its lift to the induced subgraph, in a drawing of the subgraph that places these vertices at the
  same points.
* `SimpleGraph.PlaneDrawing.mem_edges_of_mem_seg_of_mem_polygon`: a point of the segment of an edge
  on the polygon of a walk, other than the points of the ends, makes the edge an edge of the walk.
* `SimpleGraph.PlaneDrawing.pos_mem_inside_or_mem_support`: an edge with one end inside a cycle has
  its other end inside the cycle or on it.
* `SimpleGraph.PlaneDrawing.disjoint_seg_inside`: an edge with no end inside a cycle, which is an
  edge of the cycle when both its ends are on it, has no point inside the cycle.
* `Set.attachedPiece S att x`: the vertex `x` and the vertices of `S` that `att` attaches at `x`.
* `SimpleGraph.PlaneDrawing.exists_replace`: the vertices of a set `S`, each attached through the
  vertices of `S` to one vertex `x` outside `S`, can be drawn again, those attached at `x` with `x`
  by a drawing of the subgraph they induce that lies in a region at `x` off the drawing, when the
  regions at distinct vertices are disjoint.

## References

* E. A. Dinitz, A. V. Karzanov, M. V. Lomonosov, *On the structure of the system of minimum edge
  cuts of a graph*, in *Studies in Discrete Optimization* (A. A. Fridman, ed.), Nauka, Moscow, 1976,
  290-306 (in Russian), Section 7: the regularization of a plane drawing, which makes it regular by
  drawing parts of it again. The proofs here are the package's own.
-/

@[expose] public noncomputable section

open Set

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V}

/-! ### Polygons and the points of the vertices -/

/-- Two drawings that place the vertices of a walk at the same points give it the same polygon. -/
theorem polygon_eq_of_forall_pos_eq (D D' : G.PlaneDrawing) {u v : V} (p : G.Walk u v)
    (h : ∀ w ∈ p.support, D.pos w = D'.pos w) : D.polygon p = D'.polygon p := by
  induction p with
  | nil => rw [polygon_nil, polygon_nil]
  | cons hadj p ih =>
    rw [polygon_cons, polygon_cons, ih fun w hw => h w (List.mem_cons_of_mem _ hw), seg_mk,
      seg_mk, h _ List.mem_cons_self, h _ (List.mem_cons_of_mem _ p.start_mem_support)]

/-- Two drawings that place the vertices of a walk at the same points give it the same inside. -/
theorem inside_eq_of_forall_pos_eq (D D' : G.PlaneDrawing) {u v : V} (p : G.Walk u v)
    (h : ∀ w ∈ p.support, D.pos w = D'.pos w) : D.inside p = D'.inside p := by
  rw [inside, inside, D.polygon_eq_of_forall_pos_eq D' p h]

/-- The polygon of a walk in a set `s` of vertices is that of its lift to the subgraph induced by
`s`, in a drawing of that subgraph that places the vertices of `s` at the same points. -/
theorem polygon_induce (D : G.PlaneDrawing) {s : Set V} (E : (G.induce s).PlaneDrawing)
    (hE : ∀ v (hv : v ∈ s), E.pos ⟨v, hv⟩ = D.pos v) {u v : V} (p : G.Walk u v)
    (hp : ∀ w ∈ p.support, w ∈ s) : E.polygon (p.induce s hp) = D.polygon p := by
  induction p with
  | nil => rw [Walk.induce_nil, polygon_nil, polygon_nil]
  | cons hadj p ih =>
    rw [Walk.induce_cons, polygon_cons, polygon_cons, ih, seg_mk, seg_mk, hE, hE]

/-- The inside of a walk in a set `s` of vertices is that of its lift to the subgraph induced by
`s`, in a drawing of that subgraph that places the vertices of `s` at the same points. -/
theorem inside_induce (D : G.PlaneDrawing) {s : Set V} (E : (G.induce s).PlaneDrawing)
    (hE : ∀ v (hv : v ∈ s), E.pos ⟨v, hv⟩ = D.pos v) {u v : V} (p : G.Walk u v)
    (hp : ∀ w ∈ p.support, w ∈ s) : E.inside (p.induce s hp) = D.inside p := by
  rw [inside, inside, D.polygon_induce E hE p hp]

/-! ### Edges and cycles -/

variable (D : G.PlaneDrawing)

/-- A point of the segment of an edge on the polygon of a walk, other than the points of the ends
of the edge, makes the edge an edge of the walk: the segments of distinct edges meet only in the
points of common ends. -/
theorem mem_edges_of_mem_seg_of_mem_polygon {a b u v : V} (h : G.Adj a b) {p : G.Walk u v}
    {z : ℂ} (hz : z ∈ D.seg s(a, b)) (hzp : z ∈ D.polygon p) (hza : z ≠ D.pos a)
    (hzb : z ≠ D.pos b) : s(a, b) ∈ p.edges := by
  obtain ⟨e, he, hze⟩ := D.mem_polygon.1 hzp
  by_contra hne
  have hne' : s(a, b) ≠ e := fun h' => hne (h' ▸ he)
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := D.seg_inter_seg_subset h (p.edges_subset_edgeSet he) hne' ⟨hz, hze⟩
  rcases Sym2.mem_iff.1 hy with rfl | rfl
  exacts [hza rfl, hzb rfl]

variable {x : V} {c : G.Walk x x}

/-- The point of a vertex inside a cycle is not on the cycle. -/
theorem notMem_support_of_pos_mem_inside (hc : c.IsCycle) {u : V} (hu : D.pos u ∈ D.inside c) :
    u ∉ c.support := fun h =>
  (D.disjoint_polygon_inside c).ne_of_mem ((D.pos_mem_polygon_iff hc.not_nil).2 h) hu rfl

/-- If one end of an edge lies inside a cycle, the other end lies inside the cycle or on it: the
segment of the edge does not meet the polygon before its other end. -/
theorem pos_mem_inside_or_mem_support (hc : c.IsCycle) {u w : V} (huw : G.Adj u w)
    (hu : D.pos u ∈ D.inside c) : D.pos w ∈ D.inside c ∨ w ∈ c.support := by
  by_contra h
  rw [not_or] at h
  have hu' := D.notMem_support_of_pos_mem_inside hc hu
  have hdisj : Disjoint (D.seg s(u, w)) (D.polygon c) := by
    refine Set.disjoint_left.2 fun z hz hzc => ?_
    have hzu : z ≠ D.pos u := fun h' => (D.disjoint_polygon_inside c).ne_of_mem hzc hu h'
    have hzw : z ≠ D.pos w := fun h' => h.2 ((D.pos_mem_polygon_iff hc.not_nil).1 (h' ▸ hzc))
    exact hu' (c.fst_mem_support_of_mem_edges
      (D.mem_edges_of_mem_seg_of_mem_polygon huw hz hzc hzu hzw))
  exact h.1 ((D.isConnected_seg _).isPreconnected.subset_inside hdisj
    (D.pos_mem_seg (Sym2.mem_mk_left u w)) hu (D.pos_mem_seg (Sym2.mem_mk_right u w)))

/-- An edge with no end inside a cycle, which is an edge of the cycle when both its ends are on the
cycle, has no point inside the cycle. Otherwise its open segment, which does not meet the polygon,
would lie inside the cycle, and its ends, in the closure of the inside but not inside, would be on
the polygon. -/
theorem disjoint_seg_inside (hc : c.IsCycle) {u w : V} (huw : G.Adj u w)
    (hu : D.pos u ∉ D.inside c) (hw : D.pos w ∉ D.inside c)
    (hch : u ∈ c.support → w ∈ c.support → s(u, w) ∈ c.edges) :
    Disjoint (D.seg s(u, w)) (D.inside c) := by
  by_cases hep : s(u, w) ∈ c.edges
  · exact (D.disjoint_polygon_inside c).mono_left (D.seg_subset_polygon hep)
  refine Set.disjoint_left.2 fun z hz hzi => ?_
  have hzu : z ≠ D.pos u := fun h => hu (h ▸ hzi)
  have hzw : z ≠ D.pos w := fun h => hw (h ▸ hzi)
  have hzo : z ∈ openSegment ℝ (D.pos u) (D.pos w) :=
    mem_openSegment_of_ne_left_right hzu.symm hzw.symm hz
  have hdisj : Disjoint (openSegment ℝ (D.pos u) (D.pos w)) (D.polygon c) := by
    refine Set.disjoint_left.2 fun y hy hyc => hep ?_
    have hy' : y ∈ D.seg s(u, w) := openSegment_subset_segment _ _ _ hy
    refine D.mem_edges_of_mem_seg_of_mem_polygon huw hy' hyc (fun h => ?_) (fun h => ?_)
    · rw [h, left_mem_openSegment_iff] at hy
      exact huw.ne (D.injective hy)
    · rw [h, right_mem_openSegment_iff] at hy
      exact huw.ne (D.injective hy)
  have hsub := (convex_openSegment _ _).isPreconnected.subset_inside hdisj hzo hzi
  have hcl : ∀ y ∈ D.seg s(u, w), y ∉ D.inside c → y ∈ D.polygon c := by
    intro y hy hyi
    have h := closure_mono hsub (segment_subset_closure_openSegment hy)
    rw [closure_eq_self_union_frontier] at h
    exact D.frontier_inside hc ▸ h.resolve_left hyi
  exact hep (hch
    ((D.pos_mem_polygon_iff hc.not_nil).1 (hcl _ (D.pos_mem_seg (Sym2.mem_mk_left u w)) hu))
    ((D.pos_mem_polygon_iff hc.not_nil).1 (hcl _ (D.pos_mem_seg (Sym2.mem_mk_right u w)) hw)))

end SimpleGraph.PlaneDrawing

/-! ### Replacing pieces of a drawing -/

namespace Set

variable {V : Type*}

/-- The piece attached at `x`: `x` and the vertices of `S` that `att` attaches at `x`. -/
def attachedPiece (S : Set V) (att : V → V) (x : V) : Set V := insert x {v | v ∈ S ∧ att v = x}

theorem mem_attachedPiece_self (S : Set V) (att : V → V) (x : V) : x ∈ S.attachedPiece att x :=
  mem_insert _ _

theorem mem_attachedPiece_att {S : Set V} {att : V → V} {v : V} (hv : v ∈ S) :
    v ∈ S.attachedPiece att (att v) :=
  Or.inr ⟨hv, rfl⟩

end Set

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : G.PlaneDrawing)

/-- Replacing pieces of a drawing. Let `S` be a set of vertices and `att` attach each vertex of `S`
at a vertex outside `S`, so that an edge from a vertex `u` of `S` goes to a vertex of `S` attached
at the same vertex, or to the vertex `att u` itself. For each attaching vertex `x`, let a drawing of
the subgraph induced by the piece at `x` place `x` where `D` does and lie, but for that point, in a
region `Ω x` off the drawing `D`, the regions at distinct vertices being disjoint. Then the drawing
that places the vertices of `S` as these drawings do, and the other vertices as `D` does, is a
plane drawing. Its points are points of `D` that come from the vertices off `S` and the edges
between them, and points of the drawings of the pieces. -/
theorem exists_replace {S : Set V} {att : V → V} (hatt : ∀ u ∈ S, att u ∉ S)
    (hadj : ∀ ⦃u w : V⦄, u ∈ S → G.Adj u w → (w ∈ S ∧ att w = att u) ∨ w = att u)
    {Ω : V → Set ℂ} (hΩ : ∀ u ∈ S, Disjoint (Ω (att u)) D.image)
    (hΩΩ : ∀ u ∈ S, ∀ w ∈ S, att u ≠ att w → Disjoint (Ω (att u)) (Ω (att w)))
    (E : ∀ x, (G.induce (S.attachedPiece att x)).PlaneDrawing)
    (hEx : ∀ u ∈ S, (E (att u)).pos ⟨att u, mem_attachedPiece_self S att (att u)⟩ = D.pos (att u))
    (hEΩ : ∀ u ∈ S, (E (att u)).image ⊆ insert (D.pos (att u)) (Ω (att u))) :
    ∃ D' : G.PlaneDrawing, (∀ v ∉ S, D'.pos v = D.pos v) ∧
      (∀ u ∈ S, ∀ v (hv : v ∈ S.attachedPiece att (att u)), D'.pos v = (E (att u)).pos ⟨v, hv⟩) ∧
      ∀ z ∈ D'.image, (∃ v ∉ S, D.pos v = z) ∨
        (∃ v w, v ∉ S ∧ w ∉ S ∧ G.Adj v w ∧ z ∈ D.seg s(v, w)) ∨
          ∃ u ∈ S, z ∈ (E (att u)).image := by
  classical
  have htr : ∀ x y, x = y → ∀ v (hx : v ∈ S.attachedPiece att x) (hy : v ∈ S.attachedPiece att y),
      (E x).pos ⟨v, hx⟩ = (E y).pos ⟨v, hy⟩ := by
    rintro x _ rfl v hx hy
    rfl
  let q : V → ℂ := fun v =>
    if hv : v ∈ S then (E (att v)).pos ⟨v, mem_attachedPiece_att hv⟩ else D.pos v
  have hqR : ∀ v, v ∉ S → q v = D.pos v := fun v hv => dite_eq_right hv
  have hqP : ∀ u ∈ S, ∀ v (hv : v ∈ S.attachedPiece att (att u)),
      q v = (E (att u)).pos ⟨v, hv⟩ := by
    intro u hu v hv
    rcases hv with hv | ⟨hvS, hvx⟩
    · subst hv
      rw [hqR _ (hatt u hu), hEx u hu]
    · exact (dite_eq_left hvS).trans (htr _ _ hvx v _ _)
  have hΩD : ∀ u ∈ S, ∀ z ∈ D.image, z ∉ Ω (att u) :=
    fun u hu z hz hzΩ => (hΩ u hu).ne_of_mem hzΩ hz rfl
  have hqΩ : ∀ u ∈ S, q u ∈ Ω (att u) := by
    intro u hu
    have h1 : q u ∈ insert (D.pos (att u)) (Ω (att u)) := by
      rw [hqP u hu u (mem_attachedPiece_att hu)]
      exact hEΩ u hu ((E (att u)).pos_mem_image _)
    refine h1.resolve_left fun h => ?_
    rw [hqP u hu u (mem_attachedPiece_att hu), ← hEx u hu] at h
    have huu : u = att u := congrArg Subtype.val ((E (att u)).injective h)
    exact hatt u hu (huu ▸ hu)
  have hcls : ∀ ⦃v w⦄, G.Adj v w → (v ∉ S ∧ w ∉ S) ∨
      ∃ u ∈ S, v ∈ S.attachedPiece att (att u) ∧ w ∈ S.attachedPiece att (att u) := by
    intro v w h
    by_cases hv : v ∈ S
    · refine Or.inr ⟨v, hv, mem_attachedPiece_att hv, ?_⟩
      rcases hadj hv h with ⟨hw, hwv⟩ | hw
      · exact Or.inr ⟨hw, hwv⟩
      · exact Or.inl hw
    · by_cases hw : w ∈ S
      · refine Or.inr ⟨w, hw, ?_, mem_attachedPiece_att hw⟩
        rcases hadj hw h.symm with ⟨hv', -⟩ | hv'
        · exact absurd hv' hv
        · exact Or.inl hv'
      · exact Or.inl ⟨hv, hw⟩
  have hout : ∀ u ∈ S, ∀ z, z ∉ S.attachedPiece att (att u) →
      q z ∉ insert (D.pos (att u)) (Ω (att u)) := by
    intro u hu z hz hzin
    by_cases hzS : z ∈ S
    · have hne : att z ≠ att u := fun h => hz (Or.inr ⟨hzS, h⟩)
      rcases hzin with h | h
      · exact hΩD z hzS _ (D.pos_mem_image _) (h ▸ hqΩ z hzS)
      · exact (hΩΩ z hzS u hu hne).ne_of_mem (hqΩ z hzS) h rfl
    · rw [hqR z hzS] at hzin
      rcases hzin with h | h
      · exact hz (Or.inl (D.injective h))
      · exact hΩD u hu _ (D.pos_mem_image _) h
  have hsegR : ∀ ⦃v w⦄, v ∉ S → w ∉ S → segment ℝ (q v) (q w) = D.seg s(v, w) := by
    intro v w hv hw
    rw [hqR v hv, hqR w hw, seg_mk]
  have hsegP : ∀ u ∈ S, ∀ ⦃v w⦄ (hv : v ∈ S.attachedPiece att (att u))
      (hw : w ∈ S.attachedPiece att (att u)),
      segment ℝ (q v) (q w) = (E (att u)).seg s(⟨v, hv⟩, ⟨w, hw⟩) := by
    intro u hu v w hv hw
    rw [hqP u hu v hv, hqP u hu w hw, seg_mk]
  have hsegPsub : ∀ u ∈ S, ∀ ⦃v w⦄ (hv : v ∈ S.attachedPiece att (att u))
      (hw : w ∈ S.attachedPiece att (att u)), G.Adj v w →
      segment ℝ (q v) (q w) ⊆ insert (D.pos (att u)) (Ω (att u)) := by
    intro u hu v w hv hw h
    rw [hsegP u hu hv hw]
    exact ((E (att u)).seg_subset_image h).trans (hEΩ u hu)
  have hRP : ∀ ⦃v w v' w'⦄, G.Adj v w → G.Adj v' w' → v ∉ S → w ∉ S → ∀ u ∈ S,
      ∀ (hv' : v' ∈ S.attachedPiece att (att u)) (hw' : w' ∈ S.attachedPiece att (att u)),
      segment ℝ (q v) (q w) ∩ segment ℝ (q v') (q w') ⊆ q '' ({v, w} ∩ {v', w'}) := by
    intro v w v' w' h h' hv hw u hu hv' hw' z ⟨hz, hz'⟩
    rw [hsegR hv hw] at hz
    have hzx : z = D.pos (att u) :=
      (hsegPsub u hu hv' hw' h' hz').resolve_right (hΩD u hu z (D.seg_subset_image h hz))
    subst hzx
    have h1 : att u ∈ ({v, w} : Set V) := by
      by_contra hn
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
      exact D.notMem_segment h hn.1 hn.2 hz
    have h2 : att u ∈ ({v', w'} : Set V) := by
      by_contra hn
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
      rw [hsegP u hu hv' hw', ← hEx u hu, seg_mk] at hz'
      exact (E (att u)).notMem_segment (u := ⟨v', hv'⟩) (v := ⟨w', hw'⟩) h'
        (fun e => hn.1 (congrArg Subtype.val e)) (fun e => hn.2 (congrArg Subtype.val e)) hz'
    exact ⟨att u, ⟨h1, h2⟩, hqR _ (hatt u hu)⟩
  refine ⟨⟨q, ?_, ?_, ?_⟩, hqR, hqP, ?_⟩
  · intro v w hvw
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · by_cases hx : att v = att w
      · have hw' : w ∈ S.attachedPiece att (att v) := Or.inr ⟨hw, hx.symm⟩
        rw [hqP v hv v (mem_attachedPiece_att hv), hqP v hv w hw'] at hvw
        exact congrArg Subtype.val ((E (att v)).injective hvw)
      · exact absurd hvw ((hΩΩ v hv w hw hx).ne_of_mem (hqΩ v hv) (hqΩ w hw))
    · rw [hqR w hw] at hvw
      exact absurd (hvw ▸ hqΩ v hv) (hΩD v hv _ (D.pos_mem_image w))
    · rw [hqR v hv] at hvw
      exact absurd (hvw ▸ hqΩ w hw) (hΩD w hw _ (D.pos_mem_image v))
    · rw [hqR v hv, hqR w hw] at hvw
      exact D.injective hvw
  · intro v w z h hzv hzw
    rcases hcls h with ⟨hv, hw⟩ | ⟨u, hu, hv, hw⟩
    · rw [hsegR hv hw]
      by_cases hz : z ∈ S
      · exact fun hzs => hΩD z hz _ (D.seg_subset_image h hzs) (hqΩ z hz)
      · rw [hqR z hz]
        exact D.notMem_segment h hzv hzw
    · by_cases hz : z ∈ S.attachedPiece att (att u)
      · rw [hsegP u hu hv hw, hqP u hu z hz, seg_mk]
        exact (E (att u)).notMem_segment (u := ⟨v, hv⟩) (v := ⟨w, hw⟩) h
          (fun e => hzv (congrArg Subtype.val e)) (fun e => hzw (congrArg Subtype.val e))
      · exact fun hzs => hout u hu z hz (hsegPsub u hu hv hw h hzs)
  · intro v w v' w' h h' hne
    rcases hcls h with ⟨hv, hw⟩ | ⟨u, hu, hv, hw⟩ <;>
      rcases hcls h' with ⟨hv', hw'⟩ | ⟨u', hu', hv', hw'⟩
    · rw [hsegR hv hw, hsegR hv' hw', seg_mk, seg_mk]
      refine (D.segment_inter_subset h h' hne).trans ?_
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, hy, hqR y ?_⟩
      rcases hy.1 with rfl | rfl
      exacts [hv, hw]
    · exact hRP h h' hv hw u' hu' hv' hw'
    · rw [inter_comm, inter_comm {v, w}]
      exact hRP h' h hv' hw' u hu hv hw
    · by_cases hx : att u = att u'
      · have hv'' : v' ∈ S.attachedPiece att (att u) := hx ▸ hv'
        have hw'' : w' ∈ S.attachedPiece att (att u) := hx ▸ hw'
        rw [hsegP u hu hv hw, hsegP u hu hv'' hw'', seg_mk, seg_mk]
        have hne' :
            s((⟨v, hv⟩ : S.attachedPiece att (att u)), ⟨w, hw⟩) ≠ s(⟨v', hv''⟩, ⟨w', hw''⟩) := by
          intro he
          apply hne
          simpa using congrArg (Sym2.map Subtype.val) he
        refine ((E (att u)).segment_inter_subset
          (show (G.induce _).Adj ⟨v, hv⟩ ⟨w, hw⟩ from h)
          (show (G.induce _).Adj ⟨v', hv''⟩ ⟨w', hw''⟩ from h') hne').trans ?_
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨y.val, ?_, hqP u hu y.val y.property⟩
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff] at hy ⊢
        exact hy
      · rintro z ⟨hz, hz'⟩
        exfalso
        rcases hsegPsub u hu hv hw h hz with h1 | h1 <;>
          rcases hsegPsub u' hu' hv' hw' h' hz' with h2 | h2
        · exact hx (D.injective (h1.symm.trans h2))
        · exact hΩD u' hu' _ (D.pos_mem_image _) (h1 ▸ h2)
        · exact hΩD u hu _ (D.pos_mem_image _) (h2 ▸ h1)
        · exact (hΩΩ u hu u' hu' hx).ne_of_mem h1 h2 rfl
  · intro z hz
    rcases (mem_image _).1 hz with ⟨v, rfl⟩ | ⟨e, he, hze⟩
    · by_cases hv : v ∈ S
      · refine Or.inr (Or.inr ⟨v, hv, ?_⟩)
        change q v ∈ _
        rw [hqP v hv v (mem_attachedPiece_att hv)]
        exact (E _).pos_mem_image _
      · exact Or.inl ⟨v, hv, (hqR v hv).symm⟩
    · induction e using Sym2.ind with
      | h v w =>
        have hze' : z ∈ segment ℝ (q v) (q w) := hze
        rcases hcls he with ⟨hv, hw⟩ | ⟨u, hu, hv, hw⟩
        · exact Or.inr (Or.inl ⟨v, w, hv, hw, he, hsegR hv hw ▸ hze'⟩)
        · refine Or.inr (Or.inr ⟨u, hu, ?_⟩)
          rw [hsegP u hu hv hw] at hze'
          exact (E (att u)).seg_subset_image he hze'

end SimpleGraph.PlaneDrawing
