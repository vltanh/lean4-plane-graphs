module

public import PlaneGraphs.Drawing.Local

/-! # Cactus graphs

A cactus is a connected graph in which every edge lies on at most one cycle; equivalently, two
cycles with distinct subgraphs share at most one vertex.

* `SimpleGraph.IsCactus`.
* `SimpleGraph.IsCactus.subsingleton_inter`, `SimpleGraph.isCactus_iff_subsingleton_inter`: the
  characterization by common vertices.
* `SimpleGraph.PlaneDrawing.IsRegular.exists_gap_subset_inside`: in a regular drawing, the two
  edges of a cycle at a vertex are consecutive in the counterclockwise order, and the gap between
  them that lies inside the cycle meets no point of the drawing.

## References

* F. Harary, G. E. Uhlenbeck, *On the number of Husimi trees, I*, Proc. Nat. Acad. Sci. U.S.A. 39
  (1953), 315-322: cactus graphs, under the name of Husimi trees.
-/

@[expose] public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A cactus: a connected graph in which every edge lies on at most one cycle, that is, two cycles
through a common edge have the same subgraph. -/
def IsCactus (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃u v : V⦄ (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle → c'.IsCycle →
    ∀ e ∈ c.edges, e ∈ c'.edges → c.toSubgraph = c'.toSubgraph

theorem IsCactus.connected (hG : G.IsCactus) : G.Connected := hG.1

/-- In a cactus, two cycles with distinct subgraphs share at most one vertex. If two cycles `c` and
`c'` with no common edge shared two vertices `x` and `y`, the part of `c'` from `x` to `y` and the
part of `c` from `y` back to the second vertex `b` of `c` would join the ends of the first edge
`s(x, b)` of `c` without it; this edge and a path between its ends would form a cycle through an
edge of `c` without the edges of `c` from `y` to `x`. -/
theorem IsCactus.subsingleton_inter (hG : G.IsCactus) {u v : V} {c : G.Walk u u}
    {c' : G.Walk v v} (hc : c.IsCycle) (hc' : c'.IsCycle) (hne : c.toSubgraph ≠ c'.toSubgraph) :
    (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  classical
  have hdisj : ∀ e ∈ c.edges, e ∉ c'.edges := fun e he he' => hne (hG.2 c c' hc hc' e he he')
  rintro x ⟨hxc, hxc'⟩ y ⟨hyc, hyc'⟩
  rw [Walk.mem_verts_toSubgraph] at hxc hxc' hyc hyc'
  by_contra hxy
  have hyC : y ∈ (c.rotate x hxc).support := by
    rwa [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph]
  have hyC' : y ∈ (c'.rotate x hxc').support := by
    rwa [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph]
  have hCe : ∀ e, e ∈ (c.rotate x hxc).edges ↔ e ∈ c.edges := fun e =>
    (c.rotate_edges x hxc).mem_iff
  have hC'e : ∀ e, e ∈ (c'.rotate x hxc').edges ↔ e ∈ c'.edges := fun e =>
    (c'.rotate_edges x hxc').mem_iff
  have hCt : (c.rotate x hxc).IsTrail := (hc.rotate hxc).isCircuit.isTrail
  set P := (c.rotate x hxc).takeUntil y hyC with hP
  set Q := (c.rotate x hxc).dropUntil y hyC with hQ
  set P' := (c'.rotate x hxc').takeUntil y hyC' with hP'
  have hPQ : P.edges.Disjoint Q.edges := hCt.disjoint_edges_takeUntil_dropUntil hyC
  have hPc : ∀ e ∈ P.edges, e ∈ c.edges := fun e he =>
    (hCe e).1 (Walk.edges_takeUntil_subset_edges _ _ he)
  have hQc : ∀ e ∈ Q.edges, e ∈ c.edges := fun e he =>
    (hCe e).1 (Walk.edges_dropUntil_subset_edges _ _ he)
  have hP'c : ∀ e ∈ P'.edges, e ∈ c'.edges := fun e he =>
    (hC'e e).1 (Walk.edges_takeUntil_subset_edges _ _ he)
  have hPt : P.IsTrail := hCt.takeUntil hyC
  obtain ⟨b, h, P₁, hP₁⟩ := Walk.not_nil_iff.1 (Walk.not_nil_of_ne (p := P) hxy)
  obtain ⟨b', h', Q₁, hQ₁⟩ := Walk.not_nil_iff.1 (Walk.not_nil_of_ne (p := Q) (Ne.symm hxy))
  have heP : s(x, b) ∈ P.edges := by rw [hP₁, Walk.edges_cons]; exact List.mem_cons_self
  have hfQ : s(y, b') ∈ Q.edges := by rw [hQ₁, Walk.edges_cons]; exact List.mem_cons_self
  have hP₁P : ∀ e ∈ P₁.edges, e ∈ P.edges := fun e he => by
    rw [hP₁, Walk.edges_cons]; exact List.mem_cons_of_mem _ he
  have heP₁ : s(x, b) ∉ P₁.edges := by
    have := hPt.edges_nodup
    rw [hP₁, Walk.edges_cons, List.nodup_cons] at this
    exact this.1
  -- A walk from `x` to `b` without the edge `s(x, b)`.
  set W : G.Walk x b := P'.append P₁.reverse with hW
  have heW : s(x, b) ∉ W.edges := by
    rw [hW, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse, not_or]
    exact ⟨fun he => hdisj _ (hPc _ heP) (hP'c _ he), heP₁⟩
  set K : G.Walk b b := Walk.cons h.symm W.bypass with hK
  have hKc : K.IsCycle := Path.cons_isCycle ⟨W.bypass, W.bypass_isPath⟩ h.symm
    (fun he => heW (W.edges_bypass_subset_edges (by rwa [Sym2.eq_swap] at he)))
  have heK : s(x, b) ∈ K.edges := by
    rw [hK, Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
  have hKc' := hG.2 K c hKc hc _ heK (hPc _ heP)
  have hfK : s(y, b') ∈ K.edges := by
    rw [← Walk.mem_edges_toSubgraph, hKc', Walk.mem_edges_toSubgraph]
    exact hQc _ hfQ
  rw [hK, Walk.edges_cons, List.mem_cons] at hfK
  rcases hfK with hf | hf
  · exact hPQ (hf ▸ (Sym2.eq_swap ▸ heP)) hfQ
  · have hf' := W.edges_bypass_subset_edges hf
    rw [hW, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hf'
    rcases hf' with hf' | hf'
    · exact hdisj _ (hQc _ hfQ) (hP'c _ hf')
    · exact hPQ (hP₁P _ hf') hfQ

/-- A connected graph is a cactus exactly when two cycles with distinct subgraphs share at most one
vertex. -/
theorem isCactus_iff_subsingleton_inter : G.IsCactus ↔ G.Connected ∧
    ∀ ⦃u v : V⦄ (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle → c'.IsCycle →
      c.toSubgraph ≠ c'.toSubgraph → (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton := by
  refine ⟨fun hG => ⟨hG.1, fun u v c c' hc hc' hne => hG.subsingleton_inter hc hc' hne⟩,
    fun h => ⟨h.1, fun u v c c' hc hc' e he he' => ?_⟩⟩
  by_contra hne
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := (c.adj_of_mem_edges he).ne
    refine hab (h.2 c c' hc hc' hne ?_ ?_) <;> simp only [Set.mem_inter_iff,
      Walk.mem_verts_toSubgraph]
    · exact ⟨c.fst_mem_support_of_mem_edges he, c'.fst_mem_support_of_mem_edges he'⟩
    · exact ⟨c.snd_mem_support_of_mem_edges he, c'.snd_mem_support_of_mem_edges he'⟩

namespace PlaneDrawing

variable [Finite V] {D : G.PlaneDrawing} {u v a b : V} {c : G.Walk u u}

open Metric Complex in
/-- In a regular drawing, if the sector from the direction of the neighbour `a` of `v` to that of
the neighbour `b` lies inside a cycle, then `b` is the next neighbour after `a`: a neighbour in
between would put points of its edge inside the cycle. -/
theorem IsRegular.nextCCW_eq_of_diskSector_subset_inside (hD : D.IsRegular) (hc : c.IsCycle)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) {r : ℝ} (hr : 0 < r)
    (hsub : diskSector (D.pos v) r (D.dir v a) (D.dir v b) ⊆ D.inside c) : D.nextCCW v a = b := by
  refine (D.nextCCW_eq_iff hva hvb (Ne.symm hab)).2 fun y hy hya => ?_
  by_contra hlt
  rw [not_le] at hlt
  have hdy : 0 < ‖D.dir v y‖ := norm_pos_iff.2 (D.dir_ne_zero hy.ne)
  set t : ℝ := min 1 (r / (2 * ‖D.dir v y‖)) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos hr (mul_pos two_pos hdy))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htr : t * ‖D.dir v y‖ < r := by
    calc t * ‖D.dir v y‖ ≤ r / (2 * ‖D.dir v y‖) * ‖D.dir v y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hdy.le
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  set z : ℂ := D.pos v + t * D.dir v y with hz
  have hzseg : z ∈ D.seg s(v, y) := by
    rw [seg_mk, segment_eq_image']
    exact ⟨t, ⟨ht0.le, ht1⟩, by simp only [real_smul, dir, hz]⟩
  have hzv : z - D.pos v = t * D.dir v y := by rw [hz, add_sub_cancel_left]
  have hzs : z ∈ diskSector (D.pos v) r (D.dir v a) (D.dir v b) := by
    refine ⟨?_, ?_, ?_, Or.inl ?_⟩
    · rw [dist_eq, hzv, norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
      exact htr
    · intro h
      rw [h, sub_self, eq_comm, mul_eq_zero, ofReal_eq_zero] at hzv
      exact hzv.elim ht0.ne' (D.dir_ne_zero hy.ne)
    · rw [hzv, ccwAngle_mul_ofReal_right ht0]
      exact D.ccwAngle_dir_pos hva hy (Ne.symm hya)
    · rw [hzv, ccwAngle_mul_ofReal_right ht0]
      exact hlt
  exact Set.disjoint_left.1 (hD c hc) (D.seg_subset_image hy hzseg) (hsub hzs)

/-- In a regular drawing, the two edges of a cycle at a vertex `v`, to `a` and to `b`, are
consecutive in the counterclockwise order at `v`, and the gap between them that lies inside the
cycle meets no point of the drawing, for a small radius. -/
theorem IsRegular.exists_gap_subset_inside (hD : D.IsRegular) (hc : c.IsCycle)
    (ha : s(v, a) ∈ c.edges) (hb : s(v, b) ∈ c.edges) (hab : a ≠ b) :
    ∃ r > 0,
      (D.nextCCW v a = b ∧ D.gap v a r ⊆ D.inside c ∧ Disjoint (D.gap v a r) D.image) ∨
      (D.nextCCW v b = a ∧ D.gap v b r ⊆ D.inside c ∧ Disjoint (D.gap v b r) D.image) := by
  have hva : G.Adj v a := c.adj_of_mem_edges ha
  have hvb : G.Adj v b := c.adj_of_mem_edges hb
  obtain ⟨r₁, hr₁, hsec⟩ := D.exists_diskSector_subset_inside hc ha hb hab
  obtain ⟨r₂, hr₂, hgap⟩ := D.exists_disjoint_gap_image v
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  have hmono : ∀ d d' : ℂ, Complex.diskSector (D.pos v) (min r₁ r₂) d d' ⊆
      Complex.diskSector (D.pos v) r₁ d d' := fun _ _ => Complex.diskSector_mono (min_le_left _ _)
  have hgap' : ∀ w, G.Adj v w → Disjoint (D.gap v w (min r₁ r₂)) D.image := fun w hw =>
    (hgap w hw).mono_left (Complex.diskSector_mono (min_le_right _ _))
  rcases hsec with ⟨h₁, -⟩ | ⟨-, h₂⟩
  · have hn := hD.nextCCW_eq_of_diskSector_subset_inside hc hva hvb hab hr₁ h₁
    refine Or.inl ⟨hn, ?_, hgap' a hva⟩
    rw [gap, hn]
    exact (hmono _ _).trans h₁
  · have hn := hD.nextCCW_eq_of_diskSector_subset_inside hc hvb hva (Ne.symm hab) hr₁ h₂
    refine Or.inr ⟨hn, ?_, hgap' b hvb⟩
    rw [gap, hn]
    exact (hmono _ _).trans h₂

end PlaneDrawing

end SimpleGraph
