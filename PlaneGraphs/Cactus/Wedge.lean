module

public import PlaneGraphs.Cactus.Defs
public import PlaneGraphs.Cactus.Gluing

/-! # Drawings of a cactus inside a wedge

Every finite cactus has a regular straight-line plane drawing with a given vertex at a given point
and every other point of the drawing inside a given open wedge at that point, of any opening angle
less than `π` and any radius.

* `Complex.openWedge p d θ δ`: the open wedge at `p` around the direction `d`, of opening angle `θ`
  and radius `δ`.
* `SimpleGraph.IsCactus.drawable`: every set of vertices of a finite cactus connected by its inside
  edges is cone drawable from each of its vertices, and segment drawable along every path of
  bridges.
* `SimpleGraph.IsCactus.exists_isRegular_image_subset_openWedge`: the drawing inside a wedge.
* `SimpleGraph.IsCactus.exists_isRegular`: every finite cactus has a regular drawing.

## The argument

The drawing is built by strong induction on the number of vertices of a set `s` of vertices
connected by its inside edges, for two statements at once (`SimpleGraph.ConeDrawable` and
`SimpleGraph.SegmentDrawable`): `s` can be drawn with a vertex `r` at the apex of any open cone of
opening angle less than `π`, everything else inside the cone and near the apex; and, along a path
from `x` to `y` whose edges lie on no cycle inside `s`, `s` can be drawn with the path on any
segment `[a, b]` and everything else to the left of it and near it.

* If `r` has no neighbour in `s`, then `s = {r}`.
* If `r` has a neighbour `x` and the edge `rx` lies on no cycle inside `s`, deleting it splits `s`
  into the side of `r` and the side of `x` (`SimpleGraph.exists_split_of_noCycleOn`). The side of
  `r` is drawn in the half of the cone next to its first ray, the side of `x` in a cone at a point
  `q` of the other half, and the edge as `[p, q]`.
* If `rx` lies on a cycle `r, x, …, y, r` inside `s`, deleting `rx` and `ry` splits `s` into the
  side of `r` and the side of `x` and `y`, which contains the path `x, …, y` of the cycle, a path of
  bridges of that side (`SimpleGraph.IsCactus.exists_split_of_mem_edges`). The side of `r` is drawn
  in the half of the cone next to its first ray, below a line, and the other side along a segment
  `[X, Y]` of that line in the other half; the cycle is drawn as the triangle `p X Y`, with nothing
  inside it.
* Along a path of bridges `x, x', …, y`, deleting `xx'` splits `s` into the side of `x` and the side
  of `x'`, which contains the rest of the path (`SimpleGraph.exists_split_of_isPath`). The side of
  `x` is drawn in a cone at `a` to the left of `[a, b]`, and the side of `x'` along the second half
  of the segment, or in a cone at `b` when `x' = y`.

Two parts are glued along the edges between them (`SimpleGraph.IsPlaneOn.union`); the drawing is
regular because a cycle inside `s` lies in one part, or is the triangle, and every point of the
drawing off one part leaves the image of that part along a ray, so that it is not inside a cycle of
that part (`SimpleGraph.IsRegularOn.union`, `Set.notMem_inside_of_ray`). All the regions are
described by linear inequalities in the coordinates of a frame.

The construction is direct and elementary: it uses neither the Jordan curve theorem nor any result
on plane graphs.

## References

* Cactus graphs are outerplanar, and their plane drawings are folklore; the construction here is
  the package's own proof.
* E. A. Dinitz, A. V. Karzanov, M. V. Lomonosov, *On the structure of the system of minimum edge
  cuts of a graph*, in *Studies in Discrete Optimization* (A. A. Fridman, ed.), Nauka, Moscow, 1976,
  290-306 (in Russian), Section 7: regular drawings, those with no point inside a cycle.
-/

@[expose] public section

open Set Real Complex Metric

namespace Complex

/-- The open wedge at `p` around the direction of `d`, of opening angle `θ` and radius `δ`: the
points `z ≠ p` at distance less than `δ` from `p` whose direction from `p` makes an angle less than
`θ / 2` with the direction of `d`. -/
def openWedge (p d : ℂ) (θ δ : ℝ) : Set ℂ :=
  {z | z ≠ p ∧ dist z p < δ ∧ |arg ((z - p) / d)| < θ / 2}

/-- The open cone at `p` spanned by `d (1 - i sin (θ / 2))` and `d (1 + i sin (θ / 2))` lies, near
`p`, in the wedge at `p` around `d` of opening angle `θ`: its points `z` have
`|Im ((z - p) / d)| < sin (θ / 2) Re ((z - p) / d)`. -/
theorem openCone_inter_ball_subset_openWedge {p d : ℂ} (hd : d ≠ 0) {θ δ : ℝ} (hθ : 0 < θ)
    (hθπ : θ < π) :
    openCone p (d * (1 - (Real.sin (θ / 2) : ℂ) * I)) (d * (1 + (Real.sin (θ / 2) : ℂ) * I)) ∩
      ball p δ ⊆ openWedge p d θ δ := by
  set κ := Real.sin (θ / 2) with hκ
  have hθ2 : 0 < θ / 2 := by linarith
  have hθ2' : θ / 2 < π / 2 := by linarith
  have hκ0 : 0 < κ := Real.sin_pos_of_pos_of_lt_pi hθ2 (by linarith)
  have hκ1 : κ ≤ 1 := Real.sin_le_one _
  have hd2 : 0 < normSq d := normSq_pos.2 hd
  rintro z ⟨⟨h1, h2⟩, hzδ⟩
  set w := (z - p) / d with hw
  have hzw : z - p = d * w := by rw [hw, mul_div_cancel₀ _ hd]
  rw [hzw, cross_mul_mul] at h1 h2
  have e1 : cross (1 - (κ : ℂ) * I) w = w.im + κ * w.re := by
    simp only [cross, sub_re, sub_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
    ring
  have e2 : cross w (1 + (κ : ℂ) * I) = κ * w.re - w.im := by
    simp only [cross, add_re, add_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have h1' : 0 < w.im + κ * w.re := pos_of_mul_pos_right h1 hd2.le
  have h2' : 0 < κ * w.re - w.im := pos_of_mul_pos_right h2 hd2.le
  have hre : 0 < w.re := by nlinarith
  have hnorm : w.re ≤ ‖w‖ := re_le_norm w
  have hnpos : 0 < ‖w‖ := lt_of_lt_of_le hre hnorm
  have hκn : κ * w.re ≤ κ * ‖w‖ := mul_le_mul_of_nonneg_left hnorm hκ0.le
  refine ⟨fun h => ?_, mem_ball.1 hzδ, ?_⟩
  · have : w = 0 := by rw [hw, h, sub_self, zero_div]
    rw [this, zero_re] at hre
    exact lt_irrefl 0 hre
  · rw [← hw, arg_of_re_nonneg hre.le, abs_lt]
    have hlt : w.im / ‖w‖ < κ := by rw [div_lt_iff₀ hnpos]; linarith
    have hgt : -κ < w.im / ‖w‖ := by rw [lt_div_iff₀ hnpos]; linarith
    have hs : Real.arcsin κ = θ / 2 := Real.arcsin_sin (by linarith) hθ2'.le
    constructor
    · have := Real.arcsin_lt_arcsin (by linarith) hgt (by linarith)
      rw [Real.arcsin_neg, hs] at this
      linarith
    · have := Real.arcsin_lt_arcsin (by linarith) hlt hκ1
      rwa [hs] at this

end Complex

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every set of vertices of a finite cactus connected by its inside edges is cone drawable from
each of its vertices, and segment drawable along every path whose edges lie on no cycle inside
it. The proof is by strong induction on the number of vertices of the set. -/
theorem IsCactus.drawable [Finite V] (hG : G.IsCactus) (s : Set V) :
    (∀ r, G.ConnectedOn s r → G.ConeDrawable s r) ∧
      (∀ x y (P : G.Walk x y), x ≠ y → P.IsPath → (∀ w ∈ P.support, w ∈ s) →
        (∀ e ∈ P.edges, G.NoCycleOn s e) → G.ConnectedOn s x → G.SegmentDrawable s x y) := by
  induction hs : s.ncard using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  have hlt : ∀ t : Set V, t ⊆ s → ∀ w ∈ s, w ∉ t → t.ncard < n := fun t hts w hws hwt =>
    hs ▸ Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨hts, fun h => hwt (h ▸ hws)⟩)
  refine ⟨fun r hconn => ?_, fun x y P hxy hP hPs hPno hconn => ?_⟩
  · by_cases hnb : ∃ x ∈ s, G.Adj r x
    · obtain ⟨x, hxs, hrx⟩ := hnb
      by_cases hno : G.NoCycleOn s s(r, x)
      · obtain ⟨A, B, hsAB, hAB, hA, hB, hcross, hcyc, -⟩ :=
          exists_split_of_noCycleOn hconn hxs hrx hno
        have hAs : A ⊆ s := by rw [hsAB]; exact subset_union_left
        have hBs : B ⊆ s := by rw [hsAB]; exact subset_union_right
        have hA' := (ih _ (hlt A hAs x hxs (Set.disjoint_right.1 hAB hB.1)) A rfl).1 r hA
        have hB' := (ih _ (hlt B hBs r hconn.1 (Set.disjoint_left.1 hAB hA.1)) B rfl).1 x hB
        subst hsAB
        exact coneDrawable_union_of_bridge hAB hA.1 hB.1 hcross hcyc hA' hB'
      · unfold NoCycleOn at hno
        push Not at hno
        obtain ⟨u, c, hc, hcs, he⟩ := hno
        obtain ⟨y, hry, P, A, B, hxy, hP, hsAB, hAB, hA, hB, hPB, hPno, hcross, hcyc⟩ :=
          hG.exists_split_of_mem_edges hconn hrx c hc hcs he
        have hAs : A ⊆ s := by rw [hsAB]; exact subset_union_left
        have hBs : B ⊆ s := by rw [hsAB]; exact subset_union_right
        have hA' := (ih _ (hlt A hAs x hxs (Set.disjoint_right.1 hAB hB.1)) A rfl).1 r hA
        have hB' := (ih _ (hlt B hBs r hconn.1 (Set.disjoint_left.1 hAB hA.1)) B rfl).2 x y P hxy hP
          hPB hPno hB
        subst hsAB
        exact coneDrawable_union_of_cycle hAB hA.1 hB.1 (hPB y P.end_mem_support) hrx hry P hP
          hPB hcross hcyc hA' hB'
    · push Not at hnb
      rw [hconn.eq_singleton hnb]
      exact coneDrawable_singleton r
  · obtain ⟨x', hxx', P', T, B, hsTB, hTB, hT, hB, hP', hP'B, hP'no, hcross, hcyc, hpath⟩ :=
      exists_split_of_isPath hconn P hxy hP hPs hPno
    have hTs : T ⊆ s := by rw [hsTB]; exact subset_union_left
    have hBs : B ⊆ s := by rw [hsTB]; exact subset_union_right
    have hT' := (ih _ (hlt T hTs x' (hBs hB.1) (Set.disjoint_right.1 hTB hB.1)) T rfl).1 x hT
    have hnB := hlt B hBs x hconn.1 (Set.disjoint_left.1 hTB hT.1)
    have hB' : (x' = y ∧ G.ConeDrawable B y) ∨ (x' ≠ y ∧ G.SegmentDrawable B x' y) := by
      by_cases h : x' = y
      · subst h
        exact Or.inl ⟨rfl, (ih _ hnB B rfl).1 _ hB⟩
      · exact Or.inr ⟨h, (ih _ hnB B rfl).2 x' y P' h hP' hP'B hP'no hB⟩
    subst hsTB
    exact segmentDrawable_union hTB hT.1 hB.1 (hP'B y P'.end_mem_support) hcross hcyc hpath hT' hB'

/-- The vertices of a finite cactus are cone drawable from each vertex. -/
theorem IsCactus.coneDrawable_univ [Finite V] (hG : G.IsCactus) (r : V) :
    G.ConeDrawable univ r :=
  (hG.drawable univ).1 r
    ⟨mem_univ r, fun w _ => by
      rw [spanningCoe_induce_top, spanningCoe_induce_univ]; exact hG.connected.preconnected r w⟩

/-- A finite cactus has a regular drawing with the vertex `r` at the point `p` and every other point
of the drawing in the open wedge at `p` around the direction `d`, of opening angle `θ < π` and
radius `δ`. -/
theorem IsCactus.exists_isRegular_image_subset_openWedge [Finite V] (hG : G.IsCactus) (r : V)
    (p d : ℂ) (hd : d ≠ 0) {θ δ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) (hδ : 0 < δ) :
    ∃ D : G.PlaneDrawing, D.IsRegular ∧ D.pos r = p ∧
      D.image ⊆ insert p (Complex.openWedge p d θ δ) := by
  have hκ : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcross : 0 < cross (d * (1 - (Real.sin (θ / 2) : ℂ) * I))
      (d * (1 + (Real.sin (θ / 2) : ℂ) * I)) := by
    rw [cross_mul_mul]
    refine mul_pos (normSq_pos.2 hd) ?_
    simp only [cross, sub_re, sub_im, add_re, add_im, one_re, one_im, re_ofReal_mul,
      im_ofReal_mul, I_re, I_im]
    linarith
  obtain ⟨f, hf, hreg, hfr, him⟩ :=
    hG.coneDrawable_univ r p _ _ (ball p δ) hcross isOpen_ball (mem_ball_self hδ)
  refine ⟨hf.toPlaneDrawing, hf.isRegular_toPlaneDrawing hreg, hfr, ?_⟩
  rw [hf.image_toPlaneDrawing]
  refine him.trans (insert_subset_insert ?_)
  rw [inter_comm]
  exact openCone_inter_ball_subset_openWedge hd hθ hθπ

/-- Every finite cactus has a regular drawing. -/
theorem IsCactus.exists_isRegular [Finite V] (hG : G.IsCactus) :
    ∃ D : G.PlaneDrawing, D.IsRegular := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨D, hD, -⟩ := hG.exists_isRegular_image_subset_openWedge r 0 1 one_ne_zero
    (div_pos pi_pos two_pos) (half_lt_self pi_pos) one_pos
  exact ⟨D, hD⟩

end SimpleGraph
