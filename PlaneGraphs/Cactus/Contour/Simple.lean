module

public import PlaneGraphs.Cactus.Contour.Pieces

/-! # The contour is a simple closed curve off the drawing

A cyclic sequence of arcs, each from a point to the next, any two of which meet only in common
ends, forms a simple closed curve. For `ε` small compared with the separation constants of the
drawing, the pieces of the contour form such a sequence: near a vertex, pieces of different gaps lie
in disjoint sectors, and consecutive pieces in one gap meet only in their corner point; away from
the vertices, pieces of distinct edges are farther apart than `δ − 2 ε`, and the two offset segments
of one edge are `2 ε` apart. The pieces miss the drawing, which near a vertex meets no gap and away
from the vertices is at distance at least `ε` from them.

* `PlaneGraphs.isSimpleClosedCurve_iUnion`: a cyclic chain of arcs is a simple closed curve.
* `SimpleGraph.PlaneDrawing.IsContourScale.isSimpleClosedCurve`: the contour is a simple closed
  curve.
* `SimpleGraph.PlaneDrawing.IsContourScale.disjoint_image`: the contour misses the drawing.
-/

@[expose] public noncomputable section

open Set Metric Complex
open scoped Real

namespace PlaneGraphs

open Janiszewski

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Arcs `Q k` from `a k` to `a (k + 1)`, indexed cyclically, with distinct points `a k`, two of
which meet only in common ends, form a simple closed curve. -/
theorem isSimpleClosedCurve_iUnion {N : ℕ} (hN : 2 ≤ N) {Q : ZMod N → Set X} {a : ZMod N → X}
    (ha : Function.Injective a) (hQ : ∀ k, IsArc (Q k) (a k) (a (k + 1)))
    (hint : ∀ j k, j ≠ k → Q j ∩ Q k ⊆ {a j, a (j + 1)} ∩ {a k, a (k + 1)}) :
    IsSimpleClosedCurve (⋃ k, Q k) := by
  have hcast : ∀ i j : ℕ, i < N → j < N → (i : ZMod N) = (j : ZMod N) → i = j := by
    intro i j hi hj h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact h
  -- The union of the first `m` arcs is an arc from `a 0` to `a m`.
  set P : ℕ → Set X := fun m => ⋃ (i : ℕ) (_ : i < m), Q i with hP
  have hPsucc : ∀ m, P (m + 1) = P m ∪ Q m := fun m => by
    ext x
    simp only [hP, mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨i, hi, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [Or.inl ⟨i, hi, hx⟩, Or.inr hx]
    · rintro (⟨i, hi, hx⟩ | hx)
      exacts [⟨i, hi.trans (Nat.lt_succ_self m), hx⟩, ⟨m, Nat.lt_succ_self m, hx⟩]
  have hP0 : P 0 = ∅ := by
    simp only [hP, not_lt_zero, iUnion_of_empty, iUnion_empty]
  have harc : ∀ m, 1 ≤ m → m ≤ N - 1 → IsArc (P m) (a 0) (a m) := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ m ih =>
      rw [hPsucc]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [hP0, empty_union]
        have := hQ 0
        simpa using this
      have hIH := ih hm (by omega)
      have hQm := hQ m
      rw [show ((m : ZMod N) + 1) = ((m + 1 : ℕ) : ZMod N) by push_cast; ring] at hQm
      refine hIH.union hQm (Subset.antisymm (fun x hx => ?_) ?_)
      · obtain ⟨hx1, hx2⟩ := hx
        simp only [hP, mem_iUnion, exists_prop] at hx1
        obtain ⟨i, hi, hxi⟩ := hx1
        have hne : (i : ZMod N) ≠ m := fun h => by
          have := hcast i m (by omega) (by omega) h
          omega
        have h := hint i m hne ⟨hxi, hx2⟩
        rw [show ((m : ZMod N) + 1) = ((m + 1 : ℕ) : ZMod N) by push_cast; ring,
          show ((i : ZMod N) + 1) = ((i + 1 : ℕ) : ZMod N) by push_cast; ring] at h
        obtain ⟨h1 | h1, h2 | h2⟩ := h
        · have := hcast i m (by omega) (by omega) (ha (h1.symm.trans h2))
          omega
        · have := hcast i (m + 1) (by omega) (by omega) (ha (h1.symm.trans h2))
          omega
        · exact h2
        · have := hcast (i + 1) (m + 1) (by omega) (by omega) (ha (h1.symm.trans h2))
          omega
      · rintro x rfl
        exact ⟨hIH.right_mem, hQm.left_mem⟩
  have hN1 : 1 ≤ N - 1 := by omega
  have hlast : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
    rw [show ((N - 1 : ℕ) : ZMod N) + 1 = ((N - 1 + 1 : ℕ) : ZMod N) by
      rw [Nat.cast_add, Nat.cast_one], Nat.sub_add_cancel (by omega : 1 ≤ N), ZMod.natCast_self]
  have hA := harc (N - 1) hN1 le_rfl
  have hB := hQ ((N - 1 : ℕ) : ZMod N)
  rw [hlast] at hB
  refine ⟨a 0, a ((N - 1 : ℕ) : ZMod N), P (N - 1), Q ((N - 1 : ℕ) : ZMod N), hA, hB.symm, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨hx1, hx2⟩ := hx
      simp only [hP, mem_iUnion, exists_prop] at hx1
      obtain ⟨i, hi, hxi⟩ := hx1
      have hne : (i : ZMod N) ≠ ((N - 1 : ℕ) : ZMod N) := fun h => by
        have := hcast i (N - 1) (by omega) (by omega) h
        omega
      have h := hint i _ hne ⟨hxi, hx2⟩
      rw [hlast, show ((i : ZMod N) + 1) = ((i + 1 : ℕ) : ZMod N) by push_cast; ring] at h
      obtain ⟨h1 | h1, h2 | h2⟩ := h
      · have := hcast i (N - 1) (by omega) (by omega) (ha (h1.symm.trans h2))
        omega
      · exact Or.inl h2
      · exact Or.inr h2
      · have h0 : ((i + 1 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by
          rw [Nat.cast_zero]
          exact ha (h1.symm.trans h2)
        have := hcast (i + 1) 0 (by omega) (by omega) h0
        omega
    · rintro x (rfl | rfl)
      · exact ⟨hA.left_mem, hB.right_mem⟩
      · exact ⟨hA.right_mem, hB.left_mem⟩
  · refine Subset.antisymm (union_subset ?_ (subset_iUnion _ _)) (iUnion_subset fun k => ?_)
    · simp only [hP]
      exact iUnion₂_subset fun i _ => subset_iUnion _ _
    · intro x hx
      have hk : ((k.val : ℕ) : ZMod N) = k := by
        have : NeZero N := ⟨by omega⟩
        exact ZMod.natCast_zmod_val k
      have hkN : k.val < N := by
        have : NeZero N := ⟨by omega⟩
        exact ZMod.val_lt k
      rcases Nat.lt_or_ge k.val (N - 1) with hlt | hge
      · left
        simp only [hP, mem_iUnion, exists_prop]
        exact ⟨k.val, hlt, by rwa [hk]⟩
      · right
        have : k.val = N - 1 := by omega
        rwa [← this, hk]

end PlaneGraphs

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] {D : G.PlaneDrawing} {T : D.OuterTour}

theorem OuterTour.two_le_len (T : D.OuterTour) : 2 ≤ T.len := by
  by_contra h
  have hlen : T.len = 1 := by have := T.len_pos; omega
  have h1 : ((1 : ℕ) : ZMod T.len) = 0 := by
    rw [← hlen]
    exact ZMod.natCast_self _
  have := T.fst_succ 0
  rw [zero_add, ← Nat.cast_one, h1] at this
  exact T.ne 0 this

variable {ε r δ : ℝ} (hs : D.IsContourScale r δ ε)
include hs

/-- A point of a piece of the contour away from the points of all vertices lies on its offset
segment, at distance `ε` from the point at distance `t` from the head on the segment of its edge. -/
theorem IsContourScale.exists_of_far {k : ZMod T.len} {z : ℂ} (hz : z ∈ D.contourPiece T ε k)
    (hfar : ∀ x, z ∉ ball (D.pos x) (r / 2)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ ‖D.dir (T.dart k).2 (T.dart k).1‖ ∧
      z = D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (t + ε * I) := by
  rcases hz with hz | hz
  · obtain ⟨t, ht1, ht2, rfl⟩ := hs.mem_offsetSeg_head hz
    have h1 := mul_nonneg hs.eps_pos.le (cornerCot_nonneg (D.gapAngle (T.dart k).2 (T.dart k).1))
    have h2 := mul_nonneg hs.eps_pos.le
      (cornerCot_nonneg (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1))
    exact ⟨t, by linarith, by linarith, rfl⟩
  · exfalso
    refine hfar (T.dart k).2 ?_
    rw [mem_ball, dist_eq, hs.norm_cornerArc (T.ne k).symm hz]
    linarith [hs.eps_lt, hs.pos]

/-- The foot on the segment of the edge of a point of an offset segment. -/
theorem IsContourScale.foot_mem {k : ZMod T.len} {t : ℝ} (h0 : 0 ≤ t)
    (hL : t ≤ ‖D.dir (T.dart k).2 (T.dart k).1‖) :
    D.pos (T.dart k).2 + t * D.udir (T.dart k).2 (T.dart k).1 ∈
        D.seg s((T.dart k).1, (T.dart k).2) ∧
      ‖D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (t + ε * I) -
        (D.pos (T.dart k).2 + t * D.udir (T.dart k).2 (T.dart k).1)‖ = ε := by
  refine ⟨pos_add_mem_seg h0 hL, ?_⟩
  rw [show D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (t + ε * I) -
      (D.pos (T.dart k).2 + t * D.udir (T.dart k).2 (T.dart k).1) =
      D.udir (T.dart k).2 (T.dart k).1 * (ε * I) by ring, norm_mul, D.norm_udir (T.ne k).symm,
    norm_mul, norm_real, norm_I, Real.norm_of_nonneg hs.eps_pos.le]
  ring

/-- Two distinct pieces do not meet away from the points of the vertices. -/
theorem IsContourScale.not_far {j k : ZMod T.len} (hjk : j ≠ k) {z : ℂ}
    (hzj : z ∈ D.contourPiece T ε j) (hzk : z ∈ D.contourPiece T ε k)
    (hfar : ∀ x, z ∉ ball (D.pos x) (r / 2)) : False := by
  have hε := hs.eps_pos
  obtain ⟨t, ht0, htL, hzt⟩ := hs.exists_of_far hzj hfar
  obtain ⟨t', ht0', htL', hzt'⟩ := hs.exists_of_far hzk hfar
  obtain ⟨hf, hfz⟩ := hs.foot_mem (k := j) ht0 htL
  obtain ⟨hf', hfz'⟩ := hs.foot_mem (k := k) ht0' htL'
  rw [← hzt] at hfz
  rw [← hzt'] at hfz'
  by_cases he : s((T.dart j).1, (T.dart j).2) = s((T.dart k).1, (T.dart k).2)
  · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hjk (T.eq_of_dart_eq h1 h2)
    -- The two offset segments of one edge, on its two sides.
    have hL := D.pos_eq_add_udir (T.ne j).symm
    have hsw := D.udir_swap (T.dart j).2 (T.dart j).1
    rw [← h1, ← h2, hsw, hL] at hzt'
    have hu := D.udir_ne_zero (T.ne j).symm
    have h3 : D.udir (T.dart j).2 (T.dart j).1 * (t + ε * I) =
        D.udir (T.dart j).2 (T.dart j).1 * ((‖D.dir (T.dart j).2 (T.dart j).1‖ - t' : ℝ) -
          ε * I) := by
      push_cast
      linear_combination hzt.symm.trans hzt'
    have h4 := congrArg im (mul_left_cancel₀ hu h3)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, sub_im] at h4
    linarith
  · -- Points of two distinct edges, closer than `δ`.
    have h1 : dist (D.pos (T.dart j).2 + t * D.udir (T.dart j).2 (T.dart j).1) z = ε := by
      rw [dist_comm, dist_eq]
      exact hfz
    have h2 : dist z (D.pos (T.dart k).2 + t' * D.udir (T.dart k).2 (T.dart k).1) = ε := by
      rw [dist_eq]
      exact hfz'
    have hd : dist (D.pos (T.dart j).2 + t * D.udir (T.dart j).2 (T.dart j).1)
        (D.pos (T.dart k).2 + t' * D.udir (T.dart k).2 (T.dart k).1) < δ := by
      have := dist_triangle (D.pos (T.dart j).2 + t * D.udir (T.dart j).2 (T.dart j).1) z
        (D.pos (T.dart k).2 + t' * D.udir (T.dart k).2 (T.dart k).1)
      linarith [hs.four_eps_lt]
    obtain ⟨w, -, -, hw, -⟩ := hs.sep (T.adj j) (T.adj k) he _ hf _ hf' hd
    refine hfar w ?_
    rw [mem_ball]
    have := dist_triangle z (D.pos (T.dart j).2 + t * D.udir (T.dart j).2 (T.dart j).1) (D.pos w)
    rw [dist_comm z (D.pos (T.dart j).2 + t * D.udir (T.dart j).2 (T.dart j).1)] at this
    linarith [hs.eps_lt]

/-- Two distinct pieces of the contour meet only in common ends. -/
theorem IsContourScale.contourPiece_inter {j k : ZMod T.len} (hjk : j ≠ k) :
    D.contourPiece T ε j ∩ D.contourPiece T ε k ⊆
      {D.offsetStart T ε j, D.offsetStart T ε (j + 1)} ∩
        {D.offsetStart T ε k, D.offsetStart T ε (k + 1)} := by
  rintro z ⟨hzj, hzk⟩
  by_cases hfar : ∀ x, z ∉ ball (D.pos x) (r / 2)
  · exact (hs.not_far hjk hzj hzk hfar).elim
  push Not at hfar
  obtain ⟨x, hx⟩ := hfar
  -- The gap at `x` that contains `z` determines a dart: `j` or `j - 1`, and `k` or `k - 1`.
  have key : ∀ {m m' : ZMod T.len}, (T.dart m).2 = x → (T.dart m').2 = x →
      z ∈ D.gap (T.dart m).2 (T.dart m).1 r → z ∈ D.gap (T.dart m').2 (T.dart m').1 r → m = m' := by
    intro m m' hm hm' hzm hzm'
    have h2 : (T.dart m).2 = (T.dart m').2 := hm.trans hm'.symm
    refine T.eq_of_dart_eq ?_ h2
    by_contra hne
    rw [h2] at hzm
    exact Set.disjoint_left.1 (D.disjoint_gap (h2 ▸ (T.adj m).symm) (T.adj m').symm hne r) hzm hzm'
  rcases hs.mem_contourPiece_ball hzj hx with ⟨hxj, hgj⟩ | ⟨hxj, hsj, hgj⟩ <;>
    rcases hs.mem_contourPiece_ball hzk hx with ⟨hxk, hgk⟩ | ⟨hxk, hsk, hgk⟩
  · exact (hjk (key hxj.symm hxk.symm hgj hgk)).elim
  · -- `k` follows `j`.
    have hk : k = j + 1 := by
      have := key (m := j) (m' := k - 1) hxj.symm (by rw [← T.fst_eq]; exact hxk.symm) hgj hgk
      rw [this, sub_add_cancel]
    subst hk
    have := hs.contourPiece_inter_offsetSeg_succ j ⟨hzj, hsk⟩
    rw [mem_singleton_iff] at this
    subst this
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · -- `j` follows `k`.
    have hj : j = k + 1 := by
      have := key (m := k) (m' := j - 1) hxk.symm (by rw [← T.fst_eq]; exact hxj.symm) hgk hgj
      rw [this, sub_add_cancel]
    subst hj
    have := hs.contourPiece_inter_offsetSeg_succ k ⟨hzk, hsj⟩
    rw [mem_singleton_iff] at this
    subst this
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  · have := key (m := j - 1) (m' := k - 1) (by rw [← T.fst_eq]; exact hxj.symm)
      (by rw [← T.fst_eq]; exact hxk.symm) hgj hgk
    exact (hjk (sub_left_injective this)).elim

/-- The contour is a simple closed curve. -/
theorem IsContourScale.isSimpleClosedCurve :
    Janiszewski.IsSimpleClosedCurve (D.contour T ε) := by
  rw [contour_eq_iUnion]
  exact PlaneGraphs.isSimpleClosedCurve_iUnion T.two_le_len hs.offsetStart_injective
    hs.isArc_contourPiece fun j k hjk => hs.contourPiece_inter hjk

/-- The pieces of the contour miss the drawing. -/
theorem IsContourScale.disjoint_contourPiece_image (k : ZMod T.len) :
    Disjoint (D.contourPiece T ε k) D.image := by
  rw [Set.disjoint_left]
  intro z hz hzi
  by_cases hfar : ∀ x, z ∉ ball (D.pos x) (r / 2)
  · obtain ⟨t, ht0, htL, hzt⟩ := hs.exists_of_far hz hfar
    obtain ⟨hf, hfz⟩ := hs.foot_mem (k := k) ht0 htL
    rw [← hzt] at hfz
    rcases D.mem_image.1 hzi with ⟨y, hy⟩ | ⟨e, he, hze⟩
    · refine hfar y ?_
      rw [hy, mem_ball, dist_self]
      exact half_pos hs.pos
    by_cases hee : e = s((T.dart k).1, (T.dart k).2)
    · -- On the segment of its own edge, the point would be at distance `0` from the edge line.
      subst hee
      rw [Sym2.eq_swap] at hze
      have hne : z ≠ D.pos (T.dart k).2 := fun h => hfar (T.dart k).2 (by
        rw [h, mem_ball, dist_self]
        exact half_pos hs.pos)
      obtain ⟨s, -, hs'⟩ := D.exists_eq_mul_dir_of_mem_seg hze hne
      rw [hzt, add_sub_cancel_left, D.dir_eq_norm_mul_udir (T.ne k).symm] at hs'
      have hu := D.udir_ne_zero (T.ne k).symm
      have h1 : D.udir (T.dart k).2 (T.dart k).1 * (t + ε * I) =
          D.udir (T.dart k).2 (T.dart k).1 * ((s * ‖D.dir (T.dart k).2 (T.dart k).1‖ : ℝ)) := by
        rw [hs']
        push_cast
        ring
      have h2 := congrArg im (mul_left_cancel₀ hu h1)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        zero_add] at h2
      linarith [hs.eps_pos]
    · have hd : dist (D.pos (T.dart k).2 + t * D.udir (T.dart k).2 (T.dart k).1) z < δ := by
        rw [dist_eq, norm_sub_rev, hfz]
        linarith [hs.four_eps_lt, hs.eps_pos]
      obtain ⟨w, -, -, -, hw⟩ := hs.sep (T.adj k) he (Ne.symm hee) _ hf _ hze hd
      exact hfar w (by rw [mem_ball]; linarith [hs.pos])
  · push Not at hfar
    obtain ⟨x, hx⟩ := hfar
    rcases hs.mem_contourPiece_ball hz hx with ⟨-, hg⟩ | ⟨-, -, hg⟩
    · exact Set.disjoint_left.1 (hs.disjoint_gap (T.adj k).symm) hg hzi
    · exact Set.disjoint_left.1 (hs.disjoint_gap (T.adj (k - 1)).symm) hg hzi

/-- The contour misses the drawing. -/
theorem IsContourScale.disjoint_image : Disjoint (D.contour T ε) D.image := by
  rw [contour_eq_iUnion, disjoint_iUnion_left]
  exact hs.disjoint_contourPiece_image

end SimpleGraph.PlaneDrawing
