module

public import PlaneGraphs.Cactus.Contour.Scale

/-! # The pieces of the contour

The contour at distance `ε` along the outer face walk `T` is the union of the pieces
`contourPiece T ε k`: the offset segment of the dart `T.dart k`, from the corner point at its tail
to the corner point at its head, followed by the arc of the corner at its head. For `ε` small
compared with the separation constants of the drawing:

* the offset segment of the dart `(u, v)` is `{pos v + e (t + ε i)}` for `t` from `ε κ` at the head
  to `‖pos u − pos v‖ − ε κ'` at the tail, `e` the unit direction from `v` to `u`;
* near the point of a vertex, a piece lies in a gap of that vertex: the gap of the dart at its
  head, or the gap of the previous dart at its tail;
* away from the vertices, a piece runs at distance `ε` along the segment of its edge;
* a piece is an arc from the corner point at the tail of its dart to that of the next dart, and
  it meets the next piece only in this corner point.

* `Complex.segment_add_mul`: a segment on a line as the image of an interval;
  `PlaneGraphs.isArc_segment`: a segment between distinct points is an arc.
* `SimpleGraph.PlaneDrawing.offsetStart`, `SimpleGraph.PlaneDrawing.contourPiece`.
* `SimpleGraph.PlaneDrawing.offsetSeg_eq_head`, `offsetSeg_eq_tail`: the offset segment in the
  frames of its head and of its tail.
* `SimpleGraph.PlaneDrawing.IsContourScale.mem_contourPiece_ball`: the pieces near a vertex.
* `SimpleGraph.PlaneDrawing.IsContourScale.isArc_contourPiece`: a piece is an arc.
* `SimpleGraph.PlaneDrawing.IsContourScale.contourPiece_inter_offsetSeg_succ`: consecutive pieces
  meet only in the corner point between them.
-/

@[expose] public noncomputable section

open Set Metric Complex
open scoped Real

/-- A segment on a line, as the image of an interval. -/
theorem Complex.segment_add_mul (p d : ℂ) (a b : ℝ) :
    segment ℝ (p + a * d) (p + b * d) = (fun t : ℝ => p + t * d) '' uIcc a b := by
  have h := image_segment ℝ (AffineMap.lineMap p (p + d) : ℝ →ᵃ[ℝ] ℂ) a b
  have hf : ∀ t : ℝ, (AffineMap.lineMap p (p + d) : ℝ →ᵃ[ℝ] ℂ) t = p + t * d := fun t => by
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, real_smul, add_comm]
  simp only [hf, segment_eq_uIcc] at h
  rw [← h]

/-- A segment between distinct points is an arc. -/
theorem PlaneGraphs.isArc_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E}
    (h : a ≠ b) :
    IsArc (segment ℝ a b) a b := by
  have := (Path.segment a b).isArc_range (Path.segment_injective_of_ne h)
  rwa [Path.range_segment] at this

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] {D : G.PlaneDrawing}

namespace OuterTour

variable (T : D.OuterTour)

theorem fst_eq (k : ZMod T.len) : (T.dart k).1 = (T.dart (k - 1)).2 := by
  have := T.succ (k - 1)
  rw [sub_add_cancel] at this
  rw [this]

theorem snd_eq (k : ZMod T.len) :
    (T.dart k).2 = D.nextCCW (T.dart (k - 1)).2 (T.dart (k - 1)).1 := by
  have := T.succ (k - 1)
  rw [sub_add_cancel] at this
  rw [this]

theorem fst_succ (k : ZMod T.len) : (T.dart (k + 1)).1 = (T.dart k).2 := by
  rw [T.succ]

theorem snd_succ (k : ZMod T.len) :
    (T.dart (k + 1)).2 = D.nextCCW (T.dart k).2 (T.dart k).1 := by
  rw [T.succ]

theorem ne (k : ZMod T.len) : (T.dart k).1 ≠ (T.dart k).2 := (T.adj k).ne

/-- Darts of the outer face walk with the same head and the same tail are equal. -/
theorem eq_of_dart_eq {j k : ZMod T.len} (h1 : (T.dart j).1 = (T.dart k).1)
    (h2 : (T.dart j).2 = (T.dart k).2) : j = k :=
  T.injective (Prod.ext h1 h2)

end OuterTour

variable (D) (T : D.OuterTour) (ε : ℝ)

/-- The start of the offset segment of the dart `T.dart k`: the corner point at its tail. -/
def offsetStart (k : ZMod T.len) : ℂ :=
  D.cornerOut ε (T.dart (k - 1)).2 (T.dart (k - 1)).1

/-- The piece of the contour of the dart `T.dart k`: its offset segment and the arc of the corner
at its head. -/
def contourPiece (k : ZMod T.len) : Set ℂ :=
  D.offsetSeg T ε k ∪ D.cornerArc ε (T.dart k).2 (T.dart k).1

theorem contour_eq_iUnion : D.contour T ε = ⋃ k, D.contourPiece T ε k := rfl

variable {D T ε}

omit [Finite V] in
/-- The point at distance `t` from `v` on the segment of the edge from `v` to `u`. -/
theorem pos_add_mem_seg {u v : V} {t : ℝ} (h0 : 0 ≤ t) (hL : t ≤ ‖D.dir v u‖) :
    D.pos v + t * D.udir v u ∈ D.seg s(u, v) := by
  rw [seg_mk, segment_symm, segment_eq_image']
  refine ⟨t / ‖D.dir v u‖, ⟨div_nonneg h0 (norm_nonneg _),
    div_le_one_of_le₀ hL (norm_nonneg _)⟩, ?_⟩
  simp only [real_smul, udir, dir]
  push_cast
  ring

/-- The offset segment in the frame of its head: `pos v + e (t + ε i)` for `t` between `ε κ` at
the head and `‖pos u − pos v‖ − ε κ'` at the tail. -/
theorem offsetSeg_eq_head (k : ZMod T.len) :
    D.offsetSeg T ε k = (fun t : ℝ => D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
      (t + ε * I)) '' uIcc (ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1))
        (‖D.dir (T.dart k).2 (T.dart k).1‖ -
          ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1)) := by
  have hu : (T.dart (k - 1)).2 = (T.dart k).1 := (T.fst_eq k).symm
  have hn : D.nextCCW (T.dart (k - 1)).2 (T.dart (k - 1)).1 = (T.dart k).2 := (T.snd_eq k).symm
  rw [offsetSeg, cornerOut, hn, cornerIn, hu]
  set u := (T.dart k).1
  set v := (T.dart k).2
  set e := D.udir v u
  have hpos : D.pos u = D.pos v + ‖D.dir v u‖ * e := D.pos_eq_add_udir (T.ne k).symm
  have hswap : D.udir u v = -e := D.udir_swap v u
  rw [segment_symm, hpos, hswap]
  have e1 : D.pos v + ε * e * (cornerCot (D.gapAngle v u) + I) =
      D.pos v + e * (ε * I) + ((ε * cornerCot (D.gapAngle v u) : ℝ) : ℂ) * e := by
    push_cast
    ring
  have e2 : D.pos v + ‖D.dir v u‖ * e + ε * -e * (cornerCot (D.gapAngle u (T.dart (k - 1)).1) - I) =
      D.pos v + e * (ε * I) +
        ((‖D.dir v u‖ - ε * cornerCot (D.gapAngle u (T.dart (k - 1)).1) : ℝ) : ℂ) * e := by
    push_cast
    ring
  rw [e1, e2, segment_add_mul]
  congr 1
  funext t
  ring

/-- The offset segment in the frame of its tail: `pos u + f (s − ε i)` for `s` between `ε κ'` at
the tail and `‖pos v − pos u‖ − ε κ` at the head, `f` the unit direction from `u` to `v`. -/
theorem offsetSeg_eq_tail (k : ZMod T.len) :
    D.offsetSeg T ε k = (fun s : ℝ => D.pos (T.dart k).1 + D.udir (T.dart k).1 (T.dart k).2 *
      (s - ε * I)) '' uIcc (ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1))
        (‖D.dir (T.dart k).1 (T.dart k).2‖ -
          ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1)) := by
  have hu : (T.dart (k - 1)).2 = (T.dart k).1 := (T.fst_eq k).symm
  have hn : D.nextCCW (T.dart (k - 1)).2 (T.dart (k - 1)).1 = (T.dart k).2 := (T.snd_eq k).symm
  rw [offsetSeg, cornerOut, hn, cornerIn, hu]
  set u := (T.dart k).1
  set v := (T.dart k).2
  set f := D.udir u v
  have hpos : D.pos v = D.pos u + ‖D.dir u v‖ * f := D.pos_eq_add_udir (T.ne k)
  have hswap : D.udir v u = -f := D.udir_swap u v
  rw [hpos, hswap]
  have e1 : D.pos u + ε * f * (cornerCot (D.gapAngle u (T.dart (k - 1)).1) - I) =
      D.pos u - f * (ε * I) + ((ε * cornerCot (D.gapAngle u (T.dart (k - 1)).1) : ℝ) : ℂ) * f := by
    push_cast
    ring
  have e2 : D.pos u + ‖D.dir u v‖ * f + ε * -f * (cornerCot (D.gapAngle v u) + I) =
      D.pos u - f * (ε * I) + ((‖D.dir u v‖ - ε * cornerCot (D.gapAngle v u) : ℝ) : ℂ) * f := by
    push_cast
    ring
  rw [e1, e2, segment_add_mul]
  congr 1
  funext s
  ring

section Scale

variable {r δ : ℝ} (hs : D.IsContourScale r δ ε)
include hs

theorem IsContourScale.cornerCot_lt {v u : V} (h : G.Adj v u) :
    ε * cornerCot (D.gapAngle v u) < r / 4 := by
  have := hs.corner h
  nlinarith [hs.eps_pos]

theorem IsContourScale.dir_gt {v u : V} (h : v ≠ u) : 4 * r < ‖D.dir v u‖ := by
  have := hs.dist_pos h
  rwa [dist_comm, dist_eq] at this

/-- Under the conditions on `ε`, the ends of an offset segment are in order. -/
theorem IsContourScale.lt_offsetEnd (k : ZMod T.len) :
    ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) + r / 2 <
      ‖D.dir (T.dart k).2 (T.dart k).1‖ -
        ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1) - r / 2 := by
  have h1 := hs.cornerCot_lt (T.adj k).symm
  have h2 := hs.cornerCot_lt (T.adj (k - 1)).symm
  have h3 := hs.dir_gt (T.ne k).symm
  have := hs.pos
  linarith

theorem IsContourScale.mem_offsetSeg_head {k : ZMod T.len} {z : ℂ} (hz : z ∈ D.offsetSeg T ε k) :
    ∃ t : ℝ, ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) ≤ t ∧
      t ≤ ‖D.dir (T.dart k).2 (T.dart k).1‖ -
        ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1) ∧
      z = D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 * (t + ε * I) := by
  rw [offsetSeg_eq_head, uIcc_of_le (by linarith [hs.lt_offsetEnd k, hs.pos])] at hz
  obtain ⟨t, ⟨h1, h2⟩, rfl⟩ := hz
  exact ⟨t, h1, h2, rfl⟩

theorem IsContourScale.mem_offsetSeg_tail {k : ZMod T.len} {z : ℂ} (hz : z ∈ D.offsetSeg T ε k) :
    ∃ s : ℝ, ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1) ≤ s ∧
      s ≤ ‖D.dir (T.dart k).1 (T.dart k).2‖ -
        ε * cornerCot (D.gapAngle (T.dart k).2 (T.dart k).1) ∧
      z = D.pos (T.dart k).1 + D.udir (T.dart k).1 (T.dart k).2 * (s - ε * I) := by
  have h := hs.lt_offsetEnd k
  rw [D.norm_dir_swap] at h
  rw [offsetSeg_eq_tail, uIcc_of_le (by linarith [hs.pos])] at hz
  obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := hz
  exact ⟨s, h1, h2, rfl⟩

omit hs in
theorem mem_cornerArc {v u : V} {z : ℂ} (hz : z ∈ D.cornerArc ε v u) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ D.gapAngle v u - π ∧ z = D.pos v + ε * D.udir v u * (I * exp (φ * I)) := by
  obtain ⟨φ, ⟨h1, h2⟩, rfl⟩ := hz
  exact ⟨φ, h1, h2, rfl⟩

theorem IsContourScale.norm_cornerArc {v u : V} (h : v ≠ u) {z : ℂ} (hz : z ∈ D.cornerArc ε v u) :
    ‖z - D.pos v‖ = ε := by
  obtain ⟨φ, -, -, rfl⟩ := mem_cornerArc hz
  rw [add_sub_cancel_left, norm_mul, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg hs.eps_pos.le, D.norm_udir h, norm_I, norm_exp_ofReal_mul_I]
  ring

/-- Near the point of a vertex `x`, a piece of the contour lies in a gap of `x`: the gap of its
dart when `x` is the head, the gap of the previous dart when `x` is the tail. -/
theorem IsContourScale.mem_contourPiece_ball {k : ZMod T.len} {x : V} {z : ℂ}
    (hz : z ∈ D.contourPiece T ε k) (hx : z ∈ ball (D.pos x) (r / 2)) :
    (x = (T.dart k).2 ∧ z ∈ D.gap (T.dart k).2 (T.dart k).1 r) ∨
      (x = (T.dart k).1 ∧ z ∈ D.offsetSeg T ε k ∧
        z ∈ D.gap (T.dart (k - 1)).2 (T.dart (k - 1)).1 r) := by
  have hr := hs.pos
  have hε := hs.eps_pos
  have hεr := hs.eps_lt
  rw [mem_ball, dist_eq] at hx
  rcases hz with hz | hz
  swap
  · -- A point of the arc is at distance `ε` from the head.
    have hnorm := hs.norm_cornerArc (T.ne k).symm hz
    have hxv : x = (T.dart k).2 := by
      by_contra hne
      have := hs.dist_pos hne
      rw [dist_eq] at this
      have := norm_sub_le_norm_sub_add_norm_sub (D.pos x) z (D.pos (T.dart k).2)
      rw [norm_sub_rev (D.pos x) z] at this
      linarith
    refine Or.inl ⟨hxv, ?_⟩
    obtain ⟨φ, h1, h2, rfl⟩ := mem_cornerArc hz
    exact D.arc_mem_gap (T.adj k).symm hε (by linarith) h1 h2
  obtain ⟨t, ht1, ht2, rfl⟩ := hs.mem_offsetSeg_head hz
  set u := (T.dart k).1
  set v := (T.dart k).2
  have hκ := mul_nonneg hε.le (cornerCot_nonneg (D.gapAngle v u))
  have hκ' := mul_nonneg hε.le (cornerCot_nonneg (D.gapAngle (T.dart (k - 1)).2
    (T.dart (k - 1)).1))
  -- The point of the edge at the foot of `z`.
  have hseg : D.pos v + t * D.udir v u ∈ D.seg s(u, v) :=
    pos_add_mem_seg (by linarith) (by linarith)
  have hfoot : ‖D.pos v + D.udir v u * (t + ε * I) - (D.pos v + t * D.udir v u)‖ = ε := by
    rw [show D.pos v + D.udir v u * (t + ε * I) - (D.pos v + t * D.udir v u) =
      D.udir v u * (ε * I) by ring, norm_mul, D.norm_udir (T.ne k).symm, norm_mul, norm_real,
      norm_I, Real.norm_of_nonneg hε.le]
    ring
  by_cases hxv : x = v
  · refine Or.inl ⟨hxv, D.head_mem_gap (T.adj k).symm hε ht1 ?_⟩
    rw [hxv, add_sub_cancel_left, norm_mul, D.norm_udir (T.ne k).symm, one_mul] at hx
    linarith
  by_cases hxu : x = u
  · refine Or.inr ⟨hxu, ?_, ?_⟩
    · rw [offsetSeg_eq_head]
      exact ⟨t, by rw [uIcc_of_le (by linarith [hs.lt_offsetEnd k])]; exact ⟨ht1, ht2⟩, rfl⟩
    -- In the frame of the tail.
    set w := (T.dart (k - 1)).1
    have hu' : (T.dart (k - 1)).2 = u := T.fst_eq k ▸ rfl
    have hadj : G.Adj u w := by rw [← hu']; exact (T.adj (k - 1)).symm
    have hnext : D.nextCCW u w = v := by rw [← hu']; exact (T.snd_eq k).symm
    have hL := D.pos_eq_add_udir (T.ne k)
    set L := ‖D.dir u v‖
    have hLswap : ‖D.dir v u‖ = L := D.norm_dir_swap u v
    have hswap : D.udir v u = -D.udir u v := D.udir_swap u v
    have hf : D.udir u v = D.udir u w * exp (D.gapAngle u w * I) := by
      rw [← hnext]
      exact D.udir_nextCCW hadj
    have hz' : D.pos v + D.udir v u * (t + ε * I) =
        D.pos u + D.udir u w * (exp (D.gapAngle u w * I) * ((L - t : ℝ) - ε * I)) := by
      rw [hL, hswap, hf]
      push_cast
      ring
    rw [hu'] at ht2 hκ'
    rw [hz', hu']
    refine D.tail_mem_gap (t := L - t) hadj hε (by rw [hLswap] at ht2; linarith) ?_
    rw [hxu, hz', add_sub_cancel_left, norm_mul, D.norm_udir hadj.ne, one_mul, norm_mul,
      norm_exp_ofReal_mul_I, one_mul] at hx
    have hconj : ‖((L - t : ℝ) : ℂ) + ε * I‖ = ‖((L - t : ℝ) : ℂ) - ε * I‖ := by
      rw [← norm_conj]
      congr 1
      simp only [map_add, map_mul, conj_ofReal, conj_I]
      ring
    rw [hconj]
    linarith
  · -- Off the ends of the edge, the point is too far from `x`.
    exfalso
    have hxe : x ∉ s(u, v) := by
      rw [Sym2.mem_iff]
      push Not
      exact ⟨hxu, hxv⟩
    have hd := hs.dist_seg (T.adj k) hxe _ hseg
    rw [dist_eq] at hd
    have := norm_sub_le_norm_sub_add_norm_sub (D.pos v + t * D.udir v u)
      (D.pos v + D.udir v u * (t + ε * I)) (D.pos x)
    rw [norm_sub_rev (D.pos v + t * D.udir v u) (D.pos v + D.udir v u * (t + ε * I))] at this
    linarith

end Scale

theorem offsetStart_eq (k : ZMod T.len) :
    D.offsetStart T ε k = D.pos (T.dart k).2 + D.udir (T.dart k).2 (T.dart k).1 *
      ((‖D.dir (T.dart k).2 (T.dart k).1‖ -
        ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1) : ℝ) + ε * I) := by
  have hu : (T.dart (k - 1)).2 = (T.dart k).1 := (T.fst_eq k).symm
  have hn : D.nextCCW (T.dart (k - 1)).2 (T.dart (k - 1)).1 = (T.dart k).2 := (T.snd_eq k).symm
  rw [offsetStart, cornerOut, hn, hu, D.pos_eq_add_udir (T.ne k).symm, D.udir_swap]
  push_cast
  ring

theorem cornerIn_eq_head (ε : ℝ) (v u : V) :
    D.cornerIn ε v u = D.pos v + D.udir v u * ((ε * cornerCot (D.gapAngle v u) : ℝ) + ε * I) := by
  rw [cornerIn_eq]
  push_cast
  ring

theorem offsetStart_succ (k : ZMod T.len) :
    D.offsetStart T ε (k + 1) = D.cornerOut ε (T.dart k).2 (T.dart k).1 := by
  rw [offsetStart, add_sub_cancel_right]

section Scale'

variable {r δ : ℝ} (hs : D.IsContourScale r δ ε)
include hs

/-- Consecutive pieces meet only in the corner point between them. -/
theorem IsContourScale.contourPiece_inter_offsetSeg_succ (j : ZMod T.len) :
    D.contourPiece T ε j ∩ D.offsetSeg T ε (j + 1) ⊆ {D.offsetStart T ε (j + 1)} := by
  rintro z ⟨hz, hz'⟩
  have hadj : G.Adj (T.dart j).2 (T.dart j).1 := (T.adj j).symm
  have hε := hs.eps_pos
  have he := D.udir_ne_zero hadj.ne
  obtain ⟨s, hs1, -, hzs⟩ := hs.mem_offsetSeg_tail hz'
  rw [add_sub_cancel_right] at hs1
  rw [T.fst_succ, T.snd_succ, D.udir_nextCCW hadj, mul_assoc] at hzs
  rw [mem_singleton_iff, offsetStart_succ, D.cornerOut_eq hadj, hzs]
  rcases hz with hz | hz
  · obtain ⟨t, ht1, -, hzt⟩ := hs.mem_offsetSeg_head hz
    have h := mul_left_cancel₀ he (add_left_cancel (hzt.symm.trans hzs))
    obtain ⟨-, hs'⟩ := corner_eq_of_head_eq_tail (D.gapAngle_pos _ _) (D.gapAngle_le _ _) hε ht1
      hs1 h
    rw [hs']
  · obtain ⟨φ, -, -, hzφ⟩ := mem_cornerArc hz
    have h1 := hzφ.symm.trans hzs
    rw [show (ε : ℂ) * D.udir (T.dart j).2 (T.dart j).1 * (I * exp (φ * I)) =
      D.udir (T.dart j).2 (T.dart j).1 * (ε * (I * exp (φ * I))) by ring] at h1
    obtain ⟨hs0, hκ⟩ := corner_eq_of_arc_eq_tail hε hs1 (mul_left_cancel₀ he (add_left_cancel h1))
    rw [hs0, hκ, mul_zero]

/-- A piece of the contour is an arc from the corner point at the tail of its dart to that of the
next dart. -/
theorem IsContourScale.isArc_contourPiece (k : ZMod T.len) :
    IsArc (D.contourPiece T ε k) (D.offsetStart T ε k) (D.offsetStart T ε (k + 1)) := by
  have hadj : G.Adj (T.dart k).2 (T.dart k).1 := (T.adj k).symm
  have hε := hs.eps_pos
  have he := D.udir_ne_zero hadj.ne
  have hlt := hs.lt_offsetEnd k
  have hr := hs.pos
  have hne : D.offsetStart T ε k ≠ D.cornerIn ε (T.dart k).2 (T.dart k).1 := by
    rw [offsetStart_eq, cornerIn_eq_head]
    intro h
    have h' := congrArg re (mul_left_cancel₀ he (add_left_cancel h))
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at h'
    linarith
  have hseg : IsArc (D.offsetSeg T ε k) (D.offsetStart T ε k)
      (D.cornerIn ε (T.dart k).2 (T.dart k).1) := PlaneGraphs.isArc_segment hne
  rw [offsetStart_succ, contourPiece]
  set u := (T.dart k).1
  set v := (T.dart k).2
  have hγ0 := D.gapAngle_pos v u
  have hγ2 := D.gapAngle_le v u
  rcases le_or_gt (D.gapAngle v u) π with hγ | hγ
  · -- No arc: the offset segment ends at the corner point.
    rw [← D.cornerIn_eq_cornerOut hadj ε hγ]
    convert hseg using 1
    refine union_eq_left.2 fun z hz => ?_
    obtain ⟨φ, h1, h2, rfl⟩ := mem_cornerArc hz
    have hφ : φ = 0 := by linarith
    have hπ : D.gapAngle v u = π := by linarith
    have hin : D.cornerIn ε v u ∈ D.offsetSeg T ε k := right_mem_segment ℝ _ _
    convert hin using 1
    rw [cornerIn, hφ, hπ, cornerCot_of_ge le_rfl (by linarith [Real.pi_pos])]
    simp
  · -- The arc from the end of the offset segment to the start of the next one.
    have hκ : cornerCot (D.gapAngle v u) = 0 := cornerCot_of_ge hγ.le hγ2
    set f : ℝ → ℂ := fun φ => D.pos v + ε * D.udir v u * (I * exp (φ * I)) with hf
    have hcont : Continuous f := by fun_prop
    have hinj : InjOn f (Icc 0 (D.gapAngle v u - π)) := by
      intro a ha b hb hab
      simp only [hf] at hab
      have h1 := add_left_cancel hab
      have hεe : (ε : ℂ) * D.udir v u * I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hε.ne') he) I_ne_zero
      have h2 : exp (a * I) = exp (b * I) := by
        refine mul_left_cancel₀ hεe ?_
        linear_combination h1
      have h3 := congrArg arg h2
      rw [arg_exp_mul_I, arg_exp_mul_I,
        (toIocMod_eq_self _).2 ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩,
        (toIocMod_eq_self _).2 ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩] at h3
      exact h3
    have hIcc : IsArc (Icc (0 : ℝ) (D.gapAngle v u - π)) 0 (D.gapAngle v u - π) := by
      rw [← segment_eq_Icc (by linarith)]
      exact PlaneGraphs.isArc_segment (by linarith)
    have harc := Janiszewski.isArc_image hIcc hcont.continuousOn hinj
    have hf0 : f 0 = D.cornerIn ε v u := by
      simp [hf, cornerIn, hκ]
    have hf1 : f (D.gapAngle v u - π) = D.cornerOut ε v u := by
      rw [D.cornerOut_eq hadj, hκ]
      simp only [hf]
      rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I]
      push_cast
      field_simp
      ring
    rw [hf0, hf1] at harc
    refine hseg.union harc (Subset.antisymm (fun z hz => ?_) ?_)
    · obtain ⟨t, -, -, rfl⟩ := hs.mem_offsetSeg_head hz.1
      have hn := hs.norm_cornerArc hadj.ne hz.2
      rw [add_sub_cancel_left, norm_mul, D.norm_udir hadj.ne, one_mul] at hn
      have ht := eq_zero_of_norm_corner_eq hn
      rw [mem_singleton_iff, cornerIn_eq_head, ht, hκ]
      simp only [ofReal_zero, zero_add, mul_zero]
      rfl
    · rintro z rfl
      exact ⟨right_mem_segment ℝ _ _, ⟨0, ⟨le_rfl, by linarith⟩, hf0⟩⟩

/-- The corner point at the tail of a dart lies near the point of the tail, in the gap of the
previous dart. -/
theorem IsContourScale.offsetStart_mem (k : ZMod T.len) :
    D.offsetStart T ε k ∈ ball (D.pos (T.dart (k - 1)).2) (r / 4) ∩
      D.gap (T.dart (k - 1)).2 (T.dart (k - 1)).1 r := by
  have hadj : G.Adj (T.dart (k - 1)).2 (T.dart (k - 1)).1 := (T.adj (k - 1)).symm
  have hε := hs.eps_pos
  have hc0 : 0 ≤ ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1) :=
    mul_nonneg hε.le (cornerCot_nonneg _)
  have hnorm : ‖((ε * cornerCot (D.gapAngle (T.dart (k - 1)).2 (T.dart (k - 1)).1) : ℝ) : ℂ) +
      ε * I‖ < r / 4 := by
    refine (norm_corner_le hc0 hε.le).trans_lt ?_
    linarith [hs.corner hadj]
  rw [offsetStart, D.cornerOut_eq hadj]
  refine ⟨?_, D.tail_mem_gap hadj hε le_rfl (by linarith [hs.pos])⟩
  rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, D.norm_udir hadj.ne, one_mul, norm_mul,
    norm_exp_ofReal_mul_I, one_mul, norm_corner_sub]
  exact hnorm

/-- The corner points at the tails of the darts are pairwise distinct. -/
theorem IsContourScale.offsetStart_injective : Function.Injective (D.offsetStart T ε) := by
  intro j k h
  obtain ⟨hj1, hj2⟩ := hs.offsetStart_mem j
  obtain ⟨hk1, hk2⟩ := hs.offsetStart_mem k
  rw [h] at hj1 hj2
  have hv : (T.dart (j - 1)).2 = (T.dart (k - 1)).2 := by
    by_contra hne
    have := hs.dist_pos hne
    rw [mem_ball] at hj1 hk1
    have := dist_triangle_left (D.pos (T.dart (j - 1)).2) (D.pos (T.dart (k - 1)).2)
      (D.offsetStart T ε k)
    linarith [hs.pos]
  rw [hv] at hj2
  have hu : (T.dart (j - 1)).1 = (T.dart (k - 1)).1 := by
    by_contra hne
    exact Set.disjoint_left.1 (D.disjoint_gap (T.adj (k - 1)).symm
      (hv ▸ (T.adj (j - 1)).symm) (Ne.symm hne) r) hk2 hj2
  exact sub_left_injective (T.eq_of_dart_eq hu hv)

end Scale'

end SimpleGraph.PlaneDrawing
