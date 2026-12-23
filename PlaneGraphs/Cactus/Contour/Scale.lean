module

public import PlaneGraphs.Cactus.Contour.Corner

/-! # Separation constants of a drawing

For a straight-line plane drawing of a finite graph there are `r > 0` and `δ > 0` such that the
points of distinct vertices are more than `4 r` apart, the segment of an edge keeps the distance `r`
from the points of the other vertices, the gaps of radius `r` meet no point of the drawing, and
two points of the segments of distinct edges closer than `δ` both lie within `r / 4` of the point of
a common end. The contour at distance `ε` is built for `ε` small compared with `r` and `δ`.

* `exists_pos_forall_of_finite`: a lower bound for finitely many radii.
* `SimpleGraph.PlaneDrawing.IsSeparation`, `SimpleGraph.PlaneDrawing.exists_isSeparation`.
* `SimpleGraph.PlaneDrawing.IsContourScale`: the conditions on `ε`.
-/

@[expose] public section

open Set Metric Complex
open scoped Real

/-- A property of radii that holds for every smaller positive radius, and for some positive radius
at each index of a finite family, holds for one positive radius at every index. -/
theorem exists_pos_forall_of_finite {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hP : ∀ i ⦃r s : ℝ⦄, 0 < s → s ≤ r → P i r → P i s) (h : ∀ i, ∃ r > 0, P i r) :
    ∃ r > 0, ∀ i, P i r := by
  choose f hf0 hf using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · have := Fintype.ofFinite ι
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty f :=
      (Finset.lt_inf'_iff _).2 fun i _ => hf0 i
    exact ⟨_, hpos, fun i => hP i hpos (Finset.inf'_le _ (Finset.mem_univ i)) (hf i)⟩

namespace SimpleGraph.PlaneDrawing

variable {V : Type*} {G : SimpleGraph V} [Finite V] (D : G.PlaneDrawing)

/-- Separation constants of a drawing: the points of distinct vertices are more than `4 r` apart,
the segment of an edge keeps the distance `r` from the points of the vertices off the edge, the
gaps of radius `r` meet no point of the drawing, and two points of the segments of distinct edges
closer than `δ` both lie within `r / 4` of the point of a common end. -/
structure IsSeparation (r δ : ℝ) : Prop where
  pos : 0 < r
  delta_pos : 0 < δ
  dist_pos : ∀ ⦃v w : V⦄, v ≠ w → 4 * r < dist (D.pos v) (D.pos w)
  dist_seg : ∀ ⦃e : Sym2 V⦄, e ∈ G.edgeSet → ∀ ⦃w : V⦄, w ∉ e → ∀ x ∈ D.seg e,
    r ≤ dist x (D.pos w)
  disjoint_gap : ∀ ⦃v u : V⦄, G.Adj v u → Disjoint (D.gap v u r) D.image
  sep : ∀ ⦃e e' : Sym2 V⦄, e ∈ G.edgeSet → e' ∈ G.edgeSet → e ≠ e' → ∀ x ∈ D.seg e,
    ∀ x' ∈ D.seg e', dist x x' < δ →
      ∃ w, w ∈ e ∧ w ∈ e' ∧ dist x (D.pos w) < r / 4 ∧ dist x' (D.pos w) < r / 4

omit [Finite V] in
/-- Two points of the segments of distinct edges, closer than some `δ`, lie within `ρ` of the point
of a common end. -/
theorem exists_sep (e e' : Sym2 V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, e ∈ G.edgeSet → e' ∈ G.edgeSet → e ≠ e' → ∀ x ∈ D.seg e, ∀ x' ∈ D.seg e',
      dist x x' < δ → ∃ w, w ∈ e ∧ w ∈ e' ∧ dist x (D.pos w) < ρ ∧ dist x' (D.pos w) < ρ := by
  by_cases hyp : e ∈ G.edgeSet ∧ e' ∈ G.edgeSet ∧ e ≠ e'
  swap
  · exact ⟨1, one_pos, fun he he' hne => absurd ⟨he, he', hne⟩ hyp⟩
  obtain ⟨he, he', hne⟩ := hyp
  -- The pairs of points far from the points of the common ends form a compact set.
  set K : Set (ℂ × ℂ) := (D.seg e ×ˢ D.seg e') ∩ ⋂ w : V,
    {p | w ∈ e → w ∈ e' → ρ ≤ dist p.1 (D.pos w) ∨ ρ ≤ dist p.2 (D.pos w)} with hK
  have hKc : IsCompact K := by
    refine ((D.isCompact_seg e).prod (D.isCompact_seg e')).inter_right
      (isClosed_iInter fun w => ?_)
    by_cases hw : w ∈ e ∧ w ∈ e'
    · simp only [hw, true_implies]
      exact (isClosed_le continuous_const (continuous_fst.dist continuous_const)).union
        (isClosed_le continuous_const (continuous_snd.dist continuous_const))
    · have : {p : ℂ × ℂ | w ∈ e → w ∈ e' → ρ ≤ dist p.1 (D.pos w) ∨ ρ ≤ dist p.2 (D.pos w)} =
          univ := eq_univ_of_forall fun p h1 h2 => absurd ⟨h1, h2⟩ hw
      rw [this]
      exact isClosed_univ
  have hnot : ∀ x ∈ D.seg e, ∀ x' ∈ D.seg e', (x, x') ∉ K →
      ∃ w, w ∈ e ∧ w ∈ e' ∧ dist x (D.pos w) < ρ ∧ dist x' (D.pos w) < ρ := by
    intro x hx x' hx' hK'
    simp only [hK, mem_inter_iff, mem_prod, mem_iInter, mem_ofPred_eq, not_and, not_forall] at hK'
    obtain ⟨w, hw, hw', hfar⟩ := hK' ⟨hx, hx'⟩
    push Not at hfar
    exact ⟨w, hw, hw', hfar⟩
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, one_pos, fun _ _ _ x hx x' hx' _ => hnot x hx x' hx' (by rw [hKe]; exact id)⟩
  obtain ⟨p, hp, hmin⟩ := hKc.exists_isMinOn hKne (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨dist p.1 p.2, dist_pos.2 fun h => ?_, fun _ _ _ x hx x' hx' hd => hnot x hx x' hx' ?_⟩
  · have h1 : p.1 ∈ D.seg e ∩ D.seg e' := ⟨hp.1.1, h ▸ hp.1.2⟩
    obtain ⟨w, ⟨hw, hw'⟩, hpw⟩ := D.seg_inter_seg_subset he he' hne h1
    have := mem_iInter.1 hp.2 w hw hw'
    rw [← h, ← hpw, dist_self] at this
    rcases this with h' | h' <;> linarith
  · intro hK'
    exact absurd (hmin hK') (not_le.2 hd)

/-- Every drawing of a finite graph has separation constants. -/
theorem exists_isSeparation : ∃ r δ, D.IsSeparation r δ := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_pos_forall_of_finite (ι := V × V)
    (P := fun p r => p.1 ≠ p.2 → 4 * r < dist (D.pos p.1) (D.pos p.2))
    (fun _ _ _ _ hsr h hne => lt_of_le_of_lt (by linarith) (h hne)) fun p => by
      by_cases hp : p.1 = p.2
      · exact ⟨1, one_pos, fun h => absurd hp h⟩
      · have := dist_pos.2 (D.injective.ne hp)
        exact ⟨dist (D.pos p.1) (D.pos p.2) / 8, by positivity, fun _ => by linarith⟩
  obtain ⟨r₂, hr₂, h₂⟩ := exists_pos_forall_of_finite (ι := Sym2 V × V)
    (P := fun p r => p.1 ∈ G.edgeSet → p.2 ∉ p.1 → ∀ x ∈ D.seg p.1, r ≤ dist x (D.pos p.2))
    (fun _ _ _ _ hsr h he hw x hx => hsr.trans (h he hw x hx)) fun p => by
      by_cases hp : p.1 ∈ G.edgeSet ∧ p.2 ∉ p.1
      · have hn : D.pos p.2 ∉ D.seg p.1 := fun h => hp.2 ((D.pos_mem_seg_iff hp.1).1 h)
        have hpos := ((D.isCompact_seg p.1).isClosed.notMem_iff_infDist_pos
          (D.seg_nonempty p.1)).1 hn
        refine ⟨_, hpos, fun _ _ x hx => ?_⟩
        rw [dist_comm]
        exact infDist_le_dist_of_mem hx
      · exact ⟨1, one_pos, fun he hw => absurd ⟨he, hw⟩ hp⟩
  obtain ⟨r₃, hr₃, h₃⟩ := exists_pos_forall_of_finite (ι := V)
    (P := fun v r => ∀ u, G.Adj v u → Disjoint (D.gap v u r) D.image)
    (fun _ _ _ _ hsr h u hu => (h u hu).mono_left (sector_mono hsr)) fun v =>
      D.exists_disjoint_gap_image v
  set r := min r₁ (min r₂ r₃) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  obtain ⟨δ, hδ, h₄⟩ := exists_pos_forall_of_finite (ι := Sym2 V × Sym2 V)
    (P := fun p δ => p.1 ∈ G.edgeSet → p.2 ∈ G.edgeSet → p.1 ≠ p.2 → ∀ x ∈ D.seg p.1,
      ∀ x' ∈ D.seg p.2, dist x x' < δ →
        ∃ w, w ∈ p.1 ∧ w ∈ p.2 ∧ dist x (D.pos w) < r / 4 ∧ dist x' (D.pos w) < r / 4)
    (fun _ _ _ _ hsr h he he' hne x hx x' hx' hd => h he he' hne x hx x' hx' (hd.trans_le hsr))
    fun p => D.exists_sep p.1 p.2 (by positivity)
  refine ⟨r, δ, hr0, hδ, fun v w hvw => ?_, fun e he w hw x hx => ?_, fun v u hu => ?_,
    fun e e' he he' hne x hx x' hx' hd => h₄ (e, e') he he' hne x hx x' hx' hd⟩
  · exact lt_of_le_of_lt (by linarith [min_le_left r₁ (min r₂ r₃)]) (h₁ (v, w) hvw)
  · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (h₂ (e, w) he hw x hx)
  · exact (h₃ v u hu).mono_left
      (sector_mono (le_trans (min_le_right _ _) (min_le_right _ _)))

/-- The conditions on `ε` for the contour at distance `ε`, given separation constants `r` and `δ`:
the corners lie within `r / 4` of their vertices, and `4 ε < δ`. -/
structure IsContourScale (r δ ε : ℝ) : Prop extends D.IsSeparation r δ where
  eps_pos : 0 < ε
  eps_lt : ε < r / 4
  four_eps_lt : 4 * ε < δ
  corner : ∀ ⦃v u : V⦄, G.Adj v u → ε * (cornerCot (D.gapAngle v u) + 1) < r / 4

/-- The corner coefficients of a drawing of a finite graph are bounded. -/
theorem exists_cornerCot_le : ∃ K, 0 ≤ K ∧ ∀ v u : V, cornerCot (D.gapAngle v u) ≤ K := by
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : V × V => cornerCot (D.gapAngle p.1 p.2)).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun v u => le_trans ?_ (le_max_left _ _)⟩
  exact hK ⟨(v, u), rfl⟩

/-- For separation constants `r` and `δ`, every small enough `ε > 0` satisfies the conditions. -/
theorem IsSeparation.exists_isContourScale {r δ : ℝ} (h : D.IsSeparation r δ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → D.IsContourScale r δ ε := by
  obtain ⟨K, hK0, hK⟩ := D.exists_cornerCot_le
  have hr := h.pos
  have hδ := h.delta_pos
  refine ⟨min (r / 4 / (K + 1)) (δ / 4), lt_min (by positivity) (by positivity),
    fun ε hε hε₀ => ⟨h, hε, ?_, ?_, fun v u _ => ?_⟩⟩
  · have h1 := lt_of_lt_of_le hε₀ (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  · have := lt_of_lt_of_le hε₀ (min_le_right _ _)
    linarith
  · have h1 := lt_of_lt_of_le hε₀ (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [hK v u]

end SimpleGraph.PlaneDrawing
