module

public import PlaneGraphs.Cactus.Contour.Main
public import PlaneGraphs.Cactus.Wedge

/-!
# Solution: straight-line drawings of cactus graphs and their outer contours

Proofs of the statements of `palomar/CactusDrawings/Challenge.lean` from the library `PlaneGraphs`:

* the characterization of cactus graphs (`PlaneGraphs/Cactus/Defs.lean`);
* the drawings inside a wedge (`PlaneGraphs/Cactus/Wedge.lean`): an induction on the number of
  vertices that splits the graph at a bridge or at a cycle through a vertex, and glues drawings of
  the parts placed in disjoint regions;
* the outer darts and the outer face walk (`PlaneGraphs/Cactus/Tour.lean`): the outer darts are
  closed under the face permutation and form a single orbit;
* the contour (`PlaneGraphs/Cactus/Contour/`): the contour at distance `ε` along the outer face
  walk, for every small `ε`, which is a simple closed curve by the Jordan curve theorem of
  ContinuumTheory.
-/

@[expose] public section

namespace CactusDrawingsChallenge

open Set SimpleGraph

theorem isCactus_iff_subsingleton_inter {V : Type*} {G : SimpleGraph V} :
    G.IsCactus ↔ G.Connected ∧ ∀ ⦃u v : V⦄ (c : G.Walk u u) (c' : G.Walk v v), c.IsCycle →
      c'.IsCycle → c.toSubgraph ≠ c'.toSubgraph →
        (c.toSubgraph.verts ∩ c'.toSubgraph.verts).Subsingleton :=
  SimpleGraph.isCactus_iff_subsingleton_inter

theorem exists_isRegular_image_subset_wedge {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) (r : V) (p d : ℂ) (hd : d ≠ 0) {θ δ : ℝ} (hθ : 0 < θ)
    (hθπ : θ < Real.pi) (hδ : 0 < δ) :
    ∃ D : G.PlaneDrawing, D.IsRegular ∧ D.pos r = p ∧
      D.image ⊆ insert p {z | z ≠ p ∧ dist z p < δ ∧ |Complex.arg ((z - p) / d)| < θ / 2} :=
  hG.exists_isRegular_image_subset_openWedge r p d hd hθ hθπ hδ

theorem isOuterDart_of_isBridge {V : Type*} [Finite V] {G : SimpleGraph V} (D : G.PlaneDrawing)
    {u v : V} (h : G.IsBridge s(u, v)) : D.IsOuterDart u v :=
  D.isOuterDart_of_isBridge h

theorem isOuterDart_iff_not_isOuterDart {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) {D : G.PlaneDrawing} (hD : D.IsRegular) {w u v : V} {c : G.Walk w w}
    (hc : c.IsCycle) (he : s(u, v) ∈ c.edges) : D.IsOuterDart u v ↔ ¬ D.IsOuterDart v u :=
  (hD.isOuterDart_iff_isInnerDart hG hc he).trans not_not.symm

theorem nonempty_outerTour {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsCactus) {D : G.PlaneDrawing} (hD : D.IsRegular) : Nonempty D.OuterTour :=
  hD.nonempty_outerTour hG

theorem exists_contour {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsCactus) {D : G.PlaneDrawing} (hD : D.IsRegular) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Circle → ℂ, Continuous f ∧ Function.Injective f ∧ Disjoint (range f) D.image ∧
      (∀ z ∈ range f, ∃ x ∈ D.image, dist z x ≤ ε) ∧ D.image ⊆ (range f).inside ∧
      ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle →
        D.inside c ⊆ (range f).inside ∧ range f ⊆ D.outside c := by
  obtain ⟨T⟩ := hD.nonempty_outerTour hG
  obtain ⟨r, δ, hsep⟩ := D.exists_isSeparation
  obtain ⟨ε₀, hε₀, hscale⟩ := hsep.exists_isContourScale
  -- The contour at a distance `η` below both `ε` and `ε₀`.
  set η := min ε ε₀ / 2
  have hη0 : 0 < η := half_pos (lt_min hε hε₀)
  have hηε : η ≤ ε := (half_le_self (lt_min hε hε₀).le).trans (min_le_left _ _)
  have hηε₀ : η < ε₀ := (half_lt_self (lt_min hε hε₀)).trans_le (min_le_right _ _)
  have hs := hscale η hη0 hηε₀
  obtain ⟨f, hf, hfi, hrange⟩ :=
    exists_circle_of_isSimpleClosedCurve (hs.isSimpleClosedCurve (T := T))
  refine ⟨f, hf, hfi, ?_⟩
  rw [hrange]
  refine ⟨hs.disjoint_image, fun z hz => ?_, hs.image_subset_inside hG,
    fun w c hc => ⟨hs.inside_subset_inside hG hc, hs.contour_subset_outside hG c⟩⟩
  obtain ⟨x, hx, hzx⟩ := hs.exists_image_near hz
  exact ⟨x, hx, (dist_eq_norm z x).trans_le (hzx.trans hηε)⟩

end CactusDrawingsChallenge
