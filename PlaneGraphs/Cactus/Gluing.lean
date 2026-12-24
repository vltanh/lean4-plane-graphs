module

public import PlaneGraphs.Drawing.OnSet
public import PlaneGraphs.Cactus.Blocks

/-! # Gluing drawings of the parts of a cactus

Two properties of a set `s` of vertices drive the construction of regular drawings of cactus
graphs. The set is *cone drawable* from `r` when, for every point `p`, every open cone at `p` of
opening angle less than `π` and every open neighbourhood `U` of `p`, the edges inside `s` have a
regular drawing with `r` at `p` and every other point in the cone and in `U`. It is *segment
drawable* from `x` to `y` when, for every segment `[a, b]` and every open neighbourhood `U` of it,
the edges inside `s` have a regular drawing with `x` at `a`, `y` at `b` and every other point on the
segment or to its left in `U`, in which every path from `x` to `y` is drawn as the segment.

These properties pass from the parts of a split (`SimpleGraph.exists_split_of_noCycleOn`,
`SimpleGraph.IsCactus.exists_split_of_mem_edges`, `SimpleGraph.exists_split_of_isPath`) to the
whole:

* at a bridge `rx` at the root, the side of `r` is drawn in the half of the cone next to its first
  ray, and the side of `x` in a small cone at a point `q` of the other half, joined by `[p, q]`;
* at a cycle through the root, the side of `r` is drawn in the half of the cone next to its first
  ray and below a line, and the side of the rest of the cycle along a segment `[X, Y]` of that line
  inside the other half, joined by `[p, X]` and `[p, Y]`; the cycle is drawn as the triangle
  `p X Y`, and nothing lies inside it;
* along a path of bridges from `x` to `y`, the side of `x` is drawn in a cone at `a` to the left of
  `[a, b]`, and the side of the next vertex `x'` along the rest of the segment, from its midpoint,
  or in a cone at `b` when `x' = y`.

All the regions are described by linear inequalities in the coordinates of a frame
(`Complex.ofCoords`); a point is outside a cycle of one part when a ray from it avoids the image of
that part (`Set.notMem_inside_of_ray`).

* `SimpleGraph.ConeDrawable`, `SimpleGraph.SegmentDrawable`.
* `SimpleGraph.coneDrawable_singleton`, `SimpleGraph.coneDrawable_union_of_bridge`,
  `SimpleGraph.coneDrawable_union_of_cycle`, `SimpleGraph.segmentDrawable_union`.
-/

@[expose] public noncomputable section

open Set Metric Complex
open scoped PlaneGraphs

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- The edges inside `s` have, for every point `p`, every open cone at `p` of opening angle less
than `π` and every open neighbourhood `U` of `p`, a regular drawing with `r` at `p` and every other
point in the cone and in `U`. -/
def ConeDrawable (s : Set V) (r : V) : Prop :=
  ∀ (p e₁ e₂ : ℂ) (U : Set ℂ), 0 < cross e₁ e₂ → IsOpen U → p ∈ U →
    ∃ f : V → ℂ, G.IsPlaneOn f s ∧ G.IsRegularOn f s ∧ f r = p ∧
      G.straightImageOn f s ⊆ insert p (U ∩ openCone p e₁ e₂)

variable (G) in
/-- The edges inside `s` have, for every segment `[a, b]` and every open neighbourhood `U` of it, a
regular drawing with `x` at `a`, `y` at `b` and every other point on the segment or to its left in
`U`, in which every path from `x` to `y` inside `s` is drawn as the segment. -/
def SegmentDrawable (s : Set V) (x y : V) : Prop :=
  ∀ (a b : ℂ) (U : Set ℂ), a ≠ b → IsOpen U → segment ℝ a b ⊆ U →
    ∃ f : V → ℂ, G.IsPlaneOn f s ∧ G.IsRegularOn f s ∧ f x = a ∧ f y = b ∧
      G.straightImageOn f s ⊆ segment ℝ a b ∪ {z | z ∈ U ∧ 0 < cross (b - a) (z - a)} ∧
      ∀ q : G.Walk x y, q.IsPath → (∀ w ∈ q.support, w ∈ s) → q.straightPolygon f = segment ℝ a b

/-- A positive real number that scales two vectors into a ball. -/
private theorem exists_pos_norm_ofReal_mul_lt {ε : ℝ} (hε : 0 < ε) (w₁ w₂ : ℂ) :
    ∃ l : ℝ, 0 < l ∧ ‖(l : ℂ) * w₁‖ < ε ∧ ‖(l : ℂ) * w₂‖ < ε := by
  have hpos : 0 < ‖w₁‖ + ‖w₂‖ + 1 := by positivity
  refine ⟨ε / (‖w₁‖ + ‖w₂‖ + 1), div_pos hε hpos, ?_, ?_⟩ <;>
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hε hpos),
      div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [norm_nonneg w₁, norm_nonneg w₂]

/-- It is enough to draw in the cones whose spanning vectors have cross product `1`. -/
theorem ConeDrawable.of_cross_eq_one {s : Set V} {r : V}
    (h : ∀ (p e₁ e₂ : ℂ) (U : Set ℂ), cross e₁ e₂ = 1 → IsOpen U → p ∈ U →
      ∃ f : V → ℂ, G.IsPlaneOn f s ∧ G.IsRegularOn f s ∧ f r = p ∧
        G.straightImageOn f s ⊆ insert p (U ∩ openCone p e₁ e₂)) :
    G.ConeDrawable s r := by
  intro p e₁ e₂ U hk hU hp
  have hk' : cross e₁ ((((cross e₁ e₂)⁻¹ : ℝ) : ℂ) * e₂) = 1 := by
    rw [cross_ofReal_mul_right, inv_mul_cancel₀ hk.ne']
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := h p e₁ _ U hk' hU hp
  refine ⟨f, h₁, h₂, h₃, h₄.trans (insert_subset_insert (inter_subset_inter_right _ ?_))⟩
  rintro z ⟨hz₁, hz₂⟩
  rw [cross_ofReal_mul_right] at hz₂
  exact ⟨hz₁, pos_of_mul_pos_right hz₂ (inv_pos.2 hk).le⟩

/-- A single vertex is cone drawable. -/
theorem coneDrawable_singleton (r : V) : G.ConeDrawable {r} r := by
  intro p e₁ e₂ U _ _ _
  refine ⟨fun _ => p, isPlaneOn_singleton, isRegularOn_singleton, rfl, ?_⟩
  rw [straightImageOn_singleton]
  exact singleton_subset_iff.2 (mem_insert _ _)

/-- A ray from a point avoids a set, given by coordinates. -/
private theorem exists_ray_of_coords {p e₁ e₂ : ℂ} (hk0 : cross e₁ e₂ ≠ 0) {S : Set ℂ}
    {α β : ℝ} (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → ofCoords p e₁ e₂ (α + t * a) (β + t * b) ∉ S) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → ofCoords p e₁ e₂ α β + t * w ∉ S :=
  ⟨_, comb_ne_zero hk0 hab, fun t ht => by rw [ofCoords_add_mul]; exact h t ht⟩

/-! ### The split at a bridge at the root -/

/-- The union of the sides of a bridge `rx` is cone drawable from `r` when the side `A` of `r` is
cone drawable from `r` and the side `B` of `x` from `x`. -/
theorem coneDrawable_union_of_bridge {A B : Set V} {r x : V} (hAB : Disjoint A B) (hr : r ∈ A)
    (hx : x ∈ B) (hcross : ∀ ⦃a b⦄, a ∈ A → b ∈ B → G.Adj a b → a = r ∧ b = x)
    (hcyc : ∀ ⦃u⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ A ∪ B) →
      (∀ w ∈ c.support, w ∈ A) ∨ (∀ w ∈ c.support, w ∈ B))
    (hA : G.ConeDrawable A r) (hB : G.ConeDrawable B x) : G.ConeDrawable (A ∪ B) r := by
  classical
  refine ConeDrawable.of_cross_eq_one fun p e₁ e₂ U hk hU hp => ?_
  have hk0 : cross e₁ e₂ ≠ 0 := by rw [hk]; exact one_ne_zero
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨l, hl, hlε, -⟩ :=
    exists_pos_norm_ofReal_mul_lt hε (((1 : ℝ) : ℂ) * e₁ + ((2 : ℝ) : ℂ) * e₂) 0
  set q := ofCoords p e₁ e₂ l (2 * l) with hq
  have hqball : q ∈ ball p ε := by
    rw [mem_ball, dist_eq_norm, hq, ofCoords_sub_self]
    convert hlε using 2
    push_cast; ring
  have hsegU : segment ℝ p q ⊆ U :=
    ((convex_ball p ε).segment_subset (mem_ball_self hε) hqball).trans hεU
  have hqc : q ∈ openCone p (e₁ + e₂) e₂ := by
    rw [hq]; simp_coords; rw [hk]; constructor <;> linarith
  obtain ⟨fA, hA₁, hA₂, hA₃, hA₄⟩ := hA p e₁ (e₁ + e₂) U
    (by rw [cross_add_right, cross_self, hk]; norm_num) hU hp
  obtain ⟨fB, hB₁, hB₂, hB₃, hB₄⟩ := hB q (e₁ + e₂) e₂ (U ∩ openCone p (e₁ + e₂) e₂)
    (by rw [cross_add_left, cross_self, hk]; norm_num) (hU.inter isOpen_openCone)
    ⟨hsegU (right_mem_segment ℝ p q), hqc⟩
  set f : V → ℂ := A.piecewise fA fB
  have hfA : EqOn f fA A := piecewise_eqOn A fA fB
  have hfB : EqOn f fB B := fun z hz => piecewise_eq_of_notMem A fA fB (disjoint_right.1 hAB hz)
  rw [← straightImageOn_congr hfA] at hA₄
  rw [← straightImageOn_congr hfB] at hB₄
  have hfr : f r = p := (hfA hr).trans hA₃
  have hfx : f x = q := (hfB hx).trans hB₃
  -- the images in coordinates
  have hPA : ∀ α β, ofCoords p e₁ e₂ α β ∈ G.straightImageOn f A →
      (α = 0 ∧ β = 0) ∨ (0 < β ∧ β < α) := by
    intro α β h
    rcases hA₄ h with h | ⟨-, h⟩
    · exact Or.inl ((ofCoords_eq_self_iff hk0).1 h)
    · simp_coords at h
      rw [hk] at h
      exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hPB : ∀ α β, ofCoords p e₁ e₂ α β ∈ G.straightImageOn f B → l ≤ β - α ∧ 0 < α ∧ α < β := by
    intro α β h
    rcases hB₄ h with h | ⟨⟨-, h₁⟩, h₂⟩
    · rw [hq, ofCoords_eq_ofCoords_iff hk0] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by linarith, hl, by linarith⟩
    · rw [hq] at h₂
      simp_coords at h₁ h₂
      rw [hk] at h₁ h₂
      exact ⟨by linarith [h₂.1], by linarith [h₁.2], by linarith [h₁.1]⟩
  have hseg : ∀ z ∈ segment ℝ p q,
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ofCoords p e₁ e₂ (t * l) (t * (2 * l)) :=
    fun z hz => mem_segment_self_ofCoords (by rwa [hq] at hz)
  have hpA : p ∈ G.straightImageOn f A := hfr ▸ apply_mem_straightImageOn hr
  have hqB : q ∈ G.straightImageOn f B := hfx ▸ apply_mem_straightImageOn hx
  refine ⟨f, IsPlaneOn.union (hA₁.congr hfA.symm) (hB₁.congr hfB.symm) Subset.rfl Subset.rfl
    ?_ ?_ ?_ ?_, IsRegularOn.union (hA₂.congr hfA.symm) (hB₂.congr hfB.symm) ?_ ?_ ?_, hfr, ?_⟩
  · rw [Set.disjoint_left]
    intro z hzA hzB
    obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
    have := hPB α β hzB
    rcases hPA α β hzA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [this.2.1, this.2.2]
  · intro u v hu hv huv z hz hzA
    obtain ⟨rfl, rfl⟩ := hcross hu hv huv
    rw [hfr, hfx] at hz
    rw [hfr]
    obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hz
    rcases hPA _ _ hzA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (ofCoords_eq_self_iff hk0).2 ⟨h1, h2⟩
    · nlinarith
  · intro u v hu hv huv z hz hzB
    obtain ⟨rfl, rfl⟩ := hcross hu hv huv
    rw [hfr, hfx] at hz
    rw [hfx]
    obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hz
    have h := (hPB _ _ hzB).1
    have ht : t = 1 := le_antisymm ht₁ (by nlinarith)
    subst ht
    rw [hq]
    simp only [one_mul]
  · intro u v u' v' hu hv hu' hv' h h' hne
    obtain ⟨rfl, rfl⟩ := hcross hu hv h
    obtain ⟨rfl, rfl⟩ := hcross hu' hv' h'
    exact absurd rfl hne
  · intro u c hc hcs
    rcases hcyc c hc hcs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro z hz hzA
    rcases mem_straightImageOn_union hz with h | h | ⟨u, v, hu, hv, huv, hzs⟩
    · exact absurd h hzA
    · obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
      obtain ⟨-, h1, h2⟩ := hPB α β h
      refine exists_ray_of_coords hk0 0 1 (Or.inr one_ne_zero) fun t ht hm => ?_
      rcases hPA _ _ hm with ⟨h3, -⟩ | ⟨-, h3⟩ <;> nlinarith
    · obtain ⟨rfl, rfl⟩ := hcross hu hv huv
      rw [hfr, hfx] at hzs
      obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hzs
      have ht : 0 < t := by
        rcases ht₀.eq_or_lt with rfl | ht
        · simp only [zero_mul, ofCoords_zero_zero] at hzA; exact absurd hpA hzA
        · exact ht
      refine exists_ray_of_coords hk0 0 1 (Or.inr one_ne_zero) fun s hs hm => ?_
      rcases hPA _ _ hm with ⟨h3, -⟩ | ⟨-, h3⟩ <;> nlinarith
  · intro z hz hzB
    rcases mem_straightImageOn_union hz with h | h | ⟨u, v, hu, hv, huv, hzs⟩
    · obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
      have h1 : β - α < l := by rcases hPA α β h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      refine exists_ray_of_coords hk0 0 (-1) (Or.inr (by norm_num)) fun t ht hm => ?_
      have := (hPB _ _ hm).1
      linarith
    · exact absurd h hzB
    · obtain ⟨rfl, rfl⟩ := hcross hu hv huv
      rw [hfr, hfx] at hzs
      obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hzs
      have ht : t < 1 := by
        rcases ht₁.eq_or_lt with rfl | ht
        · simp only [one_mul] at hzB; exact absurd (hq ▸ hqB) hzB
        · exact ht
      refine exists_ray_of_coords hk0 0 (-1) (Or.inr (by norm_num)) fun s hs hm => ?_
      have := (hPB _ _ hm).1
      nlinarith
  · intro z hz
    rcases mem_straightImageOn_union hz with h | h | ⟨u, v, hu, hv, huv, hzs⟩
    · rcases hA₄ h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, openCone_subset_openCone_add_right h2⟩
    · rcases hB₄ h with h | ⟨⟨h1, h2⟩, -⟩
      · rw [h]
        exact Or.inr ⟨hsegU (right_mem_segment ℝ p q), openCone_add_subset_openCone hqc⟩
      · exact Or.inr ⟨h1, openCone_add_subset_openCone h2⟩
    · obtain ⟨rfl, rfl⟩ := hcross hu hv huv
      rw [hfr, hfx] at hzs
      by_cases hzp : z = p
      · exact Or.inl hzp
      · exact Or.inr ⟨hsegU hzs,
          openCone_add_subset_openCone (mem_openCone_of_mem_segment hqc hzs hzp)⟩

/-! ### The split at a cycle through the root -/

/-- The union of the sides of the two edges `rx` and `ry` of a cycle at the root is cone drawable
from `r` when the side `A` of `r` is cone drawable from `r` and the side `B` of `x` and `y` is
segment drawable from `x` to `y`, along the path `P` of the cycle. -/
theorem coneDrawable_union_of_cycle {A B : Set V} {r x y : V} (hAB : Disjoint A B) (hr : r ∈ A)
    (hx : x ∈ B) (hy : y ∈ B) (hrx : G.Adj r x) (hry : G.Adj r y) (P : G.Walk x y)
    (hP : P.IsPath) (hPs : ∀ w ∈ P.support, w ∈ B)
    (hcross : ∀ ⦃a b⦄, a ∈ A → b ∈ B → G.Adj a b → a = r ∧ (b = x ∨ b = y))
    (hcyc : ∀ ⦃u⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ A ∪ B) →
      (∀ w ∈ c.support, w ∈ A) ∨ (∀ w ∈ c.support, w ∈ B) ∨
        ∀ e, e ∈ c.edges ↔ e ∈ (Walk.cons hrx (P.concat hry.symm)).edges)
    (hA : G.ConeDrawable A r) (hB : G.SegmentDrawable B x y) : G.ConeDrawable (A ∪ B) r := by
  classical
  refine ConeDrawable.of_cross_eq_one fun p e₁ e₂ U hk hU hp => ?_
  have hk0 : cross e₁ e₂ ≠ 0 := by rw [hk]; exact one_ne_zero
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨l, hl, hlX, hlY⟩ := exists_pos_norm_ofReal_mul_lt hε
    (((1 : ℝ) : ℂ) * e₁ + ((3 : ℝ) : ℂ) * e₂) (((2 : ℝ) : ℂ) * e₁ + ((3 : ℝ) : ℂ) * e₂)
  set X := ofCoords p e₁ e₂ l (3 * l) with hX
  set Y := ofCoords p e₁ e₂ (2 * l) (3 * l) with hY
  have hXball : X ∈ ball p ε := by
    rw [mem_ball, dist_eq_norm, hX, ofCoords_sub_self]
    convert hlX using 2
    push_cast; ring
  have hYball : Y ∈ ball p ε := by
    rw [mem_ball, dist_eq_norm, hY, ofCoords_sub_self]
    convert hlY using 2
    push_cast; ring
  have hpXU : segment ℝ p X ⊆ U :=
    ((convex_ball p ε).segment_subset (mem_ball_self hε) hXball).trans hεU
  have hpYU : segment ℝ p Y ⊆ U :=
    ((convex_ball p ε).segment_subset (mem_ball_self hε) hYball).trans hεU
  have hXYU : segment ℝ X Y ⊆ U := ((convex_ball p ε).segment_subset hXball hYball).trans hεU
  have hXc : X ∈ openCone p (e₁ + e₂) e₂ := by
    rw [hX]; simp_coords; rw [hk]; constructor <;> linarith
  have hYc : Y ∈ openCone p (e₁ + e₂) e₂ := by
    rw [hY]; simp_coords; rw [hk]; constructor <;> linarith
  have hXYc : segment ℝ X Y ⊆ openCone p (e₁ + e₂) e₂ := convex_openCone.segment_subset hXc hYc
  have hXneY : X ≠ Y := by
    rw [hX, hY, Ne, ofCoords_eq_ofCoords_iff hk0]
    intro h
    linarith [h.1]
  obtain ⟨fA, hA₁, hA₂, hA₃, hA₄⟩ := hA p e₁ (e₁ + e₂) (U ∩ {z | cross e₁ (z - p) < 3 * l})
    (by rw [cross_add_right, cross_self, hk]; norm_num)
    (hU.inter (isOpen_lt (continuous_cross_sub e₁ p) continuous_const))
    ⟨hp, show cross e₁ (p - p) < 3 * l by rw [sub_self, cross_zero_right]; linarith⟩
  obtain ⟨fB, hB₁, hB₂, hB₃, hB₄, hB₅, hB₆⟩ := hB X Y (U ∩ openCone p (e₁ + e₂) e₂) hXneY
    (hU.inter isOpen_openCone) (subset_inter hXYU hXYc)
  set f : V → ℂ := A.piecewise fA fB
  have hfA : EqOn f fA A := piecewise_eqOn A fA fB
  have hfB : EqOn f fB B := fun z hz => piecewise_eq_of_notMem A fA fB (disjoint_right.1 hAB hz)
  rw [← straightImageOn_congr hfA] at hA₄
  rw [← straightImageOn_congr hfB] at hB₅
  have hfr : f r = p := (hfA hr).trans hA₃
  have hfx : f x = X := (hfB hx).trans hB₃
  have hfy : f y = Y := (hfB hy).trans hB₄
  have hA₁' := hA₁.congr hfA.symm
  have hB₁' := hB₁.congr hfB.symm
  have hpA : p ∈ G.straightImageOn f A := hfr ▸ apply_mem_straightImageOn hr
  -- the images in coordinates
  have hPA : ∀ α β, ofCoords p e₁ e₂ α β ∈ G.straightImageOn f A →
      (α = 0 ∧ β = 0) ∨ (0 < β ∧ β < α ∧ β < 3 * l) := by
    intro α β h
    rcases hA₄ h with h | ⟨⟨-, h1⟩, h2⟩
    · exact Or.inl ((ofCoords_eq_self_iff hk0).1 h)
    · have h1' : cross e₁ (ofCoords p e₁ e₂ α β - p) < 3 * l := h1
      simp_coords at h1' h2
      rw [hk] at h1' h2
      exact Or.inr ⟨by linarith [h2.1], by linarith [h2.2], by linarith⟩
  have hPB : ∀ α β, ofCoords p e₁ e₂ α β ∈ G.straightImageOn f B → 0 < α ∧ α < β ∧ 3 * l ≤ β := by
    intro α β h
    rcases hB₅ h with h | ⟨⟨-, h1⟩, h2⟩
    · rw [hX, hY] at h
      obtain ⟨t, ht₀, ht₁, h⟩ := mem_segment_ofCoords h
      rw [ofCoords_eq_ofCoords_iff hk0] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · have h2' : 0 < cross (Y - X) (ofCoords p e₁ e₂ α β - X) := h2
      rw [hX, hY] at h2'
      simp_coords at h1 h2'
      rw [hk] at h1 h2'
      refine ⟨by linarith [h1.2], by linarith [h1.1], ?_⟩
      by_contra hβ
      nlinarith
  -- the segments from `p` to the ends of the path
  have hcr : ∀ ⦃u v⦄, u ∈ A → v ∈ B → G.Adj u v →
      u = r ∧ ∃ c : ℝ, l ≤ c ∧ c ≤ 2 * l ∧ f v = ofCoords p e₁ e₂ c (3 * l) := by
    intro u v hu hv huv
    obtain ⟨rfl, hv'⟩ := hcross hu hv huv
    refine ⟨rfl, ?_⟩
    rcases hv' with rfl | rfl
    · exact ⟨l, le_rfl, by linarith, hfx⟩
    · exact ⟨2 * l, by linarith, le_rfl, hfy⟩
  have hfvB : ∀ ⦃v⦄, v ∈ B → f v ∈ G.straightImageOn f B := fun v hv => apply_mem_straightImageOn hv
  refine ⟨f, IsPlaneOn.union hA₁' hB₁' Subset.rfl Subset.rfl ?_ ?_ ?_ ?_,
    IsRegularOn.union (hA₂.congr hfA.symm) (hB₂.congr hfB.symm) ?_ ?_ ?_, hfr, ?_⟩
  · rw [Set.disjoint_left]
    intro z hzA hzB
    obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
    have := hPB α β hzB
    rcases hPA α β hzA with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ <;> linarith [this.1, this.2.1]
  · intro u v hu hv huv z hz hzA
    obtain ⟨rfl, c, hc₁, hc₂, hfv⟩ := hcr hu hv huv
    rw [hfr, hfv] at hz
    rw [hfr]
    obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_self_ofCoords hz
    rcases hPA _ _ hzA with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · exact (ofCoords_eq_self_iff hk0).2 ⟨h1, h2⟩
    · nlinarith
  · intro u v hu hv huv z hz hzB
    obtain ⟨rfl, c, hc₁, hc₂, hfv⟩ := hcr hu hv huv
    rw [hfr, hfv] at hz
    rw [hfv]
    obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_self_ofCoords hz
    have h := (hPB _ _ hzB).2.2
    have ht : t = 1 := le_antisymm ht₁ (by nlinarith)
    subst ht
    simp only [one_mul]
  · intro u v u' v' hu hv hu' hv' h h' hne z ⟨hz, hz'⟩
    obtain ⟨rfl, c, hc₁, hc₂, hfv⟩ := hcr hu hv h
    obtain ⟨hu'', c', hc₁', hc₂', hfv'⟩ := hcr hu' hv' h'
    rw [hfr, hfv] at hz
    rw [hu'', hfr, hfv'] at hz'
    obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_self_ofCoords hz
    obtain ⟨t', ht₀', ht₁', h2⟩ := mem_segment_self_ofCoords hz'
    rw [ofCoords_eq_ofCoords_iff hk0] at h2
    have htt : t = t' := by nlinarith [h2.2]
    subst htt
    have ht : t = 0 := by
      by_contra ht
      have hcc : c = c' := mul_left_cancel₀ ht h2.1
      subst hcc
      exact hne (by rw [hu'', hB₁'.injOn hv hv' (hfv.trans hfv'.symm)])
    subst ht
    refine ⟨u, ⟨mem_insert _ _, ?_⟩, ?_⟩
    · rw [hu'']
      exact mem_insert _ _
    · rw [hfr]; simp only [zero_mul, ofCoords_zero_zero]
  · intro u c hc hcs
    rcases hcyc c hc hcs with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ?_)
    rw [Walk.straightPolygon_congr h, Walk.straightPolygon_cons, Walk.straightPolygon_concat, hfr,
      hfx, hfy, Walk.straightPolygon_congr_fun (fun w hw => hfB (hPs w hw)), hB₆ P hP hPs]
    set J := segment ℝ p X ∪ (segment ℝ X Y ∪ segment ℝ Y p) with hJ
    have hJc : ∀ α β, ofCoords p e₁ e₂ α β ∈ J → α ≤ β ∧ β ≤ 3 * l := by
      intro α β h
      rcases h with h | h | h
      · obtain ⟨t, ht₀, ht₁, h⟩ := mem_segment_self_ofCoords h
        rw [ofCoords_eq_ofCoords_iff hk0] at h
        obtain ⟨rfl, rfl⟩ := h
        constructor <;> nlinarith
      · rw [hX, hY] at h
        obtain ⟨t, ht₀, ht₁, h⟩ := mem_segment_ofCoords h
        rw [ofCoords_eq_ofCoords_iff hk0] at h
        obtain ⟨rfl, rfl⟩ := h
        constructor <;> nlinarith
      · rw [segment_symm] at h
        obtain ⟨t, ht₀, ht₁, h⟩ := mem_segment_self_ofCoords h
        rw [ofCoords_eq_ofCoords_iff hk0] at h
        obtain ⟨rfl, rfl⟩ := h
        constructor <;> nlinarith
    rw [Set.disjoint_left]
    intro z hz hzin
    by_cases hzJ : z ∈ J
    · exact hzin.1 hzJ
    rcases mem_straightImageOn_union hz with h | h | ⟨u, v, hu, hv, huv, hzs⟩
    · obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
      rcases hPA α β h with ⟨rfl, rfl⟩ | ⟨h1, h2, -⟩
      · exact hzJ (Or.inl (by rw [ofCoords_zero_zero]; exact left_mem_segment ℝ p X))
      · refine notMem_inside_of_ray (comb_ne_zero (a := 1) (b := 0) hk0 (Or.inl one_ne_zero))
          (fun t ht hm => ?_) hzin
        rw [ofCoords_add_mul] at hm
        have := hJc _ _ hm
        linarith [this.1]
    · rcases hB₅ h with h | ⟨-, h2⟩
      · exact hzJ (Or.inr (Or.inl h))
      · obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
        have h2' : 0 < cross (Y - X) (ofCoords p e₁ e₂ α β - X) := h2
        rw [hX, hY] at h2'
        simp_coords at h2'
        rw [hk] at h2'
        have hβ : 3 * l < β := by by_contra hβ; nlinarith
        refine notMem_inside_of_ray (comb_ne_zero (a := 0) (b := 1) hk0 (Or.inr one_ne_zero))
          (fun t ht hm => ?_) hzin
        rw [ofCoords_add_mul] at hm
        have := hJc _ _ hm
        linarith [this.2]
    · obtain ⟨rfl, hv'⟩ := hcross hu hv huv
      rcases hv' with rfl | rfl
      · rw [hfr, hfx] at hzs
        exact hzJ (Or.inl hzs)
      · rw [hfr, hfy, segment_symm] at hzs
        exact hzJ (Or.inr (Or.inr hzs))
  · intro z hz hzA
    have key : ∀ α β, 0 < α → α < β → ∃ w : ℂ, w ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → ofCoords p e₁ e₂ α β + t * w ∉ G.straightImageOn f A := by
      intro α β h1 h2
      refine exists_ray_of_coords hk0 0 1 (Or.inr one_ne_zero) fun t ht hm => ?_
      rcases hPA _ _ hm with ⟨h3, -⟩ | ⟨-, h3, -⟩ <;> nlinarith
    rcases mem_straightImageOn_union hz with h | h | ⟨u, v, hu, hv, huv, hzs⟩
    · exact absurd h hzA
    · obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
      obtain ⟨h1, h2, -⟩ := hPB α β h
      exact key α β h1 h2
    · obtain ⟨rfl, c, hc₁, hc₂, hfv⟩ := hcr hu hv huv
      rw [hfr, hfv] at hzs
      obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_self_ofCoords hzs
      have ht : 0 < t := by
        rcases ht₀.eq_or_lt with rfl | ht
        · simp only [zero_mul, ofCoords_zero_zero] at hzA; exact absurd hpA hzA
        · exact ht
      exact key _ _ (by nlinarith) (by nlinarith)
  · intro z hz hzB
    have key : ∀ α β, β < 3 * l → ∃ w : ℂ, w ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → ofCoords p e₁ e₂ α β + t * w ∉ G.straightImageOn f B := by
      intro α β h1
      refine exists_ray_of_coords hk0 0 (-1) (Or.inr (by norm_num)) fun t ht hm => ?_
      have := (hPB _ _ hm).2.2
      linarith
    rcases mem_straightImageOn_union hz with h | h | ⟨u, v, hu, hv, huv, hzs⟩
    · obtain ⟨α, β, rfl⟩ := exists_eq_ofCoords hk0 p z
      refine key α β ?_
      rcases hPA α β h with ⟨-, rfl⟩ | ⟨-, -, h3⟩ <;> linarith
    · exact absurd h hzB
    · obtain ⟨rfl, c, hc₁, hc₂, hfv⟩ := hcr hu hv huv
      rw [hfr, hfv] at hzs
      obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_self_ofCoords hzs
      have ht : t < 1 := by
        rcases ht₁.eq_or_lt with rfl | ht
        · simp only [one_mul] at hzB; exact absurd (hfv ▸ hfvB hv) hzB
        · exact ht
      exact key _ _ (by nlinarith)
  · intro z hz
    rcases mem_straightImageOn_union hz with h | h | ⟨u, v, hu, hv, huv, hzs⟩
    · rcases hA₄ h with h | ⟨⟨h1, -⟩, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, openCone_subset_openCone_add_right h2⟩
    · rcases hB₅ h with h | ⟨⟨h1, h2⟩, -⟩
      · exact Or.inr ⟨hXYU h, openCone_add_subset_openCone (hXYc h)⟩
      · exact Or.inr ⟨h1, openCone_add_subset_openCone h2⟩
    · obtain ⟨rfl, hv'⟩ := hcross hu hv huv
      by_cases hzp : z = p
      · exact Or.inl hzp
      rcases hv' with rfl | rfl
      · rw [hfr, hfx] at hzs
        exact Or.inr ⟨hpXU hzs,
          openCone_add_subset_openCone (mem_openCone_of_mem_segment hXc hzs hzp)⟩
      · rw [hfr, hfy] at hzs
        exact Or.inr ⟨hpYU hzs,
          openCone_add_subset_openCone (mem_openCone_of_mem_segment hYc hzs hzp)⟩

/-! ### The split along a path of bridges -/

/-- The union of the sides of the first edge `xx'` of a path of bridges from `x` to `y` is segment
drawable from `x` to `y` when the side `T` of `x` is cone drawable from `x`, and the side `B` of
`x'` is cone drawable from `y` when `x' = y`, segment drawable from `x'` to `y` otherwise. -/
theorem segmentDrawable_union {T B : Set V} {x x' y : V} (hTB : Disjoint T B) (hx : x ∈ T)
    (hx' : x' ∈ B) (hy : y ∈ B)
    (hcross : ∀ ⦃a b⦄, a ∈ T → b ∈ B → G.Adj a b → a = x ∧ b = x')
    (hcyc : ∀ ⦃u⦄ (c : G.Walk u u), c.IsCycle → (∀ w ∈ c.support, w ∈ T ∪ B) →
      (∀ w ∈ c.support, w ∈ T) ∨ (∀ w ∈ c.support, w ∈ B))
    (hpath : ∀ Q : G.Walk x y, Q.IsPath → (∀ w ∈ Q.support, w ∈ T ∪ B) →
      ∃ Q'' : G.Walk x' y, Q''.IsPath ∧ (∀ w ∈ Q''.support, w ∈ B) ∧
        Q.edges = s(x, x') :: Q''.edges)
    (hT : G.ConeDrawable T x)
    (hB : (x' = y ∧ G.ConeDrawable B y) ∨ (x' ≠ y ∧ G.SegmentDrawable B x' y)) :
    G.SegmentDrawable (T ∪ B) x y := by
  classical
  intro a b U hab hU hsegU
  obtain ⟨v, rfl⟩ : ∃ v, b = a + v := ⟨b - a, by ring⟩
  have hv : v ≠ 0 := by rintro rfl; exact hab (add_zero a).symm
  set n : ℂ := (((normSq v)⁻¹ : ℝ) : ℂ) * (I * v) with hn
  have hk : cross v n = 1 := by
    rw [hn, cross_ofReal_mul_right, cross_I_mul_self, inv_mul_cancel₀ (normSq_pos.2 hv).ne']
  have hk0 : cross v n ≠ 0 := by rw [hk]; exact one_ne_zero
  have hb : a + v = ofCoords a v n 1 0 := by simp only [ofCoords]; push_cast; ring
  rw [add_sub_cancel_left]
  rw [hb] at hsegU ⊢
  set b := ofCoords a v n 1 0 with hbdef
  have haU : a ∈ U := hsegU (left_mem_segment ℝ _ _)
  have hbU : b ∈ U := hsegU (right_mem_segment ℝ _ _)
  have hcone : 0 < cross (((1 : ℝ) : ℂ) * v + ((1 : ℝ) : ℂ) * n)
      (((-1 : ℝ) : ℂ) * v + ((1 : ℝ) : ℂ) * n) := by
    rw [cross_comb_comb, hk]; norm_num
  -- the drawing of the side of `x`
  obtain ⟨fT, hT₁, hT₂, hT₃, hT₄⟩ := hT a (((1 : ℝ) : ℂ) * v + ((1 : ℝ) : ℂ) * n)
    (((-1 : ℝ) : ℂ) * v + ((1 : ℝ) : ℂ) * n) (U ∩ {z | cross (z - a) n < 1 / 4}) hcone
    (hU.inter (isOpen_lt (continuous_sub_cross n a) continuous_const))
    ⟨haU, show cross (a - a) n < 1 / 4 by rw [sub_self, cross_zero_left]; norm_num⟩
  -- the drawing of the side of `x'`, from the point `a'` of coordinate `μ` on the segment
  obtain ⟨μ, fB, hμ₀, hμ₁, hB₁, hB₂, hB₃, hB₄, hcB, hB₅, hB₆⟩ : ∃ (μ : ℝ) (fB : V → ℂ),
      1 / 4 < μ ∧ μ ≤ 1 ∧ G.IsPlaneOn fB B ∧ G.IsRegularOn fB B ∧
      fB x' = ofCoords a v n μ 0 ∧ fB y = b ∧
      (∀ σ τ, ofCoords a v n σ τ ∈ G.straightImageOn fB B →
        (μ ≤ σ ∧ σ ≤ 1 ∧ τ = 0) ∨ (1 / 4 < σ ∧ 0 < τ)) ∧
      G.straightImageOn fB B ⊆ segment ℝ a b ∪ {z | z ∈ U ∧ 0 < cross v (z - a)} ∧
      ∀ Q'' : G.Walk x' y, Q''.IsPath → (∀ w ∈ Q''.support, w ∈ B) →
        segment ℝ a (ofCoords a v n μ 0) ∪ Q''.straightPolygon fB = segment ℝ a b := by
    have hUBo : IsOpen (U ∩ {z | 1 / 4 < cross (z - a) n}) :=
      hU.inter (isOpen_lt continuous_const (continuous_sub_cross n a))
    rcases hB with ⟨rfl, hB⟩ | ⟨-, hB⟩
    · obtain ⟨fB, h₁, h₂, h₃, h₄⟩ := hB b (((1 : ℝ) : ℂ) * v + ((1 : ℝ) : ℂ) * n)
        (((-1 : ℝ) : ℂ) * v + ((1 : ℝ) : ℂ) * n) _ hcone hUBo
        ⟨hbU, show 1 / 4 < cross (b - a) n by rw [hbdef]; simp_coords; rw [hk]; norm_num⟩
      refine ⟨1, fB, by norm_num, le_rfl, h₁, h₂, h₃, h₃, fun σ τ h => ?_, fun z hz => ?_,
        fun Q'' hQ'' _ => ?_⟩
      · rcases h₄ h with h | ⟨⟨-, h1⟩, h2⟩
        · rw [hbdef, ofCoords_eq_ofCoords_iff hk0] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inl ⟨le_rfl, le_rfl, rfl⟩
        · have h1' : 1 / 4 < cross (ofCoords a v n σ τ - a) n := h1
          rw [hbdef] at h2
          simp_coords at h1' h2
          rw [hk] at h1' h2
          exact Or.inr ⟨by linarith, by linarith [h2.1, h2.2]⟩
      · rcases h₄ hz with h | ⟨⟨h1, -⟩, h2⟩
        · rw [h]; exact Or.inl (right_mem_segment ℝ _ _)
        · obtain ⟨σ, τ, rfl⟩ := exists_eq_ofCoords hk0 a z
          rw [hbdef] at h2
          refine Or.inr ⟨h1, ?_⟩
          simp_coords at h2 ⊢
          rw [hk] at h2 ⊢
          linarith [h2.1, h2.2]
      · rw [Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hQ''), Walk.straightPolygon_nil,
          union_empty]
    · have ha' : ofCoords a v n (1 / 2) 0 ∈ segment ℝ a b := by
        have := ofCoords_mem_segment_self (p := a) (e₁ := v) (e₂ := n) (α' := 1) (β' := 0)
          (t := 1 / 2) (by norm_num) (by norm_num)
        rwa [mul_one, mul_zero] at this
      have hsub : segment ℝ (ofCoords a v n (1 / 2) 0) b ⊆ segment ℝ a b :=
        (convex_segment a b).segment_subset ha' (right_mem_segment ℝ a b)
      obtain ⟨fB, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hB (ofCoords a v n (1 / 2) 0) b _
        (by rw [hbdef, Ne, ofCoords_eq_ofCoords_iff hk0]; norm_num) hUBo (fun z hz => by
          refine ⟨hsegU (hsub hz), ?_⟩
          rw [hbdef] at hz
          obtain ⟨t, ht₀, ht₁, rfl⟩ := mem_segment_ofCoords hz
          change 1 / 4 < cross (ofCoords a v n _ _ - a) n
          simp_coords
          rw [hk]
          nlinarith)
      refine ⟨1 / 2, fB, by norm_num, by norm_num, h₁, h₂, h₃, h₄, fun σ τ h => ?_,
        fun z hz => ?_, fun Q'' hQ'' hQ''B => ?_⟩
      · rcases h₅ h with h | ⟨⟨-, h1⟩, h2⟩
        · rw [hbdef] at h
          obtain ⟨t, ht₀, ht₁, h⟩ := mem_segment_ofCoords h
          rw [ofCoords_eq_ofCoords_iff hk0] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inl ⟨by nlinarith, by nlinarith, by ring⟩
        · have h1' : 1 / 4 < cross (ofCoords a v n σ τ - a) n := h1
          have h2' : 0 < cross (b - ofCoords a v n (1 / 2) 0)
            (ofCoords a v n σ τ - ofCoords a v n (1 / 2) 0) := h2
          rw [hbdef] at h2'
          simp_coords at h1' h2'
          rw [hk] at h1' h2'
          exact Or.inr ⟨by linarith, by linarith⟩
      · rcases h₅ hz with h | ⟨⟨h1, -⟩, h2⟩
        · exact Or.inl (hsub h)
        · obtain ⟨σ, τ, rfl⟩ := exists_eq_ofCoords hk0 a z
          have h2' : 0 < cross (b - ofCoords a v n (1 / 2) 0)
            (ofCoords a v n σ τ - ofCoords a v n (1 / 2) 0) := h2
          rw [hbdef] at h2'
          refine Or.inr ⟨h1, ?_⟩
          simp_coords at h2' ⊢
          rw [hk] at h2' ⊢
          linarith
      · rw [h₆ Q'' hQ'' hQ''B]
        exact segment_union_segment ha'
  have ha'b : ofCoords a v n μ 0 ∈ segment ℝ a b := by
    have := ofCoords_mem_segment_self (p := a) (e₁ := v) (e₂ := n) (α' := 1) (β' := 0)
      (t := μ) (by linarith) hμ₁
    rwa [mul_one, mul_zero] at this
  set f : V → ℂ := T.piecewise fT fB
  have hfT : EqOn f fT T := piecewise_eqOn T fT fB
  have hfB : EqOn f fB B := fun z hz => piecewise_eq_of_notMem T fT fB (disjoint_right.1 hTB hz)
  rw [← straightImageOn_congr hfT] at hT₄
  rw [← straightImageOn_congr hfB] at hB₅ hcB
  have hfx : f x = a := (hfT hx).trans hT₃
  have hfx' : f x' = ofCoords a v n μ 0 := (hfB hx').trans hB₃
  have hfy : f y = b := (hfB hy).trans hB₄
  have haT : a ∈ G.straightImageOn f T := hfx ▸ apply_mem_straightImageOn hx
  have ha'B : ofCoords a v n μ 0 ∈ G.straightImageOn f B := hfx' ▸ apply_mem_straightImageOn hx'
  -- the image of the side of `x` in coordinates
  have hcT : ∀ σ τ, ofCoords a v n σ τ ∈ G.straightImageOn f T →
      (σ = 0 ∧ τ = 0) ∨ (σ < 1 / 4 ∧ 0 < τ) := by
    intro σ τ h
    rcases hT₄ h with h | ⟨⟨-, h1⟩, h2⟩
    · exact Or.inl ((ofCoords_eq_self_iff hk0).1 h)
    · have h1' : cross (ofCoords a v n σ τ - a) n < 1 / 4 := h1
      simp_coords at h1' h2
      rw [hk] at h1' h2
      exact Or.inr ⟨by linarith, by linarith [h2.1, h2.2]⟩
  have hseg : ∀ z ∈ segment ℝ a (ofCoords a v n μ 0),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ofCoords a v n (t * μ) (t * 0) :=
    fun z hz => mem_segment_self_ofCoords hz
  refine ⟨f, IsPlaneOn.union (hT₁.congr hfT.symm) (hB₁.congr hfB.symm) Subset.rfl Subset.rfl
    ?_ ?_ ?_ ?_, IsRegularOn.union (hT₂.congr hfT.symm) (hB₂.congr hfB.symm) ?_ ?_ ?_, hfx, hfy,
    ?_, fun Q hQ hQs => ?_⟩
  · rw [Set.disjoint_left]
    intro z hzT hzB
    obtain ⟨σ, τ, rfl⟩ := exists_eq_ofCoords hk0 a z
    rcases hcT σ τ hzT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hcB σ τ hzB with ⟨h3, -, h4⟩ | ⟨h3, h4⟩ <;> linarith
  · intro u w hu hw huw z hz hzT
    obtain ⟨rfl, rfl⟩ := hcross hu hw huw
    rw [hfx, hfx'] at hz
    rw [hfx]
    obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hz
    rcases hcT _ _ hzT with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact (ofCoords_eq_self_iff hk0).2 ⟨h1, h2⟩
    · simp only [mul_zero] at h2; exact absurd h2 (lt_irrefl 0)
  · intro u w hu hw huw z hz hzB
    obtain ⟨rfl, rfl⟩ := hcross hu hw huw
    rw [hfx, hfx'] at hz
    rw [hfx']
    obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hz
    rcases hcB _ _ hzB with ⟨h1, -, -⟩ | ⟨-, h2⟩
    · have ht : t = 1 := le_antisymm ht₁ (by nlinarith)
      subst ht
      simp only [one_mul, mul_zero]
    · simp only [mul_zero] at h2; exact absurd h2 (lt_irrefl 0)
  · intro u w u' w' hu hw hu' hw' h h' hne
    obtain ⟨rfl, rfl⟩ := hcross hu hw h
    obtain ⟨rfl, rfl⟩ := hcross hu' hw' h'
    exact absurd rfl hne
  · intro u c hc hcs
    rcases hcyc c hc hcs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro z hz hzT
    -- a point off the image of `T` leaves it along `-n` or `n`
    have key : ∀ σ τ, (0 < σ ∧ τ ≤ 0) ∨ 1 / 4 < σ → ∃ w : ℂ, w ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → ofCoords a v n σ τ + t * w ∉ G.straightImageOn f T := by
      rintro σ τ (⟨h1, h2⟩ | h1)
      · refine exists_ray_of_coords hk0 0 (-1) (Or.inr (by norm_num)) fun t ht hm => ?_
        rcases hcT _ _ hm with ⟨h3, -⟩ | ⟨-, h3⟩ <;> linarith
      · refine exists_ray_of_coords hk0 0 1 (Or.inr one_ne_zero) fun t ht hm => ?_
        rcases hcT _ _ hm with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
    rcases mem_straightImageOn_union hz with h | h | ⟨u, w, hu, hw, huw, hzs⟩
    · exact absurd h hzT
    · obtain ⟨σ, τ, rfl⟩ := exists_eq_ofCoords hk0 a z
      rcases hcB σ τ h with ⟨h1, -, h2⟩ | ⟨h1, -⟩
      · exact key σ τ (Or.inl ⟨by linarith, h2.le⟩)
      · exact key σ τ (Or.inr h1)
    · obtain ⟨rfl, rfl⟩ := hcross hu hw huw
      rw [hfx, hfx'] at hzs
      obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hzs
      have ht : 0 < t := by
        rcases ht₀.eq_or_lt with rfl | ht
        · simp only [zero_mul, ofCoords_zero_zero] at hzT; exact absurd haT hzT
        · exact ht
      exact key _ _ (Or.inl ⟨by nlinarith, by simp⟩)
  · intro z hz hzB
    -- a point off the image of `B` leaves it along `n` or `-n`
    have key : ∀ σ τ, σ < 1 / 4 ∨ (σ < μ ∧ τ ≤ 0) → ∃ w : ℂ, w ≠ 0 ∧
        ∀ t : ℝ, 0 ≤ t → ofCoords a v n σ τ + t * w ∉ G.straightImageOn f B := by
      rintro σ τ (h1 | ⟨h1, h2⟩)
      · refine exists_ray_of_coords hk0 0 1 (Or.inr one_ne_zero) fun t ht hm => ?_
        rcases hcB _ _ hm with ⟨h3, -, -⟩ | ⟨h3, -⟩ <;> linarith
      · refine exists_ray_of_coords hk0 0 (-1) (Or.inr (by norm_num)) fun t ht hm => ?_
        rcases hcB _ _ hm with ⟨h3, -, -⟩ | ⟨-, h3⟩ <;> linarith
    rcases mem_straightImageOn_union hz with h | h | ⟨u, w, hu, hw, huw, hzs⟩
    · obtain ⟨σ, τ, rfl⟩ := exists_eq_ofCoords hk0 a z
      rcases hcT σ τ h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact key σ τ (Or.inl (by linarith))
      · exact key σ τ (Or.inl h1)
    · exact absurd h hzB
    · obtain ⟨rfl, rfl⟩ := hcross hu hw huw
      rw [hfx, hfx'] at hzs
      obtain ⟨t, ht₀, ht₁, rfl⟩ := hseg z hzs
      have ht : t < 1 := by
        rcases ht₁.eq_or_lt with rfl | ht
        · simp only [one_mul, mul_zero] at hzB; exact absurd ha'B hzB
        · exact ht
      exact key _ _ (Or.inr ⟨by nlinarith, by simp⟩)
  · intro z hz
    rcases mem_straightImageOn_union hz with h | h | ⟨u, w, hu, hw, huw, hzs⟩
    · rcases hT₄ h with h | ⟨⟨h1, -⟩, h2⟩
      · rw [h]; exact Or.inl (left_mem_segment ℝ _ _)
      · obtain ⟨σ, τ, rfl⟩ := exists_eq_ofCoords hk0 a z
        refine Or.inr ⟨h1, ?_⟩
        simp_coords at h2 ⊢
        rw [hk] at h2 ⊢
        linarith [h2.1, h2.2]
    · exact hB₅ h
    · obtain ⟨rfl, rfl⟩ := hcross hu hw huw
      rw [hfx, hfx'] at hzs
      exact Or.inl ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) ha'b hzs)
  · obtain ⟨Q'', hQ''₁, hQ''₂, hedges⟩ := hpath Q hQ hQs
    rw [Walk.straightPolygon_eq_of_edges_eq_cons hedges, straightSeg_mk, hfx, hfx',
      Walk.straightPolygon_congr_fun (fun w hw => hfB (hQ''₂ w hw))]
    exact hB₆ Q'' hQ''₁ hQ''₂

end SimpleGraph
