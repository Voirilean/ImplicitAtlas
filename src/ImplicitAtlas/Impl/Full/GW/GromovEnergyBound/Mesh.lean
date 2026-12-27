import Mathlib

/-! Finite good atlases on compact charted spaces, with uniform constants. -/

noncomputable section
open scoped Topology
open Set Metric

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (M : Type) [MetricSpace M] [ChartedSpace V M]

/-- Finitely many charts, chosen through `idx`, with uniform comparison constants. -/
structure Good where
  η : ℝ
  idx : M → M
  r : M → ℝ
  ρ : ℝ
  δ : ℝ
  δ₁ : ℝ
  ℓ : ℝ
  ηpos : 0 < η
  ℓpos : 0 < ℓ
  ηle : η ≤ ℓ / 4
  δle : δ ≤ ℓ / 3
  ρpos : 0 < ρ
  δpos : 0 < δ
  δ₁pos : 0 < δ₁
  rpos : ∀ p, 0 < r p
  sub : ∀ y, closedBall (chartAt V (idx y) (idx y)) (r (idx y)) ⊆ (chartAt V (idx y)).target
  δ₁le : δ₁ ≤ ℓ
  near : ∀ y z, dist z y < ℓ → z ∈ (chartAt V (idx y)).source ∧
    chartAt V (idx y) z ∈ ball (chartAt V (idx y) (idx y)) (r (idx y) / 2)
  back : ∀ y a, a ∈ ball (chartAt V (idx y) y) ρ →
    a ∈ ball (chartAt V (idx y) (idx y)) (r (idx y)) → dist ((chartAt V (idx y)).symm a) y < η
  fwd : ∀ y z, dist z y < δ₁ → chartAt V (idx y) z ∈ ball (chartAt V (idx y) y) ρ
  edge : ∀ y u v, dist u y < δ → dist v y < δ → u ∈ (chartAt V (idx u)).source ∧
    v ∈ (chartAt V (idx u)).source ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      chartAt V (idx u) u + t • (chartAt V (idx u) v - chartAt V (idx u) u) ∈
        ball (chartAt V (idx u) (idx u)) (r (idx u) / 2) ∧
      dist ((chartAt V (idx u)).symm
        (chartAt V (idx u) u + t • (chartAt V (idx u) v - chartAt V (idx u) u))) y < δ₁

theorem finset_uniform {α : Type*} (t : Finset α) (P : α → ℝ → Prop)
    (h : ∀ p, ∃ d > 0, P p d) (hm : ∀ p d d', P p d → 0 < d' → d' ≤ d → P p d') :
    ∃ d > 0, ∀ p ∈ t, P p d := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Finset.not_mem_empty p)⟩
  | @insert a s _ ih =>
    obtain ⟨d1, h1, H1⟩ := ih
    obtain ⟨d2, h2, H2⟩ := h a
    refine ⟨min d1 d2, lt_min h1 h2, fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hm _ _ _ H2 (lt_min h1 h2) (min_le_right _ _)
    · exact hm _ _ _ (H1 p hp) (lt_min h1 h2) (min_le_left _ _)

theorem exists_good [CompactSpace M] [FiniteDimensional ℝ V] (η0 : ℝ) (hη0 : 0 < η0) :
    ∃ g : Good V M, g.η ≤ η0 := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  have hr : ∀ p : M, ∃ r > 0, closedBall (chartAt V p p) r ⊆ (chartAt V p).target := by
    intro p
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (chartAt V p).open_target (chartAt V p p)
      (mem_chart_target V p)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans h⟩
  choose r rpos rsub using hr
  set U : M → Set M := fun p => (chartAt V p).source ∩
    chartAt V p ⁻¹' ball (chartAt V p p) (r p / 2) with hU
  have hUo : ∀ p, IsOpen (U p) := fun p => (chartAt V p).isOpen_inter_preimage isOpen_ball
  have hUm : ∀ p, p ∈ U p := fun p =>
    ⟨mem_chart_source V p, mem_ball_self (half_pos (rpos p))⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => mem_iUnion.2 ⟨x, hUm x⟩)
  have hcov : (univ : Set M) ⊆ ⋃ i : t, U i.1 := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨ℓ, ℓpos, hℓ⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set M)) isCompact_univ
    (c := fun i : t => U i.1) (fun i => hUo i.1) hcov
  choose k hk using fun y => hℓ y (mem_univ y)
  set K : M → Set M := fun p => (chartAt V p).symm '' closedBall (chartAt V p p) (3 * r p / 4)
    with hK
  have h34 : ∀ p, closedBall (chartAt V p p) (3 * r p / 4) ⊆ (chartAt V p).target := by
    intro p
    refine (closedBall_subset_closedBall ?_).trans (rsub p)
    have := rpos p
    linarith
  have hKc : ∀ p, IsCompact (K p) := fun p =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt V p).continuousOn_symm.mono (h34 p))
  have hKs : ∀ p, K p ⊆ (chartAt V p).source := by
    rintro p _ ⟨a, ha, rfl⟩
    exact (chartAt V p).map_target (h34 p ha)
  have hUK : ∀ p, U p ⊆ K p := by
    intro p z hz
    refine ⟨chartAt V p z, ?_, (chartAt V p).left_inv hz.1⟩
    have h1 : dist (chartAt V p z) (chartAt V p p) < r p / 2 := hz.2
    have := rpos p
    exact mem_closedBall.2 (by linarith)
  have hsym : ∀ ε > 0, ∃ d > 0, ∀ p ∈ t, ∀ a ∈ closedBall (chartAt V p p) (r p),
      ∀ b ∈ closedBall (chartAt V p p) (r p), dist a b < d →
        dist ((chartAt V p).symm a) ((chartAt V p).symm b) < ε := by
    intro ε hε
    refine finset_uniform t _ (fun p => ?_) (fun p d d' H _ hd a ha b hb hab =>
      H a ha b hb (hab.trans_le hd))
    have hu := (isCompact_closedBall (chartAt V p p) (r p)).uniformContinuousOn_of_continuous
      ((chartAt V p).continuousOn_symm.mono (rsub p))
    exact Metric.uniformContinuousOn_iff.1 hu ε hε
  have hfor : ∀ ε > 0, ∃ d > 0, ∀ p ∈ t, ∀ a ∈ K p, ∀ b ∈ K p, dist a b < d →
      dist (chartAt V p a) (chartAt V p b) < ε := by
    intro ε hε
    refine finset_uniform t _ (fun p => ?_) (fun p d d' H _ hd a ha b hb hab =>
      H a ha b hb (hab.trans_le hd))
    have hu := (hKc p).uniformContinuousOn_of_continuous
      ((chartAt V p).continuousOn.mono (hKs p))
    exact Metric.uniformContinuousOn_iff.1 hu ε hε
  set η := min η0 (ℓ / 4) with hηdef
  have hη : 0 < η := lt_min hη0 (by positivity)
  obtain ⟨ρ, ρpos, hρ⟩ := hsym η hη
  obtain ⟨d1, d1pos, hd1⟩ := hfor ρ ρpos
  set δ₁ := min d1 ℓ with hδ₁
  have δ₁pos : 0 < δ₁ := lt_min d1pos ℓpos
  obtain ⟨ρ1, ρ1pos, hρ1⟩ := hsym (δ₁ / 2) (half_pos δ₁pos)
  obtain ⟨d2, d2pos, hd2⟩ := hfor ρ1 ρ1pos
  set δ := min (δ₁ / 2) (min (ℓ / 3) (d2 / 3)) with hδ
  have δpos : 0 < δ := lt_min (half_pos δ₁pos) (lt_min (by positivity) (by positivity))
  have hnear : ∀ y z, dist z y < ℓ → z ∈ U (k y).1 := fun y z h => hk y (mem_ball.2 h)
  have hself : ∀ y, y ∈ U (k y).1 := fun y => hnear y y (by rwa [dist_self])
  have hbig : ∀ p a, a ∈ ball (chartAt V p p) (r p / 2) → a ∈ closedBall (chartAt V p p) (r p) := by
    intro p a ha
    have h1 : dist a (chartAt V p p) < r p / 2 := ha
    have := rpos p
    exact mem_closedBall.2 (by linarith)
  have δle : δ ≤ ℓ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨⟨η, fun y => (k y).1, r, ρ, δ, δ₁, ℓ, hη, ℓpos, min_le_right _ _, δle, ρpos, δpos,
    δ₁pos, rpos, fun y => rsub _, min_le_right _ _, fun y z h => hnear y z h, ?_, ?_, ?_⟩,
    min_le_left _ _⟩
  · intro y a ha har
    have h := hρ (k y).1 (k y).2 a (ball_subset_closedBall har) _ (hbig _ _ (hself y).2)
      (mem_ball.1 ha)
    rwa [(chartAt V (k y).1).left_inv (hself y).1] at h
  · intro y z h
    have hz := hnear y z (h.trans_le (min_le_right _ _))
    exact mem_ball.2 (hd1 _ (k y).2 z (hUK _ hz) y (hUK _ (hself y)) (h.trans_le (min_le_left _ _)))
  · intro y u v hu hv
    have δ1 : δ ≤ δ₁ / 2 := min_le_left _ _
    have δ2 : δ ≤ ℓ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have δ3 : δ ≤ d2 / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have hvu : dist v u < 2 * δ := by
      have := dist_triangle_right v u y
      linarith
    have hu' := hself u
    have hv' : v ∈ U (k u).1 := hnear u v (by linarith)
    refine ⟨hu'.1, hv'.1, fun s hs => ?_⟩
    set p := (k u).1 with hp
    set eu := chartAt V p u with heu
    set ev := chartAt V p v with hev
    have hseg : eu + s • (ev - eu) ∈ ball (chartAt V p p) (r p / 2) :=
      (convex_ball _ _).add_smul_sub_mem hu'.2 hv'.2 hs
    refine ⟨hseg, ?_⟩
    have h1 : dist ev eu < ρ1 :=
      hd2 p (k u).2 v (hUK _ hv') u (hUK _ hu') (by linarith)
    have h2 : dist (eu + s • (ev - eu)) eu < ρ1 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) ?_
      rwa [← dist_eq_norm]
    have h3 := hρ1 p (k u).2 _ (hbig _ _ hseg) eu (hbig _ _ hu'.2) h2
    have h4 : (chartAt V p).symm eu = u := (chartAt V p).left_inv hu'.1
    rw [h4] at h3
    have h5 := dist_triangle ((chartAt V p).symm (eu + s • (ev - eu))) u y
    linarith

end ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh
