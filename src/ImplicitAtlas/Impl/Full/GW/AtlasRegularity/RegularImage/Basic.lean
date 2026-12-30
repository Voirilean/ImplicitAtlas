import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-! Pardon B.10 (arXiv:1309.2370v6): near the origin the glued map is
continuous and injective, lands in the regular locus, commutes with the
projection, and records exactly which gluing parameters are nonzero. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.RegularImage.Basic

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Filter Topology

/-- A bounded right inverse survives a small perturbation of the operator. -/
theorem surjective_of_rightInverse_perturb {X H : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (D D' : X →L[ℝ] H) (Q : H →L[ℝ] X) (hQ : ∀ y, D (Q y) = y)
    (h : ‖Q‖ * ‖D' - D‖ < 1) : Function.Surjective D' := by
  have hn : ‖-((D' - D).comp Q)‖ < 1 := by
    rw [norm_neg]
    refine lt_of_le_of_lt ((D' - D).opNorm_comp_le Q) ?_
    rwa [mul_comm]
  let u : (H →L[ℝ] H)ˣ := Units.oneSub (-((D' - D).comp Q)) hn
  intro y
  have hu : (u : H →L[ℝ] H) ((↑u⁻¹ : H →L[ℝ] H) y) = y := by
    change ((u : H →L[ℝ] H) * (↑u⁻¹ : H →L[ℝ] H)) y = y
    rw [u.mul_inv]
    rfl
  refine ⟨Q ((↑u⁻¹ : H →L[ℝ] H) y), ?_⟩
  generalize (↑u⁻¹ : H →L[ℝ] H) y = w at hu ⊢
  have key : (u : H →L[ℝ] H) w = D' (Q w) := by
    change (1 - -((D' - D).comp Q)) w = D' (Q w)
    simp [hQ]
  rw [← key]
  exact hu

theorem proved : ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck.RegularImage := by
  intro B _ Z _ _ _ s S H π x d m hin T hR hI
  obtain ⟨_, _, _, hF0, _, _, _, _, hIdx, hRead, _, hDiff, hComp, _⟩ := hin
  obtain ⟨_, _, _, ⟨_, _, hL⟩, _⟩ := hIdx
  obtain ⟨_, hx, _, _, r₁, hr₁, hRd⟩ := hRead
  obtain ⟨R, C, hRpos, hC, hD⟩ := hDiff
  obtain ⟨r₀, hr₀, hcpt⟩ := hComp
  obtain ⟨_, _, ⟨C₁, hC₁, hCor⟩, hRange⟩ := hR
  obtain ⟨_, ⟨r₂, hr₂, _, hN2⟩, hsel⟩ := hI
  have hLpre : ∀ᶠ p in 𝓝 (0 : s.P), ∀ κ, s.L p (s.pre p κ) = κ := hL.mono fun p h => h.2.1
  have hQ : ∀ᶠ p in 𝓝 (0 : s.P), ‖iterationInverse s.f T p‖ ≤ C₁ ∧
      ∀ y, (s.f p).D (iterationInverse s.f T p y) = y := by
    filter_upwards [hCor] with p hp
    obtain ⟨h, hn, hr, _⟩ := hp
    have he : iterationInverse s.f T p = correctedOperator (s.f p).D (T p) h := dif_pos h
    rw [he]
    exact ⟨hn, hr⟩
  obtain ⟨r, hr, hr0, hr1, hr2, hrR, hsmall⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ R ∧ C₁ * (C * r) < 1 := by
    have hb : 0 < 1 / (2 * C₁ * C) := by positivity
    refine ⟨min r₀ (min r₁ (min r₂ (min R (1 / (2 * C₁ * C))))),
      lt_min hr₀ (lt_min hr₁ (lt_min hr₂ (lt_min hRpos hb))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    have h : min r₀ (min r₁ (min r₂ (min R (1 / (2 * C₁ * C))))) ≤ 1 / (2 * C₁ * C) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    calc C₁ * (C * min r₀ (min r₁ (min r₂ (min R (1 / (2 * C₁ * C))))))
        ≤ C₁ * (C * (1 / (2 * C₁ * C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hC.le) hC₁.le
      _ = 1 / 2 := by
          have h1 : C₁ ≠ 0 := hC₁.ne'
          have h2 : C ≠ 0 := hC.ne'
          field_simp
          try ring
      _ < 1 := by norm_num
  obtain ⟨ρ, hρ, hρr, K, hK, hlow, hup⟩ := hcpt r hr hr0
  have hfst : Tendsto (Prod.fst : s.Q → s.P) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have hall : ∀ᶠ q in 𝓝 (0 : s.Q),
      (‖q.1‖ ≤ ρ ∧ ‖s.select T q‖ ≤ ρ) ∧
      (s.normalized q.1 (s.select T q) ∧ s.L q.1 (s.select T q) = q.2) ∧
      (∀ ξ : (s.f q.1).X, ‖ξ‖ ≤ r → (s.f q.1).F ξ = 0 → s.L q.1 ξ = q.2 →
        ξ = s.select T q) := by
    have hN : ∀ᶠ q in 𝓝 (0 : s.Q), NewtonConclusion (s.f q.1).F
        (iterationInverse s.f T q.1) (s.pre q.1 q.2) r₂ := by
      rw [← nhds_prod_eq] at hN2
      exact hN2
    have hn1 : ∀ᶠ q in 𝓝 (0 : s.Q), ‖q.1‖ ≤ ρ := by
      have h : Tendsto (fun q : s.Q => ‖q.1‖) (𝓝 0) (𝓝 0) :=
        (continuous_norm.comp continuous_fst).tendsto' _ _ (by simp)
      exact (h.eventually_lt_const hρ).mono fun _ h => h.le
    have hn2 : ∀ᶠ q in 𝓝 (0 : s.Q), ‖s.select T q‖ ≤ ρ :=
      (hsel.eventually_lt_const hρ).mono fun _ h => h.le
    filter_upwards [hN, hn1, hn2, hfst.eventually hRange, hfst.eventually hLpre,
      hfst.eventually hD] with q hNq hq hs hRq hPq hDq
    have hmem := hNq.2.2.2.1
    have h0 : s.L q.1 (s.select T q - s.pre q.1 q.2) = 0 := by
      have h : s.select T q - s.pre q.1 q.2 ∈ Set.range (iterationInverse s.f T q.1) := hmem.1
      rw [hRq] at h
      exact h
    rw [map_sub, hPq, sub_eq_zero] at h0
    refine ⟨⟨hq, hs⟩, ⟨⟨(hDq _ (hs.trans (hρr.trans hrR))).1, hmem.2.2⟩, h0⟩, ?_⟩
    intro ξ hξ hF hLξ
    refine hNq.2.2.2.2 ξ ⟨?_, hξ.trans hr2, hF⟩
    rw [hRq]
    show s.L q.1 (ξ - s.pre q.1 q.2) = 0
    rw [map_sub, hLξ, hPq, sub_self]
  obtain ⟨O, hO, hOopen, h0O⟩ := eventually_nhds_iff.mp
    (hall.and ((hfst.eventually hRd).and ((hfst.eventually hQ).and (hfst.eventually hD))))
  have hread : ∀ q ∈ O, s.trace (s.gluedMap T q) = (q.1, q.2) ∧
      π (s.actual (s.gluedMap T q)) = s.proj q.2 ∧
      (s.actual (s.gluedMap T q) ∈ H ↔ ∀ i, q.1.1 i ≠ 0) ∧
      s.actual (s.gluedMap T q) ∈ S := by
    intro q hq
    obtain ⟨⟨⟨_, hsρ⟩, ⟨hnorm, hLq⟩, _⟩, hRdq, ⟨hQn, hQr⟩, hDq⟩ := hO q hq
    obtain ⟨ht, hp, hH, hS⟩ := hRdq (s.select T q) (hsρ.trans (hρr.trans hr1)) hnorm
    rw [hLq] at ht hp
    refine ⟨ht, hp, hH, hS ?_⟩
    refine surjective_of_rightInverse_perturb (s.f q.1).D _ (iterationInverse s.f T q.1) hQr ?_
    have hd := (hDq (s.select T q) (hsρ.trans (hρr.trans hrR))).2.2
    exact lt_of_le_of_lt (mul_le_mul hQn
      (hd.trans (mul_le_mul_of_nonneg_left (hsρ.trans hρr) hC.le))
      (norm_nonneg _) hC₁.le) hsmall
  have hsel0 : s.select T 0 = (0 : (s.f 0).X) :=
    ((hO 0 h0O).1.2.2 (0 : (s.f 0).X) (by rw [norm_zero]; exact hr.le) hF0 (map_zero _)).symm
  have hG0 : s.actual (s.gluedMap T 0) = x := by
    change s.actual (s.read 0 (s.select T 0)) = x
    rw [hsel0]
    exact hx
  have hcont : ContinuousOn (s.gluedMap T) O := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨Prod.fst '' (K ∩ univ ×ˢ t),
      ((hK.inter_right (isClosed_univ.prod ht)).image continuous_fst).isClosed, ?_⟩
    ext q
    constructor
    · rintro ⟨hqt, hq⟩
      refine ⟨⟨(q, s.gluedMap T q), ⟨hlow ?_, mem_univ _, hqt⟩, rfl⟩, hq⟩
      obtain ⟨⟨⟨hqρ, hsρ⟩, ⟨hnorm, hLq⟩, _⟩, _⟩ := hO q hq
      exact ⟨hqρ, s.select T q, hsρ, hnorm, hLq, rfl⟩
    · rintro ⟨⟨⟨q', y⟩, ⟨hmem, _, hy⟩, rfl⟩, hq⟩
      refine ⟨?_, hq⟩
      obtain ⟨_, ξ, hξ, hnorm, hLξ, hy'⟩ := hup hmem
      have hu := (hO q' hq).1.2.2 ξ hξ hnorm.2 hLξ
      show s.read q'.1 (s.select T q') ∈ t
      rw [← hu, hy']
      exact hy
  have hinj : Set.InjOn (s.gluedMap T) O := by
    intro q hq q' hq' h
    have h1 := (hread q hq).1
    have h2 := (hread q' hq').1
    rw [h] at h1
    exact h1.symm.trans h2
  refine ⟨hG0, ⟨O, hOopen, h0O, hcont⟩, ⟨O, hOopen, h0O, hinj⟩,
    ⟨O, hOopen, h0O, fun q hq => (hread q hq).2.2.2⟩,
    ⟨O, hOopen, h0O, fun q hq => (hread q hq).2.1⟩, ?_⟩
  exact Filter.eventually_of_mem (hOopen.mem_nhds h0O) fun q hq => (hread q hq).2.2.1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.RegularImage.Basic
