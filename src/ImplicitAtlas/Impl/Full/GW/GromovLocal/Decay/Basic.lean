import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Loops

/-! Exponential decay of the energy of small-energy holomorphic annuli
(McDuff–Salamon, Lemma 4.7.3, energy part). -/

noncomputable section
open Set Metric Filter MeasureTheory
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.GW
open scoped ContDiff Manifold Topology Real ENNReal

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

section
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M}
  [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {u : ℂ → X} {a b : ℝ}

theorem continuousOn_energyDensity {U : Set ℂ} (h : HolomorphicOn J u U) (hU : IsOpen U) :
    ContinuousOn (energyDensity J u) U := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨i, hi⟩ : ∃ i : X, i = u z := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Set ℂ, O = U ∩ u ⁻¹' (chartAt E i).source := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hO]
    exact h.1.continuousOn.isOpen_inter_preimage hU (chartAt E i).open_source
  have hzO : z ∈ O := by
    rw [hO]
    exact ⟨hz, by rw [mem_preimage, hi]; exact mem_chart_source E (u z)⟩
  have hOU : ∀ w ∈ O, w ∈ U ∧ u w ∈ (chartAt E i).source := fun w hw => by
    rw [hO] at hw
    exact hw
  obtain ⟨V, hV⟩ : ∃ V : ℂ → E, V = chartAt E i ∘ u := ⟨_, rfl⟩
  have hVs : ContDiffOn ℝ ∞ V O := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    rw [← contMDiffAt_iff_contDiffAt, hV]
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := i)).contMDiffAt
      ((chartAt E i).open_source.mem_nhds (hOU w hw).2)).comp w
      (contMDiffAt_holo h hU (hOU w hw).1)
  have hmaps : MapsTo V O (chartAt E i).target := fun w hw => by
    rw [hV]
    exact (chartAt E i).map_source (hOU w hw).2
  have hc := (contDiffOn_pull (closedTwoForm_formCLM M.symp i).smooth hOo hVs hmaps (1 : ℂ)
    Complex.I).continuousOn
  have he : ∀ w ∈ O, energyDensity J u w = pull (formCLM M.symp i) V 1 Complex.I w := by
    intro w hw
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w :=
      (contMDiffAt_holo h hU (hOU w hw).1).mdifferentiableAt (by norm_num)
    rw [hV, formCLM_pull M.symp hd (hOU w hw).2]
    exact (congrArg (fun v => M.symp.omega (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)) v)
      (h.2 w (hOU w hw).1)).symm
  exact (hc.congr he).continuousAt (hOo.mem_nhds hzO)

theorem continuousOn_cyl (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) :
    ContinuousOn (cylDensity J u) (Ioo a b ×ˢ univ) := by
  show ContinuousOn (fun p : ℝ × ℝ => Real.exp p.1 ^ 2 * energyDensity J u (cexp p)) _
  refine ContinuousOn.mul ((Real.continuous_exp.comp continuous_fst).pow 2).continuousOn ?_
  exact (continuousOn_energyDensity h (isOpen_annulus _ _)).comp
    contDiff_cexp.continuous.continuousOn (fun p hp => cexp_mem_annulus.2 hp.1)

/-- The energy of a sub-annulus is the integral of the flux. -/
theorem energy_annulus (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {a' b' : ℝ}
    (ha : a < a') (hb : b' < b) (hab : a' ≤ b') :
    localEnergy J u (annulus (Real.exp a') (Real.exp b')) =
        ENNReal.ofReal (∫ s in a'..b', flux J u s) ∧
      IntervalIntegrable (flux J u) volume a' b' := by
  have hsub : annulus (Real.exp a') (Real.exp b') ⊆ annulus (Real.exp a) (Real.exp b) :=
    annulus_mono (Real.exp_le_exp.2 ha.le) (Real.exp_le_exp.2 hb.le)
  have hFc : ContinuousOn (cylDensity J u) (Icc a' b' ×ˢ Icc (-π) π) :=
    (continuousOn_cyl h).mono fun p hp =>
      ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩, mem_univ _⟩
  have hFi : IntegrableOn (cylDensity J u) (Icc a' b' ×ˢ Icc (-π) π) :=
    hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hFi' : IntegrableOn (cylDensity J u) (Ioo a' b' ×ˢ Ioo (-π) π) :=
    hFi.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h0 : ∀ p, 0 ≤ cylDensity J u p := fun p =>
    cylDensity_nonneg (J := J) (fun x v hv => J.tame x v hv) u p
  have hprod : volume.restrict (Icc a' b' ×ˢ Icc (-π) π) =
      (volume.restrict (Icc a' b')).prod (volume.restrict (Icc (-π) π)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hprod' : volume.restrict (Ioo a' b' ×ˢ Ioo (-π) π) =
      (volume.restrict (Ioo a' b')).prod (volume.restrict (Ioo (-π) π)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint : IntegrableOn (flux J u) (Icc a' b') := by
    have h1 : Integrable (cylDensity J u)
        ((volume.restrict (Icc a' b')).prod (volume.restrict (Icc (-π) π))) := by
      rw [← hprod]
      exact hFi
    exact h1.integral_prod_left
  refine ⟨?_, ?_⟩
  · have hg : ContinuousOn (fun z => ENNReal.ofReal (energyDensity J u z))
        (annulus (Real.exp a') (Real.exp b')) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_energyDensity h (isOpen_annulus _ _)).mono hsub)
    unfold localEnergy
    rw [lintegral_annulus _ hg]
    have e : (∫⁻ p in Ioo a' b' ×ˢ Ioo (-π) π,
          ENNReal.ofReal (Real.exp p.1 ^ 2) * ENNReal.ofReal (energyDensity J u (cexp p))) =
        ∫⁻ p in Ioo a' b' ×ˢ Ioo (-π) π, ENNReal.ofReal (cylDensity J u p) := by
      refine lintegral_congr fun p => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      rfl
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hFi' (Eventually.of_forall h0)]
    refine congrArg ENNReal.ofReal ?_
    have h1 : Integrable (cylDensity J u)
        ((volume.restrict (Ioo a' b')).prod (volume.restrict (Ioo (-π) π))) := by
      rw [← hprod']
      exact hFi'
    rw [hprod', integral_prod _ h1, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    exact integral_Icc_eq_integral_Ioo.symm
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hint

end

namespace Basic

theorem proved : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
    GromovInteriorFacts J → GromovAnnulusDecay J := by
  intro E X _ _ _ _ M J hJ
  have : CompactSpace X := M.compact
  have : T2Space X := M.hausdorff
  have : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  have : FiniteDimensional ℝ E := M.symp.finite
  obtain ⟨δm, Cm, hδm, hCm, hmv⟩ := hJ.meanValue
  obtain ⟨ρ, ρ', B, c, L, pts, K, hD⟩ := exists_chartData M.symp J.ac J.tame J.smooth
  have hρ' := hD.posρ'
  have hB := hD.posB
  have hc := hD.posc
  have hL := hD.posL
  have hπ := Real.pi_pos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * π * B * (L ^ 2 / c) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min δm (c * (ρ' / (16 * π * L)) ^ 2 / (4 * Cm)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    refine lt_min hδm ?_
    positivity
  have hsmall : L ^ 2 / c * (4 * Cm * δ) ≤ (ρ' / (16 * π)) ^ 2 := by
    have h1 : δ ≤ c * (ρ' / (16 * π * L)) ^ 2 / (4 * Cm) := hδ ▸ min_le_right _ _
    have h2 : L ^ 2 / c * (4 * Cm * (c * (ρ' / (16 * π * L)) ^ 2 / (4 * Cm))) =
        (ρ' / (16 * π)) ^ 2 := by
      field_simp
      ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)
  refine ⟨δ, Real.exp (1 / κ), 1 / κ, hδ0, Real.exp_pos _, by positivity, ?_⟩
  intro u r R T hr hT h hE
  have hin : {z : ℂ | Real.exp T * r < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * R} ⊆
      {z | r < ‖z‖ ∧ ‖z‖ < R} := by
    rintro z ⟨h1, h2⟩
    have e1 : 1 ≤ Real.exp T := Real.one_le_exp hT
    have e2 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hR : 0 < R := by
      by_contra hR
      have : Real.exp (-T) * R ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.1 hR)
      linarith [norm_nonneg z]
    exact ⟨lt_of_le_of_lt (le_mul_of_one_le_left hr.le e1) h1,
      h2.trans_le (mul_le_of_le_one_left hR.le e2)⟩
  rcases le_or_lt T 1 with hT1 | hT1
  · have hmono : localEnergy J u {z | Real.exp T * r < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * R} ≤
        localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} := lintegral_mono_set hin
    refine hmono.trans (le_mul_of_one_le_left (zero_le _) ?_)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : 1 / κ * T ≤ 1 / κ := mul_le_of_le_one_right (by positivity) hT1
    linarith
  by_cases hne : Real.exp T * r < Real.exp (-T) * R
  swap
  · have : {z : ℂ | Real.exp T * r < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * R} = ∅ :=
      eq_empty_of_forall_not_mem fun z hz => hne (hz.1.trans hz.2)
    rw [this]
    simp [localEnergy]
  have hR : 0 < R := by
    have h1 : 0 < Real.exp (-T) * R := lt_trans (by positivity) hne
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  obtain ⟨a, rfl⟩ : ∃ a, r = Real.exp a := ⟨Real.log r, (Real.exp_log hr).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, R = Real.exp b := ⟨Real.log R, (Real.exp_log hR).symm⟩
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp] at hne
  have eT : {z : ℂ | Real.exp T * Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * Real.exp b} =
      annulus (Real.exp (a + T)) (Real.exp (b - T)) := by
    rw [← Real.exp_add, ← Real.exp_add, add_comm T a, add_comm (-T) b, ← sub_eq_add_neg]
    rfl
  have hA : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b)) := h
  rw [eT]
  have hlog : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨I, hI⟩ : ∃ I : Set ℝ, I = Ioo (a + Real.log 2) (b - Real.log 2) := ⟨_, rfl⟩
  have hIm : ∀ s, a + Real.log 2 < s → s < b - Real.log 2 → s ∈ I := fun s h1 h2 => by
    rw [hI]
    exact ⟨h1, h2⟩
  have hIo : IsOpen I := by
    rw [hI]
    exact isOpen_Ioo
  have hImem : ∀ s ∈ I, a + Real.log 2 < s ∧ s < b - Real.log 2 := fun s hs => by
    rw [hI] at hs
    exact hs
  have hIab : ∀ s ∈ I, s ∈ Ioo a b := fun s hs =>
    ⟨by linarith [(hImem s hs).1], by linarith [(hImem s hs).2]⟩
  have hη : ∀ s ∈ I, ∀ t, cylDensity J u (s, t) ≤ 4 * Cm * δ := by
    intro s hs t
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = cexp (s, t) := ⟨_, rfl⟩
    have hzn : ‖z‖ = Real.exp s := by
      rw [hz]
      exact norm_cexp (s, t)
    have h2a : 2 * Real.exp a < Real.exp s := by
      have := Real.exp_lt_exp.2 (hImem s hs).1
      rwa [Real.exp_add, Real.exp_log two_pos, mul_comm] at this
    have h2b : 2 * Real.exp s < Real.exp b := by
      have h3 : s + Real.log 2 < b := by linarith [(hImem s hs).2]
      have := Real.exp_lt_exp.2 h3
      rwa [Real.exp_add, Real.exp_log two_pos, mul_comm] at this
    have hr2 : 0 < Real.exp s / 2 := by positivity
    have hball : ball z (Real.exp s / 2) ⊆ annulus (Real.exp a) (Real.exp b) := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      have h1 := norm_sub_norm_le z w
      have h2 := norm_sub_norm_le w z
      rw [norm_sub_rev] at h1
      have := Real.exp_pos s
      show Real.exp a < ‖w‖ ∧ ‖w‖ < Real.exp b
      exact ⟨by linarith, by linarith⟩
    have hEb : localEnergy J u (ball z (Real.exp s / 2)) ≤ ENNReal.ofReal δ :=
      (lintegral_mono_set hball).trans hE
    have hH : HolomorphicOn J u (ball z (Real.exp s / 2)) :=
      And.intro (hA.1.mono hball) (fun w hw => hA.2 w (hball hw))
    have hm := hmv u z _ hr2 hH
      (hEb.trans (ENNReal.ofReal_le_ofReal (hδ ▸ min_le_left _ _)))
    have htr : (localEnergy J u (ball z (Real.exp s / 2))).toReal ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ0.le hEb
    have h3 : energyDensity J u z ≤ Cm * δ / (Real.exp s / 2) ^ 2 :=
      hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr hCm.le) (sq_nonneg _))
    have h4 : Real.exp s ^ 2 * (Cm * δ / (Real.exp s / 2) ^ 2) = 4 * Cm * δ := by
      have := (Real.exp_pos s).ne'
      field_simp
      ring
    have h5 : cylDensity J u (s, t) = Real.exp s ^ 2 * energyDensity J u z := by
      rw [hz]
      rfl
    rw [h5, ← h4]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  choose idx hidx hint using hD.cover
  obtain ⟨p, hp⟩ : ∃ p : ℝ → X, ∀ s, p s = u (cexp (s, -π)) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : ℝ → ℝ, ∀ s, A s = area J u (idx (p s)) s := ⟨_, fun _ => rfl⟩
  have hloop : ∀ s ∈ I, ∀ i ∈ pts, p s ∈ K i → s ∈ goodSet (E := E) u a b i ∧
      ∀ t, dist (loopFam (E := E) u i (s, t)) (loopFam (E := E) u i (s, -π)) < ρ' / 2 := by
    intro s hs i hi hK
    rw [hp] at hK
    have h1 := small_loop hD hA hi (hIab s hs) hK (hη s hs) hsmall
    exact ⟨⟨hIab s hs, fun t => (h1 t).1⟩, fun t => (h1 t).2⟩
  have hKidx : ∀ s, p s ∈ K (idx (p s)) := fun s => interior_subset (hint _)
  have hbound : ∀ s ∈ I, |A s| ≤ κ * flux J u s := by
    intro s hs
    obtain ⟨hg, hsm⟩ := hloop s hs _ (hidx _) (hKidx s)
    have hK := hKidx s
    rw [hp s] at hK hg hsm
    rw [hκ, hAd, hp s]
    exact area_bound hD hA (hidx _) hg hK hsm
  have hder : ∀ s0 ∈ I, HasDerivAt A (flux J u s0) s0 := by
    intro s0 hs0
    obtain ⟨i, hi⟩ : ∃ i : X, i = idx (p s0) := ⟨_, rfl⟩
    have hipts : i ∈ pts := by
      rw [hi]
      exact hidx _
    have hpc : ContinuousOn p I := by
      intro s hs
      have e : p = (fun q : ℝ × ℝ => u (cexp q)) ∘ fun s : ℝ => (s, -π) := funext hp
      rw [e]
      exact ((continuousAt_cyl hA (p := (s, -π)) (hIab s hs)).comp
        (f := fun s : ℝ => (s, -π))
        (continuous_id.prod_mk continuous_const).continuousAt).continuousWithinAt
    obtain ⟨J0, hJ0⟩ : ∃ J0 : Set ℝ, J0 = I ∩ p ⁻¹' interior (K i) := ⟨_, rfl⟩
    have hJ0o : IsOpen J0 := by
      rw [hJ0]
      exact hpc.isOpen_inter_preimage hIo isOpen_interior
    have hs00 : s0 ∈ J0 := by
      rw [hJ0]
      exact ⟨hs0, by rw [mem_preimage, hi]; exact hint _⟩
    have hJ0m : ∀ s ∈ J0, s ∈ I ∧ p s ∈ K i := fun s hs => by
      rw [hJ0] at hs
      exact ⟨hs.1, interior_subset hs.2⟩
    have hK0 : u (cexp (s0, -π)) ∈ K i := by
      rw [← hp]
      exact (hJ0m s0 hs00).2
    have h1 := hasDerivAt_area hD hA hipts hJ0o
      (fun s hs => (hloop s (hJ0m s hs).1 i hipts (hJ0m s hs).2).1)
      (fun s hs => (hloop s (hJ0m s hs).1 i hipts (hJ0m s hs).2).2) hs00 hK0
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hJ0o.mem_nhds hs00] with s hs
    obtain ⟨hsI, hsK⟩ := hJ0m s hs
    obtain ⟨hg, hsm⟩ := hloop s hsI i hipts hsK
    obtain ⟨hg', -⟩ := hloop s hsI _ (hidx _) (hKidx s)
    have hK' := hKidx s
    rw [hp s] at hsK hK' hg'
    rw [hAd, hp s]
    exact (area_eq hD hA hipts (hidx _) hg hg' hsK hK' hsm).symm
  have hTI : ∀ x ∈ Icc (1 : ℝ) T, a + x ∈ I ∧ b - x ∈ I := by
    intro x hx
    have h1 := hx.1
    have h2 := hx.2
    exact ⟨hIm _ (by linarith) (by linarith), hIm _ (by linarith) (by linarith)⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun x => A (b - x) - A (a + x) := ⟨_, rfl⟩
  have hHx : ∀ x, H x = A (b - x) - A (a + x) := fun x => by rw [hH]
  have hHd : ∀ x ∈ Icc (1 : ℝ) T,
      HasDerivAt H (-(flux J u (b - x)) - flux J u (a + x)) x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hTI x hx
    have d1 : HasDerivAt (fun y => A (b - y)) (flux J u (b - x) * -1) x :=
      (hder _ h2).comp x ((hasDerivAt_id x).const_sub b)
    have d2 : HasDerivAt (fun y => A (a + y)) (flux J u (a + x) * 1) x :=
      (hder _ h1).comp x ((hasDerivAt_id x).const_add a)
    rw [hH]
    exact (d1.sub d2).congr_deriv (by ring)
  have hHb : ∀ x ∈ Icc (1 : ℝ) T, H x ≤ κ * (flux J u (b - x) + flux J u (a + x)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hTI x hx
    have b1 := (abs_le.1 (hbound _ h2)).2
    have b2 := (abs_le.1 (hbound _ h1)).1
    rw [hHx, mul_add]
    linarith
  have hanti : AntitoneOn (fun x => H x * Real.exp (x / κ)) (Icc 1 T) := by
    have hd : ∀ x ∈ Icc (1 : ℝ) T, HasDerivAt (fun x => H x * Real.exp (x / κ))
        ((-(flux J u (b - x)) - flux J u (a + x)) * Real.exp (x / κ) +
          H x * (Real.exp (x / κ) * (1 / κ))) x :=
      fun x hx => (hHd x hx).mul ((hasDerivAt_id x).div_const κ).exp
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hd x (interior_subset hx)).deriv]
    have h1 := hHb x (interior_subset hx)
    have h2 : H x * (1 / κ) ≤ flux J u (b - x) + flux J u (a + x) := by
      rw [mul_one_div, div_le_iff₀ hκ0, mul_comm (flux J u (b - x) + flux J u (a + x))]
      exact h1
    have h3 : (-(flux J u (b - x)) - flux J u (a + x) + H x * (1 / κ)) * Real.exp (x / κ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    refine le_of_eq_of_le ?_ h3
    ring
  have h1T : (1 : ℝ) ∈ Icc (1 : ℝ) T := ⟨le_rfl, hT1.le⟩
  have hTT : T ∈ Icc (1 : ℝ) T := ⟨hT1.le, le_rfl⟩
  have hT' : H T * Real.exp (T / κ) ≤ H 1 * Real.exp (1 / κ) := hanti h1T hTT hT1.le
  have henergy : ∀ x ∈ Icc (1 : ℝ) T,
      localEnergy J u (annulus (Real.exp (a + x)) (Real.exp (b - x))) = ENNReal.ofReal (H x) := by
    intro x hx
    have h1 := hx.1
    have h2 := hx.2
    have hab : a + x ≤ b - x := by linarith
    obtain ⟨he, hi⟩ := energy_annulus hA (a' := a + x) (b' := b - x) (by linarith)
      (by linarith) hab
    rw [he, hHx]
    refine congrArg ENNReal.ofReal ?_
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_) hi
    rw [uIcc_of_le hab] at hs
    exact hder s (hIm s (by linarith [hs.1]) (by linarith [hs.2]))
  rw [henergy T hTT]
  have hfinal : H T ≤ Real.exp (1 / κ) * Real.exp (-(1 / κ * T)) * H 1 := by
    have h1 : H T = H T * Real.exp (T / κ) * Real.exp (-(T / κ)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    refine h1.le.trans ((mul_le_mul_of_nonneg_right hT' (Real.exp_pos _).le).trans_eq ?_)
    rw [one_div_mul_eq_div]
    ring
  refine (ENNReal.ofReal_le_ofReal hfinal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left' ?_ _
  rw [← henergy 1 h1T]
  exact lintegral_mono_set (annulus_mono (Real.exp_le_exp.2 (by linarith))
    (Real.exp_le_exp.2 (by linarith)))

end Basic

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

end
