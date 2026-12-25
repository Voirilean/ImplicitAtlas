import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Local.Basic

/-! Pardon, arXiv:1309.2370, C.1.6 and C.4.1: an oriented smooth frame of the tangent bundle of a
symplectic target along the lifted interval `(-1, 2)` of a loop, glued from a local oriented
atlas. On each overlap the change of frame is frozen at one point by a smooth reparametrization. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff Topology

/-- Two smooth frames along the same curve differ by a smooth family of matrices. -/
theorem transition_smooth {T : FloerTarget} {n : ℕ} (β : ℝ → T.M)
    (E F : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (β s)) {J : Set ℝ} (hJ : IsOpen J)
    (hE : letI := T.σ.manifold
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin n → ℝ) => (⟨β z.1, E z.1 z.2⟩ : TangentBundle T.I T.M)) (J ×ˢ univ))
    (hF : letI := T.σ.manifold
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin n → ℝ) => (⟨β z.1, F z.1 z.2⟩ : TangentBundle T.I T.M)) (J ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => (E z.1).symm (F z.1 z.2)) (J ×ˢ univ) := by
  letI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  rintro ⟨s₀, v₀⟩ ⟨hs₀, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hmem : ∀ v : Fin n → ℝ, J ×ˢ (univ : Set (Fin n → ℝ)) ∈ 𝓝 (s₀, v) := fun v =>
    (hJ.prod isOpen_univ).mem_nhds ⟨hs₀, mem_univ _⟩
  have coords : ∀ G : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (β s),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin n → ℝ) => (⟨β z.1, G z.1 z.2⟩ : TangentBundle T.I T.M)) (J ×ˢ univ) →
      ∀ v, ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) =>
        (trivializationAt T.E (TangentSpace T.I) (β s₀)
          (⟨β z.1, G z.1 z.2⟩ : TangentBundle T.I T.M)).2) (s₀, v) := by
    intro G hG v
    have h := hG.contMDiffAt (hmem v)
    rw [Bundle.contMDiffAt_totalSpace] at h
    have h2 := h.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffAt
  have cont : ContinuousOn β J := by
    intro s hs
    have h := hE.contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds (show (s, (0 : Fin n → ℝ)) ∈ J ×ˢ univ from
        ⟨hs, mem_univ _⟩))
    rw [Bundle.contMDiffAt_totalSpace] at h
    have h1 : ContinuousAt (fun z : ℝ × (Fin n → ℝ) => β z.1) (s, 0) := h.1.continuousAt
    exact (h1.comp (f := fun t : ℝ => (t, (0 : Fin n → ℝ)))
      (continuousAt_id.prod continuousAt_const)).continuousWithinAt
  let e := trivializationAt T.E (TangentSpace T.I) (β s₀)
  have hJ' : IsOpen (J ∩ β ⁻¹' e.baseSet) := cont.isOpen_inter_preimage hJ e.open_baseSet
  have hs₀' : s₀ ∈ J ∩ β ⁻¹' e.baseSet :=
    ⟨hs₀, FiberBundle.mem_baseSet_trivializationAt T.E (TangentSpace T.I) (β s₀)⟩
  have clm : ∀ G : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (β s),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin n → ℝ) => (⟨β z.1, G z.1 z.2⟩ : TangentBundle T.I T.M)) (J ×ˢ univ) →
      ∃ Φ : ℝ → (Fin n → ℝ) →L[ℝ] T.E, ContDiffAt ℝ ∞ Φ s₀ ∧
        ∀ s (hs : s ∈ J ∩ β ⁻¹' e.baseSet),
          Φ s = ((G s).trans (e.continuousLinearEquivAt ℝ (β s) hs.2) :
            (Fin n → ℝ) →L[ℝ] T.E) := by
    intro G hG
    refine ⟨fun s => ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight
      (e (⟨β s, G s (Pi.single j 1)⟩ : TangentBundle T.I T.M)).2, ?_, ?_⟩
    · refine ContDiffAt.sum fun j _ => ?_
      have h0 : ContDiffAt ℝ ∞ (fun s : ℝ => (s, (Pi.single j 1 : Fin n → ℝ))) s₀ :=
        contDiffAt_id.prod contDiffAt_const
      have h1 : ContDiffAt ℝ ∞ ((fun z : ℝ × (Fin n → ℝ) =>
          (e (⟨β z.1, G z.1 z.2⟩ : TangentBundle T.I T.M)).2) ∘
            fun s : ℝ => (s, (Pi.single j 1 : Fin n → ℝ))) s₀ :=
        ContDiffAt.comp (f := fun s : ℝ => (s, (Pi.single j 1 : Fin n → ℝ))) s₀
          (coords G hG (Pi.single j 1)) h0
      exact ((ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) T.E
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)).contDiff.contDiffAt).comp
          s₀ h1
    · intro s hs
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : v = ∑ j, v j • (Pi.single j 1 : Fin n → ℝ) := by
        conv_lhs => rw [← Finset.univ_sum_single v]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      set L := (G s).trans (e.continuousLinearEquivAt ℝ (β s) hs.2) with hL
      have r : L v = ∑ j, v j • L (Pi.single j 1) := by
        conv_lhs => rw [hv]
        rw [map_sum]
        simp only [map_smul]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe]
      rw [r]
      rfl
  obtain ⟨ΦE, sE, eE⟩ := clm E hE
  obtain ⟨ΦF, sF, eF⟩ := clm F hF
  have inv : ContDiffAt ℝ ∞ (fun s => (ΦE s).inverse) s₀ := by
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞)
      ((E s₀).trans (e.continuousLinearEquivAt ℝ (β s₀) hs₀'.2))
    rw [← eE s₀ hs₀'] at h
    exact h.comp s₀ sE
  have main : ContDiffAt ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => (ΦE z.1).inverse (ΦF z.1 z.2))
      (s₀, v₀) :=
    (inv.comp (s₀, v₀) contDiffAt_fst).clm_apply
      ((sF.comp (s₀, v₀) contDiffAt_fst).clm_apply contDiffAt_snd)
  refine main.congr_of_eventuallyEq ?_
  filter_upwards [(hJ'.preimage continuous_fst).mem_nhds
    (show (s₀, v₀) ∈ Prod.fst ⁻¹' (J ∩ β ⁻¹' e.baseSet) from hs₀')] with z hz
  rw [eE z.1 hz, eF z.1 hz, ContinuousLinearMap.inverse_equiv]
  show (E z.1).symm (F z.1 z.2) = (E z.1).symm
    ((e.continuousLinearEquivAt ℝ (β z.1) hz.2).symm
      (e.continuousLinearEquivAt ℝ (β z.1) hz.2 (F z.1 z.2)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- A frame along the lifted loop which is smooth over the set `S`. -/
def SmoothFrame {T : FloerTarget} {γ : FloerTime → T.M} {n : ℕ}
    (F : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime))) (S : Set ℝ) : Prop :=
  letI := T.σ.manifold
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
    (fun z : ℝ × (Fin n → ℝ) => (⟨γ (z.1 : FloerTime), F z.1 z.2⟩ : TangentBundle T.I T.M))
    (S ×ˢ univ)

/-- A frame which is positive with respect to the atlas over the set `S`. -/
def PositiveFrame {T : FloerTarget} {γ : FloerTime → T.M} {n : ℕ}
    (A : OrientedLoopAtlas T γ n)
    (F : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime))) (S : Set ℝ) : Prop :=
  ∀ (j : A.ι) (s : ℝ), s ∈ S → (s : FloerTime) ∈ A.dom j →
    0 < LinearMap.det ((F s).trans (A.frame j (s : FloerTime)).symm).toLinearEquiv.toLinearMap

/-- Extend an oriented frame across one patch of the atlas. -/
theorem glue_frame {T : FloerTarget} {γ : FloerTime → T.M} {n : ℕ}
    (A : OrientedLoopAtlas T γ n) (i : A.ι)
    (F : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime))) {l b c d m η : ℝ}
    (hF : SmoothFrame F (Ioo l b)) (hP : PositiveFrame A F (Ioo l b))
    (hi : ∀ s ∈ Ioo c d, (s : FloerTime) ∈ A.dom i)
    (hlc : l < c) (hcm : c < m - η) (hη : 0 < η) (hmb : m + η < b) (hbd : b ≤ d) :
    ∃ G : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime)),
      SmoothFrame G (Ioo l d) ∧ PositiveFrame A G (Ioo l d) := by
  letI := T.σ.manifold
  obtain ⟨E, hE⟩ : ∃ E : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime)),
      E = fun s : ℝ => A.frame i (s : FloerTime) := ⟨_, rfl⟩
  have Esm : SmoothFrame E (Ioo c d) := by
    rw [hE]
    exact (A.smooth i).mono fun z hz => hi z.1 hz.1
  obtain ⟨C, hC⟩ : ∃ C : ℝ → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      C = fun s => (F s).trans (E s).symm := ⟨_, rfl⟩
  have Csm : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => C z.1 z.2) (Ioo c b ×ˢ univ) := by
    rw [hC]
    exact transition_smooth (fun s : ℝ => γ (s : FloerTime)) E F isOpen_Ioo
      (ContMDiffOn.mono Esm (prod_mono (Ioo_subset_Ioo_right hbd) subset_rfl))
      (ContMDiffOn.mono hF (prod_mono (Ioo_subset_Ioo_left hlc.le) subset_rfl))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun s =>
      m + (s - m) * (1 - Real.smoothTransition ((s - m + η) / (2 * η))) := ⟨_, rfl⟩
  have ρsm : ContDiff ℝ ∞ ρ := by
    rw [hρ]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _))))
  have ρid : ∀ s, s ≤ m - η → ρ s = s := by
    intro s hs
    have h0 : (s - m + η) / (2 * η) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [hρ]
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos h0]
    ring
  have ρmem : ∀ s ∈ Ioo c d, ρ s ∈ Ioo c b := by
    intro s hs
    by_cases h : s ≤ m - η
    · rw [ρid s h]
      exact ⟨hs.1, by linarith⟩
    have h' : m - η < s := not_le.mp h
    by_cases h2 : m + η ≤ s
    · have h1 : 1 ≤ (s - m + η) / (2 * η) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have e : ρ s = m := by
        rw [hρ]
        dsimp only
        rw [Real.smoothTransition.one_of_one_le h1]
        ring
      rw [e]
      exact ⟨by linarith, by linarith⟩
    have h3 : s < m + η := not_le.mp h2
    have t0 := Real.smoothTransition.nonneg ((s - m + η) / (2 * η))
    have t1 := Real.smoothTransition.le_one ((s - m + η) / (2 * η))
    have habs : |ρ s - m| < η := by
      have e : ρ s - m = (s - m) * (1 - Real.smoothTransition ((s - m + η) / (2 * η))) := by
        rw [hρ]
        ring
      rw [e, abs_mul]
      have a : |s - m| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
      have b' : |1 - Real.smoothTransition ((s - m + η) / (2 * η))| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |s - m| * |1 - Real.smoothTransition ((s - m + η) / (2 * η))|
          ≤ |s - m| * 1 := mul_le_mul_of_nonneg_left b' (abs_nonneg _)
        _ < η := by rw [mul_one]; exact a
    obtain ⟨p, q⟩ := abs_lt.mp habs
    exact ⟨by linarith, by linarith⟩
  obtain ⟨G, hG⟩ : ∃ G : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime)),
      G = fun s => if s ≤ m - η then F s else (C (ρ s)).trans (E s) := ⟨_, rfl⟩
  have Gleft : ∀ s, s ≤ m - η → G s = F s := fun s h => by
    rw [hG]
    exact if_pos h
  have Gright : ∀ s ∈ Ioo c d, G s = (C (ρ s)).trans (E s) := by
    intro s _
    by_cases h : s ≤ m - η
    · rw [Gleft s h, ρid s h, hC]
      refine ContinuousLinearEquiv.ext (funext fun v => ?_)
      exact ((E s).apply_symm_apply (F s v)).symm
    · rw [hG]
      exact if_neg h
  refine ⟨G, ?_, ?_⟩
  · rintro z ⟨hz, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : z.1 < m - η
    · have base := ContMDiffOn.contMDiffAt hF ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show z ∈ Ioo l b ×ˢ univ from ⟨⟨hz.1, by linarith⟩, mem_univ _⟩))
      refine base.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show z ∈ {w : ℝ × (Fin n → ℝ) | w.1 < m - η} from h)] with w hw
      rw [Gleft w.1 (le_of_lt hw)]
    · have hz' : z.1 ∈ Ioo c d := ⟨by linarith [not_lt.mp h], hz.2⟩
      have second : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin n → ℝ) => C (ρ w.1) w.2)
          (Ioo c d ×ˢ univ) :=
        Csm.comp ((ρsm.comp contDiff_fst).prod contDiff_snd).contDiffOn
          (fun w hw => ⟨ρmem w.1 hw.1, mem_univ _⟩)
      have secondM : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun w : ℝ × (Fin n → ℝ) => C (ρ w.1) w.2) (Ioo c d ×ˢ univ) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact second.contMDiffOn
      have inner := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin n → ℝ))
        (n := ∞)).contMDiffOn.prod_mk secondM
      have comp := ContMDiffOn.comp Esm inner (fun w hw => ⟨hw.1, mem_univ _⟩)
      have at_z := comp.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show z ∈ Ioo c d ×ˢ univ from ⟨hz', mem_univ _⟩))
      refine at_z.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show z ∈ Prod.fst ⁻¹' Ioo c d from hz')] with w hw
      rw [Gright w.1 hw]
      rfl
  · intro j s hs hj
    by_cases h : s ≤ m - η
    · rw [Gleft s h]
      exact hP j s ⟨hs.1, by linarith⟩ hj
    have hs' : s ∈ Ioo c d := ⟨by linarith [not_le.mp h], hs.2⟩
    have hρs := ρmem s hs'
    have a : 0 < LinearMap.det
        ((E s).trans (A.frame j (s : FloerTime)).symm).toLinearEquiv.toLinearMap := by
      rw [hE]
      exact A.positive i j _ (hi s hs') hj
    have b' : 0 < LinearMap.det (C (ρ s)).toLinearEquiv.toLinearMap := by
      rw [hC, hE]
      exact hP i (ρ s) ⟨lt_trans hlc hρs.1, hρs.2⟩ (hi _ ⟨hρs.1, lt_of_lt_of_le hρs.2 hbd⟩)
    rw [Gright s hs']
    have split : (((C (ρ s)).trans (E s)).trans
          (A.frame j (s : FloerTime)).symm).toLinearEquiv.toLinearMap =
        ((E s).trans (A.frame j (s : FloerTime)).symm).toLinearEquiv.toLinearMap ∘ₗ
          (C (ρ s)).toLinearEquiv.toLinearMap := rfl
    rw [split, LinearMap.det_comp]
    exact mul_pos a b'

theorem orientedIntervalFrame : ∀ (T : FloerTarget) (γ : FloerTime → T.M) (n : ℕ)
    (A : OrientedLoopAtlas T γ n), Nonempty (OrientedIntervalFrame A) := by
  intro T γ n A
  letI := T.σ.manifold
  have hopen : ∀ i, IsOpen {s : ℝ | (s : FloerTime) ∈ A.dom i} := fun i =>
    (A.isOpen_dom i).preimage continuous_quotient_mk'
  obtain ⟨δ, hδ, leb⟩ := lebesgue_number_lemma_of_metric (s := Icc (-1 : ℝ) 2) isCompact_Icc
    hopen (fun s _ => mem_iUnion.mpr (A.cover (s : FloerTime)))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 12 / δ < N := exists_nat_gt _
  have Npos : (0 : ℝ) < N := lt_trans (div_pos (by norm_num) hδ) hN
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 3 / N := ⟨_, rfl⟩
  have hpos : 0 < h := by
    rw [hh]
    exact div_pos (by norm_num) Npos
  have hsmall : h ≤ δ / 4 := by
    rw [hh, div_le_iff₀ Npos]
    have := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have htot : (N : ℝ) * h = 3 := by
    rw [hh]
    field_simp
  have near : ∀ (t s : ℝ), s ∈ Ioo (t - δ / 2) (t + δ / 2) → s ∈ Metric.ball t δ := by
    intro t s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have step : ∀ k : ℕ, k ≤ N →
      ∃ F : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime)),
        SmoothFrame F (Ioo (-1 - δ / 2) (-1 + k * h + δ / 2)) ∧
        PositiveFrame A F (Ioo (-1 - δ / 2) (-1 + k * h + δ / 2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨i, hi⟩ := leb (-1) ⟨le_rfl, by norm_num⟩
      have sub : ∀ s ∈ Ioo (-1 - δ / 2) (-1 + ((0 : ℕ) : ℝ) * h + δ / 2),
          (s : FloerTime) ∈ A.dom i := by
        intro s hs
        rw [Nat.cast_zero, zero_mul, add_zero] at hs
        exact hi (near (-1) s hs)
      refine ⟨fun s : ℝ => A.frame i (s : FloerTime), ?_, ?_⟩
      · exact (A.smooth i).mono fun z hz => sub z.1 hz.1
      · intro j s hs hj
        exact A.positive i j _ (sub s hs) hj
    | succ k ih =>
      intro hk
      obtain ⟨F, hF, hP⟩ := ih (by omega)
      have hk' : ((k : ℝ) + 1) * h ≤ 3 := by
        rw [← htot]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hpos.le
      have hk0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hpos.le
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -1 + ((k : ℝ) + 1) * h := ⟨_, rfl⟩
      have tk : -1 + (k : ℝ) * h = t - h := by
        rw [ht]
        ring
      obtain ⟨i, hi⟩ := leb t ⟨by rw [ht]; nlinarith, by rw [ht]; linarith⟩
      have target : -1 + ((k + 1 : ℕ) : ℝ) * h + δ / 2 = t + δ / 2 := by
        rw [ht]
        push_cast
        ring
      rw [target]
      have htl : -1 + h ≤ t := by
        rw [ht]
        nlinarith
      exact glue_frame A i F (c := t - δ / 2) (d := t + δ / 2) (m := t - h) (η := h / 2) hF hP
        (fun s hs => hi (near t s hs)) (by linarith) (by linarith) (by linarith)
        (by rw [tk]; linarith) (by rw [tk]; linarith)
  obtain ⟨F, hF, hP⟩ := step N le_rfl
  have sub : Ioo (-1 : ℝ) 2 ⊆ Ioo (-1 - δ / 2) (-1 + N * h + δ / 2) := by
    rw [htot]
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  exact ⟨⟨F, ContMDiffOn.mono hF (prod_mono sub subset_rfl),
    fun j s hs hj => hP j s (sub hs) hj⟩⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
