import ImplicitAtlas.Specs.Full.GW.SmoothOrientChartStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT.BanachIFT

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_IFT

Reduces a `BanachSlice x m` to a finite-dimensional `C¹` `SliceChartData x m`
via the Banach implicit function theorem (`banach_ift`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT.Main

private lemma mfderiv_comp_lift_zero
    {E₁ E₂ M_T V : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup M_T] [NormedSpace ℝ M_T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T X : Type} [TopologicalSpace T] [ChartedSpace M_T T]
    [TopologicalSpace X] [ChartedSpace V X]
    {γ : E₁ → E₂} (hγ0 : γ 0 = 0) (hγ : HasFDerivAt γ (fderiv ℝ γ 0) 0)
    {G : E₂ × T → X} {p : T}
    (hG : MDifferentiableAt (𝓘(ℝ, E₂).prod 𝓘(ℝ, M_T)) 𝓘(ℝ, V) G (0, p))
    (δ : E₁) :
    mfderiv (𝓘(ℝ, E₁).prod 𝓘(ℝ, M_T)) 𝓘(ℝ, V) (fun q : E₁ × T => G (γ q.1, q.2)) (0, p)
      ((δ, 0) : E₁ × M_T) =
    mfderiv (𝓘(ℝ, E₂).prod 𝓘(ℝ, M_T)) 𝓘(ℝ, V) G (0, p)
      ((fderiv ℝ γ 0 δ, 0) : E₂ × M_T) := by
  have hG0 : HasMFDerivAt (𝓘(ℝ, E₂).prod 𝓘(ℝ, M_T)) 𝓘(ℝ, V) G (γ 0, p)
      (mfderiv (𝓘(ℝ, E₂).prod 𝓘(ℝ, M_T)) 𝓘(ℝ, V) G (0, p)) := by
    rw [hγ0]
    exact hG.hasMFDerivAt
  have h1 : HasMFDerivAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, M_T)) 𝓘(ℝ, E₂)
      (fun q : E₁ × T => γ q.1) (0, p)
      ((fderiv ℝ γ 0).comp (ContinuousLinearMap.fst ℝ E₁ M_T)) :=
    hγ.hasMFDerivAt.comp (0, p)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, M_T)) (x := (0, p)))
  have h2 : HasMFDerivAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, M_T)) 𝓘(ℝ, M_T)
      (fun q : E₁ × T => q.2) (0, p)
      (ContinuousLinearMap.snd ℝ E₁ M_T) :=
    hasMFDerivAt_snd (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, M_T)) (x := (0, p))
  have hlift : HasMFDerivAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, M_T)) (𝓘(ℝ, E₂).prod 𝓘(ℝ, M_T))
      (fun q : E₁ × T => (γ q.1, q.2)) (0, p)
      (((fderiv ℝ γ 0).comp (ContinuousLinearMap.fst ℝ E₁ M_T)).prod
        (ContinuousLinearMap.snd ℝ E₁ M_T)) :=
    ⟨h1.1.prod h2.1, h1.2.prod h2.2⟩
  have hcomp := (hG0.comp (0, p) hlift).mfderiv
  exact congrArg (fun L => L ((δ, 0) : E₁ × M_T)) hcomp

/-- Main theorem for `XT3_GW_REG_SMOOTH_ORIENT_CHART_IFT`:
every `BanachSlice x m` induces a finite-dimensional `C¹` `SliceChartData x m`. -/
theorem proved : BanachSliceToChart := by
  intro g n V _ _ X _ _ W atlas J β ι _ α _ x m S
  obtain ⟨D⟩ := banach_ift S.isOpen_B S.zero_mem_B S.F_zero S.contDiffOn_F
    S.surj_fderiv S.finDim_ker S.finrank_ker
  -- Convert `ContDiffOn ℝ 1 D.γ D.O` to `ContMDiffOn` and `HasFDerivAt`.
  have hγ_md : ContMDiffOn 𝓘(ℝ, SmoothOrient.Par m) 𝓘(ℝ, S.E) 1 D.γ D.O :=
    D.contDiffOn_γ.contMDiffOn
  have hγ_cont : ContinuousOn D.γ D.O := D.contDiffOn_γ.continuousOn
  have hγ_diff0 : DifferentiableAt ℝ D.γ 0 :=
    (D.contDiffOn_γ.contDiffAt (D.isOpen_O.mem_nhds D.zero_mem_O)).differentiableAt le_rfl
  have hγ_fderiv0 : HasFDerivAt D.γ (fderiv ℝ D.γ 0) 0 := hγ_diff0.hasFDerivAt
  -- Helper: pull back a `BanachExtends` witness along `q ↦ (D.γ q.1, q.2)`.
  have hpull_ext : ∀ (N_E : Set (S.E × S.P.T)) (G_E : S.E × S.P.T → X),
      BanachExtends (V := V) S.P S.B S.b S.U G_E N_E →
      ∃ N : Set (SmoothOrient.Par m × S.P.T),
        (∀ q : SmoothOrient.Par m × S.P.T, q ∈ N ↔ q.1 ∈ D.O ∧ (D.γ q.1, q.2) ∈ N_E) ∧
        Extends (V := V) S.P D.O (fun v => S.b (D.γ v)) (fun q => S.U (D.γ q.1, q.2))
          (fun q => G_E (D.γ q.1, q.2)) N := by
    intro N_E G_E ⟨hNE_open, hGE_cd, hGE_eq⟩
    let lift : SmoothOrient.Par m × S.P.T → S.E × S.P.T := fun q => (D.γ q.1, q.2)
    let N : Set (SmoothOrient.Par m × S.P.T) :=
      (D.O ×ˢ Set.univ) ∩ lift ⁻¹' N_E
    have hlift_cont : ContinuousOn lift (D.O ×ˢ Set.univ) :=
      (hγ_cont.comp continuousOn_fst (fun q hq => hq.1)).prod continuousOn_snd
    have hN_open : IsOpen N :=
      hlift_cont.isOpen_inter_preimage (D.isOpen_O.prod isOpen_univ) hNE_open
    have hlift_cd : ContMDiffOn
        (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + S.ℓ)))
        (𝓘(ℝ, S.E).prod 𝓘(ℝ, TotalModel g (n + S.ℓ))) 1 lift N := by
      have h1 : ContMDiffOn
          (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + S.ℓ)))
          𝓘(ℝ, S.E) 1 (fun q : SmoothOrient.Par m × S.P.T => D.γ q.1) N :=
        hγ_md.comp contMDiffOn_fst (fun q hq => hq.1.1)
      have h2 : ContMDiffOn
          (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + S.ℓ)))
          𝓘(ℝ, TotalModel g (n + S.ℓ)) 1 (fun q : SmoothOrient.Par m × S.P.T => q.2) N :=
        contMDiffOn_snd
      exact h1.prod_mk h2
    have hG_cd : ContMDiffOn
        (𝓘(ℝ, SmoothOrient.Par m).prod 𝓘(ℝ, TotalModel g (n + S.ℓ)))
        𝓘(ℝ, V) 1 (fun q => G_E (D.γ q.1, q.2)) N :=
      hGE_cd.comp hlift_cd (fun q hq => hq.2)
    refine ⟨N, fun q => by simp [N, lift], hN_open, hG_cd, ?_⟩
    intro q hq hqO hproj
    exact hGE_eq (D.γ q.1, q.2) hq.2 (D.γ_mem q.1 hqO) hproj
  -- Assemble `SliceChartData x m`.
  refine ⟨{
    O := D.O
    isOpen_O := D.isOpen_O
    zero_mem_O := D.zero_mem_O
    ψ := fun v => S.readout (D.γ v)
    ψ_zero := by dsimp only; rw [D.γ_zero, S.readout_zero]
    continuousOn_ψ := S.continuousOn_readout.comp hγ_cont
      (fun v hv => ⟨D.γ_mem v hv, D.F_γ v hv⟩)
    injOn_ψ := fun v₁ hv₁ v₂ hv₂ h =>
      D.injOn_γ hv₁ hv₂ (S.injOn_readout ⟨D.γ_mem v₁ hv₁, D.F_γ v₁ hv₁⟩
        ⟨D.γ_mem v₂ hv₂, D.F_γ v₂ hv₂⟩ h)
    ℓ := S.ℓ
    P := S.P
    Div := S.Div
    hol_P := S.hol_P
    b := fun v => S.b (D.γ v)
    κ := fun v => S.κ (D.γ v)
    U := fun q => S.U (D.γ q.1, q.2)
    contMDiffOn_b := S.contMDiffOn_b.comp hγ_md (fun v hv => D.γ_mem v hv)
    contDiffOn_κ := fun φ => (S.contDiffOn_κ φ).comp D.contDiffOn_γ (fun v hv => D.γ_mem v hv)
    rep_on := fun v hv => S.rep_of_zero (D.γ v) (D.γ_mem v hv) (D.F_γ v hv)
    smooth_zero := by dsimp only; rw [D.γ_zero]; exact S.smooth_zero
    mark_zero := fun j => by dsimp only; rw [D.γ_zero]; exact S.mark_zero j
    extends_on := fun v hv p hp => by
      obtain ⟨N_E, G_E, hvp, hext_E⟩ := S.extends_on (D.γ v) (D.γ_mem v hv) p hp
      obtain ⟨N, hN_iff, hext⟩ := hpull_ext N_E G_E hext_E
      exact ⟨N, fun q => G_E (D.γ q.1, q.2), (hN_iff (v, p)).mpr ⟨hv, hvp⟩, hext⟩
    deriv_inj_zero := by
      intro δ hb_zero hκ_zero hG_zero
      let δ_E : S.E := fderiv ℝ D.γ 0 δ
      have hδ_E : δ_E = 0 := by
        apply S.deriv_inj_zero δ_E
        · exact D.deriv_ker δ
        · have hb_md : MDifferentiableAt 𝓘(ℝ, S.E) 𝓘(ℝ, BaseModel g (n + S.ℓ)) S.b 0 :=
            (S.contMDiffOn_b.mdifferentiableOn (by simp)).mdifferentiableAt
              (S.isOpen_B.mem_nhds S.zero_mem_B)
          have hb0 : HasMFDerivAt 𝓘(ℝ, S.E) 𝓘(ℝ, BaseModel g (n + S.ℓ)) S.b (D.γ 0)
              (mfderiv 𝓘(ℝ, S.E) 𝓘(ℝ, BaseModel g (n + S.ℓ)) S.b 0) := by
            rw [D.γ_zero]
            exact hb_md.hasMFDerivAt
          have hcomp := (hb0.comp 0 hγ_fderiv0.hasMFDerivAt).mfderiv
          have heval := congrArg (fun L => L δ) hcomp
          exact (heval.symm.trans hb_zero)
        · intro φ
          have hκ_diff : DifferentiableAt ℝ (fun w => φ (S.κ w)) 0 :=
            ((S.contDiffOn_κ φ).contDiffAt (S.isOpen_B.mem_nhds S.zero_mem_B)).differentiableAt le_rfl
          have hκ0 : HasFDerivAt (fun w => φ (S.κ w))
              (fderiv ℝ (fun w => φ (S.κ w)) 0) (D.γ 0) := by
            rw [D.γ_zero]
            exact hκ_diff.hasFDerivAt
          have hcomp := (hκ0.comp 0 hγ_fderiv0).fderiv
          have heval := congrArg (fun L => L δ) hcomp
          exact (heval.symm.trans (hκ_zero φ))
        · intro p hp N_E G_E h0p hext_E
          obtain ⟨N, hN_iff, hext⟩ := hpull_ext N_E G_E hext_E
          have h0p_N : (0, p) ∈ N := (hN_iff (0, p)).mpr ⟨D.zero_mem_O, by simpa [D.γ_zero] using h0p⟩
          have hp0 : S.P.F.proj p = S.b (D.γ 0) := by rw [D.γ_zero]; exact hp
          have hzero := hG_zero p hp0 N (fun q => G_E (D.γ q.1, q.2)) h0p_N hext
          have hGE_md : MDifferentiableAt
              (𝓘(ℝ, S.E).prod 𝓘(ℝ, TotalModel g (n + S.ℓ))) 𝓘(ℝ, V) G_E (0, p) :=
            (hext_E.2.1.mdifferentiableOn (by simp)).mdifferentiableAt
              (hext_E.1.mem_nhds h0p)
          have heval := mfderiv_comp_lift_zero D.γ_zero hγ_fderiv0 hGE_md δ
          exact heval.symm.trans hzero
      exact D.deriv_inj (hδ_E.trans (map_zero (fderiv ℝ D.γ 0)).symm)
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT.Main
