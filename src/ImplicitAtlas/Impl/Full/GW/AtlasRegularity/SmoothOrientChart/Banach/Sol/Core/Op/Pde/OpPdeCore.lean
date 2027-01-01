import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.ChartSmoothness

/-!
# Core Assembly of the Local `C¹` PDE Operator (`OpPdeData`)

Packages `PullbackDiffeo`, `PulledComplex`, `MovingPts`, `RawOperator`, `ChartFormula`, and
`ChartSmoothness` into `OpPdeData setup triv geom`, supplying every field of `SmoothBanachOpPde`
from `triv.smooth_π_N`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

section OpPdeCore

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} (setup : SmoothSliceSetup x)
  (triv : SmoothFibreTriv setup)
  (geom : SmoothBanachOpGeom setup triv)

/-- Standalone mirror of the updated `SmoothBanachOpPde` structure, parameterized by `hπ_smooth`. -/
structure OpPdeData where
  B_pde : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
  isOpen_B_pde : IsOpen B_pde
  zero_mem_B_pde : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_pde
  B_pde_sub : B_pde ⊆ geom.B_geom
  N_pts : Set (Fin (∑ i, (α i).r) → setup.S.P.T)
  isOpen_N_pts : IsOpen N_pts
  center_mem_N_pts : (fun i => (setup.S.center.pts i).1) ∈ N_pts
  F_pde : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) → setup.M.Y
  F_pde_zero : F_pde 0 = 0
  contDiffOn_F_pde : ContDiffOn ℝ 1 F_pde B_pde
  F_pde_vert : ∀ (u : setup.M.U) (e : setup.M.E),
    fderiv ℝ F_pde 0 (0, u, e) = fderiv ℝ setup.ch.F setup.ch.center (u, e)
  F_pde_eq_zero_iff : ∀ w ∈ B_pde, ∀ (t : AN.GWTuple setup.S.input),
    t.base = geom.b w →
    setup.S.coeff t.param = geom.κ w →
    (∀ z, t.map z = geom.U (w, z.val)) →
    (fun i => (t.pts i).1) ∈ N_pts →
    ∀ (hx : ∀ i, (t.pts i).1 ∈ setup.S.input.family.smoothLocus
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))),
    (∀ i, t.map (t.pts i) ∈ (setup.S.input.Dpt i).interior) →
    (∀ i, ∃ z, (setup.S.input.geometry.norm t.base).ν z = t.pts i ∧
      AN.IsTransverseAt 𝓘(ℝ, ℂ)
        (fun q => t.map ((setup.S.input.geometry.norm t.base).ν q)) z (setup.S.input.Dpt i)) →
    (F_pde w = 0 ↔ t.Equation setup.S.input hx)

private lemma model_η_injective : Function.Injective setup.M.η := by
  intro y₁ y₂ he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [setup.M.tnorm, map_sub, he, sub_self]
  simpa only [map_zero, norm_zero] using (setup.M.tnorm 0).symm

/-- Construct `OpPdeData setup triv geom` from `hπ_smooth`. -/
theorem buildOpPdeData
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T) :
    Nonempty (OpPdeData setup triv geom) := by
  obtain ⟨fd⟩ := buildFibreDiffeo setup triv hπ_smooth
  obtain ⟨mp⟩ := buildMovingPtsData fd
  obtain ⟨V_B_bij, hVBbij_open, _, _, hbij_A⟩ := exists_open_proj01_bijective fd hπ_smooth
  obtain ⟨B_sm, F_pde, hBsm_open, h0_Bsm, hBsm_mem, hF_cd, hF_eq⟩ :=
    exists_contDiffOn_F_pde fd mp hπ_smooth
  let Ω_bij : Set (BaseModel g (n + setup.S.stab.ℓ)) := triv.Ω_B ∩ triv.b₀ ⁻¹' V_B_bij
  have hΩbij_open : IsOpen Ω_bij :=
    triv.contMDiffOn_b₀.continuousOn.isOpen_inter_preimage triv.isOpen_Ω_B hVBbij_open
  have h0_Ωbij : (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ Ω_bij :=
    ⟨triv.zero_mem_Ω_B, by rwa [mem_preimage, triv.b₀_zero]⟩
  let B_pde : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) :=
    B_sm ∩ geom.B_geom ∩ (Ω_bij ×ˢ Set.univ ×ˢ Set.univ)
  have hBpde_open : IsOpen B_pde :=
    (hBsm_open.inter geom.isOpen_B_geom).inter
      (hΩbij_open.prod (isOpen_univ.prod isOpen_univ))
  have h0_Bpde : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_pde :=
    ⟨⟨h0_Bsm, geom.zero_mem_B_geom⟩, ⟨h0_Ωbij, mem_univ _, mem_univ _⟩⟩
  -- Central equality `F_pde (0, u, e) = setup.ch.F (u, e₀ + e)` for `(0, u, e) ∈ B_pde`.
  have hF_central : ∀ (u : setup.M.U) (e : setup.M.E), ((0, u, e) : _ × _ × _) ∈ B_pde →
      F_pde (0, u, e) = setup.ch.F (u, setup.M.coeff.symm setup.a.val.param + e) := by
    intro u e hmem
    have hsm := hmem.1.1
    have hu_pts : u ∈ mp.U_pts := (hBsm_mem _ hsm).2.2
    apply model_η_injective setup
    rw [hF_eq _ hsm, triv.b₀_zero, rawOp_central_eq_raw fd mp hπ_smooth hu_pts e]
    exact (setup.ch.equation (u, setup.M.coeff.symm setup.a.val.param + e) (mp.U_pts_sub hu_pts)).symm
  have hF_zero : F_pde 0 = 0 := by
    have h := hF_central 0 0 h0_Bpde
    rw [add_zero] at h
    exact h.trans setup.ch.zero
  have hF_vert : ∀ (u : setup.M.U) (e : setup.M.E),
      fderiv ℝ F_pde 0 (0, u, e) = fderiv ℝ setup.ch.F setup.ch.center (u, e) := by
    intro u e
    let ιV : setup.M.U × setup.M.E →L[ℝ]
        BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E :=
      ContinuousLinearMap.inr ℝ (BaseModel g (n + setup.S.stab.ℓ)) (setup.M.U × setup.M.E)
    let sh : setup.M.U × setup.M.E → setup.M.U × setup.M.E :=
      fun p => (p.1, setup.M.coeff.symm setup.a.val.param + p.2)
    have hF_diff : DifferentiableAt ℝ F_pde 0 :=
      (hF_cd.contDiffAt (hBsm_open.mem_nhds h0_Bsm)).differentiableAt le_rfl
    have hch_diff : DifferentiableAt ℝ setup.ch.F setup.ch.center :=
      (setup.ch.differentiable.contDiffAt
        ((setup.ch.toCoordinates.isOpen.prod isOpen_univ).mem_nhds
          ⟨setup.ch.toCoordinates.zero_mem, mem_univ _⟩)).differentiableAt le_rfl
    have hsh_has : HasFDerivAt sh (ContinuousLinearMap.id ℝ (setup.M.U × setup.M.E)) 0 := by
      have h1 : HasFDerivAt (fun p : setup.M.U × setup.M.E => p.1)
          (ContinuousLinearMap.fst ℝ setup.M.U setup.M.E) 0 := hasFDerivAt_fst
      have h2 : HasFDerivAt (fun p : setup.M.U × setup.M.E =>
          setup.M.coeff.symm setup.a.val.param + p.2)
          (ContinuousLinearMap.snd ℝ setup.M.U setup.M.E) 0 := by
        have hc : HasFDerivAt (fun _ : setup.M.U × setup.M.E => setup.M.coeff.symm setup.a.val.param)
            (0 : setup.M.U × setup.M.E →L[ℝ] setup.M.E) 0 := hasFDerivAt_const _ _
        have hs : HasFDerivAt (fun p : setup.M.U × setup.M.E => p.2)
            (ContinuousLinearMap.snd ℝ setup.M.U setup.M.E) 0 :=
          (ContinuousLinearMap.snd ℝ setup.M.U setup.M.E).hasFDerivAt
        simpa only [zero_add] using hc.add hs
      have hid : (ContinuousLinearMap.fst ℝ setup.M.U setup.M.E).prod
          (ContinuousLinearMap.snd ℝ setup.M.U setup.M.E) =
          ContinuousLinearMap.id ℝ (setup.M.U × setup.M.E) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [← hid]
      exact h1.prod h2
    have hcomp_ev : (F_pde ∘ ιV) =ᶠ[𝓝 (0 : setup.M.U × setup.M.E)] (setup.ch.F ∘ sh) := by
      filter_upwards [ιV.continuous.continuousAt.preimage_mem_nhds
        (hBpde_open.mem_nhds h0_Bpde)] with p hp
      exact hF_central p.1 p.2 hp
    have h1 : HasFDerivAt (F_pde ∘ ιV) ((fderiv ℝ F_pde 0).comp ιV) 0 := by
      have h0 : ιV 0 = 0 := map_zero ιV
      exact (h0 ▸ hF_diff.hasFDerivAt).comp 0 ιV.hasFDerivAt
    have h2 : HasFDerivAt (setup.ch.F ∘ sh) (fderiv ℝ setup.ch.F setup.ch.center) 0 := by
      have h0 : sh 0 = setup.ch.center := by simp [sh, Chart.center]
      have hcomp := (h0 ▸ hch_diff.hasFDerivAt).comp 0 hsh_has
      rwa [h0, ContinuousLinearMap.comp_id] at hcomp
    have heq := (h1.congr_of_eventuallyEq hcomp_ev.symm).unique h2
    exact congrArg (fun L => L (u, e)) heq
  refine ⟨{
    B_pde := B_pde
    isOpen_B_pde := hBpde_open
    zero_mem_B_pde := h0_Bpde
    B_pde_sub := fun _ hw => hw.1.2
    N_pts := mp.N_pts
    isOpen_N_pts := mp.isOpen_N_pts
    center_mem_N_pts := mp.center_mem_N_pts
    F_pde := F_pde
    F_pde_zero := hF_zero
    contDiffOn_F_pde := hF_cd.mono fun _ hw => hw.1.1
    F_pde_vert := hF_vert
    F_pde_eq_zero_iff := fun w hw t hbase hparam hmap hpts_N hx hint _ => by
      have hsm := hw.1.1
      have hmem := hBsm_mem w hsm
      have hbij := hbij_A (triv.b₀ w.1) hw.2.1.2
      have hη_zero : F_pde w = 0 ↔ rawOp fd mp (triv.b₀ w.1) w.2.1 w.2.2 = 0 := by
        constructor
        · intro h0; rw [← hF_eq w hsm, h0, map_zero]
        · intro h0; apply model_η_injective setup; rw [hF_eq w hsm, h0, map_zero]
      rw [hη_zero]
      exact rawOp_eq_zero_iff_equation fd mp hπ_smooth hmem.2.1 hbij hmem.2.2 w.2.2 t
        (hbase.trans (geom.b_def w)) (hparam.trans (geom.κ_def w))
        (fun z => (hmap z).trans (geom.U_def w z.val)) hpts_N hx hint
  }⟩

end OpPdeCore

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
end
