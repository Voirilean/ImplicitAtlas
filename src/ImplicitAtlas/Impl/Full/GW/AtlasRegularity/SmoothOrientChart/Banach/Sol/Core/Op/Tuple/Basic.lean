import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreOpStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.LocalProj

/-!
# Basic Center Identities and Smooth-Fibre Base Neighborhoods

Provides center identities for `geom.b`, `geom.κ`, `geom.U`, the open smooth-fibre base
neighborhood `B_sm ∋ setup.S.s`, and local injectivity of `triv.b₀` near `0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 2000000

section CenterAndBase

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

lemma b_zero (geom : SmoothBanachOpGeom setup triv) :
    geom.b 0 = setup.S.s := by
  rw [geom.b_def 0]
  exact triv.b₀_zero

lemma κ_zero (geom : SmoothBanachOpGeom setup triv) :
    geom.κ 0 = setup.a.val.param := by
  rw [geom.κ_def 0]
  simp only [Prod.snd_zero, add_zero, LinearEquiv.apply_symm_apply]

lemma U_zero (geom : SmoothBanachOpGeom setup triv) (z : setup.S.P.F.fibre setup.S.s) :
    geom.U (0, z.val) = setup.S.center.map z := by
  rw [geom.U_def 0 z.val]
  have hv := congrFun (vary_zero setup.ch.toCoordinates)
    (setup.a.val.domain.curve.ν (triv.π_N z.val))
  change vary setup.ch.toCoordinates 0 (setup.a.val.domain.curve.ν (triv.π_N z.val)) = _
  rw [hv]
  let c : setup.a.val.domain.curve.C :=
    setup.S.iso.hom.symm ((setup.S.P.realise setup.S.s).symm z)
  have hz : z = setup.S.P.realise setup.S.s (setup.S.iso.hom c) := by
    simp [c]
  have hπ : setup.a.val.domain.curve.ν (triv.π_N z.val) = c := by
    rw [hz]
    exact triv.π_N_central c
  rw [hπ]
  rfl

/-- On a smooth curve `a.val.domain.curve` (`nodes = ∅`), `ν : N → C` is injective. -/
lemma ν_injective_of_no_nodes (setup : SmoothSliceSetup x) :
    Function.Injective setup.a.val.domain.curve.ν := by
  intro z₁ z₂ h
  by_contra hne
  have hmem : setup.a.val.domain.curve.ν z₁ ∈ setup.a.val.domain.curve.nodes :=
    ⟨z₁, z₂, hne, rfl, h.symm⟩
  rw [setup.a_smooth] at hmem
  exact hmem

/-- Every fibre over an open neighborhood `B_sm ∋ setup.S.s` lies entirely in `smoothLocus`. -/
theorem exists_open_smooth_base (setup : SmoothSliceSetup x) :
    ∃ B_sm : Set setup.S.P.B, IsOpen B_sm ∧ setup.S.s ∈ B_sm ∧
      ∀ b ∈ B_sm, ∀ q : setup.S.P.F.fibre b,
        q.val ∈ setup.S.P.F.smoothLocus
          𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) := by
  haveI : T2Space setup.S.P.B := setup.S.P.geom.base_hausdorff
  haveI : LocallyCompactSpace setup.S.P.B :=
    ChartedSpace.locallyCompactSpace (BaseModel g (n + setup.S.stab.ℓ)) setup.S.P.B
  have hclosed : IsClosed (setup.S.P.F.proj ''
      (setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))ᶜ) := by
    have hproper : IsProperMap setup.S.P.F.proj :=
      isProperMap_iff_isCompact_preimage.mpr
        ⟨setup.S.P.F.proj_continuous, fun K hK => setup.S.P.proper K hK⟩
    exact hproper.isClosedMap _ setup.S.P.geom.open_smooth.isClosed_compl
  refine ⟨(setup.S.P.F.proj '' (setup.S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))ᶜ)ᶜ,
    hclosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨q, hq_ns, hq_proj⟩
    exact hq_ns (central_fibre_smooth setup hq_proj)
  · intro b hb q
    by_contra hns
    exact hb ⟨q.val, hns, q.property⟩

/-- `triv.b₀` is injective on an open neighborhood `Ω_inj ⊆ triv.Ω_B` of `0`. -/
theorem exists_open_b₀_inj (triv : SmoothFibreTriv setup) :
    ∃ Ω_inj : Set (BaseModel g (n + setup.S.stab.ℓ)),
      IsOpen Ω_inj ∧ (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ Ω_inj ∧
      Ω_inj ⊆ triv.Ω_B ∧ Set.InjOn triv.b₀ Ω_inj := by
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.B :=
    isManifold_real_of_complex
  let φB := extChartAt 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) setup.S.s
  let f : BaseModel g (n + setup.S.stab.ℓ) → BaseModel g (n + setup.S.stab.ℓ) :=
    writtenInExtChartAt 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 0 triv.b₀
  have hcont_at : ContMDiffAt 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 1 triv.b₀ 0 :=
    triv.contMDiffOn_b₀.contMDiffAt (triv.isOpen_Ω_B.mem_nhds triv.zero_mem_Ω_B)
  have hf_c1 : ContDiffAt ℝ 1 f 0 := by
    have h := (contMDiffAt_iff.mp hcont_at).2
    simpa [f, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, extChartAt_self_apply] using h
  have hmd : MDifferentiableAt 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) triv.b₀ 0 :=
    hcont_at.mdifferentiableAt (by simp)
  have hmf : mfderiv 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) triv.b₀ 0 = fderiv ℝ f 0 := by
    rw [mfderiv, if_pos hmd]
    simp [f, modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_self_apply]
  have hinj : Function.Injective (fderiv ℝ f 0).toLinearMap := by
    rw [← hmf]; exact triv.mfderiv_b₀_inj
  have hbij : Function.Bijective (fderiv ℝ f 0).toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f 0).toLinearMap)).mp hinj⟩
  let e : BaseModel g (n + setup.S.stab.ℓ) ≃L[ℝ] BaseModel g (n + setup.S.stab.ℓ) :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt f (e : BaseModel g (n + setup.S.stab.ℓ) →L[ℝ] _) 0 :=
    hf_c1.hasStrictFDerivAt (by simp)
  let hloc := hstrict.toPartialHomeomorph f
  let U : Set (BaseModel g (n + setup.S.stab.ℓ)) :=
    triv.Ω_B ∩ hloc.source ∩ triv.b₀ ⁻¹' φB.source
  have hU_open : IsOpen U := by
    have h1 : IsOpen (triv.Ω_B ∩ triv.b₀ ⁻¹' φB.source) :=
      triv.contMDiffOn_b₀.continuousOn.isOpen_inter_preimage triv.isOpen_Ω_B
        (isOpen_extChartAt_source setup.S.s)
    have h2 : U = (triv.Ω_B ∩ triv.b₀ ⁻¹' φB.source) ∩ hloc.source := by
      ext t; simp [U]; tauto
    rw [h2]; exact h1.inter hloc.open_source
  have h0_U : (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ U := by
    refine ⟨⟨triv.zero_mem_Ω_B, hstrict.mem_toPartialHomeomorph_source⟩, ?_⟩
    show triv.b₀ 0 ∈ φB.source
    rw [triv.b₀_zero]
    exact mem_extChartAt_source setup.S.s
  refine ⟨U, hU_open, h0_U, fun _ ht => ht.1.1, ?_⟩
  intro t₁ ht₁ t₂ ht₂ heq
  apply hloc.injOn ht₁.1.2 ht₂.1.2
  change f t₁ = f t₂
  simp only [f, writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, triv.b₀_zero]
  rw [heq]

end CenterAndBase

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
