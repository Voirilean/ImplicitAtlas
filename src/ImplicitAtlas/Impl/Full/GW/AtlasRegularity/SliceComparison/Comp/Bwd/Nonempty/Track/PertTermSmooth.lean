import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.LocalTrivSmooth

/-!
# Smoothness of Chart-Level Perturbation Terms

Defines `pertTerm` and `rhsChart` and proves `pertTerm_contDiffOn` (`ContDiffOn ℝ ∞`)
using `IsSmoothVerticalForm` and `LocalFibreTriv.Φ_contMDiffOn_real`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical Real
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.LocalTrivSmooth

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PertTermSmooth

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Chart-level perturbation term for a single thickening datum `i` and fixed parameter `e ∈ (α i).E`,
as a function of `(β_b, w, dw, y) ∈ BaseModel × ℂ × ℂ × E`. -/
def pertTerm {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {p_i : (pd i).Q.T} (triv : LocalFibreTriv (pd i).Q (pd i).b₀ p_i)
    (c : PartialHomeomorph X E) (e : (α i).E)
    (q : BaseModel g (n + (α i).r) × ℂ × ℂ × E) : E :=
  let b := (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).symm q.1
  let pt := (pd i).u.symm (triv.Φ (b, q.2.1))
  let v_tot : TangentSpace 𝓘(ℝ, TotalModel g (n + (α i).r)) pt :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
      (fun z => (pd i).u.symm (triv.Φ (b, z))) q.2.1 q.2.2.1
  if h : pt ∈ (α i).family.regular ∧ v_tot ∈ (α i).family.vertical pt then
    (2 : ℝ) • chartJ J c q.2.2.2
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm q.2.2.2)
        ((α i).lam e ((α i).family.atRegular pt h.1) (c.symm q.2.2.2) ⟨v_tot, h.2⟩))
  else 0

lemma pertTerm_add {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {p_i : (pd i).Q.T} (triv : LocalFibreTriv (pd i).Q (pd i).b₀ p_i)
    (c : PartialHomeomorph X E) (e₁ e₂ : (α i).E) (q) :
    pertTerm pd i triv c (e₁ + e₂) q = pertTerm pd i triv c e₁ q + pertTerm pd i triv c e₂ q := by
  unfold pertTerm
  dsimp only
  split_ifs <;> simp [map_add, smul_add]

lemma pertTerm_smul {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {p_i : (pd i).Q.T} (triv : LocalFibreTriv (pd i).Q (pd i).b₀ p_i)
    (c : PartialHomeomorph X E) (s : ℝ) (e : (α i).E) (q) :
    pertTerm pd i triv c (s • e) q = s • pertTerm pd i triv c e q := by
  unfold pertTerm
  dsimp only
  split_ifs
  · simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, ContinuousLinearMap.smul_apply]
    rw [smul_comm]
  · simp

set_option maxHeartbeats 400000 in
/-- `pertTerm` is `ContDiffOn ℝ ∞` on `U_β ×ˢ ball 0 triv.R ×ˢ Set.univ ×ˢ c.target`. -/
lemma pertTerm_contDiffOn {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {p_i : (pd i).Q.T} (triv : LocalFibreTriv (pd i).Q (pd i).b₀ p_i)
    (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (e : (α i).E) :
    let cb := chartAt (BaseModel g (n + (α i).r)) (pd i).b₀
    let U_β : Set (BaseModel g (n + (α i).r)) := cb.target ∩ cb.symm ⁻¹' (triv.U_B ∩ (pd i).f.target)
    ContDiffOn ℝ ∞ (pertTerm pd i triv c e) (U_β ×ˢ ball (0 : ℂ) triv.R ×ˢ Set.univ ×ˢ c.target) := by
  letI := J.ac.manifold
  letI := (α i).family.geom.total
  letI : FiniteDimensional ℝ E := J.ac.finite
  let cb := chartAt (BaseModel g (n + (α i).r)) (pd i).b₀
  let IB := 𝓘(ℝ, BaseModel g (n + (α i).r))
  let IT := 𝓘(ℝ, TotalModel g (n + (α i).r))
  let U_β : Set (BaseModel g (n + (α i).r)) := cb.target ∩ cb.symm ⁻¹' (triv.U_B ∩ (pd i).f.target)
  let Dom := U_β ×ˢ ball (0 : ℂ) triv.R ×ˢ (Set.univ : Set ℂ) ×ˢ c.target
  have hUβ_open : IsOpen U_β :=
    cb.continuousOn_symm.isOpen_inter_preimage cb.open_target (triv.U_B_open.inter (pd i).f.open_target)
  -- Smoothness of (β_b, w) ↦ pd.u.symm (triv.Φ (cb.symm β_b, w))
  let Ψ : BaseModel g (n + (α i).r) × ℂ → (α i).C :=
    fun p => (pd i).u.symm (triv.Φ (cb.symm p.1, p.2))
  have hcb_symm_sm : ContMDiffOn IB IB ∞ cb.symm cb.target := by
    letI := (pd i).Q.geom.base
    have h1 := contMDiffOn_chart_symm (I := 𝓘(ℂ, BaseModel g (n + (α i).r))) (x := (pd i).b₀) (n := ω)
    exact (contMDiffOn_iff.mpr ⟨h1.continuousOn, fun x hx => by
      have h2 := (contMDiffOn_iff.mp h1).2 x hx
      simpa [IB, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
        preimage_id_eq, Function.comp_id, Function.id_comp] using
        ((h2.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).restrict_scalars ℝ)⟩)
  have hΨ_sm : ContMDiffOn (IB.prod 𝓘(ℝ, ℂ)) IT ∞ Ψ (U_β ×ˢ ball (0 : ℂ) triv.R) := by
    have h1 : ContMDiffOn (IB.prod 𝓘(ℝ, ℂ)) (IB.prod 𝓘(ℝ, ℂ)) ∞
        (fun p : BaseModel g (n + (α i).r) × ℂ => (cb.symm p.1, p.2)) (U_β ×ˢ ball (0 : ℂ) triv.R) :=
      (hcb_symm_sm.comp contMDiffOn_fst (fun p hp => hp.1.1)).prod_mk contMDiffOn_snd
    have h2 : ContMDiffOn (IB.prod 𝓘(ℝ, ℂ)) IT ∞
        (fun p : BaseModel g (n + (α i).r) × ℂ => triv.Φ (cb.symm p.1, p.2))
        (U_β ×ˢ ball (0 : ℂ) triv.R) :=
      (LocalFibreTriv.Φ_contMDiffOn_real triv).comp h1 (fun p hp => ⟨hp.1.2.1, hp.2⟩)
    exact (pd i).hu_symm_smooth.comp h2 (fun p hp => by
      change triv.Φ (cb.symm p.1, p.2) ∈ (pd i).u.target
      rw [(pd i).hu_tgt, mem_preimage, triv.Φ_proj _ hp.1.2.1 _ hp.2]
      exact hp.1.2.2)
  -- Tangent lift (β_b, w, dw) ↦ ⟨Ψ (β_b, w), mfderiv (Ψ(β_b, ·)) w dw⟩
  have hΨ_tan : ContMDiffOn (IB.prod (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)))) IT.tangent ∞
      (fun q : BaseModel g (n + (α i).r) × ℂ × ℂ × E =>
        (⟨Ψ (q.1, q.2.1), mfderiv 𝓘(ℝ, ℂ) IT (fun z => Ψ (q.1, z)) q.2.1 q.2.2.1⟩ :
          TangentBundle IT (α i).C)) Dom := by
    let F_tan : BaseModel g (n + (α i).r) × ℂ × ℂ × E →
        TangentBundle (IB.prod 𝓘(ℝ, ℂ)) (BaseModel g (n + (α i).r) × ℂ) :=
      fun q => ⟨(q.1, q.2.1), (0, q.2.2.1)⟩
    have hF_tan : ContMDiffOn (IB.prod (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))))
        (IB.prod 𝓘(ℝ, ℂ)).tangent ∞ F_tan Dom := by
      have hcd : ContDiffOn ℝ ∞
          (fun q : BaseModel g (n + (α i).r) × ℂ × ℂ × E =>
            ((q.1, q.2.1), ((0 : BaseModel g (n + (α i).r)), q.2.2.1))) Dom :=
        (contDiffOn_fst.prod (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))).prod
          (contDiffOn_const.prod
            (contDiffOn_fst.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _)))
      have htriv_eq : ∀ (x₀ : BaseModel g (n + (α i).r) × ℂ)
          (v : TangentBundle (IB.prod 𝓘(ℝ, ℂ)) (BaseModel g (n + (α i).r) × ℂ)),
          (trivializationAt (BaseModel g (n + (α i).r) × ℂ)
            (TangentSpace (IB.prod 𝓘(ℝ, ℂ))) x₀).toPartialHomeomorph v = (v.proj, v.snd) := by
        intro x₀ v
        change trivializationAt (BaseModel g (n + (α i).r) × ℂ)
          (TangentSpace (IB.prod 𝓘(ℝ, ℂ))) x₀ v = (v.proj, v.snd)
        simp [TangentBundle.trivializationAt_apply, IB, chartAt_self_eq,
          extChartAt_self_eq, fderivWithin_id]
      have hF_cont : ContinuousOn F_tan Dom := by
        let z0 : BaseModel g (n + (α i).r) × ℂ := (0, 0)
        let t0 := trivializationAt (BaseModel g (n + (α i).r) × ℂ)
          (TangentSpace (IB.prod 𝓘(ℝ, ℂ))) z0
        have ht0_tgt : t0.toPartialHomeomorph.target = Set.univ := by
          ext p
          change p ∈ t0.target ↔ p ∈ Set.univ
          rw [t0.target_eq]
          simp [t0, TangentBundle.trivializationAt_baseSet, IB, chartAt_self_eq]
        have hcomp : ContinuousOn (fun q => t0.toPartialHomeomorph.symm
            ((q.1, q.2.1), ((0 : BaseModel g (n + (α i).r)), q.2.2.1))) Dom :=
          t0.toPartialHomeomorph.continuousOn_symm.comp hcd.continuousOn (fun _ _ => by rw [ht0_tgt]; trivial)
        refine hcomp.congr fun q _ => ?_
        have hsrc : F_tan q ∈ t0.toPartialHomeomorph.source := by
          change F_tan q ∈ t0.source
          rw [t0.mem_source]
          simp [t0, TangentBundle.trivializationAt_baseSet, IB, chartAt_self_eq]
        have h1 := t0.toPartialHomeomorph.left_inv hsrc
        rw [htriv_eq z0 (F_tan q)] at h1
        exact h1.symm
      refine contMDiffOn_iff.mpr ⟨hF_cont, fun x hx => ?_⟩
      refine (hcd.congr (fun q _ => ?_)).mono (fun q hq => by
        simpa [IB, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
          PartialEquiv.prod_symm, PartialEquiv.refl_symm, PartialEquiv.prod_coe,
          PartialEquiv.refl_coe] using hq.2)
      simp only [Function.comp_apply, extChartAt, chartAt, FiberBundle.chartedSpace_chartAt,
        IB, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, PartialEquiv.prod_symm,
        PartialEquiv.refl_symm, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq]
      exact htriv_eq _ (F_tan q)
    have htm : ContMDiffOn (IB.prod 𝓘(ℝ, ℂ)).tangent IT.tangent ∞
        (tangentMap (IB.prod 𝓘(ℝ, ℂ)) IT Ψ)
        (Bundle.TotalSpace.proj ⁻¹' (U_β ×ˢ ball (0 : ℂ) triv.R)) :=
      (hΨ_sm.contMDiffOn_tangentMapWithin (by simp) (hUβ_open.prod isOpen_ball).uniqueMDiffOn).congr
        (fun v hv => by
          simp only [tangentMap, tangentMapWithin]
          congr 1
          rw [mfderivWithin_eq_mfderiv ((hUβ_open.prod isOpen_ball).uniqueMDiffWithinAt hv)
            ((hΨ_sm.mdifferentiableOn (by simp)).mdifferentiableAt
              ((hUβ_open.prod isOpen_ball).mem_nhds hv))])
    refine (htm.comp hF_tan (fun q hq => ⟨hq.1, hq.2.1⟩)).congr (fun q hq => ?_)
    simp only [Function.comp_apply, tangentMap, F_tan]
    congr 1
    have hmd_Ψ : MDifferentiableAt (IB.prod 𝓘(ℝ, ℂ)) IT Ψ (q.1, q.2.1) :=
      (hΨ_sm.mdifferentiableOn (by simp)).mdifferentiableAt
        ((hUβ_open.prod isOpen_ball).mem_nhds ⟨hq.1, hq.2.1⟩)
    have hmd_ins : MDifferentiableAt 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, ℂ))
        (fun z : ℂ => (q.1, z)) q.2.1 :=
      mdifferentiableAt_const.prod_mk mdifferentiableAt_id
    have h1 := mfderiv_comp q.2.1 hmd_Ψ hmd_ins
    have h2 : mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, ℂ)) (fun z : ℂ => (q.1, z)) q.2.1 q.2.2.1 =
        ((0 : BaseModel g (n + (α i).r)), q.2.2.1) := by
      have hfd : HasFDerivAt (fun z : ℂ => (q.1, z))
          ((0 : ℂ →L[ℝ] BaseModel g (n + (α i).r)).prod (ContinuousLinearMap.id ℝ ℂ)) q.2.1 :=
        (hasFDerivAt_const q.1 q.2.1).prod (hasFDerivAt_id q.2.1)
      have hmf : mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, ℂ)) (fun z : ℂ => (q.1, z)) q.2.1 =
          (0 : ℂ →L[ℝ] BaseModel g (n + (α i).r)).prod (ContinuousLinearMap.id ℝ ℂ) := by
        rw [mfderiv, if_pos hmd_ins]
        simpa [writtenInExtChartAt, IB, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          range_id, fderivWithin_univ] using hfd.fderiv
      rw [hmf]
      rfl
    rw [← h2]
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) q.2.1 →L[ℝ] _ => L q.2.2.1) h1
  -- Apply IsSmoothVerticalForm
  obtain ⟨g_form, hg_sm, hg_eq⟩ := (α i).perturbation.form.smooth e
  have hc_symm_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hc
  have hc_sm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas hc
  have hcomp_form : ContMDiffOn (IB.prod (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)))) 𝓘(ℝ, E).tangent ∞
      (fun q : BaseModel g (n + (α i).r) × ℂ × ℂ × E =>
        g_form (Fin.elim0,
          ⟨Ψ (q.1, q.2.1), mfderiv 𝓘(ℝ, ℂ) IT (fun z => Ψ (q.1, z)) q.2.1 q.2.2.1⟩,
          c.symm q.2.2.2)) Dom := by
    refine hg_sm.comp
      (contMDiffOn_const.prod_mk (hΨ_tan.prod_mk
        (hc_symm_sm.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
          (fun q hq => hq.2.2.2)))) ?_
    intro q hq
    refine ⟨⟨PatchData.u_symm_mem_regular (pd i) triv (triv.Φ_mem _ hq.1.2.1 _ hq.2.1)
        (by rw [(pd i).hu_tgt, mem_preimage, triv.Φ_proj _ hq.1.2.1 _ hq.2.1]; exact hq.1.2.2),
      fun k => Fin.elim0 k⟩,
      PatchData.u_symm_Φ_deriv_vertical (pd i) triv hq.1.2.1 hq.1.2.2 hq.2.1 q.2.2.1⟩
  have htm_c : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c) (Bundle.TotalSpace.proj ⁻¹' c.source) :=
    (hc_sm.contMDiffOn_tangentMapWithin (by simp) c.open_source.uniqueMDiffOn).congr
      (fun v hv => by
        simp only [tangentMap, tangentMapWithin]
        congr 1
        rw [mfderivWithin_eq_mfderiv (c.open_source.uniqueMDiffWithinAt hv)
          ((hc_sm.mdifferentiableOn (by simp)).mdifferentiableAt (c.open_source.mem_nhds hv))])
  have hpush_tan : ContMDiffOn (IB.prod (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)))) 𝓘(ℝ, E).tangent ∞
      (fun q => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c
        (g_form (Fin.elim0,
          ⟨Ψ (q.1, q.2.1), mfderiv 𝓘(ℝ, ℂ) IT (fun z => Ψ (q.1, z)) q.2.1 q.2.2.1⟩,
          c.symm q.2.2.2))) Dom := by
    refine htm_c.comp hcomp_form (fun q hq => ?_)
    have hreg := PatchData.u_symm_mem_regular (pd i) triv (triv.Φ_mem _ hq.1.2.1 _ hq.2.1)
      (by rw [(pd i).hu_tgt, mem_preimage, triv.Φ_proj _ hq.1.2.1 _ hq.2.1]; exact hq.1.2.2)
    have hvert := PatchData.u_symm_Φ_deriv_vertical (pd i) triv hq.1.2.1 hq.1.2.2 hq.2.1 q.2.2.1
    change (g_form (Fin.elim0, _, c.symm q.2.2.2)).proj ∈ c.source
    rw [hg_eq Fin.elim0 _ ⟨hreg, fun k => Fin.elim0 k⟩ (c.symm q.2.2.2) ⟨_, hvert⟩]
    exact c.map_target hq.2.2.2
  -- Extract fibre coordinate of TangentBundle 𝓘(ℝ, E) E (which is E × E)
  have hvec_sm : ContDiffOn ℝ ∞
      (fun q : BaseModel g (n + (α i).r) × ℂ × ℂ × E =>
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c
          (g_form (Fin.elim0,
            ⟨Ψ (q.1, q.2.1), mfderiv 𝓘(ℝ, ℂ) IT (fun z => Ψ (q.1, z)) q.2.1 q.2.2.1⟩,
            c.symm q.2.2.2))).snd) Dom := by
    have htriv_E : ∀ (x₀ : E) (v : TangentBundle 𝓘(ℝ, E) E),
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).toPartialHomeomorph v).2 = v.snd := by
      intro x₀ v
      change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ v).2 = v.snd
      simp [TangentBundle.trivializationAt_apply, chartAt_self_eq, extChartAt_self_eq, fderivWithin_id]
    intro q₀ hq₀
    have h1 := (contMDiffWithinAt_iff.mp (hpush_tan q₀ hq₀)).2
    have h2 := contDiffWithinAt_snd.comp _ h1 (Set.mapsTo_univ _ _)
    simp only [writtenInExtChartAt, IB, extChartAt_prod, extChartAt_model_space_eq_id,
      PartialEquiv.prod_symm, PartialEquiv.refl_symm, PartialEquiv.prod_coe,
      PartialEquiv.refl_coe, Set.preimage_id_eq, modelWithCornersSelf_coe, range_id,
      Set.inter_univ, Function.comp_def, id_eq] at h2
    simp only [extChartAt, chartAt, FiberBundle.chartedSpace_chartAt,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq] at h2
    refine (h2.congr (fun q _ => (htriv_E _ _).symm) (htriv_E _ _).symm).mono (fun q hq => ?_)
    refine ⟨hq, ?_⟩
    simp [ModelWithCorners.range_prod]
  have hJ_sm : ContDiffOn ℝ ∞
      (fun q : BaseModel g (n + (α i).r) × ℂ × ℂ × E => chartJ J c q.2.2.2) Dom :=
    (chartJ_contDiffOn J c hc).comp
      (contDiffOn_snd.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)) (mapsTo_univ _ _))
      (fun q hq => hq.2.2.2)
  have hfinal : ContDiffOn ℝ ∞
      (fun q : BaseModel g (n + (α i).r) × ℂ × ℂ × E =>
        (2 : ℝ) • chartJ J c q.2.2.2
          ((tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) c
            (g_form (Fin.elim0,
              ⟨Ψ (q.1, q.2.1), mfderiv 𝓘(ℝ, ℂ) IT (fun z => Ψ (q.1, z)) q.2.1 q.2.2.1⟩,
              c.symm q.2.2.2))).snd)) Dom :=
    contDiffOn_const.smul (hJ_sm.clm_apply hvec_sm)
  refine hfinal.congr fun q hq => ?_
  have hreg := PatchData.u_symm_mem_regular (pd i) triv (triv.Φ_mem _ hq.1.2.1 _ hq.2.1)
    (by rw [(pd i).hu_tgt, mem_preimage, triv.Φ_proj _ hq.1.2.1 _ hq.2.1]; exact hq.1.2.2)
  have hvert := PatchData.u_symm_Φ_deriv_vertical (pd i) triv hq.1.2.1 hq.1.2.2 hq.2.1 q.2.2.1
  unfold pertTerm
  dsimp only
  rw [dif_pos ⟨hreg, hvert⟩]
  rw [hg_eq Fin.elim0 _ ⟨hreg, fun k => Fin.elim0 k⟩ (c.symm q.2.2.2) ⟨_, hvert⟩]
  rfl

/-- The chart-level inhomogeneous RHS `F_r (z, y)` of the thickened Cauchy–Riemann equation
for a representative `r`, expressed via `pertTerm` and the holomorphic transitions `g_i`. -/
def rhsChart {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i)
    {p_i : ∀ i : ι, (pd i).Q.T} (trivs : ∀ i : ι, LocalFibreTriv (pd i).Q (pd i).b₀ (p_i i))
    (c : PartialHomeomorph X E)
    (b_i : ∀ i : ι, (pd i).Q.B) (g_i : ι → ℂ → ℂ) (e_i : ∀ i : ι, (α i).E)
    (q : ℂ × E) : E :=
  ∑ i : ι, pertTerm pd i (trivs i) c (e_i i)
    ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b_i i), g_i i q.1, deriv (g_i i) q.1, q.2)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PertTermSmooth
end
