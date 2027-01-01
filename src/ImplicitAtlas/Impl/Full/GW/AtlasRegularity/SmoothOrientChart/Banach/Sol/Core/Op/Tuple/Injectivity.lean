import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Surjectivity
import ImplicitAtlas.Impl.Full.GW.VerticalCoords.Main

/-!
# Local Injectivity of the Solution Map `(t, u, e) ↦ (geom.b, geom.κ, geom.U)`

Proves that on an open neighborhood `B_inj ∋ 0`, the data `(geom.b w, geom.κ w, fun z : fibre (geom.b w) => geom.U (w, z.val))`
uniquely determines `w ∈ B_inj`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 2500000

section Injectivity
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- Near the zero section of `TangentBundle 𝓘(ℝ, V) X`, `t ↦ (t.1, exp t.1 t.2)` is locally
injective around every `⟨x₀, 0⟩`. -/
private lemma exists_local_exp_inj (setup : SmoothSliceSetup x) (x₀ : X) :
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    ∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
      (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O ∧
      ∀ t₁ ∈ O, ∀ t₂ ∈ O, t₁.1 = t₂.1 →
        setup.ch.exp t₁.1 t₁.2 = setup.ch.exp t₂.1 t₂.2 → t₁ = t₂ := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  haveI : FiniteDimensional ℝ V := J.ac.finite
  let φ := extChartAt 𝓘(ℝ, V) x₀
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
  let g_map : V × V → V := fun qv =>
    φ (setup.ch.exp (φ.symm qv.1) (e.symm (φ.symm qv.1) qv.2))
  let F_map : V × V → V × V := fun qv => (qv.1, g_map qv)
  have he_base : x₀ ∈ e.baseSet := mem_chart_source V x₀
  have hφ_symm0 : φ.symm (φ x₀) = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  have htriv_symm0 : e.symm x₀ (0 : V) = 0 := (e.symmL ℝ x₀).map_zero
  have hg_c1 : ContDiffAt ℝ 1 g_map (φ x₀, 0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, V) ∞ (fun qv : V × V => φ.symm qv.1) (φ x₀, 0) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, V)) (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))).comp
          (φ x₀, 0) contDiffAt_fst.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, V).tangent ∞
        (fun qv : V × V => e.toPartialHomeomorph.symm (φ.symm qv.1, qv.2)) (φ x₀, 0) := by
      have hmem : (φ.symm (φ x₀), (0 : V)) ∈ e.target := by
        rw [hφ_symm0]; exact e.mem_target.2 he_base
      have htriv_s := (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
        (e.open_target.mem_nhds hmem)
      exact htriv_s.comp (φ x₀, 0) (h1.prod_mk contDiffAt_snd.contMDiffAt)
    have hmk_eq : (fun qv : V × V => e.toPartialHomeomorph.symm (φ.symm qv.1, qv.2)) =ᶠ[𝓝 (φ x₀, 0)]
        (fun qv : V × V => (⟨φ.symm qv.1, e.symm (φ.symm qv.1) qv.2⟩ : TangentBundle 𝓘(ℝ, V) X)) := by
      have hcont : ContinuousAt (fun qv : V × V => φ.symm qv.1) (φ x₀, 0) := h1.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (e.open_baseSet.mem_nhds (hφ_symm0.symm ▸ he_base))] with qv hqv
      exact (e.mk_symm hqv qv.2).symm
    have h2' : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, V).tangent ∞
        (fun qv : V × V => (⟨φ.symm qv.1, e.symm (φ.symm qv.1) qv.2⟩ : TangentBundle 𝓘(ℝ, V) X))
        (φ x₀, 0) := h2.congr_of_eventuallyEq hmk_eq.symm
    have hexp_at : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun t : TangentBundle 𝓘(ℝ, V) X => setup.ch.exp t.1 t.2)
        ⟨φ.symm (φ x₀), e.symm (φ.symm (φ x₀)) 0⟩ := by
      rw [hφ_symm0, htriv_symm0]
      exact setup.ch.smooth x₀
    have h3 : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, V) ∞
        (fun qv : V × V => setup.ch.exp (φ.symm qv.1) (e.symm (φ.symm qv.1) qv.2)) (φ x₀, 0) :=
      hexp_at.comp (φ x₀, 0) h2'
    have hφ_at : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ
        (setup.ch.exp (φ.symm (φ x₀)) (e.symm (φ.symm (φ x₀)) 0)) := by
      rw [hφ_symm0, htriv_symm0, setup.ch.based x₀]
      exact contMDiffAt_extChartAt (I := 𝓘(ℝ, V))
    exact contMDiffAt_iff_contDiffAt.mp ((hφ_at.comp (φ x₀, 0) h3).of_le (by simp))
  let B : V →L[ℝ] V := (fderiv ℝ g_map (φ x₀, 0)).comp (ContinuousLinearMap.inr ℝ V V)
  have hB_id : B = ContinuousLinearMap.id ℝ V := by
    have hsymm_x₀ : ∀ v : V, e.symm x₀ v = v := fun v => by
      have h1 : (e ⟨x₀, v⟩).2 = v := by
        change tangentCoordChange 𝓘(ℝ, V) x₀ x₀ x₀ v = v
        exact tangentCoordChange_self (I := 𝓘(ℝ, V)) (x := x₀) (z := x₀)
          (mem_extChartAt_source (I := 𝓘(ℝ, V)) x₀)
      have h2 := e.symm_apply_apply_mk he_base v
      rwa [h1] at h2
    have hcomp : HasFDerivAt (fun v : V => g_map (φ x₀, v)) B 0 :=
      (hg_c1.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_const _ 0).prod (hasFDerivAt_id 0))
    have heq : (fun v : V => g_map (φ x₀, v)) = (fun v : V => φ (setup.ch.exp x₀ v)) := by
      funext v
      change φ (setup.ch.exp (φ.symm (φ x₀)) (e.symm (φ.symm (φ x₀)) v)) = _
      rw [hφ_symm0, hsymm_x₀]
    rw [heq] at hcomp
    have hfd_eq : B = fderiv ℝ (fun v : V => φ (setup.ch.exp x₀ v)) 0 := hcomp.fderiv.symm
    have hmd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => setup.ch.exp x₀ v) 0 := by
      have hdiff : DifferentiableAt ℝ (fun v : V => φ (setup.ch.exp x₀ v)) 0 := hcomp.differentiableAt
      have hφs : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ.symm (φ (setup.ch.exp x₀ 0)) := by
        rw [setup.ch.based x₀]
        exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, V)) (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
      have hcont_exp : ContinuousAt (fun v : V => setup.ch.exp x₀ v) 0 := by
        have h0 := (setup.ch.smooth x₀).continuousAt
        have hmk : ContinuousAt (fun v : V => (⟨x₀, v⟩ : TangentBundle 𝓘(ℝ, V) X)) 0 := by
          have h := (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).continuousOn.continuousAt
            (e.open_target.mem_nhds (show (x₀, (0 : V)) ∈ e.target from e.mem_target.2 he_base))
          have hc := h.comp (continuousAt_const.prod continuousAt_id)
          refine hc.congr ?_
          filter_upwards with v
          change e.toPartialHomeomorph.symm (x₀, v) = ⟨x₀, v⟩
          rw [← e.mk_symm he_base v, hsymm_x₀ v]
        exact h0.comp hmk
      have hev : (fun v : V => setup.ch.exp x₀ v) =ᶠ[𝓝 (0 : V)]
          (fun v : V => φ.symm (φ (setup.ch.exp x₀ v))) := by
        filter_upwards [hcont_exp.preimage_mem_nhds
          ((isOpen_extChartAt_source x₀).mem_nhds
            (by rw [setup.ch.based x₀]; exact mem_extChartAt_source (I := 𝓘(ℝ, V)) x₀))] with v hv
        exact (φ.left_inv hv).symm
      exact ((hφs.mdifferentiableAt (by simp)).comp 0 hdiff.mdifferentiableAt).congr_of_eventuallyEq hev
    have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => setup.ch.exp x₀ v) 0 =
        fderiv ℝ (fun v : V => φ (setup.ch.exp x₀ v)) 0 := by
      rw [mfderiv, if_pos hmd]
      simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
        extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
        setup.ch.based x₀, φ]
      rfl
    ext v
    rw [hfd_eq, ← hmf]
    exact setup.ch.linearization x₀ v
  let A : V →L[ℝ] V := (fderiv ℝ g_map (φ x₀, 0)).comp (ContinuousLinearMap.inl ℝ V V)
  have hAB : ∀ qv : V × V, fderiv ℝ g_map (φ x₀, 0) qv = A qv.1 + qv.2 := fun qv => by
    have hqv : qv = (qv.1, 0) + (0, qv.2) := by ext <;> simp
    conv_lhs => rw [hqv]
    rw [map_add]
    change A qv.1 + B qv.2 = A qv.1 + qv.2
    rw [hB_id]; rfl
  let eL : (V × V) ≃L[ℝ] (V × V) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ V V).prod (fderiv ℝ g_map (φ x₀, 0)))
      ((ContinuousLinearMap.fst ℝ V V).prod
        (ContinuousLinearMap.snd ℝ V V - A.comp (ContinuousLinearMap.fst ℝ V V)))
      (fun qv => by ext <;> simp [hAB])
      (fun qw => by ext <;> simp [hAB])
  have hF_strict : HasStrictFDerivAt F_map (eL : _ →L[ℝ] _) (φ x₀, 0) :=
    hasStrictFDerivAt_fst.prod (hg_c1.hasStrictFDerivAt (by simp))
  let hloc := hF_strict.toPartialHomeomorph F_map
  let ψ_T : TangentBundle 𝓘(ℝ, V) X → V × V := fun t => (φ t.1, (e t).2)
  have hproj_cont : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, V) X → X) :=
    FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V))
  have hψT_cont : ContinuousOn ψ_T e.source :=
    ((continuousOn_extChartAt x₀).comp hproj_cont.continuousOn
      (fun _ h => (extChartAt_source 𝓘(ℝ, V) x₀).symm ▸ e.mem_source.1 h)).prod
      (continuous_snd.comp_continuousOn e.continuousOn)
  let O : Set (TangentBundle 𝓘(ℝ, V) X) := e.source ∩ ψ_T ⁻¹' hloc.source
  have hO_open : IsOpen O := hψT_cont.isOpen_inter_preimage e.open_source hloc.open_source
  have h0_O : (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O := by
    refine ⟨e.mem_source.2 he_base, ?_⟩
    show (φ x₀, (e ⟨x₀, 0⟩).2) ∈ hloc.source
    have h0 : (e ⟨x₀, 0⟩).2 = 0 := by simpa [e.coe_linearMapAt_of_mem he_base] using (e.linearMapAt ℝ x₀).map_zero
    rw [h0]; exact hF_strict.mem_toPartialHomeomorph_source
  refine ⟨O, hO_open, h0_O, fun t₁ ht₁ t₂ ht₂ hbase hexp => ?_⟩
  have hF_eq : F_map (ψ_T t₁) = F_map (ψ_T t₂) := by
    have hrec : ∀ t ∈ e.source, φ.symm (φ t.1) = t.1 ∧ e.symm t.1 (e t).2 = t.2 := fun t ht =>
      ⟨φ.left_inv ((extChartAt_source 𝓘(ℝ, V) x₀).symm ▸ e.mem_source.1 ht),
        e.symm_apply_apply_mk (e.mem_source.1 ht) t.2⟩
    obtain ⟨h1a, h1b⟩ := hrec t₁ ht₁.1; obtain ⟨h2a, h2b⟩ := hrec t₂ ht₂.1
    ext
    · exact congrArg φ hbase
    · change φ (setup.ch.exp (φ.symm (φ t₁.1)) (e.symm (φ.symm (φ t₁.1)) (e t₁).2)) =
        φ (setup.ch.exp (φ.symm (φ t₂.1)) (e.symm (φ.symm (φ t₂.1)) (e t₂).2))
      rw [h1a, h1b, h2a, h2b, hexp]
  exact e.toPartialHomeomorph.injOn ht₁.1 ht₂.1
    (Prod.ext (by change (e t₁).1 = (e t₂).1; rw [e.coe_fst ht₁.1, e.coe_fst ht₂.1, hbase])
      (by change (e t₁).2 = (e t₂).2; exact congrArg (fun p : V × V => p.2) (hloc.injOn ht₁.2 ht₂.2 hF_eq)))

/-- Uniform open neighborhood of the zero section in `TangentBundle 𝓘(ℝ, V) X` on which
`t ↦ (t.1, setup.ch.exp t.1 t.2)` is fibrewise injective. -/
private lemma exists_global_exp_inj_tube (setup : SmoothSliceSetup x) :
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    ∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
      (∀ y : X, (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
      ∀ y : X, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, V) y,
        (⟨y, v₁⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O →
        (⟨y, v₂⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O →
        setup.ch.exp y v₁ = setup.ch.exp y v₂ → v₁ = v₂ := by
  haveI : CompactSpace X := W.compact
  haveI : T2Space X := W.hausdorff
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  haveI : FiniteDimensional ℝ V := J.ac.finite
  haveI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V X
  choose O_x hOx_open h0_Ox hOx_inj using exists_local_exp_inj setup
  have hzero_cont : Continuous (fun y : X => (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, V) X)) := by
    rw [continuous_iff_continuousAt]; intro y
    let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) y
    have hy : y ∈ e.baseSet := mem_chart_source V y
    have h1 : ContinuousAt (fun z : X => e.toPartialHomeomorph.symm (z, (0 : V))) y :=
      ((Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).continuousOn.continuousAt
        (e.open_target.mem_nhds (e.mem_target.2 hy))).comp
        (continuousAt_id.prod continuousAt_const)
    refine h1.congr ?_
    filter_upwards [e.open_baseSet.mem_nhds hy] with z hz
    change e.toPartialHomeomorph.symm (z, (0 : V)) = ⟨z, 0⟩
    rw [← e.mk_symm hz (0 : V)]
    congr 1; simpa [Trivialization.symmL_apply] using (e.symmL ℝ z).map_zero
  have hloc : ∀ x₀ : X, ∃ V_x : Set X, IsOpen V_x ∧ x₀ ∈ V_x ∧
      closure V_x ⊆ {y : X | (⟨y, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O_x x₀} := fun x₀ => by
    obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_between isCompact_singleton
      ((hOx_open x₀).preimage hzero_cont) (singleton_subset_iff.2 (h0_Ox x₀))
    exact ⟨interior K, isOpen_interior, hK_int (mem_singleton x₀),
      (closure_minimal interior_subset hK_comp.isClosed).trans hK_sub⟩
  choose V_x hVx_open hx_Vx hVx_cl using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V_x hVx_open (fun y _ => mem_iUnion.mpr ⟨y, hx_Vx y⟩)
  have hproj_cont : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, V) X → X) :=
    FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V))
  let O : Set (TangentBundle 𝓘(ℝ, V) X) :=
    ⋂ x₀ ∈ s, (Bundle.TotalSpace.proj ⁻¹' (closure (V_x x₀))ᶜ ∪ O_x x₀)
  refine ⟨O, isOpen_biInter_finset fun x₀ _ =>
      (isClosed_closure.isOpen_compl.preimage hproj_cont).union (hOx_open x₀),
    fun y => mem_iInter₂.mpr fun x₀ _ => by
      by_cases hy : y ∈ closure (V_x x₀)
      · exact Or.inr (hVx_cl x₀ hy)
      · exact Or.inl hy,
    fun y v₁ v₂ h1 h2 hexp => ?_⟩
  obtain ⟨x₀, hx₀_s, hy_Vx⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  have hy_cl : y ∈ closure (V_x x₀) := subset_closure hy_Vx
  have h1' : (⟨y, v₁⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O_x x₀ :=
    (mem_iInter₂.mp h1 x₀ hx₀_s).resolve_left (not_not.mpr hy_cl)
  have h2' : (⟨y, v₂⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O_x x₀ :=
    (mem_iInter₂.mp h2 x₀ hx₀_s).resolve_left (not_not.mpr hy_cl)
  have hteq := hOx_inj x₀ ⟨y, v₁⟩ h1' ⟨y, v₂⟩ h2' rfl hexp
  cases hteq; rfl

/-- Open ball around `0` in `setup.M.U` on which `u ↦ vary setup.ch.toCoordinates u` is injective. -/
theorem exists_open_vary_inj (setup : SmoothSliceSetup x) :
    ∃ R_u : Set setup.M.U, IsOpen R_u ∧ (0 : setup.M.U) ∈ R_u ∧
      ∀ u₁ ∈ R_u, ∀ u₂ ∈ R_u,
        (∀ c : setup.a.val.domain.curve.C,
          vary setup.ch.toCoordinates u₁ c = vary setup.ch.toCoordinates u₂ c) → u₁ = u₂ := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  obtain ⟨O, hO_open, h0_O, hO_inj⟩ := exists_global_exp_inj_tube setup
  have hloc : ∀ z : setup.a.val.domain.curve.N, ∃ i : Fin setup.M.H.count, ∃ r : ℝ, 0 < r ∧
      z ∈ (setup.M.H.coord i).source ∧
      closedBall (setup.M.H.coord i z) r ⊆ setup.M.H.core i := by
    intro z
    obtain ⟨i, hz, hc⟩ := setup.M.H.covers z
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (setup.M.H.isOpen i) _ hc
    exact ⟨i, ρ / 2, half_pos hρ, hz, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose idx r hr hsrc hball using hloc
  have hsmall : ∀ z : setup.a.val.domain.curve.N, ∃ δ : ℝ, 0 < δ ∧ ∀ t : setup.M.U, ‖t‖ < δ →
      ∀ y ∈ ball (setup.M.H.coord (idx z) z) (r z),
        Coords.liftPoint setup.M (idx z)
          (y, fun j => setup.M.H.source (setup.M.ξ t) (idx z) j y) ∈ O := by
    intro z
    have hK : IsCompact (closedBall (setup.M.H.coord (idx z) z) (r z)) := isCompact_closedBall _ _
    have hclB : closure (ball (setup.M.H.coord (idx z) z) (r z))
        ⊆ closedBall (setup.M.H.coord (idx z) z) (r z) := closure_ball_subset_closedBall
    have hrc : EL.IsChartRelCompact (ball (setup.M.H.coord (idx z) z) (r z))
        (setup.M.H.core (idx z)) :=
      ⟨hK.of_isClosed_subset isClosed_closure hclB, hclB.trans (hball z)⟩
    obtain ⟨C, hC, hC'⟩ :=
      EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
        (setup.M.H.core (idx z)) (setup.M.H.isOpen (idx z)) setup.k 0 (ENNReal.ofReal setup.p)
        (Coords.sobolevExponent setup.M) (Coords.pointwise_zero setup.M)
        (ball (setup.M.H.coord (idx z) z) (r z)) isOpen_ball hrc
    obtain ⟨ε, hε, htube⟩ := Coords.exists_tube setup.M (idx z) hO_open h0_O hK (hball z)
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t ht y hy => ?_⟩
    refine htube y (ball_subset_closedBall hy) _ ((pi_norm_lt_iff hε).2 fun j => ?_)
    have hs := (setup.M.source (setup.M.ξ t)).1 ⟨t, rfl⟩ (idx z) j
    have hc0 : ContDiffOn ℝ (0 : ℕ) (setup.M.H.source (setup.M.ξ t) (idx z) j)
        (setup.M.H.core (idx z)) := by exact_mod_cast contDiffOn_zero.2 hs.2
    have hb := (hC' _ hs.1 hc0 y (subset_closure hy)).1
    calc ‖setup.M.H.source (setup.M.ξ t) (idx z) j y‖
        ≤ C * EL.chartSobolevNorm (setup.M.H.core (idx z)) setup.k (ENNReal.ofReal setup.p)
            (setup.M.H.source (setup.M.ξ t) (idx z) j) := hb
      _ ≤ C * ‖t‖ := mul_le_mul_of_nonneg_left (Coords.norm_component_le setup.M t (idx z) j) hC.le
      _ ≤ (C + 1) * ‖t‖ := by nlinarith [norm_nonneg t]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left ht (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)
  choose δ hδ hin using hsmall
  have hopen : ∀ z : setup.a.val.domain.curve.N, IsOpen ((setup.M.H.coord (idx z)).source ∩
      setup.M.H.coord (idx z) ⁻¹' ball (setup.M.H.coord (idx z) z) (r z)) :=
    fun z => (setup.M.H.coord (idx z)).isOpen_inter_preimage isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun z _ => mem_iUnion.2 ⟨z, hsrc z, mem_ball_self (hr z)⟩)
  let R_u : Set setup.M.U := ⋂ z ∈ s, ball (0 : setup.M.U) (δ z)
  refine ⟨R_u, isOpen_biInter_finset fun _ _ => isOpen_ball,
    mem_iInter₂.2 fun z _ => mem_ball_self (hδ z), fun u₁ hu₁ u₂ hu₂ hEq => ?_⟩
  have hinO : ∀ u ∈ R_u, ∀ z : setup.a.val.domain.curve.N,
      (⟨setup.a.val.u (setup.a.val.domain.curve.ν z),
        setup.M.ξ u (setup.a.val.domain.curve.ν z)⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O := by
    intro u hu z'
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (hs (mem_univ z'))
    have htz : ‖u‖ < δ z := mem_ball_zero_iff.1 (mem_iInter₂.1 hu z hz)
    have hycore : setup.M.H.coord (idx z) z' ∈ setup.M.H.core (idx z) :=
      hball z (ball_subset_closedBall hz'.2)
    have hlift := Coords.liftPoint_eq setup.M (idx z)
      (fun w => setup.M.ξ u (setup.a.val.domain.curve.ν w)) hz'.1 hycore
    rw [← hlift]
    exact hin z u htz _ hz'.2
  have hξ_eq : setup.M.ξ (u₁ - u₂) = 0 := by
    funext c
    obtain ⟨z, rfl⟩ := setup.a.val.domain.curve.ν_surjective c
    have h1 := hO_inj _ _ _ (hinO u₁ hu₁ z) (hinO u₂ hu₂ z) (hEq _)
    rw [map_sub]
    change setup.M.ξ u₁ _ - setup.M.ξ u₂ _ = 0
    rw [h1, sub_self]
  have hnorm0 : ‖u₁ - u₂‖ = 0 := by
    rw [setup.M.snorm (u₁ - u₂), hξ_eq, ← map_zero setup.M.ξ, ← setup.M.snorm 0, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Open neighborhood `B_inj ∋ 0` on which `(geom.b, geom.κ, geom.U)` uniquely determines `w`. -/
theorem exists_open_tuple_inj (geom : SmoothBanachOpGeom setup triv) :
    ∃ B_inj : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E),
      IsOpen B_inj ∧ (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_inj ∧
      ∀ w₁ ∈ B_inj, ∀ w₂ ∈ B_inj,
        geom.b w₁ = geom.b w₂ →
        geom.κ w₁ = geom.κ w₂ →
        (∀ q : setup.S.P.F.fibre (geom.b w₁), geom.U (w₁, q.val) = geom.U (w₂, q.val)) →
        w₁ = w₂ := by
  obtain ⟨Ω_inj, hΩ_inj_open, h0_inj, _, hΩ_inj⟩ := exists_open_b₀_inj triv
  obtain ⟨Ω_surj, hΩ_surj_open, h0_surj, _, hΩ_surj⟩ := exists_open_π_N_surj triv
  obtain ⟨R_u, hRu_open, h0_Ru, hRu_inj⟩ := exists_open_vary_inj setup
  let B_inj : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) :=
    (Ω_inj ∩ Ω_surj) ×ˢ (R_u ×ˢ univ)
  refine ⟨B_inj, (hΩ_inj_open.inter hΩ_surj_open).prod (hRu_open.prod isOpen_univ),
    ⟨⟨h0_inj, h0_surj⟩, h0_Ru, mem_univ _⟩, fun w₁ hw₁ w₂ hw₂ hb hκ hU => ?_⟩
  have h1 : w₁.1 = w₂.1 := by
    rw [geom.b_def, geom.b_def] at hb
    exact hΩ_inj hw₁.1.1 hw₂.1.1 hb
  have h3 : w₁.2.2 = w₂.2.2 := by
    rw [geom.κ_def, geom.κ_def] at hκ
    exact add_left_cancel (setup.M.coeff.injective hκ)
  have h2 : w₁.2.1 = w₂.2.1 := by
    apply hRu_inj w₁.2.1 hw₁.2.1 w₂.2.1 hw₂.2.1
    intro c
    obtain ⟨z, rfl⟩ := setup.a.val.domain.curve.ν_surjective c
    obtain ⟨q, hq⟩ := hΩ_surj w₁.1 hw₁.1.2 z
    have hq' : setup.S.P.F.proj q.val = geom.b w₁ := by rw [geom.b_def]; exact q.property
    have hUq := hU ⟨q.val, hq'⟩
    rw [geom.U_def, geom.U_def, hq] at hUq
    exact hUq
  exact Prod.ext h1 (Prod.ext h2 h3)

end Injectivity

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
