import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model.CompactAntiLinear
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.BumpSpan
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedEstimate
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.Rellich
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
Proof of `FixedModelStage` (`XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_LOCAL_MODEL`):
1. `fixedModel_exists`: constructs a regular vertical model `(N, b)` at fixed Sobolev order
   `k = fixedOrder = 6`, `p = 2` for every smooth regular thickened map `r`, via
   `prepared_of_cover` and `HighOrder.{Lift,Dbar,Pert}.Basic.proved`.
2. `fredholmCondition_modelD₀`: proves `fredholmCondition (modelD₀ N b)` using surjectivity from
   `b.regular`, `SemiFredholm.peetre` with `linearizedEstimate` and `sourceCompactness`, and
   finite-dimensional extension on `Base g n × N.E × N.E`.
3. `proved`: assembles `VerticalFredholmPackage` for every regular `(N, b)` at `fixedOrder = 6`.
-/

noncomputable section
set_option maxHeartbeats 1200000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model.Main

section FixedModel

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] (M_symp : ClosedSymplectic V X)
  (atlas : ThickeningAtlas) (J : TameJ M_symp) (β : H₂ X)
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)

/-- Existence of a regular vertical model `(N, b)` at fixed Sobolev order `fixedOrder = 6`, `p = 2`. -/
private theorem fixedModel_exists (hatlas : atlas.Holomorphic) (A : Finset Idx)
    (hChart : ChartObligations J β (FinFam data A))
    (r : StableThickened J β (FinFam data A))
    (hr_loc : r.classOf ∈ locus J β (FinFam data A)) :
    ∃ (N : Vertical.Model r.val fixedOrder 2) (b : Vertical.Chart N), b.regular := by
  letI := J.ac.manifold
  obtain ⟨a, ha_eq, k₀, p₀, M₀, c₀, hc₀⟩ := hr_loc
  have hreg₀ := (Chart.criterion c₀).mp hc₀
  obtain ⟨k₁, hk₁⟩ := hChart.1 r 2 one_lt_two 1
  obtain ⟨M₁, _, _, _, _⟩ := hk₁ k₁ le_rfl
  have hord : EL.evaluationOrder fixedOrder (max 1 1) 2 := ⟨one_lt_two, by norm_num [fixedOrder]⟩
  have hPrep : Prepared r.val fixedOrder 2 :=
    prepared_of_cover r.val M₁.H fixedOrder 2 (by simpa using hord)
  obtain ⟨N, c, O, hO_open, hO_zero, hO_smooth⟩ := hPrep
  obtain ⟨R₁, hR₁_open, hR₁_zero, hR₁_sub, φ, hExt₁, hφ_smooth₁⟩ :=
    Lift.Basic.proved M_symp atlas J β g n hatlas Idx data A r fixedOrder 2 1 hord N c O
      hO_open hO_zero hO_smooth
  obtain ⟨R₂, hR₂_open, hR₂_zero, hR₂_sub, F_dbar, hFdbar_smooth, hFdbar_eq⟩ :=
    Dbar.Basic.proved M_symp atlas J β g n hatlas Idx data A r fixedOrder 2 1 hord N c O
      hO_open hO_zero hO_smooth
  obtain ⟨R₃, hR₃_open, hR₃_zero, hR₃_sub, F_pert, hFpert_smooth, hFpert_eq⟩ :=
    Pert.Basic.proved M_symp atlas J β g n hatlas Idx data A r fixedOrder 2 1 hord N c O
      hO_open hO_zero hO_smooth R₁ hR₁_open hR₁_zero hR₁_sub φ hExt₁ hφ_smooth₁
  let R : Set N.U := R₂ ∩ R₃
  have hR_open : IsOpen R := hR₂_open.inter hR₃_open
  have hR_zero : (0 : N.U) ∈ R := ⟨hR₂_zero, hR₃_zero⟩
  have hR_sub_c : R ⊆ c.radius := fun t ht => hR₂_sub ht.1
  have hR_sub_R₁ : R ⊆ R₁ := fun t ht => hR₃_sub ht.2
  let c' : Coordinates N :=
    { exp := c.exp
      based := c.based
      smooth := c.smooth
      linearization := c.linearization
      transport := c.transport
      complexLinear := c.complexLinear
      identity := c.identity
      smoothTransport := c.smoothTransport
      radius := R
      isOpen := hR_open
      zero_mem := hR_zero
      continuousRep := fun t ht => c.continuousRep t (hR_sub_c ht) }
  let F : N.U × N.E → N.Y := fun q => F_dbar q.1 + F_pert q
  have hF_smooth : ContDiffOn ℝ 1 F (R ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ (max 1 1 : ℕ) (fun q : N.U × N.E => F_dbar q.1) (R ×ˢ Set.univ) :=
      hFdbar_smooth.comp contDiffOn_fst (fun q hq => hq.1.1)
    have h2 : ContDiffOn ℝ (max 1 1 : ℕ) F_pert (R ×ˢ Set.univ) :=
      hFpert_smooth.mono (Set.prod_mono Set.inter_subset_right Subset.rfl)
    exact (h1.add h2).of_le (by norm_num)
  have hExt' : Extends c' φ := by
    refine ⟨hExt₁.1, fun i => ?_⟩
    refine ⟨(hExt₁.2 i).1.mono (Set.prod_mono Subset.rfl hR_sub_R₁), fun t ht => ?_⟩
    exact (hExt₁.2 i).2 t (hR_sub_R₁ ht)
  have hF_eq : ∀ q : N.U × N.E, q.1 ∈ R → N.η (F q) = raw c' φ q := by
    intro q hq
    change N.η (F_dbar q.1 + F_pert q) = raw c' φ q
    rw [map_add, hFdbar_eq q.1 hq.1, hFpert_eq q hq.2]
    funext z v
    change c.transport (r.val.u (r.val.domain.curve.ν z)) (N.ξ q.1 (r.val.domain.curve.ν z))
        (normalizedDbar J r.val.domain.curve.surface r.val.domain.curve.ν (vary c q.1) z v) +
      c.transport (r.val.u (r.val.domain.curve.ν z)) (N.ξ q.1 (r.val.domain.curve.ν z))
        (GW.residual 0 (fun i => (FinFam data A i).pulled r.val.domain (vary c q.1) (φ q.1 i))
          (N.coeff q.2) z v) =
      c.transport (r.val.u (r.val.domain.curve.ν z)) (N.ξ q.1 (r.val.domain.curve.ν z))
        (GW.residual (normalizedDbar J r.val.domain.curve.surface r.val.domain.curve.ν (vary c q.1))
          (fun i => (FinFam data A i).pulled r.val.domain (vary c q.1) (φ q.1 i))
          (N.coeff q.2) z v)
    rw [← map_add]; congr 1
    simp only [GW.residual, Pi.add_apply, Pi.zero_apply, zero_add]
  let b : Vertical.Chart N :=
    { toCoordinates := c'
      φ := φ
      extendsMap := hExt'
      F := F
      equation := hF_eq
      differentiable := hF_smooth }
  refine ⟨N, b, (Chart.criterion b).2 ⟨?_, ?_⟩⟩
  · exact (hChart.2 a r ha_eq k₀ p₀ fixedOrder 2 M₀ N c₀ b).1 hreg₀.1
  · intro τ hτ
    obtain ⟨f⟩ : Nonempty (ThickenedMap.Iso a.val r.val) := Quotient.exact ha_eq
    obtain ⟨ψ, hψ⟩ := hτ.1
    let T : MarkedCurve.Iso r.val.domain r.val.domain := ⟨ψ, τ, hψ, hτ.2.1⟩
    let σ : MarkedCurve.Iso a.val.domain a.val.domain := f.hom.trans (T.trans f.hom.symm)
    have hF : ∀ x, f.hom.hom (σ.hom x) = τ (f.hom.hom x) :=
      fun x => f.hom.hom.apply_symm_apply (τ (f.hom.hom x))
    have hσ : σ.hom ∈ thickAut a.val := by
      refine ⟨⟨σ.lift, σ.hom_ν⟩, σ.hom_mark, fun x => ?_, fun i x => ?_⟩
      · refine (f.u_eq _).trans (Eq.trans ?_ (f.u_eq x).symm)
        rw [hF x]; exact hτ.2.2.1 _
      · refine (f.φ_eq i _).trans (Eq.trans ?_ (f.φ_eq i x).symm)
        rw [hF x]; exact hτ.2.2.2 _ _
    have h1 := hreg₀.2 _ hσ
    refine Equiv.ext fun w => ?_
    obtain ⟨x, rfl⟩ : ∃ x, f.hom.hom x = w := ⟨f.hom.hom.symm w, f.hom.hom.apply_symm_apply w⟩
    have h2 := hF x
    rw [h1] at h2
    exact h2.symm

/-- `fredholmCondition` for the extended linearized operator `modelD₀ N b`. -/
private theorem fredholmCondition_modelD₀ (D : GraphMetrics X) (hDM : D.DMCompatible)
    (hatlas : atlas.Holomorphic) (A : Finset Idx)
    (r : StableThickened J β (FinFam data A))
    (N : Vertical.Model r.val fixedOrder 2) (b : Vertical.Chart N) (hb : b.regular) :
    fredholmCondition (modelD₀ (g := g) (n := n) N b) := by
  let D₀ := modelD₀ (g := g) (n := n) N b
  let D_U : N.U →L[ℝ] N.Y := (fderiv ℝ b.F b.center).comp (ContinuousLinearMap.inl ℝ N.U N.E)
  have hsurj_b : Function.Surjective (fderiv ℝ b.F b.center) := ((Chart.criterion b).mp hb).1
  have hsurj_D₀ : Function.Surjective D₀ := fun y => by
    obtain ⟨⟨v, e⟩, hve⟩ := hsurj_b y
    exact ⟨(0, v, e, 0), hve⟩
  have hclosed : IsClosed (Set.range D₀) := by
    rw [hsurj_D₀.range_eq]; exact isClosed_univ
  have hcoker : FiniteDimensional ℝ (N.Y ⧸ LinearMap.range D₀.toLinearMap) := by
    have htop : LinearMap.range D₀.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj_D₀
    haveI : Subsingleton (N.Y ⧸ LinearMap.range D₀.toLinearMap) := by
      rw [htop]; infer_instance
    infer_instance
  obtain ⟨C, hC, hE⟩ := linearizedEstimate M_symp atlas J β D g n hDM hatlas Idx data
    (HighOrder.Basic.proved M_symp atlas J β D g n hDM hatlas Idx data) A r fixedOrder 2 N b
  have hK := sourceCompactness M_symp atlas J β D g n hDM hatlas Idx data A r fixedOrder 2 N
  haveI hfin_kerU : FiniteDimensional ℝ (LinearMap.ker D_U.toLinearMap) :=
    (peetre D_U (fun u => N.H.norm (fixedOrder - 1) 2 (N.H.source (N.ξ u))) C hC hE hK).2
  let π : LinearMap.ker D₀.toLinearMap →ₗ[ℝ] (Base g n × N.E × N.E) :=
    { toFun := fun q => (q.1.1, q.1.2.2.1, q.1.2.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ιK : LinearMap.ker π →ₗ[ℝ] LinearMap.ker D_U.toLinearMap :=
    { toFun := fun q => ⟨q.1.1.2.1, by
        have hker : D₀ q.1.1 = 0 := q.1.2
        have hπ : π q.1 = 0 := q.2
        have he : q.1.1.2.2.1 = 0 := congrArg (fun p => p.2.1) hπ
        change fderiv ℝ b.F b.center (q.1.1.2.1, 0) = 0
        rw [← he]; exact hker⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hιK_inj : Function.Injective ιK := by
    intro q₁ q₂ h
    ext1; ext1
    have hu₁ : q₁.1.1.1 = 0 := congrArg Prod.fst q₁.2
    have hu₂ : q₂.1.1.1 = 0 := congrArg Prod.fst q₂.2
    have he₁ : q₁.1.1.2.2.1 = 0 := congrArg (fun p => p.2.1) q₁.2
    have he₂ : q₂.1.1.2.2.1 = 0 := congrArg (fun p => p.2.1) q₂.2
    have ht₁ : q₁.1.1.2.2.2 = 0 := congrArg (fun p => p.2.2) q₁.2
    have ht₂ : q₂.1.1.2.2.2 = 0 := congrArg (fun p => p.2.2) q₂.2
    have hv : q₁.1.1.2.1 = q₂.1.1.2.1 := congrArg Subtype.val h
    exact Prod.ext (hu₁.trans hu₂.symm)
      (Prod.ext hv (Prod.ext (he₁.trans he₂.symm) (ht₁.trans ht₂.symm)))
  haveI : FiniteDimensional ℝ (Base g n) := Module.Finite.trans ℂ (Base g n)
  haveI : FiniteDimensional ℝ (Base g n × N.E × N.E) := inferInstance
  haveI : FiniteDimensional ℝ (LinearMap.range π) :=
    Module.Finite.of_injective (LinearMap.range π).subtype Subtype.val_injective
  haveI : FiniteDimensional ℝ (LinearMap.ker π) := Module.Finite.of_injective ιK hιK_inj
  have hker : FiniteDimensional ℝ (LinearMap.ker D₀.toLinearMap) := by
    obtain ⟨s₁, hs₁⟩ := Module.Finite.fg_top (R := ℝ) (M := LinearMap.ker π)
    obtain ⟨s₂, hs₂⟩ := Module.Finite.fg_top (R := ℝ) (M := LinearMap.range π)
    let lift : LinearMap.range π → LinearMap.ker D₀.toLinearMap := fun y => Classical.choose y.2
    have hlift : ∀ y, π (lift y) = y.1 := fun y => Classical.choose_spec y.2
    classical
    let s : Finset (LinearMap.ker D₀.toLinearMap) := s₁.image Subtype.val ∪ s₂.image lift
    let S : Submodule ℝ (LinearMap.ker D₀.toLinearMap) := Submodule.span ℝ (s : Set _)
    refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
    have hπx_mem : π x ∈ Submodule.map π S := by
      have h1 : (⟨π x, ⟨x, rfl⟩⟩ : LinearMap.range π) ∈ Submodule.span ℝ (s₂ : Set _) := by
        rw [hs₂]; trivial
      have h2 := Submodule.mem_map_of_mem (f := (LinearMap.range π).subtype) h1
      rw [Submodule.map_span] at h2
      refine Submodule.span_le.mpr ?_ h2
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨lift y, Submodule.subset_span ?_, hlift y⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem lift (Finset.mem_coe.mp hy)))
    obtain ⟨x', hx'S, hx'π⟩ := hπx_mem
    have hmem_ker : x - x' ∈ LinearMap.ker π := by
      simp [LinearMap.mem_ker, hx'π]
    have hsub_mem : x - x' ∈ S := by
      have h1 : (⟨x - x', hmem_ker⟩ : LinearMap.ker π) ∈ Submodule.span ℝ (s₁ : Set _) := by
        rw [hs₁]; trivial
      have h2 := Submodule.mem_map_of_mem (f := (LinearMap.ker π).subtype) h1
      rw [Submodule.map_span] at h2
      refine Submodule.span_le.mpr ?_ h2
      rintro _ ⟨u, hu, rfl⟩
      exact Submodule.subset_span
        (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val (Finset.mem_coe.mp hu))))
    have hadd : x = (x - x') + x' := (sub_add_cancel x x').symm
    rw [hadd]
    exact S.add_mem hsub_mem hx'S
  exact ⟨hclosed, hker, hcoker⟩

end FixedModel

theorem proved : FixedModelStage := by
  intro V X _ _ _ _ M_symp atlas J β D g n hDM hatlas Idx _ data
    hChart _ _ c _ τ _ _ A
  dsimp only
  intro _ _ _ r hr_loc _hr_smooth
  refine ⟨fixedModel_exists M_symp atlas J β data hatlas A (hChart A) r hr_loc, fun N b hb => ?_⟩
  have hFredD₀ := fredholmCondition_modelD₀ M_symp atlas J β data D hDM hatlas A r N b hb
  have hComp₀ := isCompactOperator_C₀_sub_D₀ (W := M_symp) (atlas := atlas) (J := J) (β := β)
    (g := g) (n := n) D hDM data hatlas A r N b
  have hFredC₀ : fredholmCondition (modelC₀ (g := g) (n := n) N b) := by
    have hadd : modelD₀ (g := g) (n := n) N b +
        (modelC₀ (g := g) (n := n) N b - modelD₀ (g := g) (n := n) N b) =
        modelC₀ (g := g) (n := n) N b := add_sub_cancel _ _
    rw [← hadd]
    exact fredholmCondition_add_compact _ _ hFredD₀ hComp₀
  exact ⟨{
    J₀ := (modelProductComplexStruct (g := g) (n := n) N).1
    K₀ := (modelTargetComplexStruct N).1
    D₀ := modelD₀ (g := g) (n := n) N b
    C₀ := modelC₀ (g := g) (n := n) N b
    hD₀ := modelD₀_apply N b
    hC₀ := modelC₀_spec N b
    hJ₀ := (modelProductComplexStruct (g := g) (n := n) N).2
    hK₀ := (modelTargetComplexStruct N).2
    hFredD₀ := hFredD₀
    hFredC₀ := hFredC₀
    hComp₀ := hComp₀
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model.Main
end
