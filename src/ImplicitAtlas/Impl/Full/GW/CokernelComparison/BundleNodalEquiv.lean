import ImplicitAtlas.Impl.Full.GW.CokernelComparison.BundleNodalCont

/-!
# Identification of `SourceBanach`/`FormBanach` with `Model a 6 2` and the nodal Fredholm operator

1. Identifies `SourceBanach M₆.H 6 2` with `M₆.U` and `M₆.Y` with `FormBanach M₆.H 6 2`.
2. For any nodal curve `a.domain.curve`, identifies `M₆.U` with the closed finite-codimensional
   nodal subspace `L ⊆ W` of the pullback bundle `B`, and pulls back `restrictedOperator D_B L`
   to a Fredholm operator `D_M : M₆.U →L[ℝ] M₆.Y` satisfying `(B.localOperator b).WeakEquation`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

set_option maxHeartbeats 800000 in
/-- Builds the pullback bundle `B`, target realization `RY`, and a Fredholm operator
`D_M : M₆.U →L[ℝ] M₆.Y` acting as `B.localOperator` on `sourceSec M₆ B e` for ANY nodal curve. -/
theorem exists_nodal_fredholm_op (M₆ : Model a 6 2) :
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    letI : FiniteDimensional ℝ V := J.ac.finite
    letI := M₆.un; letI := M₆.us; letI := M₆.yn; letI := M₆.ys
    ∃ (A : Type) (_ : Fintype A)
      (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
      (e : ∀ (_ : A) (z : a.domain.curve.N),
        (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
      (center : A → X) (basePt : A → a.domain.curve.N)
      (_hFsm : B.F.IsSmooth)
      (_hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
        ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
      (_hframe : ∀ b z, z ∈ (B.S.chart b).source →
        a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
        ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
          (a.u (a.domain.curve.ν z)) ((fr V).symm v))
      (_hchart_holo : ∀ b : A,
        (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
          B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
        (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
          (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y)))
      (_hJ : ∀ b z, z ∈ (B.S.chart b).source → ∀ v,
        e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) =
          J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v))
      (RY : SobolevRealization B.S B.F 5 2 M₆.Y)
      (D_M : M₆.U →L[ℝ] M₆.Y),
      RY.sec = targetSec M₆ B e ∧
      fredholmCondition D_M ∧
      ∀ (u : M₆.U) (b : A),
        (B.localOperator b).WeakEquation (B.S.core b) (sourceSec M₆ B e u b) (RY.sec (D_M u) b) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI : TopologicalSpace a.domain.curve.N := a.domain.curve.surface.top
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  letI : CompactSpace a.domain.curve.N := a.domain.curve.surface.compact
  letI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  letI := M₆.un; letI := M₆.us; letI := M₆.uc; letI := M₆.yn; letI := M₆.ys; letI := M₆.yc
  have hk6 : IsStandingOrder 6 := by unfold IsStandingOrder; norm_num
  obtain ⟨A, fA, B, e, center, basePt, _, hFsm, hchart, hframe, hchart_holo, _, htrans, hJ⟩ :=
    exists_pullbackBundle J a.domain.curve a.u a.smooth
  let RY : SobolevRealization B.S B.F 5 2 M₆.Y :=
    realizeTarget hk6 M₆ B e center basePt hFsm hchart hchart_holo hframe htrans hJ
  have hAn := CompactFredholm.proved.1 a.domain.curve.N A (Fin (Module.finrank ℝ V)) B 6 hk6
  obtain ⟨W_B, _, _, _, ⟨RW⟩⟩ := (hAn.2.1 hk6).1
  obtain ⟨D_B, hD_B, _⟩ := hAn.2.2.2.1 hk6 W_B M₆.Y RW RY
  -- Build the node pairs `nd` with `ℓ = 0` marked points.
  obtain ⟨nd, _, _, _, hnd_eq, hnd_cov, hnd_glue, _, _⟩ :=
    exists_incidence (ℓ := 0) B.S e Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩ Fin.elim0 (fun i => i.elim0)
  have hPt := hAn.2.2.1 hk6 W_B RW
  choose evP hevP using fun i : Fin a.domain.curve.numNodes =>
    hPt (nd i).plusChart (nd i).plus (nd i).mem_plus
  choose evM hevM using fun i : Fin a.domain.curve.numNodes =>
    hPt (nd i).minusChart (nd i).minus (nd i).mem_minus
  have hLow := (hAn.2.2.2.2.2 hk6 W_B M₆.Y RW RY D_B hD_B).2
    (Fin a.domain.curve.numNodes) (Fin 0) nd Fin.elim0 Fin.elim0 evP evM Fin.elim0
    hevP hevM (fun i => i.elim0)
  let L := continuousNodalSubspace nd evP evM Fin.elim0 Fin.elim0
  have hL_closed : IsClosed (L : Set W_B) := hLow.2.1.1
  haveI : CompleteSpace L := hL_closed.completeSpace_coe
  have hL_fred : fredholmCondition (restrictedOperator D_B L) := hLow.2.2
  -- Build `Φ_S : M₆.U ≃L[ℝ] L` using `source_to_bundle_bound`, `bundle_to_source_bound`, and `node_cover`.
  have hup := source_to_bundle_bound M₆ B e center hchart hframe
  have hdn := bundle_to_source_bound M₆ B e center hchart hframe
  obtain ⟨c₁W, c₂W, hc₁W, hc₂W, hRW_norm⟩ := RW.norm_equiv
  have hS_atlas := smoothNormalizedAtlas_of_bundle B hFsm
    (fun b => ⟨(hchart b).1, (hchart b).2.1.continuousOn, (hchart b).2.2.continuousOn⟩)
  have hlaws : SectionValueLaws B.S B.T 6 2 :=
    (sectionPointAnalysis B.S B.T hS_atlas.1 6 2 isSobolevExponent_two (pointwise_of_standing hk6).1).1
  have hsrc_mem : ∀ u : M₆.U, sourceSec M₆ B e u ∈ sobolevSections B.S B.T 6 2 := fun u =>
    ⟨sourceSec_compatible M₆ B e htrans u, (hup.choose_spec.2 u).1⟩
  have hsrc_cont : ∀ (u : M₆.U) (b : A), ContinuousOn (sourceSec M₆ B e u b) (B.S.core b) :=
    sourceSec_continuousOn M₆ B e center hchart hframe
  -- For every `u : M₆.U`, `RW.surj` gives a unique `w ∈ W_B` with `RW.sec w =ᵐ sourceSec u`, and `w ∈ L`.
  have hfwd_ex : ∀ u : M₆.U, ∃ w : L, ∀ b, RW.sec w.1 b =ᵐ[volume.restrict (B.S.core b)] sourceSec M₆ B e u b := by
    intro u
    obtain ⟨w, hw⟩ := RW.surj (sourceSec M₆ B e u) (hsrc_mem u)
    have hpt_w := sourceSec_pointValue M₆ B e htrans hS_atlas.1 hsrc_cont u (RW.sec w) (RW.mem w).1 hw
    have hwL : w ∈ L := (mem_continuousNodalSubspace _ _ _ _ _ _).2 ⟨fun i => by
      have hP : evP i w = (e (nd i).plusChart (nd i).plus).symm (M₆.ξ u (a.domain.curve.ν (nd i).plus)) :=
        pointValue_unique (hevP i w) (hpt_w _ _ (nd i).mem_plus)
      have hM : evM i w = (e (nd i).minusChart (nd i).minus).symm (M₆.ξ u (a.domain.curve.ν (nd i).minus)) :=
        pointValue_unique (hevM i w) (hpt_w _ _ (nd i).mem_minus)
      rw [hP, hM]
      apply (e (nd i).minusChart (nd i).minus).injective
      refine (hnd_glue i _).trans (((e (nd i).plusChart (nd i).plus).apply_symm_apply _).trans ?_)
      have hνeq := hnd_eq i
      have hξeq : (M₆.ξ u (a.domain.curve.ν (nd i).plus) : V) = M₆.ξ u (a.domain.curve.ν (nd i).minus) := by
        generalize a.domain.curve.ν (nd i).plus = c₁ at hνeq ⊢; subst hνeq; rfl
      exact hξeq.trans ((e (nd i).minusChart (nd i).minus).apply_symm_apply _).symm, fun j => j.elim0⟩
    exact ⟨⟨w, hwL⟩, hw⟩
  choose fwd_fun hfwd_ae using hfwd_ex
  let Φ_S : M₆.U →L[ℝ] L := LinearMap.mkContinuous
    { toFun := fwd_fun
      map_add' := fun u₁ u₂ => Subtype.ext (sub_eq_zero.1 (RW.inj _ fun b => by
        filter_upwards [hfwd_ae (u₁ + u₂) b, hfwd_ae u₁ b, hfwd_ae u₂ b] with y h12 h1 h2
        change (RW.sec ((fwd_fun (u₁ + u₂)).1 - ((fwd_fun u₁).1 + (fwd_fun u₂).1)) b y) = 0
        rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, Pi.sub_apply, Pi.add_apply, h12, h1, h2]
        simp [sourceSec, map_add]))
      map_smul' := fun r u => Subtype.ext (sub_eq_zero.1 (RW.inj _ fun b => by
        filter_upwards [hfwd_ae (r • u) b, hfwd_ae u b] with y hr h1
        change (RW.sec ((fwd_fun (r • u)).1 - r • (fwd_fun u).1) b y) = 0
        rw [map_sub, _root_.map_smul, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, hr, h1]
        simp [sourceSec, _root_.map_smul])) }
    (c₁W⁻¹ * hup.choose)
    (fun u => by
      change ‖(fwd_fun u).1‖ ≤ c₁W⁻¹ * hup.choose * ‖u‖
      have h1 := (hRW_norm (fwd_fun u).1).1
      have hnorm_eq : sobolevNorm B.S 6 2 (RW.sec (fwd_fun u).1) = sobolevNorm B.S 6 2 (sourceSec M₆ B e u) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
          (chartCalculus.1 (B.S.core b) (B.S.isOpen_core b) 6 2 isSobolevExponent_two _ _
            (by filter_upwards [hfwd_ae u b] with y hy; exact congrFun hy j) ((RW.mem _).2 b j)).2.2
      rw [hnorm_eq] at h1
      have h2 := (hup.choose_spec.2 u).2
      calc ‖(fwd_fun u).1‖ = c₁W⁻¹ * (c₁W * ‖(fwd_fun u).1‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁W.ne', one_mul]
        _ ≤ c₁W⁻¹ * (hup.choose * ‖u‖) := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hc₁W.le)
        _ = c₁W⁻¹ * hup.choose * ‖u‖ := by ring)
  have hΦ_inj : Function.Injective Φ_S := fun u₁ u₂ heq => by
    have h0 : ∀ b, sourceSec M₆ B e (u₁ - u₂) b =ᵐ[volume.restrict (B.S.core b)] 0 := fun b => by
      have hae1 := hfwd_ae u₁ b; have hae2 := hfwd_ae u₂ b
      rw [show (fwd_fun u₁).1 = (fwd_fun u₂).1 from congrArg Subtype.val heq] at hae1
      filter_upwards [hae1, hae2] with y h1 h2
      have hsub : sourceSec M₆ B e (u₁ - u₂) b y = sourceSec M₆ B e u₁ b y - sourceSec M₆ B e u₂ b y := by
        simp [sourceSec, map_sub]
      exact hsub.trans (by rw [← h1, ← h2, sub_self]; rfl)
    have hzero_n : sobolevNorm B.S 6 2 (sourceSec M₆ B e (u₁ - u₂)) = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun j _ =>
        ((chartCalculus.1 (B.S.core b) (B.S.isOpen_core b) 6 2 isSobolevExponent_two _ _
          (by filter_upwards [h0 b] with y hy; exact congrFun hy j) ((hsrc_mem (u₁ - u₂)).2 b j)).2.2).trans
          (chartNorm_zero (B.S.core b) (B.S.isOpen_core b) 6 2 isSobolevExponent_two)
    have hle := (hdn.choose_spec.2 (M₆.ξ (u₁ - u₂)) (hup.choose_spec.2 (u₁ - u₂)).1).2.1
    rw [← M₆.snorm] at hle
    change ‖u₁ - u₂‖ ≤ hdn.choose * sobolevNorm B.S 6 2 (sourceSec M₆ B e (u₁ - u₂)) at hle
    rw [hzero_n, mul_zero] at hle
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
  have hΦ_surj : Function.Surjective Φ_S := by
    intro ⟨w, hwL⟩
    obtain ⟨val, hval, hcompat, hcont, hae⟩ := exists_continuous_section_rep hlaws (RW.mem w)
    let evalN : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) := fun z =>
      let b0 := Classical.choose (B.S.cover z)
      e b0 z (val b0 z)
    have heval_eq : ∀ b z, z ∈ (B.S.chart b).source → evalN z = e b z (val b z) := fun b z hz => by
      have hb0 := Classical.choose_spec (B.S.cover z)
      dsimp only [evalN]
      rw [← htrans _ b z hb0 hz, ← hcompat _ b z hb0 hz]
    have hmatch : ∀ z₁ z₂ : a.domain.curve.N, a.domain.curve.ν z₁ = a.domain.curve.ν z₂ → evalN z₁ = evalN z₂ := by
      intro z₁ z₂ hν
      by_cases hne : z₁ = z₂
      · subst hne; rfl
      · obtain ⟨i, hi⟩ := node_cover nd hnd_eq hnd_cov z₁ z₂ hne hν
        have hm := ((mem_continuousNodalSubspace _ _ _ _ _ _).1 hwL).1 i
        have hv1 : val (nd i).plusChart (nd i).plus = evP i w :=
          pointValue_unique (hval _ _ (nd i).mem_plus) (hevP i w)
        have hv2 : val (nd i).minusChart (nd i).minus = evM i w :=
          pointValue_unique (hval _ _ (nd i).mem_minus) (hevM i w)
        have heq_nd : evalN (nd i).plus = evalN (nd i).minus := by
          rw [heval_eq _ _ (nd i).mem_plus, heval_eq _ _ (nd i).mem_minus, hv1, hv2, ← hm]
          exact (hnd_glue i _).symm
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq_nd
        · exact heq_nd.symm
    let v : Directions a := fun c => evalN (Classical.choose (a.domain.curve.ν_surjective c))
    have hv_eq : ∀ b z, z ∈ (B.S.chart b).source → (e b z).symm (v (a.domain.curve.ν z)) = val b z := by
      intro b z hz
      have h1 : v (a.domain.curve.ν z) = evalN z :=
        hmatch _ z (Classical.choose_spec (a.domain.curve.ν_surjective (a.domain.curve.ν z)))
      rw [h1, heval_eq b z hz, (e b z).symm_apply_apply]
    let vf : SectionFamily A (Fin (Module.finrank ℝ V)) :=
      fun b y => (e b ((B.S.chart b).symm y)).symm (v (a.domain.curve.ν ((B.S.chart b).symm y)))
    have hvf_eq : ∀ b, ∀ y ∈ (B.S.chart b).target, vf b y = val b ((B.S.chart b).symm y) :=
      fun b y hy => hv_eq b _ ((B.S.chart b).map_target hy)
    have hvf_ae : ∀ b, vf b =ᵐ[volume.restrict (B.S.core b)] RW.sec w b := fun b =>
      Filter.EventuallyEq.trans
        (ae_restrict_of_forall_mem (B.S.isOpen_core b).measurableSet fun y hy =>
          hvf_eq b y ((B.S.relCompact_core b).2 (subset_closure hy)))
        (hae b)
    have hvf_sob : ∀ b, IsChartSobolevVec (B.S.core b) 6 2 (vf b) := fun b j =>
      (chartCalculus.1 (B.S.core b) (B.S.isOpen_core b) 6 2 isSobolevExponent_two _ _
        (by filter_upwards [(hvf_ae b).symm] with y hy; exact congrFun hy j) ((RW.mem w).2 b j)).1
    have hvf_cont : ∀ b, ContinuousOn (vf b) (B.S.chart b).target := fun b => (hcont b).congr (hvf_eq b)
    have hH_sob : M₆.H.sobolev 6 2 (M₆.H.source v) := fun ic j => by
      rw [ofReal_two]
      exact ⟨(hdn.choose_spec.2 v hvf_sob).1 ic j, (hdn.choose_spec.2 v hvf_sob).2.2 hvf_cont ic j⟩
    obtain ⟨u, hu⟩ := (M₆.source v).2 hH_sob
    refine ⟨u, Subtype.ext (sub_eq_zero.1 (RW.inj _ fun b => ?_))⟩
    filter_upwards [hfwd_ae u b, hvf_ae b] with y h1 h2
    have hsec_eq : sourceSec M₆ B e u b y = vf b y := by simp [sourceSec, vf, hu]
    change RW.sec ((fwd_fun u).1 - w) b y = 0
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, h1, hsec_eq, h2, sub_self]
  let eS : M₆.U ≃L[ℝ] L :=
    ContinuousLinearEquiv.ofBijective Φ_S (LinearMap.ker_eq_bot.2 hΦ_inj) (LinearMap.range_eq_top.2 hΦ_surj)
  let D_M : M₆.U →L[ℝ] M₆.Y := (restrictedOperator D_B L).comp eS.toContinuousLinearMap
  have hD_M_fred : fredholmCondition D_M := fredholmCondition_comp_equiv (restrictedOperator D_B L) eS hL_fred
  refine ⟨A, fA, B, e, center, basePt, hFsm, hchart, hframe, hchart_holo, hJ, RY, D_M, rfl, hD_M_fred,
    fun u b => ?_⟩
  have hweak := hD_B (eS u).1 b
  exact weakEquation_congr (B.localOperator b) (B.S.isOpen_core b) hweak (hfwd_ae u b) EventuallyEq.rfl

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
