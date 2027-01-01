import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.KernelSignSplit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth regular zero-set chart compatible with `RegularCase.test_coordinates` -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

section ZeroChartModel

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

private theorem normed_t2Space (X : Type) [NormedAddCommGroup X] : T2Space X :=
  ⟨fun x y hxy => by
    have hd : 0 < dist x y := dist_pos.mpr hxy
    exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith),
      Set.disjoint_left.mpr fun z hzx hzy => by
        have := dist_triangle_left x y z; rw [Metric.mem_ball] at hzx hzy; linarith⟩⟩

private def toCLE {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (e : X ≃ₗ[ℝ] Y) : X ≃L[ℝ] Y :=
  letI : T2Space X := normed_t2Space X
  letI : T2Space Y := normed_t2Space Y
  { e with
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

private theorem smoothLocalInverse_at {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (f : X → Y) (a : X) (C : X ≃L[ℝ] Y) (hstrict : HasStrictFDerivAt f (C : X →L[ℝ] Y) a)
    (hsm : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z) :
    ∃ (W : Set X) (hWo : IsOpen W), a ∈ W ∧
      ContDiffOn ℝ ∞ ((hstrict.toPartialHomeomorph f).restrOpen W hWo).symm
        ((hstrict.toPartialHomeomorph f).restrOpen W hWo).target := by
  have hfa := hsm.self_of_nhds
  have hc : ContinuousAt (fderiv ℝ f) a := (hfa.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hi : ∀ᶠ z in 𝓝 a, Function.Injective (fderiv ℝ f z) :=
    hc.preimage_mem_nhds ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).mem_nhds
      (show Function.Injective (fderiv ℝ f a) by rw [hstrict.hasFDerivAt.fderiv]; exact C.injective))
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.mp (hsm.and hi)
  refine ⟨W, hWo, haW, fun y hy => ?_⟩
  let r := (hstrict.toPartialHomeomorph f).restrOpen W hWo
  have hz : r.symm y ∈ r.source := r.map_target hy
  obtain ⟨hs, hi'⟩ := hW (((hstrict.toPartialHomeomorph f).restrOpen_source W hWo ▸ hz).2)
  have hsurj : Function.Surjective (fderiv ℝ f (r.symm y)).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank C.toLinearEquiv.finrank_eq).mp hi'
  let D : X ≃L[ℝ] Y := toCLE (LinearEquiv.ofBijective (fderiv ℝ f (r.symm y)).toLinearMap ⟨hi', hsurj⟩)
  have hDeq : (D : X →L[ℝ] Y) = fderiv ℝ f (r.symm y) := by ext v; rfl
  have hD : HasFDerivAt f (D : X →L[ℝ] Y) (r.symm y) := hDeq ▸ (hs.differentiableAt (by norm_num)).hasFDerivAt
  have hh : ⇑r = f := hstrict.toPartialHomeomorph_coe
  exact (r.contDiffAt_symm hy (hh ▸ hD) (hh ▸ hs)).contDiffWithinAt

omit [T2Space B] in
/-- At any zero `x` of a regular section `s`, construct a smooth coordinate splitting `(P, L)` and
a smooth `zeroChart` `φ_x` on `Metric.ball 0 δ` compatible with `RegularCase.estimate_open` and
`RegularCase.test_coordinates`, plus an open orientation-constancy neighborhood `U_or`. -/
theorem exists_smooth_zeroChart_data
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (hor : VFC.orientedPair oB oE)
    (s : VFC.Sec n r E) {d : ℕ} (hdr : d + r = n) (hs : VFC.regular s) (x : ↥(VFC.zeros s)) :
    let c := chartAt (VFC.Rn n) x.val
    let e₀ := trivializationAt (VFC.Rn r) E x.val
    let sE := VFC.frameSign (EuclideanSpace.basisFun (Fin r) ℝ).toBasis (VFC.fibreOrientation oE x.val)
    let sB := VFC.frameSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (oB x.val)
    ∃ (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn d)) (L : VFC.Rn n ≃L[ℝ] VFC.Rn n)
      (δ : ℝ) (_ : 0 < δ) (φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s)) (U_or : Opens B),
      x.val ∈ P.source ∧ P x.val = 0 ∧ x.val ∈ U_or ∧
      (∀ z ∈ P.source, z ∈ c.source ∧ z ∈ e₀.baseSet ∧
        (P z).1 = (e₀ ((asBundleSection s).toMap r z)).2 ∧ ((P z).1 = 0 ↔ z ∈ VFC.zeros s)) ∧
      (∀ z ∈ U_or, ∀ (he : z ∈ e₀.baseSet) (hb : z ∈ c.source),
        Orientation.map (Fin r) (e₀.continuousLinearEquivAt ℝ z he).toLinearEquiv (oE z) =
          VFC.fibreOrientation oE x.val ∧
        Orientation.map (Fin n) ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt
          ℝ z hb).toLinearEquiv (oB z) = oB x.val) ∧
      φ.source = Metric.ball (0 : VFC.Rn d) δ ∧
      (∀ u ∈ φ.source, (φ u).val ∈ P.source ∧ P (φ u).val = (0, u)) ∧
      (∀ z ∈ φ.target, z.val ∈ P.source ∧ φ.symm z = (P z.val).2) ∧
      VFC.zeroChart oB oE s x φ (Frame.detSign L * sE * sB) ∧
      ∃ (Q : PartialHomeomorph (VFC.Rn n) (VFC.Rn r × VFC.Rn d))
        (M : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn d)),
        L = M.trans (linearBlocks r d hdr).symm ∧
        (∀ z ∈ P.source, P z = Q (c z)) ∧
        HasStrictFDerivAt Q (M : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn d)) (c x.val) := by
  intro c e₀ sE sB
  have hxc : x.val ∈ c.source := mem_chart_source _ _
  have hxe : x.val ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hxF : sectionInChart s x (c x.val) = 0 := by
    change (e₀ (TotalSpace.mk' (VFC.Rn r) (c.symm (c x.val)) (s (c.symm (c x.val))))).2 = 0
    rw [c.left_inv hxc]
    change e₀.continuousLinearEquivAt ℝ x.val hxe (s x.val) = 0
    rw [show s x.val = 0 from x.2, map_zero]
  have hF_ev : ∀ᶠ z in 𝓝 (c x.val), ContDiffAt ℝ ∞ (sectionInChart s x) z := by
    have hmem : c.target ∩ c.symm ⁻¹' e₀.baseSet ∈ 𝓝 (c x.val) :=
      Filter.inter_mem (c.open_target.mem_nhds (c.map_source hxc))
        ((c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source hxc))).preimage_mem_nhds
          (e₀.open_baseSet.mem_nhds (by rw [c.left_inv hxc]; exact hxe)))
    filter_upwards [hmem] with z hz
    have hc : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm z :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.1)
    exact PhaseOne.contDiffAt_fibre_comp x.val
      (fun w => TotalSpace.mk' (VFC.Rn r) (c.symm w) (s (c.symm w)))
      ((s.contMDiff_toFun _).comp _ hc) hz.2
  have hF : ContDiffAt ℝ ∞ (sectionInChart s x) (c x.val) := hF_ev.self_of_nhds
  have hFd : fderiv ℝ (sectionInChart s x) (c x.val) = VFC.vertical s x.val := rfl
  obtain ⟨K, hK⟩ := kernel_split (fderiv ℝ (sectionInChart s x) (c x.val)) (hs x.val x.2) hdr
  let M : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn d) :=
    toCLE (LinearEquiv.ofBijective ((fderiv ℝ (sectionInChart s x) (c x.val)).prod K).toLinearMap hK)
  let G : VFC.Rn n → VFC.Rn r × VFC.Rn d := fun z => (sectionInChart s x z, K z - K (c x.val))
  have hG_ev : ∀ᶠ z in 𝓝 (c x.val), ContDiffAt ℝ ∞ G z :=
    hF_ev.mono fun z hz => hz.prod (K.contDiff.contDiffAt.sub contDiffAt_const)
  have hMeq : (M : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn d)) = (fderiv ℝ (sectionInChart s x) (c x.val)).prod K := by
    ext z <;> rfl
  have hG_sd : HasStrictFDerivAt G (M : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn d)) (c x.val) := by
    rw [hMeq]; exact (hF.hasStrictFDerivAt (by simp)).prod (K.hasStrictFDerivAt.sub_const _)
  have hG0 : G (c x.val) = 0 := Prod.ext hxF (sub_self _)
  obtain ⟨W_sm, hW_open, hxW_sm, hQ_cdOn⟩ := smoothLocalInverse_at G (c x.val) M hG_sd hG_ev
  let Q := (hG_sd.toPartialHomeomorph G).restrOpen W_sm hW_open
  let P := (c.restrOpen e₀.baseSet e₀.open_baseSet).trans Q
  let L := M.trans (linearBlocks r d hdr).symm
  have hP_src : ∀ z ∈ P.source, z ∈ c.source ∧ z ∈ e₀.baseSet ∧ P z = Q (c z) ∧
      (P z).1 = (e₀ ((asBundleSection s).toMap r z)).2 ∧ ((P z).1 = 0 ↔ z ∈ VFC.zeros s) := fun z hz => by
    have hf1 : (P z).1 = (e₀ ((asBundleSection s).toMap r z)).2 := by
      change (e₀ (TotalSpace.mk' (VFC.Rn r) (c.symm (c z)) (s (c.symm (c z))))).2 = _; rw [c.left_inv hz.1.1]; rfl
    exact ⟨hz.1.1, hz.1.2, rfl, hf1, by rw [hf1]; exact (e₀.continuousLinearEquivAt ℝ z hz.1.2).map_eq_zero_iff⟩
  have hxQ : c x.val ∈ Q.source := ⟨hG_sd.mem_toPartialHomeomorph_source, hxW_sm⟩
  have h0_tgt : (0 : VFC.Rn r × VFC.Rn d) ∈ P.target := hG0 ▸ P.map_source ⟨⟨hxc, hxe⟩, hxQ⟩
  have hEv : ∀ᶠ u : VFC.Rn d in 𝓝 0, (0, u) ∈ P.target :=
    (continuous_const.prod_mk continuous_id).continuousAt.eventually (P.open_target.mem_nhds h0_tgt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hEv
  have hmemZ : ∀ u ∈ Metric.ball (0 : VFC.Rn d) δ, P.symm (0, u) ∈ VFC.zeros s := fun u hu =>
    (hP_src _ (P.map_target (hball u hu))).2.2.2.2.mp (by rw [P.right_inv (hball u hu)])
  let φ : PartialHomeomorph (VFC.Rn d) ↥(VFC.zeros s) :=
    { toFun := fun u => if h : u ∈ Metric.ball (0 : VFC.Rn d) δ then ⟨P.symm (0, u), hmemZ u h⟩ else x
      invFun := fun z => (P z.val).2
      source := Metric.ball (0 : VFC.Rn d) δ
      target := {z : ↥(VFC.zeros s) | z.val ∈ P.source ∧ (P z.val).2 ∈ Metric.ball (0 : VFC.Rn d) δ}
      map_source' := fun u hu => by
        simp only [Set.mem_setOf_eq, dif_pos hu]
        exact ⟨P.map_target (hball u hu), by rw [P.right_inv (hball u hu)]; exact hu⟩
      map_target' := fun z hz => hz.2
      left_inv' := fun u hu => by simp only [dif_pos hu]; rw [P.right_inv (hball u hu)]
      right_inv' := fun z hz => by
        simp only [dif_pos hz.2]; apply Subtype.ext; dsimp only
        have h1 : (P z.val).1 = 0 := (hP_src z.val hz.1).2.2.2.2.mpr z.2
        have hpair : ((0 : VFC.Rn r), (P z.val).2) = P z.val := Prod.ext h1.symm rfl
        rw [hpair, P.left_inv hz.1]
      open_source := Metric.isOpen_ball
      open_target := isOpen_iff_mem_nhds.mpr fun z hz => by
        have h1 : {w : ↥(VFC.zeros s) | w.val ∈ P.source} ∈ 𝓝 z :=
          (P.open_source.preimage continuous_subtype_val).mem_nhds hz.1
        have hcont : ContinuousAt (fun w : ↥(VFC.zeros s) => (P w.val).2) z :=
          continuous_snd.continuousAt.comp
            ((P.continuousOn.continuousAt (P.open_source.mem_nhds hz.1)).comp continuous_subtype_val.continuousAt)
        exact Filter.inter_mem h1 (hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz.2))
      continuousOn_toFun := fun u hu => by
        refine ContinuousAt.continuousWithinAt ?_
        have hcont : ContinuousAt (fun v : VFC.Rn d => P.symm (0, v)) u :=
          (P.symm.continuousOn.continuousAt (P.open_target.mem_nhds (hball u hu))).comp
            ((continuous_const.prod_mk continuous_id).continuousAt)
        have hcont_val : ContinuousAt (fun v : VFC.Rn d =>
            (if h : v ∈ Metric.ball (0 : VFC.Rn d) δ then (⟨P.symm (0, v), hmemZ v h⟩ : ↥(VFC.zeros s)) else x).val) u :=
          hcont.congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun v hv => by simp only [dif_pos hv])
        exact (Topology.IsInducing.subtypeVal.continuousAt_iff).2 hcont_val
      continuousOn_invFun := fun z hz =>
        (continuous_snd.continuousAt.comp
          ((P.continuousOn.continuousAt (P.open_source.mem_nhds hz.1)).comp
            continuous_subtype_val.continuousAt)).continuousWithinAt }
  have hφ0 : φ 0 = x := by
    have h0 : (0 : VFC.Rn d) ∈ Metric.ball (0 : VFC.Rn d) δ := Metric.mem_ball_self hδ
    apply Subtype.ext
    change (if h : (0 : VFC.Rn d) ∈ Metric.ball 0 δ then (⟨P.symm (0, 0), hmemZ 0 h⟩ : ↥(VFC.zeros s)) else x).val = x.val
    rw [dif_pos h0]; exact (congrArg P.symm hG0.symm).trans (P.left_inv ⟨⟨hxc, hxe⟩, hxQ⟩)
  have hφ_sm : ContMDiffOn 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun u => (φ u).val) φ.source := by
    intro u hu
    have hQsm : ContDiffAt ℝ ∞ (fun v : VFC.Rn d => Q.symm (0, v)) u :=
      (hQ_cdOn.contDiffAt (Q.open_target.mem_nhds (hball u hu).1)).comp u (contDiffAt_const.prod contDiffAt_id)
    have hcs : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm (Q.symm (0, u)) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hball u hu).2.1)
    have hcomp : ContMDiffAt 𝓘(ℝ, VFC.Rn d) 𝓘(ℝ, VFC.Rn n) ∞ (fun v => c.symm (Q.symm (0, v))) u :=
      hcs.comp u hQsm.contMDiffAt
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    change (if h : v ∈ Metric.ball 0 δ then (⟨P.symm (0, v), hmemZ v h⟩ : ↥(VFC.zeros s)) else x).val = c.symm (Q.symm (0, v))
    rw [dif_pos hv]; rfl
  have hφ_deriv : fderiv ℝ (fun u => c (φ u).val) 0 =
      M.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (VFC.Rn r) (VFC.Rn d)) := by
    have hev : (fun u => c (φ u).val) =ᶠ[𝓝 (0 : VFC.Rn d)] (fun u => Q.symm (0, u)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu
      change c (if h : u ∈ Metric.ball 0 δ then (⟨P.symm (0, u), hmemZ u h⟩ : ↥(VFC.zeros s)) else x).val = Q.symm (0, u)
      rw [dif_pos hu]
      have hs' := P.map_target (hball u hu)
      have h1 := (hP_src _ hs').2.2.1; rw [P.right_inv (hball u hu)] at h1
      exact (Q.left_inv hs'.2).symm.trans (congrArg Q.symm h1.symm)
    rw [hev.fderiv_eq]
    have hQinv_sd : HasStrictFDerivAt Q.symm (M.symm : VFC.Rn r × VFC.Rn d →L[ℝ] VFC.Rn n) 0 := by
      rw [← hG0]; exact hG_sd.to_localInverse
    exact (hQinv_sd.hasFDerivAt.comp 0 (ContinuousLinearMap.inr ℝ (VFC.Rn r) (VFC.Rn d)).hasFDerivAt).fderiv
  have hks : VFC.kernelSign (m := n) (VFC.vertical s x.val)
      (fderiv ℝ (fun u => c (φ u).val) 0) (oB x.val) (VFC.fibreOrientation oE x.val)
      (Frame.detSign L * sE * sB) := by
    rw [hφ_deriv]
    exact kernelSign_of_split hdr (VFC.vertical s x.val) M (fun z => rfl) (oB x.val) (VFC.fibreOrientation oE x.val)
  obtain ⟨κE, hκE⟩ := Frame.locally_const oE hor.2 e₀ x.val hxe
  let tB := trivializationAt (VFC.Rn n) (TangentFibre n B) x.val
  let oT : ∀ z : B, Orientation ℝ (TangentFibre n B z) (Fin n) := fun z => oB z
  obtain ⟨κB, hκB⟩ := Frame.locally_const oT hor.1 tB x.val hxc
  have hκE_eq : κE = VFC.fibreOrientation oE x.val := (hκE.self_of_nhds hxe).symm
  have hκB_eq : κB = oB x.val := by
    have h0 := (hκB.self_of_nhds hxc).symm
    have hself : (tB.continuousLinearEquivAt ℝ x.val hxc).toLinearEquiv = LinearEquiv.refl ℝ (VFC.Rn n) := by
      apply LinearEquiv.ext; intro v
      exact tangentCoordChange_self (I := 𝓘(ℝ, VFC.Rn n)) (v := v) (mem_extChartAt_source x.val)
    rw [h0, hself]; exact congrArg (fun q => q (oB x.val)) (Orientation.map_refl (Fin n))
  obtain ⟨U_set, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (hκE.and hκB)
  refine ⟨P, L, δ, hδ, φ, ⟨U_set, hU_open⟩, ⟨⟨hxc, hxe⟩, hxQ⟩, hG0, hxU,
    fun z hz => ⟨(hP_src z hz).1, (hP_src z hz).2.1, (hP_src z hz).2.2.2.1, (hP_src z hz).2.2.2.2⟩,
    fun z hz he hb => ⟨(hU_sub hz).1 he |>.trans hκE_eq, (hU_sub hz).2 hb |>.trans hκB_eq⟩,
    rfl, fun u hu => by
      have ht := hball u hu
      change (if h : u ∈ Metric.ball 0 δ then (⟨P.symm (0, u), hmemZ u h⟩ : ↥(VFC.zeros s)) else x).val ∈ P.source ∧
        P (if h : u ∈ Metric.ball 0 δ then (⟨P.symm (0, u), hmemZ u h⟩ : ↥(VFC.zeros s)) else x).val = (0, u)
      rw [dif_pos hu]; exact ⟨P.map_target ht, P.right_inv ht⟩,
    fun z hz => ⟨hz.1, rfl⟩, ⟨Metric.mem_ball_self hδ, hφ0, hφ_sm, hks⟩, Q, M, rfl, fun z hz => (hP_src z hz).2.2.1, hG_sd⟩

end ZeroChartModel

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
