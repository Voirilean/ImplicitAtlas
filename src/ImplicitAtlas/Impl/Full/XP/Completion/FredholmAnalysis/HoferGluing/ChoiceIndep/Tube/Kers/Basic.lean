import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepV2Split
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Kers.Aux
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

noncomputable section

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Kers

set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Kers

/-- Sub-goal 2 of Pardon C.13.5: from a contractive right inverse and a
positive-determinant endpoint transition, construct a continuous family of
surjective stabilizations and kernel isomorphisms along the tube transport. -/
theorem proved : FloerTubeKernelFromContractive := by
  classical
  intro T p q r k δ m₁ m₂ A₁ A₂ L F S₁ S₂ κ₁ κ₂ H
  let n : ℕ := S₁.n₁ + S₁.n₂
  let W := F.transport.W
  let Y := F.transport.Y
  let Lmap : Aux n →ₗ[ℝ] Y := F.transport.exit.toLinearMap.comp S₁.L₃
  let Dop : unitInterval → W →L[ℝ] Y := fun t => (F.transport.path t).1
  let At : unitInterval → (Aux n × W) →L[ℝ] Y := fun t => augmented (Dop t) Lmap
  let Δ : unitInterval → Y →L[ℝ] Y := fun t =>
    (Dop t - Dop 0).comp ((ContinuousLinearMap.snd ℝ (Aux n) W).comp H.R₀)
  -- finite-dimensionality of the source kernel space
  haveI hK1 : FiniteDimensional ℝ (stabilizedKernel m₁.op S₁.L₁) :=
    stabilized_finite m₁.op S₁.L₁ m₁.fredholm
  haveI hK2 : FiniteDimensional ℝ (stabilizedKernel m₂.op S₁.L₂) :=
    stabilized_finite m₂.op S₁.L₂ m₂.fredholm
  let V := stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂
  haveI hVfin : FiniteDimensional ℝ V := inferInstance
  -- positivity of the determinant of the inverse endpoint transition
  have hdet_symm : 0 < LinearMap.det H.transition.symm.toLinearMap := by
    have hmul : LinearMap.det H.transition.symm.toLinearMap *
        LinearMap.det H.transition.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hid : H.transition.symm.toLinearMap.comp H.transition.toLinearMap =
          LinearMap.id := by
        apply LinearMap.ext
        intro x
        exact H.transition.symm_apply_apply x
      rw [hid, LinearMap.det_id]
    rw [eq_inv_of_mul_eq_one_left hmul]
    exact inv_pos.mpr H.transition_det_pos
  obtain ⟨eV, Φ, hΦ0, hΦ1, hΦcont⟩ := exists_glPath H.transition.symm hdet_symm
  -- the path starts at the glued datum
  have hD0 : Dop 0 = conjugated F.d₁.glued.op F.transport.entry F.transport.exit := by
    change (F.transport.path 0).1 = _
    exact congrArg Subtype.val F.transport.path.source
  -- the endpoint kernel equivalence induced by κ₁
  let κ₁pair : V →ₗ[ℝ] Aux n × F.d₁.glued.W :=
    (Submodule.subtype (LinearMap.ker (stabilizedValue F.d₁.glued.op S₁.L₃))).comp
      κ₁.toLinearMap
  let ι₁Val : V →ₗ[ℝ] Aux n × W :=
    ((LinearMap.fst ℝ (Aux n) F.d₁.glued.W).comp κ₁pair).prod
      ((F.transport.entry.toLinearMap.comp
        (LinearMap.snd ℝ (Aux n) F.d₁.glued.W)).comp κ₁pair)
  let ι₁ : V ≃ₗ[ℝ] operatorKernel (At 0) :=
    (((κ₁.trans (conjKerEquiv F.d₁.glued.op F.transport.entry F.transport.exit S₁.L₃)).trans
      (stabKernelOfEq hD0.symm Lmap)).trans
      (augKerEquiv (Dop 0) Lmap).symm)
  have ι₁_val : ∀ v : V, (ι₁ v).val = ι₁Val v := by
    intro v
    rfl
  have hDop_cont : Continuous Dop :=
    continuous_subtype_val.comp F.transport.path.continuous
  have hA0_split : SplitBy (At 0) H.R₀ := by
    intro y
    change augmented (Dop 0) Lmap (H.R₀ y) = y
    rw [augmented_apply]
    exact H.R₀_right_inv y
  have hcomp : ∀ t : unitInterval, (At t).comp H.R₀ =
      ContinuousLinearMap.id ℝ Y + Δ t := by
    intro t
    apply ContinuousLinearMap.ext
    intro y
    let z : Aux n × W := H.R₀ y
    change stabilizedValue (Dop t) Lmap z = y + (Dop t - Dop 0) z.2
    have hy : y = stabilizedValue (Dop 0) Lmap z := (H.R₀_right_inv y).symm
    have hst : ∀ (s : unitInterval) (q : Aux n × W),
        stabilizedValue (Dop s) Lmap q = Lmap q.1 + Dop s q.2 := fun _ _ => rfl
    rw [hy, hst t z, hst 0 z, ContinuousLinearMap.sub_apply]
    abel
  have hcan0 : CanCorrect (At 0) H.R₀ := hA0_split.canCorrect
  have hcan : ∀ t : unitInterval, CanCorrect (At t) H.R₀ := by
    intro t
    apply ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.canCorrect_of_norm_lt
    rw [hcomp t]
    have hsub : ContinuousLinearMap.id ℝ Y - (ContinuousLinearMap.id ℝ Y + Δ t) = -Δ t := by
      ext z
      simp
    rw [hsub, norm_neg]
    exact lt_of_le_of_lt (H.pert_small t) (by norm_num)
  have hAt_cont : Continuous At :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.continuous_augmented
      Dop hDop_cont Lmap
  have hpair_cont : Continuous (fun t : unitInterval => (At t, H.R₀)) :=
    hAt_cont.prod_mk continuous_const
  have hR_cont : Continuous (fun t : unitInterval => correct (At t) H.R₀) := by
    have hmem : ∀ t : unitInterval, (At t, H.R₀) ∈
        {z : ((Aux n × W) →L[ℝ] Y) × (Y →L[ℝ] Aux n × W) | CanCorrect z.1 z.2} :=
      fun t => hcan t
    have h := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.continuousOn_correct
      (W := Aux n × W) (Y := Y)).comp_continuous hpair_cont hmem
    simpa [Function.comp] using h
  let κFam : ∀ t : unitInterval, V ≃ₗ[ℝ] stabilizedKernel (Dop t) Lmap := fun t =>
    (Φ t).trans ((ι₁.trans (kernelChange hcan0 (hcan t))).trans
      (augKerEquiv (Dop t) Lmap))
  have vec_val : ∀ {A B : (Aux n × W) →L[ℝ] Y} {Q : Y →L[ℝ] Aux n × W}
      (ha : CanCorrect A Q) (hb : CanCorrect B Q) (x : operatorKernel A),
      (kernelChange ha hb x).val = project B (correct B Q) x.val := fun _ _ _ => rfl
  have κval : ∀ (t : unitInterval) (x : V),
      (κFam t x : Aux n × W) =
        project (At t) (correct (At t) H.R₀) (ι₁Val (Φ t x)) := by
    intro t x
    change (augKerEquiv (Dop t) Lmap
      (kernelChange hcan0 (hcan t) (ι₁ (Φ t x)))).val = _
    rw [augKerEquiv_apply_val, vec_val, ι₁_val]
  have hκ_cont : ∀ x : V,
      Continuous (fun t : unitInterval => (κFam t x : Aux n × W)) := by
    intro x
    let Llin : Aux (Module.finrank ℝ V) →ₗ[ℝ] Aux n × W :=
      ι₁Val.comp eV.symm.toLinearMap
    have hLlin_cont : Continuous Llin := LinearMap.continuous_of_finiteDimensional Llin
    have hz_cont : Continuous (fun t : unitInterval => ι₁Val (Φ t x)) := by
      have hfun : (fun t : unitInterval => ι₁Val (Φ t x)) =
          fun t : unitInterval => Llin (eV (Φ t x)) := by
        funext t
        change ι₁Val (Φ t x) = ι₁Val (eV.symm (eV (Φ t x)))
        rw [eV.symm_apply_apply]
      rw [hfun]
      exact hLlin_cont.comp (hΦcont x)
    have hAz_cont : Continuous (fun t : unitInterval => At t (ι₁Val (Φ t x))) := by
      have heval : Continuous
          (fun p : ((Aux n × W) →L[ℝ] Y) × (Aux n × W) => p.1 p.2) :=
        isBoundedBilinearMap_apply.continuous
      exact heval.comp (hAt_cont.prod_mk hz_cont)
    have hRz_cont : Continuous
        (fun t : unitInterval => (correct (At t) H.R₀) (At t (ι₁Val (Φ t x)))) := by
      have heval : Continuous (fun p : (Y →L[ℝ] Aux n × W) × Y => p.1 p.2) :=
        isBoundedBilinearMap_apply.continuous
      exact heval.comp (hR_cont.prod_mk hAz_cont)
    have hcontr : Continuous (fun t : unitInterval =>
        ι₁Val (Φ t x) - (correct (At t) H.R₀) (At t (ι₁Val (Φ t x)))) :=
      hz_cont.sub hRz_cont
    have hfun : (fun t : unitInterval => (κFam t x : Aux n × W)) =
        fun t : unitInterval => ι₁Val (Φ t x) -
          (correct (At t) H.R₀) (At t (ι₁Val (Φ t x))) := by
      funext t
      rw [κval t x, project_apply]
    rw [hfun]
    exact hcontr
  have κzero : ∀ x : V,
      (κFam 0 x : Aux n × W) =
        ((κ₁ x : Aux n × F.d₁.glued.W).1,
          F.transport.entry (κ₁ x : Aux n × F.d₁.glued.W).2) := by
    intro x
    have hv0 : At 0 (ι₁Val x) = 0 := by
      have hx : At 0 (ι₁ x).val = 0 := by
        simpa [LinearMap.mem_ker] using (ι₁ x).property
      rwa [ι₁_val x] at hx
    calc
      (κFam 0 x : Aux n × W)
          = project (At 0) (correct (At 0) H.R₀) (ι₁Val (Φ 0 x)) := κval 0 x
      _ = project (At 0) (correct (At 0) H.R₀) (ι₁Val x) := by rw [hΦ0 x]
      _ = ι₁Val x := by rw [project_apply, hv0, map_zero, sub_zero]
      _ = ((κ₁ x : Aux n × F.d₁.glued.W).1,
            F.transport.entry (κ₁ x : Aux n × F.d₁.glued.W).2) := rfl
  have hcan1 : CanCorrect (At 1) H.R₀ := hcan 1
  have hR1_eq : H.R₁ = correct (At 1) H.R₀ := by
    obtain ⟨e, he⟩ := hcan1
    apply ContinuousLinearMap.ext
    intro z
    change H.R₁ z =
      H.R₀ ((ContinuousLinearMap.inverse ((At 1).comp H.R₀)) z)
    rw [he, ContinuousLinearMap.inverse_equiv]
    have hz' : H.R₁ z = H.R₀ (e.symm z) := by
      have hz := H.R₁_compat (e.symm z)
      rw [← hz]
      congr 1
      have h1 : At 1 (H.R₀ (e.symm z)) = z := by
        have hh := congrArg (fun T : Y →L[ℝ] Y => T (e.symm z)) he
        exact hh.trans (e.apply_symm_apply z)
      simpa [At, Dop, Lmap, augmented_apply] using h1.symm
    exact hz'
  have κone : ∀ (x₁ : V)
      (x₂ : stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂),
      HEq x₁ x₂ →
      HEq (κFam 1 x₁ : Aux n × W)
        ((κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1,
          F.transport.entry' (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2) := by
    intro x₁ x₂ hx
    have hpre : HEq (H.transition (H.transition.symm x₁)) x₂ := by
      rw [H.transition.apply_symm_apply x₁]
      exact hx
    have hspec := H.transition_spec (H.transition.symm x₁) x₂ hpre
    have hval : (κFam 1 x₁ : Aux n × W) =
        (let v₁ : Aux n × W :=
          ((κ₁ (H.transition.symm x₁) : Aux n × F.d₁.glued.W).1,
            F.transport.entry (κ₁ (H.transition.symm x₁) : Aux n × F.d₁.glued.W).2)
         v₁ - H.R₁ (stabilizedValue (F.transport.path 1).1 Lmap v₁)) := by
      rw [κval 1 x₁, project_apply, hΦ1 x₁]
      rw [show correct (At 1) H.R₀ = H.R₁ from hR1_eq.symm]
      change ι₁Val (H.transition.symm x₁) -
          H.R₁ (At 1 (ι₁Val (H.transition.symm x₁))) =
        (let v₁ : Aux n × W :=
          ((κ₁ (H.transition.symm x₁) : Aux n × F.d₁.glued.W).1,
            F.transport.entry (κ₁ (H.transition.symm x₁) : Aux n × F.d₁.glued.W).2)
         v₁ - H.R₁ (stabilizedValue (F.transport.path 1).1 Lmap v₁))
      rw [augmented_apply]
      rfl
    rw [hval]
    simpa [Lmap] using hspec
  refine ⟨{
    L3Fam := fun _ => Lmap
    continuous_L3 := fun _ => continuous_const
    surj := by
      intro t y
      refine ⟨(correct (At t) H.R₀) y, ?_⟩
      have hh := (hcan t).split y
      simpa [augmented_apply] using hh
    L3_zero := rfl
    L3_one := H.L3_match
    κFam := κFam
    continuous_κ := hκ_cont
    κ_zero := κzero
    κ_one := κone }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Kers
