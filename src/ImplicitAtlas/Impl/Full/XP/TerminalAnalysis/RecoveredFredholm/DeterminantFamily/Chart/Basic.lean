import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum.Basic

/-!
# Determinant line charts over the Fredholm locus (Pardon C.13.3, (C.13.19)–(C.13.22))

Both stabilization charts of a transition are compared with the common stabilization by the
sum of the two auxiliary spaces, using the direct sum formula with the zero operator on the
trivial space.  The transition multiplier is then, up to a sign which is constant on the
overlap, a product of two determinants of endomorphisms depending continuously on the
operator.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart

open ImplicitAtlas.Full.EL DetFrame FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
  (appendIndex append_apply_inl coord_frameChange det_push)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
  (chartChoices_spec push_refl_frame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum
  (chartSum_spec append_eq_of_compat push_append_refl)

open scoped Topology

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1600000

/-! ## Finite dimensional linear algebra -/

theorem det_push_push {V₁ V₂ K : Type} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ V₁]
    [FiniteDimensional ℝ V₂] [FiniteDimensional ℝ K] (s₁ : Frame V₁) (s₂ : Frame V₂)
    (θ₁ : V₁ ≃ₗ[ℝ] K) (θ₂ : V₂ ≃ₗ[ℝ] K) (τ : V₂ ≃ₗ[ℝ] V₁) :
    (push s₂ θ₂).det (push s₁ θ₁)
      = (push s₂ τ).det s₁
        * LinearMap.det (((θ₁.trans θ₂.symm).trans τ : V₁ ≃ₗ[ℝ] V₁) : V₁ →ₗ[ℝ] V₁) := by
  have h := det_push (push s₂ θ₂) (push s₁ θ₁) (θ₂.symm.trans τ)
  have h2 : push (push s₂ θ₂) (θ₂.symm.trans τ) = push s₂ τ :=
    Basis.eq_of_apply_eq fun i => by simp [push]
  have h3 : ⇑(push (push s₁ θ₁) (θ₂.symm.trans τ))
      = (((θ₁.trans θ₂.symm).trans τ : V₁ ≃ₗ[ℝ] V₁) : V₁ →ₗ[ℝ] V₁) ∘ s₁ := by
    funext i
    simp [push]
  rw [← h, h2, h3, Basis.det_comp, mul_comm]

theorem continuous_det_family {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : X → V →ₗ[ℝ] V)
    (h : ∀ v, Continuous fun x => T x v) : Continuous fun x => LinearMap.det (T x) := by
  have h' : Continuous fun x => LinearMap.toContinuousLinearMap (T x) :=
    continuous_clm_apply.2 h
  exact ContinuousLinearMap.continuous_det.comp h'

theorem append_trivial {A A' : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup A']
    [Module ℝ A'] [FiniteDimensional ℝ A] [FiniteDimensional ℝ A'] [Subsingleton A']
    (a : Frame A) (a' : Frame A') (u : (A × A') ≃ₗ[ℝ] A) (hu : ∀ x, u (x, 0) = x) :
    append a a' u = a := by
  refine Basis.eq_of_apply_eq fun i => ?_
  obtain ⟨k, rfl⟩ := (appendIndex u).surjective i
  cases k with
  | inl j =>
    rw [append_apply_inl, hu]
    exact congrArg a (Fin.ext (by simp [appendIndex]))
  | inr k =>
    have : Module.finrank ℝ A' = 0 := Module.finrank_zero_of_subsingleton
    exact (Fin.cast this k).elim0

def prodTrivial (M M' : Type) [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] [Subsingleton M'] : (M × M') ≃ₗ[ℝ] M :=
  LinearEquiv.ofLinear (LinearMap.fst ℝ M M') (LinearMap.inl ℝ M M')
    (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => Prod.ext rfl (Subsingleton.elim _ _))

/-! ## The trivial operator on the zero space -/

abbrev V₀ := Fin 0 → ℝ
abbrev D₀ : V₀ →L[ℝ] V₀ := 0

theorem fred₀ : fredholmCondition D₀ := by
  refine ⟨?_, inferInstance, inferInstance⟩
  have h := (LinearMap.range D₀.toLinearMap).closed_of_finiteDimensional
  rwa [LinearMap.range_coe] at h

theorem surj₀ (G : Type) [AddCommGroup G] [Module ℝ G] :
    Function.Surjective (stabilizedValue D₀ (0 : G →ₗ[ℝ] V₀)) :=
  fun _ => ⟨0, Subsingleton.elim _ _⟩

theorem trivial_frames (G : Type) [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] :
    ∃ (k' : Frame (stabilizedKernel D₀ (0 : G →ₗ[ℝ] V₀))) (f' : Frame G)
      (y : determinantModel D₀) (a' : Frame (operatorKernel D₀))
      (c' : Frame (operatorCokernel D₀)),
      coord a' c' y = 1 ∧
        coord k' f' (stabilizationChart D₀ (0 : G →ₗ[ℝ] V₀) fred₀ (surj₀ G) y) = 1 := by
  letI : FiniteDimensional ℝ (operatorKernel D₀) := fred₀.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D₀) := fred₀.2.2
  letI := stabilized_finite D₀ (0 : G →ₗ[ℝ] V₀) fred₀
  let a' : Frame (operatorKernel D₀) := Module.finBasis ℝ _
  let c' : Frame (operatorCokernel D₀) := Module.finBasis ℝ _
  let b' : Frame (stabilizationImage D₀ (0 : G →ₗ[ℝ] V₀)) := Module.finBasis ℝ _
  let s' := projectionLift D₀ (0 : G →ₗ[ℝ] V₀)
  let t' := boundaryLift D₀ (0 : G →ₗ[ℝ] V₀) (surj₀ G)
  refine ⟨append b' a' (kernelSplit D₀ (0 : G →ₗ[ℝ] V₀) s'),
    append b' c' (auxiliarySplit D₀ (0 : G →ₗ[ℝ] V₀) t'), (coord a' c').symm 1, a', c',
    LinearEquiv.apply_symm_apply _ _, ?_⟩
  rw [chartChoices_spec D₀ (0 : G →ₗ[ℝ] V₀) fred₀ (surj₀ G) a' b' c' s' t',
    adaptedChart_coordinate D₀ (0 : G →ₗ[ℝ] V₀) fred₀ a' b' c' s' t',
    LinearEquiv.apply_symm_apply]

/-! ## Adding auxiliary directions -/

section Add

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F₁ F₂ H : Type} [AddCommGroup F₁] [Module ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [AddCommGroup H] [Module ℝ H]
  (D : W →L[ℝ] Y) (L₁ : F₁ →ₗ[ℝ] Y) (L₂ : F₂ →ₗ[ℝ] Y) (N : H →ₗ[ℝ] Y)
  (j : (F₁ × F₂) ≃ₗ[ℝ] H) (σ : F₂ →ₗ[ℝ] F₁ × W)

def shear : (F₁ × F₂) ≃ₗ[ℝ] (F₁ × F₂) :=
  LinearEquiv.ofLinear
    (LinearMap.prod (LinearMap.fst ℝ F₁ F₂
      - (LinearMap.fst ℝ F₁ W).comp (σ.comp (LinearMap.snd ℝ F₁ F₂))) (LinearMap.snd ℝ F₁ F₂))
    (LinearMap.prod (LinearMap.fst ℝ F₁ F₂
      + (LinearMap.fst ℝ F₁ W).comp (σ.comp (LinearMap.snd ℝ F₁ F₂))) (LinearMap.snd ℝ F₁ F₂))
    (LinearMap.ext fun p => Prod.ext (add_sub_cancel_right p.1 (σ p.2).1) rfl)
    (LinearMap.ext fun p => Prod.ext (sub_add_cancel p.1 (σ p.2).1) rfl)

variable (hN : ∀ p, N (j p) = L₁ p.1 + L₂ p.2)
  (hσ : ∀ g, L₁ (σ g).1 + D (σ g).2 = L₂ g)

private def addAmbient : (stabilizedKernel D L₁ × stabilizedKernel D₀ (0 : F₂ →ₗ[ℝ] V₀))
    →ₗ[ℝ] H × W :=
  let g : (stabilizedKernel D L₁ × stabilizedKernel D₀ (0 : F₂ →ₗ[ℝ] V₀)) →ₗ[ℝ] F₂ :=
    (LinearMap.fst ℝ F₂ V₀).comp ((LinearMap.ker _).subtype.comp (LinearMap.snd ℝ _ _))
  let r : (stabilizedKernel D L₁ × stabilizedKernel D₀ (0 : F₂ →ₗ[ℝ] V₀)) →ₗ[ℝ] F₁ × W :=
    (LinearMap.ker (stabilizedValue D L₁)).subtype.comp (LinearMap.fst ℝ _ _) - σ.comp g
  LinearMap.prod (j.toLinearMap.comp (LinearMap.prod ((LinearMap.fst ℝ F₁ W).comp r) g))
    ((LinearMap.snd ℝ F₁ W).comp r)

private def backFirst : stabilizedKernel D N →ₗ[ℝ] F₁ × W :=
  let q := (LinearMap.ker (stabilizedValue D N)).subtype
  let p := j.symm.toLinearMap.comp ((LinearMap.fst ℝ H W).comp q)
  LinearMap.prod ((LinearMap.fst ℝ F₁ F₂).comp p) ((LinearMap.snd ℝ H W).comp q)
    + σ.comp ((LinearMap.snd ℝ F₁ F₂).comp p)

private def backSecond : stabilizedKernel D N →ₗ[ℝ] F₂ × V₀ :=
  LinearMap.prod ((LinearMap.snd ℝ F₁ F₂).comp (j.symm.toLinearMap.comp
    ((LinearMap.fst ℝ H W).comp (LinearMap.ker (stabilizedValue D N)).subtype))) 0

def addEquiv : (stabilizedKernel D L₁ × stabilizedKernel D₀ (0 : F₂ →ₗ[ℝ] V₀))
    ≃ₗ[ℝ] stabilizedKernel D N :=
  LinearEquiv.ofLinear
    ((addAmbient D L₁ j σ).codRestrict (LinearMap.ker (stabilizedValue D N)) (fun p => by
      have h1 : L₁ p.1.val.1 + D p.1.val.2 = 0 := p.1.property
      have h2 := hσ p.2.val.1
      change N (j (p.1.val.1 - (σ p.2.val.1).1, p.2.val.1))
        + D (p.1.val.2 - (σ p.2.val.1).2) = 0
      rw [hN, map_sub, map_sub, ← h2]
      refine Eq.trans ?_ h1
      abel))
    (LinearMap.prod
      ((backFirst D N j σ).codRestrict (LinearMap.ker (stabilizedValue D L₁)) (fun y => by
        have h1 : N y.val.1 + D y.val.2 = 0 := y.property
        have h3 : N y.val.1 = L₁ (j.symm y.val.1).1 + L₂ (j.symm y.val.1).2 := by
          rw [← hN, j.apply_symm_apply]
        have h2 := hσ (j.symm y.val.1).2
        change L₁ ((j.symm y.val.1).1 + (σ (j.symm y.val.1).2).1)
          + D (y.val.2 + (σ (j.symm y.val.1).2).2) = 0
        rw [map_add, map_add, ← h1, h3, ← h2]
        abel))
      ((backSecond D N j).codRestrict (LinearMap.ker (stabilizedValue D₀ (0 : F₂ →ₗ[ℝ] V₀)))
        (fun _ => Subsingleton.elim _ _)))
    (LinearMap.ext fun y => by
      apply Subtype.ext
      have h4 : j ((j.symm y.val.1).1, (j.symm y.val.1).2) = y.val.1 := j.apply_symm_apply _
      refine Prod.ext ?_ ?_
      · change j ((j.symm y.val.1).1 + (σ (j.symm y.val.1).2).1 - (σ (j.symm y.val.1).2).1,
          (j.symm y.val.1).2) = y.val.1
        rw [add_sub_cancel_right]
        exact h4
      · change y.val.2 + (σ (j.symm y.val.1).2).2 - (σ (j.symm y.val.1).2).2 = y.val.2
        exact add_sub_cancel_right _ _)
    (LinearMap.ext fun p => by
      have h4 : j.symm (j (p.1.val.1 - (σ p.2.val.1).1, p.2.val.1))
          = (p.1.val.1 - (σ p.2.val.1).1, p.2.val.1) := j.symm_apply_apply _
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change ((j.symm (j (p.1.val.1 - (σ p.2.val.1).1, p.2.val.1))).1
            + (σ (j.symm (j (p.1.val.1 - (σ p.2.val.1).1, p.2.val.1))).2).1,
          p.1.val.2 - (σ p.2.val.1).2
            + (σ (j.symm (j (p.1.val.1 - (σ p.2.val.1).1, p.2.val.1))).2).2) = p.1.val
        rw [h4]
        exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
      · change ((j.symm (j (p.1.val.1 - (σ p.2.val.1).1, p.2.val.1))).2, (0 : V₀)) = p.2.val
        rw [h4]
        exact Prod.ext rfl (Subsingleton.elim _ _))

/-- The chart of the larger stabilization, in frames adapted to the smaller one. -/
theorem chart_add [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [FiniteDimensional ℝ H]
    (hD : fredholmCondition D) (hs : Function.Surjective (stabilizedValue D L₁))
    (h₃ : Function.Surjective (stabilizedValue D N))
    (k' : Frame (stabilizedKernel D₀ (0 : F₂ →ₗ[ℝ] V₀))) (f' : Frame F₂)
    (y : determinantModel D₀) (a' : Frame (operatorKernel D₀))
    (c' : Frame (operatorCokernel D₀)) (hy : coord a' c' y = 1)
    (hY : coord k' f' (stabilizationChart D₀ (0 : F₂ →ₗ[ℝ] V₀) fred₀ (surj₀ F₂) y) = 1) :
    letI := stabilized_finite D L₁ hD
    letI := stabilized_finite D₀ (0 : F₂ →ₗ[ℝ] V₀) fred₀
    letI := stabilized_finite D N hD
    ∀ (k : Frame (stabilizedKernel D L₁)) (f : Frame F₁) (x : determinantModel D),
      coord (append k k' (addEquiv D L₁ L₂ N j σ hN hσ)) (append f f' ((shear σ).trans j))
          (stabilizationChart D N hD h₃ x)
        = (-1) ^ ((Module.finrank ℝ (stabilizedKernel D L₁) + Module.finrank ℝ F₁)
            * Module.finrank ℝ F₂) * coord k f (stabilizationChart D L₁ hD hs x) := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  letI : FiniteDimensional ℝ (operatorKernel D₀) := fred₀.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D₀) := fred₀.2.2
  letI := stabilized_finite D L₁ hD
  letI := stabilized_finite D₀ (0 : F₂ →ₗ[ℝ] V₀) fred₀
  letI := stabilized_finite D N hD
  intro k f x
  haveI : Subsingleton (operatorCokernel D₀) :=
    ⟨fun p q => by
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ p
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Subsingleton.elim p q]⟩
  let a : Frame (operatorKernel D) := Module.finBasis ℝ _
  let c : Frame (operatorCokernel D) := Module.finBasis ℝ _
  let u : (operatorKernel D × operatorKernel D₀) ≃ₗ[ℝ] operatorKernel D :=
    prodTrivial _ _
  let z : (operatorCokernel D × operatorCokernel D₀) ≃ₗ[ℝ] operatorCokernel D :=
    prodTrivial _ _
  have hsum := chartSum_spec D L₁ hD hs D₀ (0 : F₂ →ₗ[ℝ] V₀) fred₀ (surj₀ F₂) D N hD h₃
  unfold chartSum at hsum
  have hincl : ∀ (p : operatorKernel D) (q : operatorKernel D₀),
      addEquiv D L₁ L₂ N j σ hN hσ (stabilizationInclusion D L₁ p,
        stabilizationInclusion D₀ (0 : F₂ →ₗ[ℝ] V₀) q)
        = stabilizationInclusion D N (u (p, q)) := by
    intro p q
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change j (0 - (σ 0).1, 0) = 0
      rw [map_zero, Prod.fst_zero, sub_zero, Prod.mk_zero_zero, map_zero]
    · change p.val - (σ 0).2 = p.val
      rw [map_zero, Prod.snd_zero, sub_zero]
  have hproj : ∀ (p : stabilizedKernel D L₁) (q : stabilizedKernel D₀ (0 : F₂ →ₗ[ℝ] V₀)),
      ((shear σ).trans j) (stabilizationProjection D L₁ p,
        stabilizationProjection D₀ (0 : F₂ →ₗ[ℝ] V₀) q)
        = stabilizationProjection D N (addEquiv D L₁ L₂ N j σ hN hσ (p, q)) :=
    fun p q => rfl
  have hbd : ∀ (p : F₁) (q : F₂),
      z (stabilizationBoundary D L₁ p, stabilizationBoundary D₀ (0 : F₂ →ₗ[ℝ] V₀) q)
        = stabilizationBoundary D N (((shear σ).trans j) (p, q)) := by
    intro p q
    change (LinearMap.range D.toLinearMap).mkQ (L₁ p)
      = (LinearMap.range D.toLinearMap).mkQ (N (j (p - (σ q).1, q)))
    rw [hN, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-(σ q).2, ?_⟩
    change D (-(σ q).2) = L₁ p - (L₁ (p - (σ q).1) + L₂ q)
    rw [map_neg, map_sub, ← hσ q]
    abel
  have h := hsum u (addEquiv D L₁ L₂ N j σ hN hσ) ((shear σ).trans j) z hincl hproj hbd
    a k f c a' k' f' c' x y
  have ha : append a a' u = a :=
    append_trivial a a' u (fun p => rfl)
  have hc : append c c' z = c :=
    append_trivial c c' z (fun p => rfl)
  have hpair : pair a c a' c' u z x y = x := by
    unfold DetFrame.pair
    have h0 : Module.finrank ℝ (operatorCokernel D₀) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hsign : (-1 : ℝ) ^ ((Module.finrank ℝ (operatorKernel D)
        + Module.finrank ℝ (operatorCokernel D))
          * Module.finrank ℝ (operatorCokernel D₀)) = 1 := by
      rw [h0, mul_zero, pow_zero]
    rw [ha, hc, hsign, one_mul, hy, mul_one]
    exact LinearEquiv.symm_apply_apply _ _
  rw [hpair] at h
  rw [h]
  unfold DetFrame.pair
  rw [LinearEquiv.apply_symm_apply, hY, mul_one]

end Add

/-! ## Centres -/

section Charts

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]

omit [CompleteSpace W] [CompleteSpace Y] in
theorem continuous_augmented {n : ℕ} (L : Aux n →ₗ[ℝ] Y) :
    Continuous fun D : W →L[ℝ] Y => augmented D L := by
  have h : (fun D : W →L[ℝ] Y => augmented D L)
      = fun D => (LinearMap.toContinuousLinearMap L).comp (ContinuousLinearMap.fst ℝ (Aux n) W)
        + D.comp (ContinuousLinearMap.snd ℝ (Aux n) W) := by
    funext D
    exact ContinuousLinearMap.ext fun z => rfl
  rw [h]
  exact continuous_const.add (continuous_id.clm_comp continuous_const)

theorem centre_continuity (hca : CorrectionAnalysis) {A : W →L[ℝ] Y} (c : Centre A)
    {X : Type} [TopologicalSpace X] (D : X → W →L[ℝ] Y) (hD : Continuous D)
    (hm : ∀ x, D x ∈ c.domain) :
    Continuous (fun x => correct (augmented (D x) c.aux) c.right) ∧
      Continuous (fun x => project (augmented (D x) c.aux)
        (correct (augmented (D x) c.aux) c.right)) := by
  obtain ⟨_, h1, h2, _⟩ := hca (Aux c.dim × W) Y
  have hz : Continuous fun x => (augmented (D x) c.aux, c.right) :=
    ((continuous_augmented c.aux).comp hD).prod_mk continuous_const
  exact ⟨h1.comp_continuous hz hm, h2.comp_continuous hz hm⟩

theorem domain_open (hca : CorrectionAnalysis) {A : W →L[ℝ] Y} (c : Centre A) :
    IsOpen c.domain :=
  (hca (Aux c.dim × W) Y).1.preimage
    ((continuous_augmented (W := W) c.aux).prod_mk continuous_const)

theorem nonempty_centre (hca : CorrectionAnalysis) (a : Locus W Y) :
    Nonempty (Centre a.val) := by
  obtain ⟨F, _, _, _, L, hL⟩ := exists_stabilization a.val a.property
  let e : (Aux (Module.finrank ℝ F)) ≃ₗ[ℝ] F := (Module.finBasis ℝ F).equivFun.symm
  have hs : Function.Surjective (stabilizedValue a.val (L ∘ₗ e.toLinearMap)) := by
    intro y
    obtain ⟨⟨f, w⟩, h⟩ := hL y
    refine ⟨(e.symm f, w), ?_⟩
    change L (e (e.symm f)) + a.val w = y
    rw [e.apply_symm_apply]
    exact h
  obtain ⟨Q, hQ⟩ := (hca W Y).2.2.2.2 a.val a.property _ _ hs
  haveI := stabilized_finite a.val (L ∘ₗ e.toLinearMap) a.property
  exact ⟨⟨_, L ∘ₗ e.toLinearMap, Q, hQ, Module.finBasis ℝ _, Module.finBasis ℝ _⟩⟩

theorem scalarChange_continuous (hca : CorrectionAnalysis) (a b : Locus W Y)
    (c : Centre a.val) (d : Centre b.val) :
    Continuous (fun z : ↥(c.patch ∩ d.patch) => c.scalarChange d z 1) := by
  rcases isEmpty_or_nonempty ↥(c.patch ∩ d.patch) with hX | ⟨⟨z₀⟩⟩
  · exact continuous_of_discreteTopology
  letI := stabilized_finite a.val c.aux a.property
  letI := stabilized_finite b.val d.aux b.property
  letI := stabilized_finite D₀ (0 : Aux c.dim →ₗ[ℝ] V₀) fred₀
  letI := stabilized_finite D₀ (0 : Aux d.dim →ₗ[ℝ] V₀) fred₀
  let D : ↥(c.patch ∩ d.patch) → W →L[ℝ] Y := fun z => z.val.val
  have hDc : Continuous D := continuous_subtype_val.comp continuous_subtype_val
  have hD : ∀ z : ↥(c.patch ∩ d.patch), fredholmCondition (D z) := fun z => z.val.property
  have hcm : ∀ z : ↥(c.patch ∩ d.patch), D z ∈ c.domain := fun z => z.property.1
  have hdm : ∀ z : ↥(c.patch ∩ d.patch), D z ∈ d.domain := fun z => z.property.2
  let N : (Aux c.dim × Aux d.dim) →ₗ[ℝ] Y := c.aux.coprod d.aux
  let σ₁ : ↥(c.patch ∩ d.patch) → Aux d.dim →ₗ[ℝ] Aux c.dim × W := fun z =>
    (correct (augmented (D z) c.aux) c.right).toLinearMap ∘ₗ d.aux
  let σ₂ : ↥(c.patch ∩ d.patch) → Aux c.dim →ₗ[ℝ] Aux d.dim × W := fun z =>
    (correct (augmented (D z) d.aux) d.right).toLinearMap ∘ₗ c.aux
  have hσ₁ : ∀ z g, c.aux (σ₁ z g).1 + D z (σ₁ z g).2 = d.aux g := fun z g =>
    (CanCorrect.split (hcm z)) (d.aux g)
  have hσ₂ : ∀ z g, d.aux (σ₂ z g).1 + D z (σ₂ z g).2 = c.aux g := fun z g =>
    (CanCorrect.split (hdm z)) (c.aux g)
  have hN₁ : ∀ p : Aux c.dim × Aux d.dim,
      N ((LinearEquiv.refl ℝ (Aux c.dim × Aux d.dim)) p) = c.aux p.1 + d.aux p.2 := fun p => rfl
  have hN₂ : ∀ p : Aux d.dim × Aux c.dim,
      N ((LinearEquiv.prodComm ℝ (Aux d.dim) (Aux c.dim)) p) = d.aux p.1 + c.aux p.2 :=
    fun p => add_comm (c.aux p.2) (d.aux p.1)
  have hs₁ : ∀ z, Function.Surjective (stabilizedValue (D z) c.aux) := fun z =>
    (CanCorrect.split (hcm z)).onto
  have hs₂ : ∀ z, Function.Surjective (stabilizedValue (D z) d.aux) := fun z =>
    (CanCorrect.split (hdm z)).onto
  have h₃ : ∀ z, Function.Surjective (stabilizedValue (D z) N) := by
    intro z y
    obtain ⟨⟨f, w⟩, h⟩ := hs₁ z y
    refine ⟨((f, 0), w), ?_⟩
    change c.aux f + d.aux 0 + D z w = y
    rw [map_zero, add_zero]
    exact h
  letI := fun z => stabilized_finite (D z) N (hD z)
  letI := fun z => stabilized_finite (D z) c.aux (hD z)
  letI := fun z => stabilized_finite (D z) d.aux (hD z)
  let e₁ := fun z => addEquiv (D z) c.aux d.aux N (LinearEquiv.refl ℝ _) (σ₁ z) hN₁ (hσ₁ z)
  let e₂ := fun z => addEquiv (D z) d.aux c.aux N (LinearEquiv.prodComm ℝ _ _) (σ₂ z) hN₂
    (hσ₂ z)
  let w₁ : ↥(c.patch ∩ d.patch) → (Aux c.dim × Aux d.dim) ≃ₗ[ℝ] (Aux c.dim × Aux d.dim) :=
    fun z => (shear (σ₁ z)).trans (LinearEquiv.refl ℝ _)
  let w₂ : ↥(c.patch ∩ d.patch) → (Aux d.dim × Aux c.dim) ≃ₗ[ℝ] (Aux c.dim × Aux d.dim) :=
    fun z => (shear (σ₂ z)).trans (LinearEquiv.prodComm ℝ _ _)
  have key₁ := fun z => chart_add (D z) c.aux d.aux N (LinearEquiv.refl ℝ _) (σ₁ z) hN₁ (hσ₁ z)
    (hD z) (hs₁ z) (h₃ z)
  have key₂ := fun z => chart_add (D z) d.aux c.aux N (LinearEquiv.prodComm ℝ _ _) (σ₂ z) hN₂
    (hσ₂ z) (hD z) (hs₂ z) (h₃ z)
  -- the auxiliary frames do not depend on the operator
  obtain ⟨k₁', f₁', y₁, a₁', c₁', hy₁, hY₁⟩ := trivial_frames (Aux d.dim)
  obtain ⟨k₂', f₂', y₂, a₂', c₂', hy₂, hY₂⟩ := trivial_frames (Aux c.dim)
  have H₁ := fun z => chart_add (D z) c.aux d.aux N (LinearEquiv.refl ℝ _) (σ₁ z) hN₁ (hσ₁ z)
    (hD z) (hs₁ z) (h₃ z) k₁' f₁' y₁ a₁' c₁' hy₁ hY₁
  have H₂ := fun z => chart_add (D z) d.aux c.aux N (LinearEquiv.prodComm ℝ _ _) (σ₂ z) hN₂
    (hσ₂ z) (hD z) (hs₂ z) (h₃ z) k₂' f₂' y₂ a₂' c₂' hy₂ hY₂
  let s₁ := append c.basisK k₁' (LinearEquiv.refl ℝ
    (stabilizedKernel a.val c.aux × stabilizedKernel D₀ (0 : Aux d.dim →ₗ[ℝ] V₀)))
  let s₂ := append d.basisK k₂' (LinearEquiv.refl ℝ
    (stabilizedKernel b.val d.aux × stabilizedKernel D₀ (0 : Aux c.dim →ₗ[ℝ] V₀)))
  let t₁ := append c.basisF f₁' (LinearEquiv.refl ℝ (Aux c.dim × Aux d.dim))
  let t₂ := append d.basisF f₂' (LinearEquiv.refl ℝ (Aux d.dim × Aux c.dim))
  let θ₁ := fun z => ((c.move (hcm z)).prod (LinearEquiv.refl ℝ _)).trans (e₁ z)
  let θ₂ := fun z => ((d.move (hdm z)).prod (LinearEquiv.refl ℝ _)).trans (e₂ z)
  let τ := (θ₂ z₀).trans (θ₁ z₀).symm
  let τ' := LinearEquiv.prodComm ℝ (Aux c.dim) (Aux d.dim)
  have hK₁ : ∀ z, append (push c.basisK (c.move (hcm z))) k₁' (e₁ z) = push s₁ (θ₁ z) := by
    intro z
    have h := append_eq_of_compat (θ₁ z) (e₁ z) (c.move (hcm z)) (LinearEquiv.refl ℝ _)
      c.basisK k₁' (fun p => rfl)
    rw [push_refl_frame] at h
    rw [← h]
    exact (push_append_refl (θ₁ z) c.basisK k₁').symm
  have hK₂ : ∀ z, append (push d.basisK (d.move (hdm z))) k₂' (e₂ z) = push s₂ (θ₂ z) := by
    intro z
    have h := append_eq_of_compat (θ₂ z) (e₂ z) (d.move (hdm z)) (LinearEquiv.refl ℝ _)
      d.basisK k₂' (fun p => rfl)
    rw [push_refl_frame] at h
    rw [← h]
    exact (push_append_refl (θ₂ z) d.basisK k₂').symm
  have hF₁ : ∀ z, append c.basisF f₁' (w₁ z) = push t₁ (w₁ z) := fun z =>
    (push_append_refl (w₁ z) c.basisF f₁').symm
  have hF₂ : ∀ z, append d.basisF f₂' (w₂ z) = push t₂ (w₂ z) := fun z =>
    (push_append_refl (w₂ z) d.basisF f₂').symm
  let T := fun z => (((θ₁ z).trans (θ₂ z).symm).trans τ :
    (stabilizedKernel a.val c.aux × stabilizedKernel D₀ (0 : Aux d.dim →ₗ[ℝ] V₀)) ≃ₗ[ℝ] _)
  let T' := fun z => (((w₂ z).trans (w₁ z).symm).trans τ' :
    (Aux d.dim × Aux c.dim) ≃ₗ[ℝ] (Aux d.dim × Aux c.dim))
  let ε₁ : ℝ := (-1) ^ ((Module.finrank ℝ (stabilizedKernel a.val c.aux)
    + Module.finrank ℝ (Aux c.dim)) * Module.finrank ℝ (Aux d.dim))
  let ε₂ : ℝ := (-1) ^ ((Module.finrank ℝ (stabilizedKernel b.val d.aux)
    + Module.finrank ℝ (Aux d.dim)) * Module.finrank ℝ (Aux c.dim))
  have hε₂ : ε₂ * ε₂ = 1 := by
    simp only [ε₂]
    rw [← mul_pow]
    norm_num
  have hform : (fun z => c.scalarChange d z 1)
      = fun z => ε₂ * ε₁ * ((push s₂ τ).det s₁ * LinearMap.det (T z).toLinearMap)
          * ((push t₁ τ').det t₂ * LinearMap.det (T' z).toLinearMap) := by
    funext z
    set x : determinantModel (D z) := (c.scale (hcm z) (hD z)).symm 1 with hx
    have hcx : c.scale (hcm z) (hD z) x = 1 := LinearEquiv.apply_symm_apply _ _
    have hm : c.scalarChange d z 1 = d.scale (hdm z) (hD z) x := rfl
    have E₁ := H₁ z (push c.basisK (c.move (hcm z))) c.basisF x
    have E₂ := H₂ z (push d.basisK (d.move (hdm z))) d.basisF x
    have r₁ : Module.finrank ℝ (stabilizedKernel (D z) c.aux)
        = Module.finrank ℝ (stabilizedKernel a.val c.aux) := (c.move (hcm z)).finrank_eq.symm
    have r₂ : Module.finrank ℝ (stabilizedKernel (D z) d.aux)
        = Module.finrank ℝ (stabilizedKernel b.val d.aux) := (d.move (hdm z)).finrank_eq.symm
    have hε₁' : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel (D z) c.aux)
        + Module.finrank ℝ (Aux c.dim)) * Module.finrank ℝ (Aux d.dim)) = ε₁ := by
      rw [r₁]
    have hε₂' : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel (D z) d.aux)
        + Module.finrank ℝ (Aux d.dim)) * Module.finrank ℝ (Aux c.dim)) = ε₂ := by
      rw [r₂]
    rw [hε₁'] at E₁
    rw [hε₂'] at E₂
    have F₁ : coord (push s₁ (θ₁ z)) (push t₁ (w₁ z))
        (stabilizationChart (D z) N (hD z) (h₃ z) x) = ε₁ := by
      rw [← hK₁, ← hF₁, E₁]
      change ε₁ * c.scale (hcm z) (hD z) x = ε₁
      rw [hcx, mul_one]
    have F₂ : coord (push s₂ (θ₂ z)) (push t₂ (w₂ z))
        (stabilizationChart (D z) N (hD z) (h₃ z) x) = ε₂ * d.scale (hdm z) (hD z) x := by
      rw [← hK₂, ← hF₂, E₂]
      rfl
    rw [coord_frameChange (push s₁ (θ₁ z)) (push s₂ (θ₂ z)) (push t₁ (w₁ z))
      (push t₂ (w₂ z)), F₁, det_push_push s₁ s₂ (θ₁ z) (θ₂ z) τ,
      det_push_push t₂ t₁ (w₂ z) (w₁ z) τ', smul_eq_mul] at F₂
    rw [hm]
    linear_combination (-ε₂) * F₂ - (d.scale (hdm z) (hD z) x) * hε₂
  rw [hform]
  have hc₁ := centre_continuity hca c D hDc hcm
  have hc₂ := centre_continuity hca d D hDc hdm
  have hT : Continuous fun z => LinearMap.det (T z).toLinearMap := by
    refine continuous_det_family _ fun v => ?_
    let Y₁ : ↥(c.patch ∩ d.patch) → (Aux c.dim × Aux d.dim) × W := fun z => (θ₁ z v).val
    have hY : Continuous Y₁ := by
      have hk : Continuous fun z => (project (augmented (D z) c.aux)
          (correct (augmented (D z) c.aux) c.right)) v.1.val := hc₁.2.clm_apply continuous_const
      have hq : Continuous fun z => (correct (augmented (D z) c.aux) c.right)
          (d.aux v.2.val.1) := hc₁.1.clm_apply continuous_const
      exact ((hk.fst.sub hq.fst).prod_mk (continuous_const (y := v.2.val.1))).prod_mk
        (hk.snd.sub hq.snd)
    have hq' : Continuous fun z => (correct (augmented (D z) d.aux) d.right)
        (c.aux (Y₁ z).1.1) :=
      hc₂.1.clm_apply ((LinearMap.continuous_of_finiteDimensional c.aux).comp hY.fst.fst)
    have h1 : Continuous fun z => ((θ₂ z).symm (θ₁ z v)).1.val :=
      (project (augmented b.val d.aux) (correct (augmented b.val d.aux) d.right)).continuous.comp
        ((hY.fst.snd.add hq'.fst).prod_mk (hY.snd.add hq'.snd))
    have h2 : Continuous fun z => ((θ₂ z).symm (θ₁ z v)).2.val :=
      hY.fst.fst.prod_mk (continuous_const (y := (0 : V₀)))
    have h12 : Continuous fun z => (θ₂ z).symm (θ₁ z v) :=
      (continuous_induced_rng.2 h1 : Continuous fun z => ((θ₂ z).symm (θ₁ z v)).1).prod_mk
        (continuous_induced_rng.2 h2 : Continuous fun z => ((θ₂ z).symm (θ₁ z v)).2)
    exact (LinearMap.continuous_of_finiteDimensional τ.toLinearMap).comp h12
  have hT' : Continuous fun z => LinearMap.det (T' z).toLinearMap := by
    refine continuous_det_family _ fun v => ?_
    have hq₂ : Continuous fun z => (correct (augmented (D z) d.aux) d.right) (c.aux v.2) :=
      hc₂.1.clm_apply continuous_const
    have hb : Continuous fun z => v.1 - ((correct (augmented (D z) d.aux) d.right)
        (c.aux v.2)).1 := continuous_const.sub hq₂.fst
    have hq₁ : Continuous fun z => (correct (augmented (D z) c.aux) c.right)
        (d.aux (v.1 - ((correct (augmented (D z) d.aux) d.right) (c.aux v.2)).1)) :=
      hc₁.1.clm_apply ((LinearMap.continuous_of_finiteDimensional d.aux).comp hb)
    exact hb.prod_mk (continuous_const.add hq₁.fst)
  exact (continuous_const.mul (continuous_const.mul hT)).mul (continuous_const.mul hT')

theorem integralChange_eq {A B : W →L[ℝ] Y} (c : Centre A) (d : Centre B)
    (z : ↥(c.patch ∩ d.patch)) :
    c.integralChange d z 1 = if c.scalarChange d z 1 > 0 then (1 : ℤ) else -1 := by
  set m := c.scalarChange d z 1 with hm
  set f₀ := (orientationEvalEquiv (Module.finrank_self ℝ) (1 : ℝ) one_ne_zero).symm 1 with hf₀
  have key : c.integralChange d z 1 = f₀.val ((c.scalarChange d z).symm 1) := rfl
  have h0 : m ≠ 0 := by
    rw [hm, Ne, LinearEquiv.map_eq_zero_iff]
    exact one_ne_zero
  have hinv : (c.scalarChange d z).symm 1 = m⁻¹ := by
    rw [LinearEquiv.symm_apply_eq]
    have h := (c.scalarChange d z).map_smul m⁻¹ 1
    rw [smul_eq_mul, mul_one, smul_eq_mul, ← hm, inv_mul_cancel₀ h0] at h
    exact h.symm
  have h1 : f₀.val (1 : ℝ) = 1 :=
    (orientationEvalEquiv (Module.finrank_self ℝ) (1 : ℝ) one_ne_zero).apply_symm_apply 1
  have h2 := orientation_on_axis f₀ m⁻¹ (1 : ℝ)
  rw [smul_eq_mul, mul_one, h1] at h2
  rw [key, hinv, h2]
  unfold orientationRayValue
  rcases lt_or_gt_of_ne h0 with h | h
  · have h' : m⁻¹ < 0 := inv_lt_zero.2 h
    rw [if_neg (not_lt_of_ge h'.le), if_pos h', if_neg (not_lt_of_ge h.le)]
  · rw [if_pos (inv_pos.2 h), if_pos h]

theorem continuous_sign_choice {X : Type} [TopologicalSpace X] {m : X → ℝ} (hm : Continuous m)
    (h0 : ∀ x, m x ≠ 0) : Continuous fun x => if m x > 0 then (1 : ℤ) else -1 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_or_gt_of_ne (h0 x) with h | h
  · refine (continuousAt_const (y := (-1 : ℤ))).congr ?_
    filter_upwards [(isOpen_lt hm continuous_const).mem_nhds h] with y hy
    rw [if_neg (not_lt_of_ge (le_of_lt hy))]
  · refine (continuousAt_const (y := (1 : ℤ))).congr ?_
    filter_upwards [(isOpen_lt continuous_const hm).mem_nhds h] with y hy
    rw [if_pos (show m y > 0 from hy)]

theorem patch_open (hca : CorrectionAnalysis) {A : W →L[ℝ] Y} (c : Centre A) :
    IsOpen c.patch :=
  (domain_open hca c).preimage continuous_subtype_val

private theorem sigma_snd_eq {T : Type} {V : T → Type} {t : T} {x y : V t}
    (h : (⟨t, x⟩ : Sigma V) = ⟨t, y⟩) : x = y := by
  cases h
  rfl

theorem realPoint_openEmbedding (hca : CorrectionAnalysis) (a : Locus W Y) (c : Centre a.val) :
    letI := realTopology W Y
    Topology.IsOpenEmbedding c.realPoint := by
  letI := realTopology W Y
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ c.realPoint_injective ?_
  · exact continuous_iff_coinduced_le.2 (le_iSup_of_le a (le_iSup_of_le c le_rfl))
  intro U hU
  change IsOpen[realTopology W Y] (c.realPoint '' U)
  unfold realTopology
  refine isOpen_iSup_iff.2 fun b => isOpen_iSup_iff.2 fun d => isOpen_coinduced.2 ?_
  let O : Set (d.patch × ℝ) := {z | z.1.val ∈ c.patch}
  have hO : IsOpen O :=
    (patch_open hca c).preimage (continuous_subtype_val.comp continuous_fst)
  let ι : O → ↥(d.patch ∩ c.patch) := fun z => ⟨z.val.1.val, ⟨z.val.1.property, z.property⟩⟩
  have hι : Continuous ι :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  let φ : O → c.patch × ℝ := fun z =>
    (⟨z.val.1.val, z.property⟩, z.val.2 * d.scalarChange c (ι z) 1)
  have hφ : Continuous φ :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
      _).prod_mk ((continuous_snd.comp continuous_subtype_val).mul
        ((scalarChange_continuous hca b a d c).comp hι))
  have hlin : ∀ (z : O),
      c.scale (φ z).1.property (φ z).1.val.property
          ((d.scale z.val.1.property z.val.1.val.property).symm z.val.2) = (φ z).2 := by
    intro z
    change d.scalarChange c (ι z) z.val.2 = z.val.2 * d.scalarChange c (ι z) 1
    have h := (d.scalarChange c (ι z)).map_smul z.val.2 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at h
  have himg : d.realPoint ⁻¹' (c.realPoint '' U) = Subtype.val '' (φ ⁻¹' U) := by
    ext ⟨w, s⟩
    constructor
    · rintro ⟨⟨v, t⟩, hvt, heq⟩
      have h1 : v.val = w.val := congrArg Sigma.fst heq
      have hmem : (w, s) ∈ O := by
        show w.val ∈ c.patch
        rw [← h1]
        exact v.property
      refine ⟨⟨(w, s), hmem⟩, ?_, rfl⟩
      have hv : v = ⟨w.val, hmem⟩ := Subtype.ext h1
      subst hv
      have h2 : (c.scale hmem w.val.property).symm t
          = (d.scale w.property w.val.property).symm s :=
        sigma_snd_eq (V := fun D : Locus W Y => determinantModel D.val) (t := w.val) heq
      have h3 : t = (φ ⟨(w, s), hmem⟩).2 := by
        rw [← hlin ⟨(w, s), hmem⟩]
        change t = c.scale hmem w.val.property ((d.scale w.property w.val.property).symm s)
        rw [← h2, LinearEquiv.apply_symm_apply]
      show φ ⟨(w, s), hmem⟩ ∈ U
      have h4 : φ ⟨(w, s), hmem⟩ = (⟨w.val, hmem⟩, t) := Prod.ext rfl h3.symm
      rw [h4]
      exact hvt
    · rintro ⟨z, hz, hzz⟩
      rw [← hzz]
      refine ⟨φ z, hz, ?_⟩
      have h : (c.scale (φ z).1.property (φ z).1.val.property).symm (φ z).2
          = (d.scale z.val.1.property z.val.1.val.property).symm z.val.2 := by
        rw [LinearEquiv.symm_apply_eq]
        exact (hlin z).symm
      exact congrArg (fun v => (⟨z.val.1.val, v⟩ : RealTotal W Y)) h
  rw [himg]
  exact hO.isOpenMap_subtype_val _ (hU.preimage hφ)

theorem integralPoint_openEmbedding (hca : CorrectionAnalysis) (a : Locus W Y)
    (c : Centre a.val) :
    letI := integralTopology W Y
    Topology.IsOpenEmbedding c.integralPoint := by
  letI := integralTopology W Y
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_
    c.integralPoint_injective ?_
  · exact continuous_iff_coinduced_le.2 (le_iSup_of_le a (le_iSup_of_le c le_rfl))
  intro U hU
  change IsOpen[integralTopology W Y] (c.integralPoint '' U)
  unfold integralTopology
  refine isOpen_iSup_iff.2 fun b => isOpen_iSup_iff.2 fun d => isOpen_coinduced.2 ?_
  let O : Set (d.patch × ℤ) := {z | z.1.val ∈ c.patch}
  have hO : IsOpen O :=
    (patch_open hca c).preimage (continuous_subtype_val.comp continuous_fst)
  let ι : O → ↥(d.patch ∩ c.patch) := fun z => ⟨z.val.1.val, ⟨z.val.1.property, z.property⟩⟩
  have hι : Continuous ι :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have hχ : Continuous fun z : ↥(d.patch ∩ c.patch) => d.integralChange c z 1 := by
    simp only [integralChange_eq]
    refine continuous_sign_choice (scalarChange_continuous hca b a d c) fun z => ?_
    rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact one_ne_zero
  let φ : O → c.patch × ℤ := fun z =>
    (⟨z.val.1.val, z.property⟩, z.val.2 * d.integralChange c (ι z) 1)
  have hφ : Continuous φ :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
      _).prod_mk ((continuous_snd.comp continuous_subtype_val).mul (hχ.comp hι))
  have hlin : ∀ (z : O),
      c.integer (φ z).1.property (φ z).1.val.property
          ((d.integer z.val.1.property z.val.1.val.property).symm z.val.2) = (φ z).2 := by
    intro z
    change d.integralChange c (ι z) z.val.2 = z.val.2 * d.integralChange c (ι z) 1
    have h := map_zsmul (d.integralChange c (ι z)) z.val.2 (1 : ℤ)
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at h
  have himg : d.integralPoint ⁻¹' (c.integralPoint '' U) = Subtype.val '' (φ ⁻¹' U) := by
    ext ⟨w, s⟩
    constructor
    · rintro ⟨⟨v, t⟩, hvt, heq⟩
      have h1 : v.val = w.val := congrArg Sigma.fst heq
      have hmem : (w, s) ∈ O := by
        show w.val ∈ c.patch
        rw [← h1]
        exact v.property
      refine ⟨⟨(w, s), hmem⟩, ?_, rfl⟩
      have hv : v = ⟨w.val, hmem⟩ := Subtype.ext h1
      subst hv
      have h2 : (c.integer hmem w.val.property).symm t
          = (d.integer w.property w.val.property).symm s :=
        sigma_snd_eq (V := fun D : Locus W Y => fredholmOrientation D.val) (t := w.val) heq
      have h3 : t = (φ ⟨(w, s), hmem⟩).2 := by
        rw [← hlin ⟨(w, s), hmem⟩]
        change t = c.integer hmem w.val.property
          ((d.integer w.property w.val.property).symm s)
        rw [← h2, LinearEquiv.apply_symm_apply]
      show φ ⟨(w, s), hmem⟩ ∈ U
      have h4 : φ ⟨(w, s), hmem⟩ = (⟨w.val, hmem⟩, t) := Prod.ext rfl h3.symm
      rw [h4]
      exact hvt
    · rintro ⟨z, hz, hzz⟩
      rw [← hzz]
      refine ⟨φ z, hz, ?_⟩
      have h : (c.integer (φ z).1.property (φ z).1.val.property).symm (φ z).2
          = (d.integer z.val.1.property z.val.1.val.property).symm z.val.2 := by
        rw [LinearEquiv.symm_apply_eq]
        exact (hlin z).symm
      exact congrArg (fun v => (⟨z.val.1.val, v⟩ : IntegralTotal W Y)) h
  rw [himg]
  exact hO.isOpenMap_subtype_val _ (hU.preimage hφ)

end Charts

theorem chartAnalysis (hca : CorrectionAnalysis) : ChartAnalysis := by
  intro W Y _ _ _ _ _ _
  letI := realTopology W Y
  letI := integralTopology W Y
  refine ⟨nonempty_centre hca, fun a c => ?_, fun a b c d => ?_⟩
  · refine ⟨domain_open hca c, patch_open hca c, realPoint_openEmbedding hca a c,
      integralPoint_openEmbedding hca a c, fun z => ?_, ?_⟩
    · exact c.parity_eq a.property z.val.property z.property
    · have hD : Continuous fun z : c.patch => z.val.val :=
        continuous_subtype_val.comp continuous_subtype_val
      have h := (centre_continuity hca c _ hD (fun z => z.property)).2
      exact (h.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  · refine ⟨scalarChange_continuous hca a b c d, ?_, integralChange_eq c d⟩
    simp only [integralChange_eq]
    refine continuous_sign_choice (scalarChange_continuous hca a b c d) fun z => ?_
    rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact one_ne_zero

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart
