import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport.Conjugation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-!
# Stabilization family transport and conjugation naturality (`XT3_FA2_HOFER_GLUE_ASSOC_TRANS`)

Proves `ImplicitAtlas.Full.EL.FloerGluingAssoc.TripleFamilyTransportStep`
(Pardon arXiv:1309.2370v6, §C.13.2 p. 193 and §C.13.5 pp. 197–199):

1. `transport_along_stabilization`: path transport in the Fredholm orientation local system
   along a continuous path of Fredholm operators carrying a continuous surjective family of
   stabilizations `M(τ)` and a continuous kernel framing `Ψ(τ)` carries the `stabilizationScalar`
   unit orientation at `τ = 0` to that at `τ = 1`.
2. `stabilizationScalar_conj`: conjugation naturality of `stabilizationScalar` (in
   `Conjugation.lean`).
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
  (coord_frameChange)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
  (push_refl_frame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum
  (append_eq_of_compat push_append_refl)

open scoped Topology

section OrientationHelpers

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def toInt {D : W →L[ℝ] Y} (s : determinantModel D ≃ₗ[ℝ] ℝ) :
    fredholmOrientation D ≃ₗ[ℤ] ℤ :=
  (orientationTransport s).trans (orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero)

private theorem toInt_symm_val {D : W →L[ℝ] Y} (s : determinantModel D ≃ₗ[ℝ] ℝ) (z : ℤ) :
    ((toInt s).symm z).val (s.symm 1) = z :=
  (toInt s).apply_symm_apply z

private theorem orientationEval_eq_of_pos {D : W →L[ℝ] Y}
    (s₁ s₂ : determinantModel D ≃ₗ[ℝ] ℝ) (hpos : 0 < s₂ (s₁.symm 1))
    (φ : fredholmOrientation D) :
    φ.val (s₁.symm 1) = φ.val (s₂.symm 1) := by
  have h : s₁.symm 1 = s₂ (s₁.symm 1) • s₂.symm 1 := by
    apply s₂.injective
    rw [map_smul, s₂.apply_symm_apply, smul_eq_mul, mul_one]
  rw [h]
  exact φ.property.1 (s₂.symm 1) (s₂ (s₁.symm 1)) hpos

private theorem toInt_eq_of_pos {D : W →L[ℝ] Y}
    (s₁ s₂ : determinantModel D ≃ₗ[ℝ] ℝ) (hpos : 0 < s₂ (s₁.symm 1)) :
    toInt s₁ = toInt s₂ := by
  apply LinearEquiv.ext
  intro φ
  exact orientationEval_eq_of_pos s₁ s₂ hpos φ

private theorem push_push {A B C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] B) (v : B ≃ₗ[ℝ] C) :
    DetFrame.push (DetFrame.push a u) v = DetFrame.push a (u.trans v) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, LinearEquiv.trans_apply]
  congr 1

private theorem det_linearEquiv_ne_zero {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] V) :
    LinearMap.det e.toLinearMap ≠ 0 := by
  intro h0
  have hmul : LinearMap.det e.symm.toLinearMap * LinearMap.det e.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => e.symm_apply_apply v
    rw [hid, LinearMap.det_id]
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

private theorem det_linearEquiv_symm {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] V) :
    LinearMap.det e.symm.toLinearMap = (LinearMap.det e.toLinearMap)⁻¹ := by
  have hmul : LinearMap.det e.symm.toLinearMap * LinearMap.det e.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => e.symm_apply_apply v
    rw [hid, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_left hmul

private theorem augmented_eq_add {N : ℕ} (D : W →L[ℝ] Y) (M : Aux N →L[ℝ] Y) :
    augmented D M.toLinearMap =
      M.comp (ContinuousLinearMap.fst ℝ (Aux N) W) +
        D.comp (ContinuousLinearMap.snd ℝ (Aux N) W) :=
  ContinuousLinearMap.ext fun _ => rfl

private theorem continuous_augmented_varying {X : Type} [TopologicalSpace X] {N : ℕ}
    (D : X → W →L[ℝ] Y) (hD : Continuous D)
    (M : X → (Aux N →L[ℝ] Y)) (hM : Continuous M) :
    Continuous fun x : X => augmented (D x) (M x).toLinearMap := by
  have h : (fun x : X => augmented (D x) (M x).toLinearMap) =
      fun x => (M x).comp (ContinuousLinearMap.fst ℝ (Aux N) W) +
        (D x).comp (ContinuousLinearMap.snd ℝ (Aux N) W) := by
    funext x
    exact augmented_eq_add (D x) (M x)
  rw [h]
  exact (hM.clm_comp continuous_const).add (hD.clm_comp continuous_const)

private def augKerEquiv {N : ℕ} (D : W →L[ℝ] Y) (L : Aux N →ₗ[ℝ] Y) :
    operatorKernel (augmented D L) ≃ₗ[ℝ] stabilizedKernel D L where
  toFun x := ⟨x.val, by
    change stabilizedValue D L x.val = 0
    rw [← augmented_apply]
    exact x.property⟩
  invFun x := ⟨x.val, by
    change augmented D L x.val = 0
    rw [augmented_apply]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def moveStab {N : ℕ} {D₁ D₂ : W →L[ℝ] Y}
    {L₁ L₂ : Aux N →ₗ[ℝ] Y} {Q : Y →L[ℝ] Aux N × W}
    (h₁ : CanCorrect (augmented D₁ L₁) Q) (h₂ : CanCorrect (augmented D₂ L₂) Q) :
    stabilizedKernel D₁ L₁ ≃ₗ[ℝ] stabilizedKernel D₂ L₂ :=
  ((augKerEquiv D₁ L₁).symm.trans (kernelChange h₁ h₂)).trans (augKerEquiv D₂ L₂)

private theorem stabilizationScalar_endpoint_eq {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {N : ℕ} {D₁ D₂ : W →L[ℝ] Y} (hEq : D₁ = D₂)
    (hD₁ : fredholmCondition D₁) (hD₂ : fredholmCondition D₂)
    (L : Aux N →ₗ[ℝ] Y)
    (hs₁ : Function.Surjective (stabilizedValue D₁ L))
    (hs₂ : Function.Surjective (stabilizedValue D₂ L))
    (kV : DetFrame.Frame V) (f : DetFrame.Frame (Aux N))
    (e₁ κ : V ≃ₗ[ℝ] stabilizedKernel D₁ L)
    (hdet : 0 < LinearMap.det (e₁.symm.toLinearMap ∘ₗ κ.toLinearMap))
    (z : ℤ) :
    (⟨⟨D₁, hD₁⟩, (toInt (stabilizationScalar D₁ hD₁ L hs₁ (DetFrame.push kV e₁) f)).symm z⟩ :
        IntegralTotal W Y) =
      ⟨⟨D₂, hD₂⟩,
        (toInt (stabilizationScalar D₂ hD₂ L hs₂
          (DetFrame.push kV (κ.trans (stabilizedKernelEq hEq))) f)).symm z⟩ := by
  subst hEq
  have hκ : κ.trans (stabilizedKernelEq (rfl : D₁ = D₁)) = κ := LinearEquiv.ext fun _ => rfl
  rw [hκ]
  congr 1
  have hpos :
      0 < stabilizationScalar D₁ hD₁ L hs₁ (DetFrame.push kV e₁) f
            ((stabilizationScalar D₁ hD₁ L hs₁ (DetFrame.push kV κ) f).symm 1) := by
    rw [stabilizationScalar_frameChange D₁ hD₁ L hs₁ (DetFrame.push kV κ) (DetFrame.push kV e₁) f f,
      (stabilizationScalar D₁ hD₁ L hs₁ (DetFrame.push kV κ) f).apply_symm_apply,
      Basis.det_self, mul_one, mul_one,
      HoferAlgebra.det_push_push kV e₁ κ]
    exact hdet
  rw [toInt_eq_of_pos _ _ hpos]

end OrientationHelpers

section VaryingStabilization

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Continuity of the real determinant-line transition scalar between a fixed `Centre` at `D₀`
with auxiliary map `M₀` and a continuously varying stabilization `(D x, M x)` sharing the same
approximate right inverse `Q₀`. -/
private theorem varying_scale_ratio_continuous {X : Type} [TopologicalSpace X] {N : ℕ}
    (D₀_op : W →L[ℝ] Y) (hD₀ : fredholmCondition D₀_op) (M₀ : Aux N →L[ℝ] Y)
    (Q₀ : Y →L[ℝ] Aux N × W) (hQ₀ : SplitBy (augmented D₀_op M₀.toLinearMap) Q₀)
    (basisK : DetFrame.Frame (stabilizedKernel D₀_op M₀.toLinearMap))
    (basisF : DetFrame.Frame (Aux N))
    (D : X → W →L[ℝ] Y) (hDc : Continuous D) (hD : ∀ x, fredholmCondition (D x))
    (M : X → (Aux N →L[ℝ] Y)) (hM : Continuous M)
    (hcm : ∀ x, CanCorrect (augmented (D x) M₀.toLinearMap) Q₀)
    (hdm : ∀ x, CanCorrect (augmented (D x) (M x).toLinearMap) Q₀) :
    let c : Centre D₀_op := ⟨N, M₀.toLinearMap, Q₀, hQ₀, basisK, basisF⟩
    Continuous fun x : X =>
      stabilizationScalar (D x) (hD x) (M x).toLinearMap (CanCorrect.split (hdm x)).onto
        (DetFrame.push basisK (moveStab hQ₀.canCorrect (hdm x)))
        basisF ((c.scale (hcm x) (hD x)).symm 1) := by
  intro c
  letI := stabilized_finite D₀_op M₀.toLinearMap hD₀
  letI := stabilized_finite Chart.D₀ (0 : Aux N →ₗ[ℝ] Chart.V₀) Chart.fred₀
  let L₀ : Aux N →ₗ[ℝ] Y := M₀.toLinearMap
  let L : X → Aux N →ₗ[ℝ] Y := fun x => (M x).toLinearMap
  let Nmap : X → (Aux N × Aux N) →ₗ[ℝ] Y := fun x => L₀.coprod (L x)
  let σ₁ : X → Aux N →ₗ[ℝ] Aux N × W := fun x =>
    (correct (augmented (D x) L₀) Q₀).toLinearMap ∘ₗ L x
  let σ₂ : X → Aux N →ₗ[ℝ] Aux N × W := fun x =>
    (correct (augmented (D x) (L x)) Q₀).toLinearMap ∘ₗ L₀
  have hσ₁ : ∀ x g, L₀ (σ₁ x g).1 + D x (σ₁ x g).2 = L x g := fun x g =>
    (CanCorrect.split (hcm x)) (L x g)
  have hσ₂ : ∀ x g, L x (σ₂ x g).1 + D x (σ₂ x g).2 = L₀ g := fun x g =>
    (CanCorrect.split (hdm x)) (L₀ g)
  have hN₁ : ∀ x (p : Aux N × Aux N),
      Nmap x ((LinearEquiv.refl ℝ (Aux N × Aux N)) p) = L₀ p.1 + L x p.2 := fun _ _ => rfl
  have hN₂ : ∀ x (p : Aux N × Aux N),
      Nmap x ((LinearEquiv.prodComm ℝ (Aux N) (Aux N)) p) = L x p.1 + L₀ p.2 :=
    fun _ _ => add_comm _ _
  have hs₁ : ∀ x, Function.Surjective (stabilizedValue (D x) L₀) := fun x =>
    (CanCorrect.split (hcm x)).onto
  have hs₂ : ∀ x, Function.Surjective (stabilizedValue (D x) (L x)) := fun x =>
    (CanCorrect.split (hdm x)).onto
  have h₃ : ∀ x, Function.Surjective (stabilizedValue (D x) (Nmap x)) := by
    intro x y
    obtain ⟨⟨a, w⟩, h⟩ := hs₁ x y
    refine ⟨((a, 0), w), ?_⟩
    change L₀ a + L x 0 + D x w = y
    rw [map_zero, add_zero]
    exact h
  letI := fun x => stabilized_finite (D x) (Nmap x) (hD x)
  letI := fun x => stabilized_finite (D x) L₀ (hD x)
  letI := fun x => stabilized_finite (D x) (L x) (hD x)
  let m₁ : ∀ x : X, stabilizedKernel D₀_op L₀ ≃ₗ[ℝ] stabilizedKernel (D x) L₀ :=
    fun x => c.move (hcm x)
  let m₂ : ∀ x : X, stabilizedKernel D₀_op L₀ ≃ₗ[ℝ] stabilizedKernel (D x) (L x) :=
    fun x => moveStab hQ₀.canCorrect (hdm x)
  let e₁ := fun x => Chart.addEquiv (D x) L₀ (L x) (Nmap x) (LinearEquiv.refl ℝ _)
    (σ₁ x) (hN₁ x) (hσ₁ x)
  let e₂ := fun x => Chart.addEquiv (D x) (L x) L₀ (Nmap x) (LinearEquiv.prodComm ℝ _ _)
    (σ₂ x) (hN₂ x) (hσ₂ x)
  let w₁ : X → (Aux N × Aux N) ≃ₗ[ℝ] (Aux N × Aux N) := fun x =>
    (Chart.shear (σ₁ x)).trans (LinearEquiv.refl ℝ _)
  let w₂ : X → (Aux N × Aux N) ≃ₗ[ℝ] (Aux N × Aux N) := fun x =>
    (Chart.shear (σ₂ x)).trans (LinearEquiv.prodComm ℝ _ _)
  obtain ⟨k', f', y₀, a', c', hy₀, hY₀⟩ := Chart.trivial_frames (Aux N)
  have H₁ := fun x => Chart.chart_add (D x) L₀ (L x) (Nmap x) (LinearEquiv.refl ℝ _)
    (σ₁ x) (hN₁ x) (hσ₁ x) (hD x) (hs₁ x) (h₃ x) k' f' y₀ a' c' hy₀ hY₀
  have H₂ := fun x => Chart.chart_add (D x) (L x) L₀ (Nmap x) (LinearEquiv.prodComm ℝ _ _)
    (σ₂ x) (hN₂ x) (hσ₂ x) (hD x) (hs₂ x) (h₃ x) k' f' y₀ a' c' hy₀ hY₀
  let s₀ := DetFrame.append basisK k'
    (LinearEquiv.refl ℝ
      (stabilizedKernel D₀_op L₀ × stabilizedKernel Chart.D₀ (0 : Aux N →ₗ[ℝ] Chart.V₀)))
  let t₀ := DetFrame.append basisF f' (LinearEquiv.refl ℝ (Aux N × Aux N))
  let θ₁ : ∀ x : X,
      (stabilizedKernel D₀_op L₀ × stabilizedKernel Chart.D₀ (0 : Aux N →ₗ[ℝ] Chart.V₀)) ≃ₗ[ℝ]
        stabilizedKernel (D x) (Nmap x) :=
    fun x => ((m₁ x).prod (LinearEquiv.refl ℝ _)).trans (e₁ x)
  let θ₂ : ∀ x : X,
      (stabilizedKernel D₀_op L₀ × stabilizedKernel Chart.D₀ (0 : Aux N →ₗ[ℝ] Chart.V₀)) ≃ₗ[ℝ]
        stabilizedKernel (D x) (Nmap x) :=
    fun x => ((m₂ x).prod (LinearEquiv.refl ℝ _)).trans (e₂ x)
  let τ := LinearEquiv.refl ℝ
    (stabilizedKernel D₀_op L₀ × stabilizedKernel Chart.D₀ (0 : Aux N →ₗ[ℝ] Chart.V₀))
  let τ' := LinearEquiv.prodComm ℝ (Aux N) (Aux N)
  have hK₁ : ∀ x,
      DetFrame.append (DetFrame.push basisK (m₁ x)) k' (e₁ x) = DetFrame.push s₀ (θ₁ x) := by
    intro x
    have h := append_eq_of_compat (θ₁ x) (e₁ x) (m₁ x) (LinearEquiv.refl ℝ _)
      basisK k' (fun _ => rfl)
    rw [push_refl_frame] at h
    rw [← h]
    exact (push_append_refl (θ₁ x) basisK k').symm
  have hK₂ : ∀ x,
      DetFrame.append (DetFrame.push basisK (m₂ x)) k' (e₂ x) = DetFrame.push s₀ (θ₂ x) := by
    intro x
    have h := append_eq_of_compat (θ₂ x) (e₂ x) (m₂ x) (LinearEquiv.refl ℝ _)
      basisK k' (fun _ => rfl)
    rw [push_refl_frame] at h
    rw [← h]
    exact (push_append_refl (θ₂ x) basisK k').symm
  have hF₁ : ∀ x, DetFrame.append basisF f' (w₁ x) = DetFrame.push t₀ (w₁ x) := fun x =>
    (push_append_refl (w₁ x) basisF f').symm
  have hF₂ : ∀ x, DetFrame.append basisF f' (w₂ x) = DetFrame.push t₀ (w₂ x) := fun x =>
    (push_append_refl (w₂ x) basisF f').symm
  let T : X →
      (stabilizedKernel D₀_op L₀ × stabilizedKernel Chart.D₀ (0 : Aux N →ₗ[ℝ] Chart.V₀)) ≃ₗ[ℝ]
        (stabilizedKernel D₀_op L₀ × stabilizedKernel Chart.D₀ (0 : Aux N →ₗ[ℝ] Chart.V₀)) :=
    fun x => ((θ₁ x).trans (θ₂ x).symm).trans τ
  let T' : X → (Aux N × Aux N) ≃ₗ[ℝ] (Aux N × Aux N) :=
    fun x => ((w₂ x).trans (w₁ x).symm).trans τ'
  let ε : ℝ := (-1) ^ ((Module.finrank ℝ (stabilizedKernel D₀_op L₀)
    + Module.finrank ℝ (Aux N)) * Module.finrank ℝ (Aux N))
  have hε : ε * ε = 1 := by
    simp only [ε]
    rw [← mul_pow]
    norm_num
  have hform :
      (fun x : X =>
        stabilizationScalar (D x) (hD x) (L x) (hs₂ x) (DetFrame.push basisK (m₂ x)) basisF
          ((c.scale (hcm x) (hD x)).symm 1)) =
      fun x => ε * ε * ((DetFrame.push s₀ τ).det s₀ * LinearMap.det (T x).toLinearMap)
        * ((DetFrame.push t₀ τ').det t₀ * LinearMap.det (T' x).toLinearMap) := by
    funext x
    set v : determinantModel (D x) := (c.scale (hcm x) (hD x)).symm 1 with hv
    have hcx : c.scale (hcm x) (hD x) v = 1 := LinearEquiv.apply_symm_apply _ _
    have E₁ := H₁ x (DetFrame.push basisK (m₁ x)) basisF v
    have E₂ := H₂ x (DetFrame.push basisK (m₂ x)) basisF v
    have r₁ : Module.finrank ℝ (stabilizedKernel (D x) L₀) =
        Module.finrank ℝ (stabilizedKernel D₀_op L₀) := (m₁ x).finrank_eq.symm
    have r₂ : Module.finrank ℝ (stabilizedKernel (D x) (L x)) =
        Module.finrank ℝ (stabilizedKernel D₀_op L₀) := (m₂ x).finrank_eq.symm
    have hε₁ : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel (D x) L₀)
        + Module.finrank ℝ (Aux N)) * Module.finrank ℝ (Aux N)) = ε := by rw [r₁]
    have hε₂ : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel (D x) (L x))
        + Module.finrank ℝ (Aux N)) * Module.finrank ℝ (Aux N)) = ε := by rw [r₂]
    rw [hε₁] at E₁
    rw [hε₂] at E₂
    have F₁ : DetFrame.coord (DetFrame.push s₀ (θ₁ x)) (DetFrame.push t₀ (w₁ x))
        (stabilizationChart (D x) (Nmap x) (hD x) (h₃ x) v) = ε := by
      rw [← hK₁ x, ← hF₁ x]
      exact E₁.trans (by change ε * c.scale (hcm x) (hD x) v = ε; rw [hcx, mul_one])
    have F₂ : DetFrame.coord (DetFrame.push s₀ (θ₂ x)) (DetFrame.push t₀ (w₂ x))
        (stabilizationChart (D x) (Nmap x) (hD x) (h₃ x) v) =
        ε * stabilizationScalar (D x) (hD x) (L x) (hs₂ x) (DetFrame.push basisK (m₂ x)) basisF v := by
      rw [← hK₂ x, ← hF₂ x]
      exact E₂
    rw [coord_frameChange (DetFrame.push s₀ (θ₁ x)) (DetFrame.push s₀ (θ₂ x))
      (DetFrame.push t₀ (w₁ x)) (DetFrame.push t₀ (w₂ x)), F₁,
      Chart.det_push_push s₀ s₀ (θ₁ x) (θ₂ x) τ,
      Chart.det_push_push t₀ t₀ (w₂ x) (w₁ x) τ', smul_eq_mul] at F₂
    linear_combination (-ε) * F₂ -
      (stabilizationScalar (D x) (hD x) (L x) (hs₂ x) (DetFrame.push basisK (m₂ x)) basisF v) * hε
  rw [hform]
  obtain ⟨_, hcorrCont, hprojCont, _⟩ := Correction.correctionAnalysis (Aux N × W) Y
  have haug₁ : Continuous fun x : X => (augmented (D x) L₀, Q₀) :=
    ((Chart.continuous_augmented L₀).comp hDc).prod_mk continuous_const
  have haug₂ : Continuous fun x : X => (augmented (D x) (L x), Q₀) :=
    (continuous_augmented_varying D hDc M hM).prod_mk continuous_const
  have hc₁_corr : Continuous fun x : X => correct (augmented (D x) L₀) Q₀ :=
    hcorrCont.comp_continuous haug₁ hcm
  have hc₁_proj : Continuous fun x : X =>
      project (augmented (D x) L₀) (correct (augmented (D x) L₀) Q₀) :=
    hprojCont.comp_continuous haug₁ hcm
  have hc₂_corr : Continuous fun x : X => correct (augmented (D x) (L x)) Q₀ :=
    hcorrCont.comp_continuous haug₂ hdm
  have hT : Continuous fun x => LinearMap.det (T x).toLinearMap := by
    refine Chart.continuous_det_family _ fun v => ?_
    let Y₁ : X → (Aux N × Aux N) × W := fun x => (θ₁ x v).val
    have hY : Continuous Y₁ := by
      have hk : Continuous fun x =>
          project (augmented (D x) L₀) (correct (augmented (D x) L₀) Q₀) v.1.val :=
        hc₁_proj.clm_apply continuous_const
      have hq : Continuous fun x => correct (augmented (D x) L₀) Q₀ (M x v.2.val.1) :=
        hc₁_corr.clm_apply (hM.clm_apply continuous_const)
      exact ((hk.fst.sub hq.fst).prod_mk (continuous_const (y := v.2.val.1))).prod_mk
        (hk.snd.sub hq.snd)
    have hq' : Continuous fun x => correct (augmented (D x) (L x)) Q₀ (M₀ (Y₁ x).1.1) :=
      hc₂_corr.clm_apply (M₀.continuous.comp hY.fst.fst)
    have h1 : Continuous fun x => ((θ₂ x).symm (θ₁ x v)).1.val :=
      (project (augmented D₀_op L₀) (correct (augmented D₀_op L₀) Q₀)).continuous.comp
        ((hY.fst.snd.add hq'.fst).prod_mk (hY.snd.add hq'.snd))
    have h2 : Continuous fun x => ((θ₂ x).symm (θ₁ x v)).2.val :=
      hY.fst.fst.prod_mk (continuous_const (y := (0 : Chart.V₀)))
    exact (continuous_induced_rng.2 h1 : Continuous fun x => ((θ₂ x).symm (θ₁ x v)).1).prod_mk
      (continuous_induced_rng.2 h2 : Continuous fun x => ((θ₂ x).symm (θ₁ x v)).2)
  have hT' : Continuous fun x => LinearMap.det (T' x).toLinearMap := by
    refine Chart.continuous_det_family _ fun v => ?_
    let b : X → Aux N := fun x => v.1 - (correct (augmented (D x) (L x)) Q₀ (M₀ v.2)).1
    have hq₂ : Continuous fun x => correct (augmented (D x) (L x)) Q₀ (M₀ v.2) :=
      hc₂_corr.clm_apply continuous_const
    have hb : Continuous b := continuous_const.sub hq₂.fst
    have hq₁ : Continuous fun x => correct (augmented (D x) L₀) Q₀ (M x (b x)) :=
      hc₁_corr.clm_apply (hM.clm_apply hb)
    exact hb.prod_mk (continuous_const.add hq₁.fst)
  exact (continuous_const.mul (continuous_const.mul hT)).mul (continuous_const.mul hT')

/-- Local continuity of the stabilization-framed orientation section around any `τ₀ : Interval`. -/
private theorem section_continuousAt {N : ℕ} {a b : Locus W Y} (p : Path a b)
    (M : Interval → (Aux N →L[ℝ] Y)) (hM : Continuous M)
    (hsurj : ∀ τ : Interval, Function.Surjective (stabilizedValue (p τ).val (M τ).toLinearMap))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Ψ : Interval → (V →L[ℝ] Aux N × W)) (hΨ : Continuous Ψ)
    (hmem : ∀ τ v, Ψ τ v ∈ LinearMap.ker (stabilizedValue (p τ).val (M τ).toLinearMap))
    (hbij : ∀ τ, Function.Bijective (fun v =>
      (⟨Ψ τ v, hmem τ v⟩ : stabilizedKernel (p τ).val (M τ).toLinearMap)))
    (kV : DetFrame.Frame V) (f : DetFrame.Frame (Aux N)) (z₀ : ℤ) (τ₀ : Interval) :
    let e : ∀ τ, V ≃ₗ[ℝ] stabilizedKernel (p τ).val (M τ).toLinearMap := fun τ =>
      LinearEquiv.ofBijective ((Ψ τ).toLinearMap.codRestrict _ (hmem τ)) (hbij τ)
    let s : ∀ τ, determinantModel (p τ).val ≃ₗ[ℝ] ℝ := fun τ =>
      stabilizationScalar (p τ).val (p τ).property (M τ).toLinearMap (hsurj τ)
        (DetFrame.push kV (e τ)) f
    letI := integralTopology W Y
    ContinuousAt (fun τ : Interval => (⟨p τ, (toInt (s τ)).symm z₀⟩ : IntegralTotal W Y)) τ₀ := by
  intro e s
  letI := integralTopology W Y
  let D : Interval → W →L[ℝ] Y := fun τ => (p τ).val
  have hDc : Continuous D := continuous_subtype_val.comp p.continuous
  obtain ⟨Q₀, hQ₀⟩ := (Correction.correctionAnalysis W Y).2.2.2.2 (D τ₀) (p τ₀).property N
    (M τ₀).toLinearMap (hsurj τ₀)
  let c : Centre (D τ₀) := ⟨N, (M τ₀).toLinearMap, Q₀, hQ₀, DetFrame.push kV (e τ₀), f⟩
  have hopenU : IsOpen {z : ((Aux N × W) →L[ℝ] Y) × (Y →L[ℝ] Aux N × W) | CanCorrect z.1 z.2} :=
    (Correction.correctionAnalysis (Aux N × W) Y).1
  let S : Set Interval :=
    {τ | CanCorrect (augmented (D τ) (M τ₀).toLinearMap) Q₀ ∧
      CanCorrect (augmented (D τ) (M τ).toLinearMap) Q₀}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {τ | CanCorrect (augmented (D τ) (M τ₀).toLinearMap) Q₀} :=
      hopenU.preimage (((Chart.continuous_augmented (M τ₀).toLinearMap).comp hDc).prod_mk continuous_const)
    have h2 : IsOpen {τ | CanCorrect (augmented (D τ) (M τ).toLinearMap) Q₀} :=
      hopenU.preimage ((continuous_augmented_varying D hDc M hM).prod_mk continuous_const)
    exact h1.inter h2
  have hτ₀_mem : τ₀ ∈ S := ⟨hQ₀.canCorrect, hQ₀.canCorrect⟩
  have hcm : ∀ x : S, CanCorrect (augmented (D x.val) (M τ₀).toLinearMap) Q₀ := fun x => x.property.1
  have hdm : ∀ x : S, CanCorrect (augmented (D x.val) (M x.val).toLinearMap) Q₀ := fun x => x.property.2
  letI := stabilized_finite (D τ₀) (M τ₀).toLinearMap (p τ₀).property
  let m₂ : ∀ x : S, stabilizedKernel (D τ₀) (M τ₀).toLinearMap ≃ₗ[ℝ]
      stabilizedKernel (D x.val) (M x.val).toLinearMap := fun x =>
    moveStab hQ₀.canCorrect (hdm x)
  have hratio₁ : Continuous fun x : S =>
      stabilizationScalar (D x.val) (p x.val).property (M x.val).toLinearMap
        (CanCorrect.split (hdm x)).onto
        (DetFrame.push c.basisK (m₂ x)) f
        ((c.scale (hcm x) (p x.val).property).symm 1) :=
    varying_scale_ratio_continuous (D τ₀) (p τ₀).property (M τ₀) Q₀ hQ₀ c.basisK f
      (fun x : S => D x.val) (hDc.comp continuous_subtype_val) (fun x => (p x.val).property)
      (fun x : S => M x.val) (hM.comp continuous_subtype_val) hcm hdm
  let α : S → (V ≃ₗ[ℝ] V) := fun x => ((e x.val).trans (m₂ x).symm).trans (e τ₀).symm
  have hα_cont : Continuous fun x : S => LinearMap.det (α x).toLinearMap := by
    refine Chart.continuous_det_family _ fun v => ?_
    have h1 : Continuous fun x : S => ((m₂ x).symm (e x.val v)).val :=
      (project (augmented (D τ₀) (M τ₀).toLinearMap)
        (correct (augmented (D τ₀) (M τ₀).toLinearMap) Q₀)).continuous.comp
        ((hΨ.comp continuous_subtype_val).clm_apply continuous_const)
    have h2 : Continuous fun x : S => (m₂ x).symm (e x.val v) :=
      continuous_induced_rng.2 h1
    exact (LinearMap.continuous_of_finiteDimensional (e τ₀).symm.toLinearMap).comp h2
  have hα_ne : ∀ x : S, LinearMap.det (α x).toLinearMap ≠ 0 := fun x =>
    det_linearEquiv_ne_zero (α x)
  let q : S → ℝ := fun x => s x.val ((c.scale (hcm x) (p x.val).property).symm 1)
  have hq_eq : q = fun x : S =>
      (LinearMap.det (α x).toLinearMap)⁻¹ *
        stabilizationScalar (D x.val) (p x.val).property (M x.val).toLinearMap
          (CanCorrect.split (hdm x)).onto
          (DetFrame.push c.basisK (m₂ x)) f
          ((c.scale (hcm x) (p x.val).property).symm 1) := by
    funext x
    dsimp only [q, s]
    have hpush : DetFrame.push c.basisK (m₂ x) = DetFrame.push kV ((e τ₀).trans (m₂ x)) :=
      push_push kV (e τ₀) (m₂ x)
    have hfc := stabilizationScalar_frameChange (D x.val) (p x.val).property (M x.val).toLinearMap
      (hsurj x.val) (DetFrame.push c.basisK (m₂ x)) (DetFrame.push kV (e x.val)) f f
      ((c.scale (hcm x) (p x.val).property).symm 1)
    rw [hfc, Basis.det_self, mul_one, hpush,
      HoferAlgebra.det_push_push kV (e x.val) ((e τ₀).trans (m₂ x))]
    have hcomp : (e x.val).symm.toLinearMap ∘ₗ ((e τ₀).trans (m₂ x)).toLinearMap =
        (α x).symm.toLinearMap := by
      ext v
      rfl
    rw [hcomp, det_linearEquiv_symm (α x)]
  have hq_cont : Continuous q := by
    rw [hq_eq]
    exact (hα_cont.inv₀ hα_ne).mul hratio₁
  have hq_pos0 : 0 < q ⟨τ₀, hτ₀_mem⟩ := by
    have hmove : c.move (hcm ⟨τ₀, hτ₀_mem⟩) = LinearEquiv.refl ℝ _ :=
      LinearEquiv.ext fun x => kernelChange_self hQ₀.canCorrect x
    have hscale : c.scale (hcm ⟨τ₀, hτ₀_mem⟩) (p τ₀).property = s τ₀ := by
      change (stabilizationChart (D τ₀) (M τ₀).toLinearMap (p τ₀).property _).trans
          (DetFrame.coord (DetFrame.push c.basisK (c.move (hcm ⟨τ₀, hτ₀_mem⟩))) f) =
        (stabilizationChart (D τ₀) (M τ₀).toLinearMap (p τ₀).property (hsurj τ₀)).trans
          (DetFrame.coord (DetFrame.push kV (e τ₀)) f)
      rw [hmove, push_refl_frame]
    change 0 < s τ₀ ((c.scale (hcm ⟨τ₀, hτ₀_mem⟩) (p τ₀).property).symm 1)
    rw [hscale, (s τ₀).apply_symm_apply]
    exact zero_lt_one
  let S' : Set Interval := Subtype.val '' {x : S | 0 < q x}
  have hS'_open : IsOpen S' :=
    hS_open.isOpenMap_subtype_val _ (isOpen_lt continuous_const hq_cont)
  have hτ₀_mem' : τ₀ ∈ S' := ⟨⟨τ₀, hτ₀_mem⟩, hq_pos0, rfl⟩
  have hS'_sub : ∀ τ ∈ S', τ ∈ S := by
    rintro τ ⟨x, _, rfl⟩
    exact x.property
  have hchart_cont : Continuous c.integralPoint :=
    continuous_iff_coinduced_le.2 (le_iSup_of_le (p τ₀) (le_iSup_of_le c le_rfl))
  have hrestrict_eq :
      S'.restrict (fun τ : Interval => (⟨p τ, (toInt (s τ)).symm z₀⟩ : IntegralTotal W Y)) =
      fun x : S' => c.integralPoint (⟨p x.val, (hS'_sub x.val x.property).1⟩, z₀) := by
    funext ⟨τ, hτ'⟩
    rcases hτ' with ⟨⟨τ', hτS⟩, hpos, rfl⟩
    change (⟨p τ', (toInt (s τ')).symm z₀⟩ : IntegralTotal W Y) =
      ⟨p τ', (toInt (c.scale hτS.1 (p τ').property)).symm z₀⟩
    congr 1
    rw [toInt_eq_of_pos (c.scale hτS.1 (p τ').property) (s τ') hpos]
  have hsub_cont : ContinuousOn
      (fun τ : Interval => (⟨p τ, (toInt (s τ)).symm z₀⟩ : IntegralTotal W Y)) S' := by
    rw [continuousOn_iff_continuous_restrict, hrestrict_eq]
    exact hchart_cont.comp
      (((p.continuous.comp continuous_subtype_val).subtype_mk fun x =>
        (hS'_sub x.val x.property).1).prod_mk continuous_const)
  exact (hsub_cont τ₀ hτ₀_mem').continuousAt (hS'_open.mem_nhds hτ₀_mem')

/-- First conjunct of `TripleFamilyTransportStep`: path transport along a continuous family of
surjective stabilizations and continuous kernel frames. -/
theorem transport_along_stabilization
    {N : ℕ} (h : PathLifting) {a b : Locus W Y} (p : Path a b)
    (M : Interval → (Aux N →L[ℝ] Y)) (hM : Continuous M)
    (hsurj : ∀ τ : Interval, Function.Surjective (stabilizedValue (p τ).val (M τ).toLinearMap))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Ψ : Interval → (V →L[ℝ] Aux N × W)) (hΨ : Continuous Ψ)
    (hmem : ∀ τ v, Ψ τ v ∈ LinearMap.ker (stabilizedValue (p τ).val (M τ).toLinearMap))
    (hbij : ∀ τ, Function.Bijective (fun v =>
      (⟨Ψ τ v, hmem τ v⟩ : stabilizedKernel (p τ).val (M τ).toLinearMap)))
    (kV : DetFrame.Frame V) (f : DetFrame.Frame (Aux N))
    (κ₀ : V ≃ₗ[ℝ] stabilizedKernel (p 0).val (M 0).toLinearMap)
    (κ₁ : V ≃ₗ[ℝ] stabilizedKernel (p 1).val (M 1).toLinearMap)
    (hdet0 : 0 < LinearMap.det
      ((LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).symm.toLinearMap ∘ₗ
        κ₀.toLinearMap))
    (hdet1 : 0 < LinearMap.det
      ((LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).symm.toLinearMap ∘ₗ
        κ₁.toLinearMap))
    (hs0 : Function.Surjective (stabilizedValue a.val (M 0).toLinearMap))
    (hs1 : Function.Surjective (stabilizedValue b.val (M 1).toLinearMap))
    (φ : fredholmOrientation a.val) :
    (pathTransport h p φ).val
      ((stabilizationScalar b.val b.property (M 1).toLinearMap hs1
          (DetFrame.push kV (κ₁.trans (stabilizedKernelEq (congrArg Subtype.val p.target)))) f).symm 1)
      = φ.val
          ((stabilizationScalar a.val a.property (M 0).toLinearMap hs0
              (DetFrame.push kV (κ₀.trans (stabilizedKernelEq (congrArg Subtype.val p.source)))) f).symm 1) := by
  let e : ∀ τ, V ≃ₗ[ℝ] stabilizedKernel (p τ).val (M τ).toLinearMap := fun τ =>
    LinearEquiv.ofBijective ((Ψ τ).toLinearMap.codRestrict _ (hmem τ)) (hbij τ)
  let s : ∀ τ, determinantModel (p τ).val ≃ₗ[ℝ] ℝ := fun τ =>
    stabilizationScalar (p τ).val (p τ).property (M τ).toLinearMap (hsurj τ)
      (DetFrame.push kV (e τ)) f
  let s_a : determinantModel a.val ≃ₗ[ℝ] ℝ :=
    stabilizationScalar a.val a.property (M 0).toLinearMap hs0
      (DetFrame.push kV (κ₀.trans (stabilizedKernelEq (congrArg Subtype.val p.source)))) f
  let s_b : determinantModel b.val ≃ₗ[ℝ] ℝ :=
    stabilizationScalar b.val b.property (M 1).toLinearMap hs1
      (DetFrame.push kV (κ₁.trans (stabilizedKernelEq (congrArg Subtype.val p.target)))) f
  let z₀ : ℤ := φ.val (s_a.symm 1)
  let ψ_b : fredholmOrientation b.val := (toInt s_b).symm z₀
  let u : Interval → IntegralTotal W Y := fun τ => ⟨p τ, (toInt (s τ)).symm z₀⟩
  have hu_cont : @Continuous Interval (IntegralTotal W Y) _ (integralTopology W Y) u := by
    letI := integralTopology W Y
    exact continuous_iff_continuousAt.2 fun τ₀ =>
      section_continuousAt p M hM hsurj Ψ hΨ hmem hbij kV f z₀ τ₀
  have hu0 : u 0 = ⟨a, φ⟩ := by
    have h0 := stabilizationScalar_endpoint_eq (congrArg Subtype.val p.source)
      (p 0).property a.property (M 0).toLinearMap (hsurj 0) hs0 kV f (e 0) κ₀ hdet0 z₀
    have hφ : (toInt s_a).symm z₀ = φ := (toInt s_a).symm_apply_apply φ
    simpa only [u, s, s_a, hφ] using h0
  have hu1 : u 1 = ⟨b, ψ_b⟩ := by
    have h1 := stabilizationScalar_endpoint_eq (congrArg Subtype.val p.target)
      (p 1).property b.property (M 1).toLinearMap (hsurj 1) hs1 kV f (e 1) κ₁ hdet1 z₀
    simpa only [u, s, s_b, ψ_b] using h1
  have hlift : Lifted p φ ψ_b := ⟨u, hu_cont, fun _ => rfl, hu0, hu1⟩
  have htr : pathTransport h p φ = ψ_b := (pathTransport_spec h p φ ψ_b).mp hlift
  rw [htr]
  exact toInt_symm_val s_b z₀

end VaryingStabilization

/-- Target proof of `TripleFamilyTransportStep` (`XT3_FA2_HOFER_GLUE_ASSOC_TRANS`). -/
theorem proved : TripleFamilyTransportStep := by
  refine ⟨?_, ?_⟩
  · intro W Y _ _ _ _ _ _ N h a b p M hM hsurj V _ _ _ Ψ hΨ hmem hbij kV f κ₀ κ₁ hdet0 hdet1 hs0 hs1 φ
    exact transport_along_stabilization h p M hM hsurj Ψ hΨ hmem hbij kV f κ₀ κ₁ hdet0 hdet1 hs0 hs1 φ
  · intro W₁ Y₁ W Y _ _ _ _ _ _ _ _ D hD e f c n₁ n₂ L₁ L₂ hs₁ hs₂ u hu k₁ f₁ φ
    exact stabilizationScalar_conj D hD e f c L₁ L₂ hs₁ hs₂ u hu k₁ f₁ φ

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport
