import ImplicitAtlas.Specs.Full.EL.IntegralOrientation

/-! Pardon B.13 and (C.13.21): tensor and dual compatibility of integer orientation lines of
real lines, and the signed comparison for the direct sum of two Fredholm operators. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation

open ImplicitAtlas.Full.EL
open scoped TensorProduct

section Ray

theorem rayValue_pos (z : ℤ) (t : ℝ) (h : 0 < t) : orientationRayValue z t = z := by
  simp [orientationRayValue, h]

theorem rayValue_neg (z : ℤ) (t : ℝ) (h : t < 0) : orientationRayValue z t = -z := by
  simp [orientationRayValue, h, not_lt.mpr h.le]

theorem rayValue_zero (z : ℤ) : orientationRayValue z 0 = 0 := by
  simp [orientationRayValue]

theorem rayValue_mul (a b : ℤ) (t u : ℝ) :
    orientationRayValue (a * b) (t * u) =
      orientationRayValue a t * orientationRayValue b u := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rcases lt_trichotomy u 0 with hu | hu | hu
    · rw [rayValue_pos _ _ (mul_pos_of_neg_of_neg ht hu), rayValue_neg _ _ ht,
        rayValue_neg _ _ hu, neg_mul_neg]
    · rw [hu, mul_zero, rayValue_zero, rayValue_zero, mul_zero]
    · rw [rayValue_neg _ _ (mul_neg_of_neg_of_pos ht hu), rayValue_neg _ _ ht,
        rayValue_pos _ _ hu, neg_mul]
  · rw [ht, zero_mul, rayValue_zero, rayValue_zero, zero_mul]
  · rcases lt_trichotomy u 0 with hu | hu | hu
    · rw [rayValue_neg _ _ (mul_neg_of_pos_of_neg ht hu), rayValue_pos _ _ ht,
        rayValue_neg _ _ hu, mul_neg]
    · rw [hu, mul_zero, rayValue_zero, rayValue_zero, mul_zero]
    · rw [rayValue_pos _ _ (mul_pos ht hu), rayValue_pos _ _ ht, rayValue_pos _ _ hu]

theorem rayValue_smul (s z : ℤ) (t : ℝ) :
    orientationRayValue (s * z) t = s * orientationRayValue z t := by
  unfold orientationRayValue
  split_ifs <;> ring

end Ray

section SignedLine

theorem finrank_one_of_generator {V : Type} [AddCommGroup V] [Module ℝ V] (v : V) (hv : v ≠ 0)
    (h : ∀ w : V, ∃ c : ℝ, c • v = w) : Module.finrank ℝ V = 1 :=
  finrank_eq_one v hv h

/-- The comparison of three real lines with chosen generators and a sign `σ`. -/
theorem signedLine {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] [AddCommGroup V₃] [Module ℝ V₃] [FiniteDimensional ℝ V₁]
    [FiniteDimensional ℝ V₂] [FiniteDimensional ℝ V₃]
    (h₁ : Module.finrank ℝ V₁ = 1) (h₂ : Module.finrank ℝ V₂ = 1)
    (h₃ : Module.finrank ℝ V₃ = 1) (v₁ : V₁) (hv₁ : v₁ ≠ 0) (v₂ : V₂) (hv₂ : v₂ ≠ 0)
    (v₃ : V₃) (hv₃ : v₃ ≠ 0) (σ : ℤ) (hσ : σ * σ = 1) :
    ∃ m : orientationTensor (integralOrientation V₁) (integralOrientation V₂) ≃ₗ[ℤ]
        integralOrientation V₃,
      (∀ (t u : ℝ) (f : integralOrientation V₁) (g : integralOrientation V₂),
        (m (f ⊗ₜ[ℤ] g)).val ((t * u) • v₃) = σ * f.val (t • v₁) * g.val (u • v₂)) ∧
      ∀ m' : orientationTensor (integralOrientation V₁) (integralOrientation V₂) ≃ₗ[ℤ]
          integralOrientation V₃,
        (∀ (f : integralOrientation V₁) (g : integralOrientation V₂),
          (m' (f ⊗ₜ[ℤ] g)).val v₃ = σ * f.val v₁ * g.val v₂) → m' = m := by
  let sE : ℤ ≃ₗ[ℤ] ℤ :=
    { toFun := fun n => σ * n
      map_add' := mul_add σ
      map_smul' := fun c x => by
        simp only [smul_eq_mul, RingHom.id_apply]
        ring
      invFun := fun n => σ * n
      left_inv := fun n => by
        change σ * (σ * n) = n
        rw [← mul_assoc, hσ, one_mul]
      right_inv := fun n => by
        change σ * (σ * n) = n
        rw [← mul_assoc, hσ, one_mul] }
  let E₃ := orientationEvalEquiv h₃ v₃ hv₃
  let T := (orientationTensorEval h₁ h₂ v₁ hv₁ v₂ hv₂).trans sE
  let m := T.trans E₃.symm
  have hm0 : ∀ (f : integralOrientation V₁) (g : integralOrientation V₂),
      (m (f ⊗ₜ[ℤ] g)).val v₃ = σ * (f.val v₁ * g.val v₂) := by
    intro f g
    change E₃ (E₃.symm (T (f ⊗ₜ[ℤ] g))) = _
    rw [E₃.apply_symm_apply]
    change σ * orientationTensorEval h₁ h₂ v₁ hv₁ v₂ hv₂ (f ⊗ₜ[ℤ] g) = _
    rw [orientationTensorEval_tmul]
  refine ⟨m, fun t u f g => ?_, fun m' h' => ?_⟩
  · rw [orientation_on_axis (m (f ⊗ₜ[ℤ] g)), orientation_on_axis f, orientation_on_axis g,
      hm0, rayValue_smul, rayValue_mul, mul_assoc]
  · apply LinearEquiv.toLinearMap_injective
    refine TensorProduct.ext' fun f g => ?_
    apply E₃.injective
    change (m' (f ⊗ₜ[ℤ] g)).val v₃ = (m (f ⊗ₜ[ℤ] g)).val v₃
    rw [h' f g, hm0, mul_assoc]

end SignedLine

theorem realLineTensorCompatibility : RealLineTensorCompatibility := by
  intro V W _ _ _ _ _ _ hV hW
  let bV := Module.finBasisOfFinrankEq ℝ V hV
  let bW := Module.finBasisOfFinrankEq ℝ W hW
  have hv0 : bV 0 ≠ 0 := bV.ne_zero 0
  have hw0 : bW 0 ≠ 0 := bW.ne_zero 0
  have hVW : Module.finrank ℝ (V ⊗[ℝ] W) = 1 := by
    rw [Module.finrank_tensorProduct, hV, hW]
  have h0 : bV 0 ⊗ₜ[ℝ] bW 0 ≠ 0 := by
    have h := (bV.tensorProduct bW).ne_zero (0, 0)
    rwa [Basis.tensorProduct_apply] at h
  let E := orientationEvalEquiv hVW _ h0
  let T := orientationTensorEval hV hW (bV 0) hv0 (bW 0) hw0
  let m := T.trans E.symm
  have hm0 : ∀ (f : integralOrientation V) (g : integralOrientation W),
      (m (f ⊗ₜ[ℤ] g)).val (bV 0 ⊗ₜ[ℝ] bW 0) = f.val (bV 0) * g.val (bW 0) := by
    intro f g
    change E (E.symm (T (f ⊗ₜ[ℤ] g))) = _
    rw [E.apply_symm_apply]
    exact orientationTensorEval_tmul hV hW (bV 0) hv0 (bW 0) hw0 f g
  have hm : ∀ (f : integralOrientation V) (g : integralOrientation W) (v : V) (w : W),
      (m (f ⊗ₜ[ℤ] g)).val (v ⊗ₜ[ℝ] w) = f.val v * g.val w := by
    intro f g v w
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (bV 0) hv0).mp hV v
    obtain ⟨b, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (bW 0) hw0).mp hW w
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      orientation_on_axis (m (f ⊗ₜ[ℤ] g)), hm0, rayValue_mul, orientation_on_axis f,
      orientation_on_axis g]
  refine ⟨m, hm, fun m' h' => ?_⟩
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun f g => ?_
  apply E.injective
  change (m' (f ⊗ₜ[ℤ] g)).val (bV 0 ⊗ₜ[ℝ] bW 0) = (m (f ⊗ₜ[ℤ] g)).val (bV 0 ⊗ₜ[ℝ] bW 0)
  rw [h', hm0]

theorem realLineDualCompatibility : RealLineDualCompatibility := by
  intro V _ _ _ hV
  let bV := Module.finBasisOfFinrankEq ℝ V hV
  have hv0 : bV 0 ≠ 0 := bV.ne_zero 0
  let l0 : Module.Dual ℝ V := bV.coord 0
  have hl0v : l0 (bV 0) = 1 := by simp [l0]
  have hl0 : l0 ≠ 0 := fun h => by
    rw [h] at hl0v
    simp at hl0v
  have hD : Module.finrank ℝ (Module.Dual ℝ V) = 1 := by
    rw [Subspace.dual_finrank_eq, hV]
  let eV := orientationEvalEquiv hV (bV 0) hv0
  let eD := orientationEvalEquiv hD l0 hl0
  let s : ℤ ≃ₗ[ℤ] Module.Dual ℤ (integralOrientation V) :=
    { toFun := fun n => n • eV.toLinearMap
      map_add' := fun a b => add_smul a b _
      map_smul' := fun c a => by
        simp only [smul_eq_mul, mul_smul, RingHom.id_apply]
      invFun := fun φ => φ (eV.symm 1)
      left_inv := fun n => by
        change n * eV (eV.symm 1) = n
        rw [eV.apply_symm_apply, mul_one]
      right_inv := fun φ => by
        refine LinearMap.ext fun x => ?_
        have hx : x = eV x • eV.symm 1 := by
          apply eV.injective
          rw [map_smul, eV.apply_symm_apply, smul_eq_mul, mul_one]
        change φ (eV.symm 1) * eV x = φ x
        conv_rhs => rw [hx, map_smul]
        rw [smul_eq_mul, mul_comm] }
  let d := eD.trans s
  have hd : ∀ (f : integralOrientation V) (g : integralOrientation (Module.Dual ℝ V)),
      orientationRightPairing (integralOrientation V) (f ⊗ₜ[ℤ] d g) =
        f.val (bV 0) * g.val l0 := by
    intro f g
    rw [orientationRightPairing_tmul]
    change g.val l0 * f.val (bV 0) = f.val (bV 0) * g.val l0
    exact mul_comm _ _
  have key : ∀ (f : integralOrientation V) (g : integralOrientation (Module.Dual ℝ V))
      (v : V) (l : Module.Dual ℝ V), l v = 1 →
      f.val v * g.val l = f.val (bV 0) * g.val l0 := by
    intro f g v l hlv
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (bV 0) hv0).mp hV v
    obtain ⟨b, rfl⟩ := (finrank_eq_one_iff_of_nonzero' l0 hl0).mp hD l
    have hab : a * b = 1 := by
      rw [LinearMap.smul_apply, map_smul, hl0v, smul_eq_mul, smul_eq_mul, mul_one] at hlv
      rw [mul_comm]
      exact hlv
    rw [orientation_on_axis f, orientation_on_axis g, ← rayValue_mul, hab]
    exact rayValue_pos _ _ one_pos
  refine ⟨d, fun f g v l hlv => ?_, fun d' h' => ?_⟩
  · rw [hd, key f g v l hlv]
  · refine LinearEquiv.ext fun g => LinearMap.ext fun f => ?_
    have h1 := h' f g (bV 0) l0 hl0v
    have h2 := hd f g
    rw [orientationRightPairing_tmul] at h1 h2
    rw [h1, h2]

section Sum

variable {W Y X Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : W →L[ℝ] Y) (E : X →L[ℝ] Z)

/-- The kernel of a direct sum. -/
def kerProd : (operatorKernel D × operatorKernel E) ≃ₗ[ℝ] operatorKernel (D.prodMap E) where
  toFun p := ⟨(p.1.val, p.2.val), by
    rw [LinearMap.mem_ker]
    exact Prod.ext (LinearMap.mem_ker.mp p.1.property) (LinearMap.mem_ker.mp p.2.property)⟩
  invFun x :=
    (⟨x.val.1, LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp x.property))⟩,
      ⟨x.val.2, LinearMap.mem_ker.mpr (congrArg Prod.snd (LinearMap.mem_ker.mp x.property))⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def cokerProdMap :
    (operatorCokernel D × operatorCokernel E) →ₗ[ℝ] operatorCokernel (D.prodMap E) :=
  LinearMap.coprod
    (Submodule.mapQ (LinearMap.range D.toLinearMap)
      (LinearMap.range (D.prodMap E).toLinearMap) (LinearMap.inl ℝ Y Z) (by
        rintro y ⟨w, rfl⟩
        exact ⟨(w, 0), Prod.ext rfl (map_zero E)⟩))
    (Submodule.mapQ (LinearMap.range E.toLinearMap)
      (LinearMap.range (D.prodMap E).toLinearMap) (LinearMap.inr ℝ Y Z) (by
        rintro z ⟨x, rfl⟩
        exact ⟨(0, x), Prod.ext (map_zero D) rfl⟩))

theorem cokerProdMap_mk (y : Y) (z : Z) :
    cokerProdMap D E ((LinearMap.range D.toLinearMap).mkQ y,
      (LinearMap.range E.toLinearMap).mkQ z) =
      (LinearMap.range (D.prodMap E).toLinearMap).mkQ (y, z) := by
  change (LinearMap.range (D.prodMap E).toLinearMap).mkQ (y, 0) +
      (LinearMap.range (D.prodMap E).toLinearMap).mkQ (0, z) = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem cokerProdMap_bijective : Function.Bijective (cokerProdMap D E) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    obtain ⟨y, rfl⟩ := (LinearMap.range D.toLinearMap).mkQ_surjective a
    obtain ⟨z, rfl⟩ := (LinearMap.range E.toLinearMap).mkQ_surjective b
    rw [cokerProdMap_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨⟨w, x⟩, hwx⟩ := h
    refine Prod.ext ?_ ?_
    · change (LinearMap.range D.toLinearMap).mkQ y = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨w, congrArg Prod.fst hwx⟩
    · change (LinearMap.range E.toLinearMap).mkQ z = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, congrArg Prod.snd hwx⟩
  · intro t
    obtain ⟨⟨y, z⟩, rfl⟩ := (LinearMap.range (D.prodMap E).toLinearMap).mkQ_surjective t
    exact ⟨_, cokerProdMap_mk D E y z⟩

/-- The cokernel of a direct sum. -/
def cokerProd :
    (operatorCokernel D × operatorCokernel E) ≃ₗ[ℝ] operatorCokernel (D.prodMap E) :=
  LinearEquiv.ofBijective (cokerProdMap D E) (cokerProdMap_bijective D E)

theorem fredholm_prod (hD : fredholmCondition D) (hE : fredholmCondition E) :
    fredholmCondition (D.prodMap E) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : Set.range (D.prodMap E) = Set.range D ×ˢ Set.range E := by
      ext ⟨y, z⟩
      constructor
      · rintro ⟨⟨w, x⟩, h⟩
        exact ⟨⟨w, congrArg Prod.fst h⟩, ⟨x, congrArg Prod.snd h⟩⟩
      · rintro ⟨⟨w, hw⟩, ⟨x, hx⟩⟩
        exact ⟨(w, x), Prod.ext hw hx⟩
    rw [h]
    exact hD.1.prod hE.1
  · haveI := hD.2.1
    haveI := hE.2.1
    exact (kerProd D E).finiteDimensional
  · haveI := hD.2.2
    haveI := hE.2.2
    exact (cokerProd D E).finiteDimensional

theorem index_prod (hD : fredholmCondition D) (hE : fredholmCondition E) :
    operatorIndex (D.prodMap E) = operatorIndex D + operatorIndex E := by
  haveI := hD.2.1
  haveI := hE.2.1
  haveI := hD.2.2
  haveI := hE.2.2
  have h1 : Module.finrank ℝ (operatorKernel (D.prodMap E)) =
      Module.finrank ℝ (operatorKernel D) + Module.finrank ℝ (operatorKernel E) := by
    rw [← (kerProd D E).finrank_eq, Module.finrank_prod]
  have h2 : Module.finrank ℝ (operatorCokernel (D.prodMap E)) =
      Module.finrank ℝ (operatorCokernel D) + Module.finrank ℝ (operatorCokernel E) := by
    rw [← (cokerProd D E).finrank_eq, Module.finrank_prod]
  change (Module.finrank ℝ (operatorKernel (D.prodMap E)) : ℤ) -
      (Module.finrank ℝ (operatorCokernel (D.prodMap E)) : ℤ) =
    ((Module.finrank ℝ (operatorKernel D) : ℤ) -
        (Module.finrank ℝ (operatorCokernel D) : ℤ)) +
      ((Module.finrank ℝ (operatorKernel E) : ℤ) -
        (Module.finrank ℝ (operatorCokernel E) : ℤ))
  rw [h1, h2]
  push_cast
  ring

end Sum

section Line

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y)

theorem frameVector_smul (k k' : OrientationFrame (operatorKernel D))
    (c c' : OrientationFrame (operatorCokernel D)) :
    determinantFrameVector D k' c' =
      (k.det k' * c'.det c) • determinantFrameVector D k c := by
  refine LinearMap.ext fun w => ?_
  change w k' • c'.det = (k.det k' * c'.det c) • (w k • c.det)
  have hw : w k' = w k * k.det k' := by
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det k w]
    rfl
  have hc : c'.det = c'.det c • c.det := AlternatingMap.eq_smul_basis_det c c'.det
  rw [hw]
  conv_lhs => arg 2; rw [hc]
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem frameVector_ne (k : OrientationFrame (operatorKernel D))
    (c : OrientationFrame (operatorCokernel D)) : determinantFrameVector D k c ≠ 0 := by
  intro h
  have h1 := determinantFrameVector_volume D k c
  rw [h] at h1
  simp at h1

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem determinantModel_finrank (hD : fredholmCondition D) :
    Module.finrank ℝ (determinantModel D) = 1 := by
  haveI := hD.2.1
  haveI := hD.2.2
  let k := Module.finBasis ℝ (operatorKernel D)
  let c := Module.finBasis ℝ (operatorCokernel D)
  refine finrank_one_of_generator (determinantFrameVector D k c) (frameVector_ne D k c) fun φ => ?_
  refine ⟨φ k.det c, LinearMap.ext fun w => ?_⟩
  change (φ k.det c) • (w k • c.det) = φ w
  conv_rhs =>
    rw [AlternatingMap.eq_smul_basis_det k w, map_smul,
      AlternatingMap.eq_smul_basis_det c (φ k.det)]
  exact smul_comm _ _ _

end Line

theorem joinedFrame_det {A B C : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (e : (A × B) ≃ₗ[ℝ] C)
    (a a' : OrientationFrame A) (b b' : OrientationFrame B) :
    (orientationJoinedFrame e a b).det (orientationJoinedFrame e a' b') =
      a.det a' * b.det b' := by
  unfold orientationJoinedFrame
  rw [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, Basis.det_map]
  have h1 : e.symm ∘ ⇑((a'.prod b').map e) = ⇑(a'.prod b') :=
    funext fun i => by rw [Function.comp_apply, Basis.map_apply, e.symm_apply_apply]
  have h2 : (a.prod b).toMatrix (a'.prod b') =
      Matrix.fromBlocks (a.toMatrix a') 0 0 (b.toMatrix b') := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Basis.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inl, Basis.prod_repr_inr]
  rw [h1, Basis.det_apply, Basis.det_apply, Basis.det_apply, h2,
    Matrix.det_fromBlocks_zero₂₁]

section Sum

variable {W Y X Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : W →L[ℝ] Y) (E : X →L[ℝ] Z)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sumFormula_existsUnique (hD : fredholmCondition D) (hE : fredholmCondition E) :
    ∃! m, IntegralSumFormula D E (kerProd D E) (cokerProd D E) m := by
  haveI := hD.2.1
  haveI := hE.2.1
  haveI := hD.2.2
  haveI := hE.2.2
  have hP := fredholm_prod D E hD hE
  haveI := hP.2.1
  haveI := hP.2.2
  let k0 := Module.finBasis ℝ (operatorKernel D)
  let l0 := Module.finBasis ℝ (operatorKernel E)
  let c0 := Module.finBasis ℝ (operatorCokernel D)
  let d0 := Module.finBasis ℝ (operatorCokernel E)
  have hD1 := determinantModel_finrank D hD
  have hE1 := determinantModel_finrank E hE
  have hP1 := determinantModel_finrank (D.prodMap E) hP
  haveI : FiniteDimensional ℝ (determinantModel D) :=
    FiniteDimensional.of_finrank_pos (by rw [hD1]; exact one_pos)
  haveI : FiniteDimensional ℝ (determinantModel E) :=
    FiniteDimensional.of_finrank_pos (by rw [hE1]; exact one_pos)
  haveI : FiniteDimensional ℝ (determinantModel (D.prodMap E)) :=
    FiniteDimensional.of_finrank_pos (by rw [hP1]; exact one_pos)
  have hσ : orientationInterchangeSign (determinantParity D)
        (Module.finrank ℝ (operatorCokernel E) : ZMod 2) *
      orientationInterchangeSign (determinantParity D)
        (Module.finrank ℝ (operatorCokernel E) : ZMod 2) = 1 := by
    unfold orientationInterchangeSign
    split_ifs <;> rfl
  obtain ⟨m, hm, huniq⟩ := signedLine hD1 hE1 hP1
    (determinantFrameVector D k0 c0) (frameVector_ne D k0 c0)
    (determinantFrameVector E l0 d0) (frameVector_ne E l0 d0)
    (determinantFrameVector (D.prodMap E) (orientationJoinedFrame (kerProd D E) k0 l0)
      (orientationJoinedFrame (cokerProd D E) c0 d0))
    (frameVector_ne (D.prodMap E) _ _) _ hσ
  refine ⟨m, ?_, fun m' h' => huniq m' fun f g => h' k0 l0 c0 d0 f g⟩
  intro k l c d f g
  have ht : k0.det k * l0.det l * (c.det c0 * d.det d0) =
      (k0.det k * c.det c0) * (l0.det l * d.det d0) := by ring
  rw [frameVector_smul D k0 k c0 c, frameVector_smul E l0 l d0 d,
    frameVector_smul (D.prodMap E) (orientationJoinedFrame (kerProd D E) k0 l0)
      (orientationJoinedFrame (kerProd D E) k l)
      (orientationJoinedFrame (cokerProd D E) c0 d0)
      (orientationJoinedFrame (cokerProd D E) c d),
    joinedFrame_det, joinedFrame_det, ht]
  exact hm _ _ f g

theorem integralSumCompatibility (hD : fredholmCondition D) (hE : fredholmCondition E) :
    IntegralSumCompatibility D E := by
  refine ⟨fredholm_prod D E hD hE, index_prod D E hD hE, ?_, kerProd D E, cokerProd D E,
    fun _ _ => rfl, cokerProdMap_mk D E, sumFormula_existsUnique D E hD hE⟩
  unfold determinantParity orientationTensorDegree
  rw [index_prod D E hD hE, Int.cast_add]

end Sum

/-- **Pardon B.13 / C.13.21**: the integral orientation lines are compatible with tensor
products, duals and direct sums of Fredholm operators. -/
theorem integralOrientationAnalysis : IntegralOrientationAnalysis :=
  ⟨realLineTensorCompatibility, realLineDualCompatibility,
    fun _ _ _ _ _ _ _ _ _ _ _ _ D E hD hE => integralSumCompatibility D E hD hE⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation
