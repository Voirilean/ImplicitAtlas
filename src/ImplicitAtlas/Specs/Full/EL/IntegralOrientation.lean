import ImplicitAtlas.Specs.Full.EL.FredholmLine

/-! Integer orientation lines, Pardon B.13 and C.13.1–3, especially
footnote 54, Remark C.13.1 and (C.13.5), (C.13.8). The grading belongs to
the index of the operator, not to the dimension of the underlying real line. -/

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct

abbrev integralOrientation (V : Type) [AddCommGroup V] [Module ℝ V] :=
  ↥(orientationLattice V)

section Evaluation
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def orientationEval (v : V) : integralOrientation V →ₗ[ℤ] ℤ where
  toFun f := f.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orientation_zero (f : integralOrientation V) : f.val 0 = 0 := by
  have h := f.property.2 0
  rw [neg_zero] at h
  omega

/-- Signed extension from the positive half of a coordinate line. -/
def orientationRayValue (z : ℤ) (t : ℝ) : ℤ :=
  if 0 < t then z else if t < 0 then -z else 0

theorem orientationRayValue_neg (z : ℤ) (t : ℝ) :
    orientationRayValue z (-t) = - orientationRayValue z t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · simp [orientationRayValue, ht, not_lt_of_ge ht.le]
  · simp [orientationRayValue, ht]
  · simp [orientationRayValue, ht, not_lt_of_ge ht.le]

theorem orientationRayValue_pos_mul (z : ℤ) (t r : ℝ) (hr : 0 < r) :
    orientationRayValue z (r * t) = orientationRayValue z t := by
  have hn : r * t < 0 ↔ t < 0 := by
    simpa using (mul_lt_mul_left hr : r * t < r * 0 ↔ t < 0)
  simp [orientationRayValue, mul_pos_iff_of_pos_left hr, hn]

variable [FiniteDimensional ℝ V]

def orientationAxis (h : Module.finrank ℝ V = 1) (v : V) (hv : v ≠ 0) :
    ℝ ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ V v)
    ⟨smul_left_injective ℝ hv, by
      intro x
      have hx : x ∈ Submodule.span ℝ ({v} : Set V) := by
        rw [(finrank_eq_one_iff_of_nonzero v hv).mp h]
        exact Submodule.mem_top
      exact Submodule.mem_span_singleton.mp hx⟩

omit [FiniteDimensional ℝ V] in
theorem orientation_on_axis (f : integralOrientation V) (t : ℝ) (v : V) :
    f.val (t • v) = orientationRayValue (f.val v) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hp := f.property.1 (-v) (-t) (neg_pos.mpr ht)
    rw [neg_smul, smul_neg, neg_neg, f.property.2 v] at hp
    simpa [orientationRayValue, ht, not_lt_of_ge ht.le] using hp
  · simp [ht, orientation_zero, orientationRayValue]
  · simpa [orientationRayValue, ht] using f.property.1 v t ht

/-- Trivialization local to the given nonzero vector. -/
def orientationEvalEquiv (h : Module.finrank ℝ V = 1) (v : V) (hv : v ≠ 0) :
    integralOrientation V ≃ₗ[ℤ] ℤ := by
  let e := orientationAxis h v hv
  apply LinearEquiv.ofBijective (orientationEval v)
  constructor
  · intro f g he
    change f.val v = g.val v at he
    apply Subtype.ext
    funext x
    obtain ⟨t, rfl⟩ := e.surjective x
    change f.val (t • v) = g.val (t • v)
    rw [orientation_on_axis, orientation_on_axis, he]
  · intro z
    refine ⟨⟨fun x => orientationRayValue z (e.symm x), ?_, ?_⟩, ?_⟩
    · intro x r hr
      dsimp only
      rw [map_smul]
      exact orientationRayValue_pos_mul _ _ _ hr
    · intro x
      dsimp only
      rw [map_neg]
      exact orientationRayValue_neg _ _
    · have he : e 1 = v := by change (1 : ℝ) • v = v; exact one_smul _ _
      have hv' : e.symm v = 1 := e.symm_apply_eq.mpr he.symm
      change orientationRayValue z (e.symm v) = z
      simp [hv', orientationRayValue]

@[simp] theorem orientationEvalEquiv_apply (h : Module.finrank ℝ V = 1)
    (v : V) (hv : v ≠ 0) (f : integralOrientation V) :
    orientationEvalEquiv h v hv f = f.val v := rfl

end Evaluation

section Transport
variable {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

def orientationPull (e : U ≃ₗ[ℝ] V) : integralOrientation V →ₗ[ℤ] integralOrientation U where
  toFun f := ⟨fun u => f.val (e u), by
    constructor
    · intro u r hr
      dsimp only
      rw [map_smul, f.property.1 _ r hr]
    · intro u
      dsimp only
      rw [map_neg, f.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orientationTransport (e : U ≃ₗ[ℝ] V) :
    integralOrientation U ≃ₗ[ℤ] integralOrientation V where
  toLinearMap := orientationPull e.symm
  invFun := orientationPull e
  left_inv f := by
    apply Subtype.ext
    funext u
    change f.val (e.symm (e u)) = f.val u
    rw [e.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    funext v
    change f.val (e (e.symm v)) = f.val v
    rw [e.apply_symm_apply]

@[simp] theorem orientationTransport_apply (e : U ≃ₗ[ℝ] V) (f : integralOrientation U) (v : V) :
    (orientationTransport e f).val v = f.val (e.symm v) := rfl

@[simp] theorem orientationTransport_refl :
    orientationTransport (LinearEquiv.refl ℝ U) = LinearEquiv.refl ℤ (integralOrientation U) := by
  ext; rfl

theorem orientationTransport_trans (e : U ≃ₗ[ℝ] V) (d : V ≃ₗ[ℝ] W) :
    orientationTransport (e.trans d) = (orientationTransport e).trans (orientationTransport d) := by
  ext; rfl

end Transport

section GradedLines
variable (A B : Type) [AddCommGroup A] [AddCommGroup B]

abbrev orientationTensor := A ⊗[ℤ] B
abbrev orientationRightDual := Module.Dual ℤ A

/-- The vector is on the left. No interchange is used to evaluate a right dual. -/
def orientationRightPairing : orientationTensor A (orientationRightDual A) →ₗ[ℤ] ℤ :=
  TensorProduct.lift (Module.Dual.eval ℤ A)

@[simp] theorem orientationRightPairing_tmul (x : A) (l : orientationRightDual A) :
    orientationRightPairing A (x ⊗ₜ[ℤ] l) = l x := rfl

def orientationInterchange (p q : ZMod 2) :
    orientationTensor A B ≃ₗ[ℤ] orientationTensor B A :=
  (TensorProduct.comm ℤ A B).trans (if p = 1 ∧ q = 1 then LinearEquiv.neg ℤ
    else LinearEquiv.refl ℤ _)

@[simp] theorem orientationInterchange_tmul (p q : ZMod 2) (x : A) (y : B) :
    orientationInterchange A B p q (x ⊗ₜ[ℤ] y) =
      orientationInterchangeSign p q • (y ⊗ₜ[ℤ] x) := by
  by_cases h : p = 1 ∧ q = 1 <;>
    simp [orientationInterchange, orientationInterchangeSign, h]

theorem orientationInterchange_twice (p q : ZMod 2) (x : orientationTensor A B) :
    orientationInterchange B A q p (orientationInterchange A B p q x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    rw [orientationInterchange_tmul, map_smul, orientationInterchange_tmul]
    by_cases h : p = 1 ∧ q = 1
    · simp [orientationInterchangeSign, h.1, h.2]
    · have h' : ¬(q = 1 ∧ p = 1) := fun k => h k.symm
      simp [orientationInterchangeSign, h, h']

/-- Parity of a tensor and parity of a right dual. -/
def orientationTensorDegree (p q : ZMod 2) : ZMod 2 := p + q
def orientationRightDualDegree (p : ZMod 2) : ZMod 2 := -p

theorem orientationRightPairing_even (p : ZMod 2) :
    orientationTensorDegree p (orientationRightDualDegree p) = 0 := add_neg_cancel p

theorem orientationInterchange_even (p q : ZMod 2) :
    orientationTensorDegree p q = orientationTensorDegree q p := add_comm p q

/-- Perfect evaluation on any integral line. Its forward map uses no choice of basis. -/
def orientationRightPairingEquiv (e : A ≃ₗ[ℤ] ℤ) :
    orientationTensor A (orientationRightDual A) ≃ₗ[ℤ] ℤ := by
  let g := e.symm 1
  have eg : e g = 1 := e.apply_symm_apply _
  have he (x : A) : (e x) • g = x := by
    apply e.injective
    rw [map_smul, eg]
    simp
  have hd (l : orientationRightDual A) : (l g) • e.toLinearMap = l := by
    ext x
    change (l g) • e x = l x
    calc
      _ = (e x) • l g := by simp [mul_comm]
      _ = l x := by rw [← map_smul, he]
  let t : orientationTensor A (orientationRightDual A) := g ⊗ₜ[ℤ] e.toLinearMap
  have ht : orientationRightPairing A t = 1 := eg
  have h (x : orientationTensor A (orientationRightDual A)) :
      (orientationRightPairing A x) • t = x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_smul]
    | add x y hx hy => rw [map_add, add_smul, hx, hy]
    | tmul x l =>
      rw [orientationRightPairing_tmul]
      calc
        _ = (e x) • (l g) • t := by
          rw [← mul_smul]
          have hmul : e x * l g = l x := by
            simpa using (map_smul l (e x) g).symm.trans (congrArg l (he x))
          rw [hmul]
        _ = x ⊗ₜ[ℤ] l := by
          unfold t
          rw [← TensorProduct.tmul_smul, hd, TensorProduct.smul_tmul', he]
  apply LinearEquiv.ofBijective (orientationRightPairing A)
  constructor
  · intro x y hxy
    exact (h x).symm.trans ((congrArg (fun z : ℤ => z • t) hxy).trans (h y))
  · intro z
    exact ⟨z • t, by rw [map_smul, ht]; simp⟩

end GradedLines

/-- The right dual to the generator selected by a ray is evaluation on that ray. -/
theorem orientationRightPairing_generator {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (h : Module.finrank ℝ V = 1) (v : V) (hv : v ≠ 0) :
    orientationRightPairing (integralOrientation V)
      ((orientationEvalEquiv h v hv).symm 1 ⊗ₜ[ℤ] orientationEval v) = 1 := by
  exact (orientationEvalEquiv h v hv).apply_symm_apply 1

def orientationTensorEval {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h : Module.finrank ℝ V = 1) (k : Module.finrank ℝ W = 1)
    (v : V) (hv : v ≠ 0) (w : W) (hw : w ≠ 0) :
    orientationTensor (integralOrientation V) (integralOrientation W) ≃ₗ[ℤ] ℤ :=
  (TensorProduct.congr (orientationEvalEquiv h v hv)
    (orientationEvalEquiv k w hw)).trans (TensorProduct.lid ℤ ℤ)

theorem orientationTensorEval_tmul {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h : Module.finrank ℝ V = 1) (k : Module.finrank ℝ W = 1)
    (v : V) (hv : v ≠ 0) (w : W) (hw : w ≠ 0)
    (f : integralOrientation V) (g : integralOrientation W) :
    orientationTensorEval h k v hv w hw (f ⊗ₜ[ℤ] g) = f.val v * g.val w := by
  simp [orientationTensorEval]

/-- Compatibility characterized on *all* pure tensors. -/
def RealLineTensorCompatibility : Prop :=
  ∀ (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
    Module.finrank ℝ V = 1 → Module.finrank ℝ W = 1 →
    ∃! m : orientationTensor (integralOrientation V) (integralOrientation W) ≃ₗ[ℤ]
        integralOrientation (V ⊗[ℝ] W),
      ∀ (f : integralOrientation V) (g : integralOrientation W) (v : V) (w : W),
        (m (f ⊗ₜ[ℤ] g)).val (v ⊗ₜ[ℝ] w) = f.val v * g.val w

/-- The evaluation convention of Remark C.13.1. -/
def RealLineDualCompatibility : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V = 1 →
    ∃! d : integralOrientation (Module.Dual ℝ V) ≃ₗ[ℤ]
        orientationRightDual (integralOrientation V),
      ∀ (f : integralOrientation V) (g : integralOrientation (Module.Dual ℝ V))
        (v : V) (l : Module.Dual ℝ V), l v = 1 →
        orientationRightPairing (integralOrientation V) (f ⊗ₜ[ℤ] d g) = f.val v * g.val l

section DirectSum

abbrev OrientationFrame (V : Type) [AddCommGroup V] [Module ℝ V] :=
  Basis (Fin (Module.finrank ℝ V)) ℝ V

/-- Concatenate the first frame followed by the second, in this order. -/
def orientationJoinedFrame {A B C : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (e : (A × B) ≃ₗ[ℝ] C)
    (a : OrientationFrame A) (b : OrientationFrame B) : OrientationFrame C := by
  have h : Module.finrank ℝ A + Module.finrank ℝ B = Module.finrank ℝ C := by
    simpa using (Module.finrank_eq_card_basis ((a.prod b).map e)).symm
  exact ((a.prod b).map e).reindex (finSumFinEquiv.trans (finCongr h))

variable {W Y X Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- In Hom(top ker forms, top coker forms), send the first dual volume
to the second one. This formula includes empty bases. -/
def determinantFrameVector (D : W →L[ℝ] Y) (k : OrientationFrame (operatorKernel D))
    (c : OrientationFrame (operatorCokernel D)) : determinantModel D where
  toFun w := w k • c.det
  map_add' w t := by
    change (w k + t k) • c.det = _
    rw [add_smul]
  map_smul' r w := by
    change (r • w k) • c.det = r • (w k • c.det)
    rw [smul_assoc]

theorem determinantFrameVector_volume (D : W →L[ℝ] Y)
    (k : OrientationFrame (operatorKernel D)) (c : OrientationFrame (operatorCokernel D)) :
    determinantFrameVector D k c k.det c = 1 := by
  change (k.det k • c.det) c = 1
  rw [Basis.det_self, one_smul, Basis.det_self]

/-- The two comparison arrows are specified on actual kernels and quotient classes.
The signed formula is required for all frames. The order agrees with the
auxiliary-first stabilization convention in (C.13.21). -/
def IntegralSumFormula (D : W →L[ℝ] Y) (E : X →L[ℝ] Z)
    (j : (operatorKernel D × operatorKernel E) ≃ₗ[ℝ] operatorKernel (D.prodMap E))
    (q : (operatorCokernel D × operatorCokernel E) ≃ₗ[ℝ] operatorCokernel (D.prodMap E))
    (m : orientationTensor (fredholmOrientation D) (fredholmOrientation E) ≃ₗ[ℤ]
      fredholmOrientation (D.prodMap E)) : Prop :=
  ∀ (k : OrientationFrame (operatorKernel D)) (l : OrientationFrame (operatorKernel E))
    (c : OrientationFrame (operatorCokernel D)) (d : OrientationFrame (operatorCokernel E))
    (f : fredholmOrientation D) (g : fredholmOrientation E),
    (m (f ⊗ₜ[ℤ] g)).val (determinantFrameVector (D.prodMap E)
      (orientationJoinedFrame j k l) (orientationJoinedFrame q c d)) =
      orientationInterchangeSign (determinantParity D)
          (Module.finrank ℝ (operatorCokernel E) : ZMod 2) *
        f.val (determinantFrameVector D k c) * g.val (determinantFrameVector E l d)

def IntegralSumCompatibility (D : W →L[ℝ] Y) (E : X →L[ℝ] Z) : Prop :=
  fredholmCondition (D.prodMap E) ∧
  operatorIndex (D.prodMap E) = operatorIndex D + operatorIndex E ∧
  determinantParity (D.prodMap E) = orientationTensorDegree (determinantParity D) (determinantParity E) ∧
  ∃ (j : (operatorKernel D × operatorKernel E) ≃ₗ[ℝ] operatorKernel (D.prodMap E))
    (q : (operatorCokernel D × operatorCokernel E) ≃ₗ[ℝ] operatorCokernel (D.prodMap E)),
    (∀ a b, (j (a,b)).val = (a.val,b.val)) ∧
    (∀ y z, q ((LinearMap.range D.toLinearMap).mkQ y, (LinearMap.range E.toLinearMap).mkQ z) =
      (LinearMap.range (D.prodMap E).toLinearMap).mkQ (y,z)) ∧
    ∃! m, IntegralSumFormula D E j q m

end DirectSum

/-- Outstanding integral-line compatibilities. These are not inputs to the construction. -/
def IntegralOrientationAnalysis : Prop :=
  RealLineTensorCompatibility ∧ RealLineDualCompatibility ∧
  ∀ (W Y X Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : W →L[ℝ] Y) (E : X →L[ℝ] Z),
    fredholmCondition D → fredholmCondition E → IntegralSumCompatibility D E

end ImplicitAtlas.Full.EL
end
