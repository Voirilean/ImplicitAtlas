import Mathlib
import ImplicitAtlas.Specs.Full.MC.BrokenMorseLines
import ImplicitAtlas.Specs.Full.EL.IntegralOrientation

/-! Pardon (7.2.4–5), (7.8.1), and C.13.1–3. The simplex with no edge
uses the right dual of the translation line. All coordinates are integral. -/
noncomputable section
open scoped TensorProduct
namespace ImplicitAtlas.Full.MC.MorseOrientation

abbrev realLine := EL.integralOrientation ℝ
def realTriv : realLine ≃ₗ[ℤ] ℤ :=
  EL.orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero
def standardReal : realLine := realTriv.symm 1
abbrev negativeLine := EL.orientationRightDual realLine
def standardNegative : negativeLine := realTriv.toLinearMap
def negativeTriv : negativeLine →ₗ[ℤ] ℤ := Module.Dual.eval ℤ realLine standardReal

theorem right_dual :
    EL.orientationRightPairing realLine (standardReal ⊗ₜ[ℤ] standardNegative) = 1 :=
  realTriv.apply_symm_apply 1

theorem negativeLine_eq_smul (φ : negativeLine) :
    φ = negativeTriv φ • standardNegative := by
  ext x
  change φ x = φ standardReal • realTriv x
  have hx : realTriv x • standardReal = x := by
    apply realTriv.injective
    rw [map_smul, show realTriv standardReal = 1 from realTriv.apply_symm_apply _]
    simp
  calc
    φ x = realTriv x • φ standardReal := by rw [← map_smul, hx]
    _ = _ := by simp [mul_comm]

def negativeEquiv : negativeLine ≃ₗ[ℤ] ℤ :=
  { negativeTriv with
    invFun := fun z => z • standardNegative
    left_inv := fun φ => (negativeLine_eq_smul φ).symm
    right_inv := fun z => by
      change negativeTriv (z • standardNegative) = z
      rw [map_smul, show negativeTriv standardNegative = 1 from right_dual]
      simp }

section
variable {L : Type} [AddCommGroup L] [Module ℤ L]
def orientationSign (ℓ : L →ₗ[ℤ] ℤ) (ω : L) : ℤ := ℓ ω
/-- Generator relative to evaluation. On a trivialized line this is primitivity. -/
def IsOrientationGenerator (ℓ : L →ₗ[ℤ] ℤ) (ω : L) : Prop := IsUnit (ℓ ω)
abbrev orientationPositive (ℓ : L →ₗ[ℤ] ℤ) (ω : L) : Prop := ℓ ω = 1

theorem generator_iff (ℓ : L →ₗ[ℤ] ℤ) (ω : L) :
    IsOrientationGenerator ℓ ω ↔ orientationSign ℓ ω = 1 ∨ orientationSign ℓ ω = -1 :=
  Int.isUnit_iff

theorem orientationSign_eq_count (ℓ : L →ₗ[ℤ] ℤ) (ω : L)
    (h : IsOrientationGenerator ℓ ω) :
    (if orientationPositive ℓ ω then (1 : ℤ) else -1) = orientationSign ℓ ω := by
  rcases Int.isUnit_iff.mp h with he | he <;> simp [orientationPositive, orientationSign, he]
end

def paritySign (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

theorem paritySign_ofNat (n : ℕ) : paritySign (n : ℤ) = (-1 : ℤ) ^ n := by
  rw [neg_one_pow_eq_ite]
  simp only [paritySign, Nat.even_iff]
  split_ifs <;> omega

theorem paritySign_sq (z : ℤ) : paritySign z * paritySign z = 1 := by
  unfold paritySign
  split <;> norm_num

def tensorCoord {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃ₗ[ℤ] ℤ) (f : B ≃ₗ[ℤ] ℤ) : (A ⊗[ℤ] B) ≃ₗ[ℤ] ℤ :=
  (TensorProduct.congr e f).trans (TensorProduct.lid ℤ ℤ)

@[simp] theorem tensorCoord_tmul {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃ₗ[ℤ] ℤ) (f : B ≃ₗ[ℤ] ℤ) (a : A) (b : B) :
    tensorCoord e f (a ⊗ₜ[ℤ] b) = e a * f b := by
  simp [tensorCoord]

/-- C.13.1 in standard coordinates. The vertex is the inverse translation
line, the interval is the empty tensor, each new gap adds a real line. -/
structure SimplexOrientationSystem where
  line : ℕ → ModuleCat.{0} ℤ
  coord : ∀ n, line n ≃ₗ[ℤ] ℤ

namespace SimplexOrientationSystem
variable (S : SimplexOrientationSystem)
def generator (n : ℕ) : S.line n := (S.coord n).symm 1
def vertex : S.line 0 ≃ₗ[ℤ] negativeLine := (S.coord 0).trans negativeEquiv.symm
def addGap (n : ℕ) : S.line (n+2) ≃ₗ[ℤ] (S.line (n+1) ⊗[ℤ] realLine) :=
  (S.coord (n+2)).trans (tensorCoord (S.coord (n+1)) realTriv).symm

@[simp] theorem generator_coord (n : ℕ) : S.coord n (S.generator n) = 1 :=
  (S.coord n).apply_symm_apply _
theorem vertex_generator : S.vertex (S.generator 0) = standardNegative := by
  apply negativeEquiv.injective
  rw [show negativeEquiv standardNegative = 1 from right_dual]
  simp [vertex]
theorem addGap_generator (n : ℕ) :
    S.addGap n (S.generator (n+2)) = S.generator (n+1) ⊗ₜ[ℤ] standardReal := by
  apply (tensorCoord (S.coord (n+1)) realTriv).injective
  simp [addGap, standardReal]

/-- Remark C.13.1. End splittings are included, as in the marked point definition. -/
def boundary (n k : ℕ) (_h : k ≤ n) :
    S.line n ≃ₗ[ℤ] (S.line k ⊗[ℤ] S.line (n-k)) :=
  ((S.coord n).trans (LinearEquiv.smulOfUnit ((-1 : ℤˣ) ^ (k+1)))).trans
    (tensorCoord (S.coord k) (S.coord (n-k))).symm

def face (n k : ℕ) (_hk : 0 < k) (_hkn : k < n) :
    S.line n ≃ₗ[ℤ] S.line (n-1) :=
  ((S.coord n).trans (LinearEquiv.smulOfUnit ((-1 : ℤˣ) ^ k))).trans (S.coord (n-1)).symm

theorem boundary_generator (n k : ℕ) (h : k ≤ n) :
    S.boundary n k h (S.generator n) =
    (-1 : ℤ) ^ (k+1) • (S.generator k ⊗ₜ[ℤ] S.generator (n-k)) := by
  apply (tensorCoord (S.coord k) (S.coord (n-k))).injective
  simp [boundary, LinearEquiv.smulOfUnit, Units.smul_def]

theorem face_generator (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    S.face n k hk hkn (S.generator n) = (-1 : ℤ) ^ k • S.generator (n-1) := by
  apply (S.coord (n-1)).injective
  simp [face, LinearEquiv.smulOfUnit, Units.smul_def]
end SimplexOrientationSystem

/-- Fixed path classes in (C.13.4–5) encoded by labels. No choice of
coherent bases is included in the gluing data. -/
structure FloerOrientationLines (P : Type) where
  line : P → P → ModuleCat.{0} ℤ
  rankOne : ∀ p q, Nonempty (line p q ≃ₗ[ℤ] ℤ)
  degree : P → P → ZMod 2
  even_glue : ∀ p q r, degree p q + degree q r = degree p r
  glue : ∀ p q r, (line p q ⊗[ℤ] line q r) ≃ₗ[ℤ] line p r
  assoc : ∀ p q r s (x : line p q) (y : line q r) (z : line r s),
    glue p r s (glue p q r (x ⊗ₜ[ℤ] y) ⊗ₜ[ℤ] z) =
      glue p q s (x ⊗ₜ[ℤ] glue q r s (y ⊗ₜ[ℤ] z))

variable {P : Type}
structure CoherentTrivialization (F : FloerOrientationLines P) where
  coord : ∀ p q, F.line p q ≃ₗ[ℤ] ℤ
  multiplicative : ∀ p q r (x : F.line p q) (y : F.line q r),
    coord p r (F.glue p q r (x ⊗ₜ[ℤ] y)) = coord p q x * coord q r y

namespace CoherentTrivialization
variable {F : FloerOrientationLines P} (τ : CoherentTrivialization F)
def generator (p q : P) : F.line p q := (τ.coord p q).symm 1
@[simp] theorem generator_coord (p q : P) : τ.coord p q (τ.generator p q) = 1 :=
  (τ.coord p q).apply_symm_apply _
theorem glue_generator (p q r : P) :
    F.glue p q r (τ.generator p q ⊗ₜ[ℤ] τ.generator q r) = τ.generator p r := by
  apply (τ.coord p r).injective
  simp [τ.multiplicative]
end CoherentTrivialization

variable (S : SimplexOrientationSystem) (F : FloerOrientationLines P)
abbrev totalLine (n : ℕ) (p q : P) := S.line n ⊗[ℤ] F.line p q

def c139 (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q : P) :
    totalLine S F n p q ≃ₗ[ℤ] totalLine S F (n-1) p q :=
  TensorProduct.congr (S.face n k hk hkn) (LinearEquiv.refl ℤ _)

theorem c139_generator (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (p q : P) (τ : CoherentTrivialization F) :
    c139 S F n k hk hkn p q (S.generator n ⊗ₜ[ℤ] τ.generator p q) =
      (-1 : ℤ) ^ k • (S.generator (n-1) ⊗ₜ[ℤ] τ.generator p q) := by
  rw [c139, TensorProduct.congr_tmul, S.face_generator, TensorProduct.smul_tmul']
  rfl

/-- (C.13.8): split both lines, then interchange the two middle factors
with the Koszul sign for the right simplex of degree n-k-1 and o_{p,q}. -/
def c138 (n k : ℕ) (h : k ≤ n) (p q r : P) :
    totalLine S F n p r ≃ₗ[ℤ] (totalLine S F k p q ⊗[ℤ] totalLine S F (n-k) q r) :=
  ((TensorProduct.congr (S.boundary n k h) (F.glue p q r).symm).trans
    (TensorProduct.tensorTensorTensorComm ℤ _ _ _ _)).trans
    (if (↑(n-k) - 1 : ZMod 2) = 1 ∧ F.degree p q = 1 then LinearEquiv.neg ℤ
     else LinearEquiv.refl ℤ _)

/-- Matching the *geometric* boundary map to this algebraic one remains
the content of Proposition C.13.2. -/
def C138Statement (n k : ℕ) (h : k ≤ n) (p q r : P)
    (restriction : totalLine S F n p r ≃ₗ[ℤ]
      (totalLine S F k p q ⊗[ℤ] totalLine S F (n-k) q r)) : Prop :=
  restriction = c138 S F n k h p q r

theorem c138_generator (n k : ℕ) (h : k ≤ n) (p q r : P)
    (τ : CoherentTrivialization F) :
    c138 S F n k h p q r (S.generator n ⊗ₜ[ℤ] τ.generator p r) =
      (-1 : ℤ) ^ (k+1) • EL.orientationInterchangeSign (↑(n-k) - 1) (F.degree p q) •
        ((S.generator k ⊗ₜ[ℤ] τ.generator p q) ⊗ₜ[ℤ]
          (S.generator (n-k) ⊗ₜ[ℤ] τ.generator q r)) := by
  have hg := (F.glue p q r).symm_apply_eq.mpr (τ.glue_generator p q r).symm
  rw [c138, LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    hg, S.boundary_generator, ← TensorProduct.smul_tmul', map_smul, map_smul,
    TensorProduct.tensorTensorTensorComm_tmul]
  by_cases hs : (↑(n-k) - 1 : ZMod 2) = 1 ∧ F.degree p q = 1
  · rw [if_pos hs, EL.orientationInterchangeSign, if_pos hs, LinearEquiv.neg_apply,
      neg_one_smul]
  · rw [if_neg hs, EL.orientationInterchangeSign, if_neg hs, LinearEquiv.refl_apply,
      one_smul]

/-- Primitivity is independent of the trivialization: use the scalar by which
the first basis element generates the second. -/
theorem generator_change {A : Type} [AddCommGroup A] (e f : A ≃ₗ[ℤ] ℤ)
    (x : A) (h : IsOrientationGenerator e.toLinearMap x) :
    IsOrientationGenerator f.toLinearMap x := by
  have hx : f (e.symm 1) * e x = f x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  have hu : IsUnit (f (e.symm 1)) := by
    have ht : f (e.symm 1) * e (f.symm 1) = 1 := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
        LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    exact isUnit_of_mul_eq_one _ _ ht
  change IsUnit (f x)
  rw [← hx]
  exact hu.mul h

section Morse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  (J : CompatibleJ M) (f : X → ℝ) {Λ : Type} (obj : P → X × Λ)

/-- The face of the simplex acts only on the simplex component. -/
def pushImage {m n : ℕ} (e : AN.FloerSimplex.Face m n)
    (U : Set (X × AN.FloerSimplex m)) : Set (X × AN.FloerSimplex n) :=
  (fun z => (z.1, AN.FloerSimplex.faceMap e z.2)) '' U

/-- The two underlying boundary operations on MC02 spaces. Their images
are specified using the ordered faces and the actual images of trajectories.
The construction of these maps is separate from choosing orientations. -/
structure MorseBoundaryMaps where
  concat : ∀ (n k : ℕ), k ≤ n → ∀ p q r,
    MorseSpace J f k Λ (obj p) (obj q) → MorseSpace J f (n-k) Λ (obj q) (obj r) →
    MorseSpace J f n Λ (obj p) (obj r)
  concat_image : ∀ n k h p q r u v,
    ∃ (a : AN.FloerSimplex.Face k n) (b : AN.FloerSimplex.Face (n-k) n),
      (∀ i, (a i).val = i.val) ∧ (∀ i, (b i).val = k + i.val) ∧
      (concat n k h p q r u v).image = pushImage a u.image ∪ pushImage b v.image ∧
      (concat n k h p q r u v).pieces = u.pieces + v.pieces
  face : ∀ (n k : ℕ), 0 < k → k < n → ∀ p q,
    MorseSpace J f (n-1) Λ (obj p) (obj q) → MorseSpace J f n Λ (obj p) (obj q)
  face_image : ∀ n k hk hkn p q u,
    ∃ a : AN.FloerSimplex.Face (n-1) n, (∀ i, (a i).val ≠ k) ∧
      (face n k hk hkn p q u).image = pushImage a u.image ∧
      (face n k hk hkn p q u).pieces = u.pieces

variable (B : MorseBoundaryMaps J f obj) (τ : CoherentTrivialization F)

/-- Definition 7.2.6 in the identifications of Proposition C.13.2.
The sections are locally constant in these lines. The product map is
applied to the *boundary* value before evaluating any sign. -/
structure CoherentMorseOrientation (B : MorseBoundaryMaps J f obj)
    (τ : CoherentTrivialization F) where
  labelDegree : Λ → ℤ
  gr : P → ℤ
  gr_eq : ∀ p, gr p = (morseIndex E f (obj p).1 : ℤ) + labelDegree (obj p).2
  parity : ∀ p q, F.degree p q = ((gr q - gr p : ℤ) : ZMod 2)
  ω : ∀ n p q, MorseSpace J f n Λ (obj p) (obj q) → totalLine S F n p q
  section_law : ∀ n p q, IsLocallyConstant (ω n p q)
  primitive : ∀ n p q u, IsOrientationGenerator
    (tensorCoord (S.coord n) (τ.coord p q)).toLinearMap (ω n p q u)
  product_law : ∀ n k h p q r u v,
    ω k p q u ⊗ₜ[ℤ] ω (n-k) q r v =
      paritySign ((k : ℤ) + gr p) • c138 S F n k h p q r
        (ω n p r (B.concat n k h p q r u v))
  face_law : ∀ (n k : ℕ) hk hkn p q u,
    -ω (n-1) p q u = paritySign ((k : ℤ) + gr p) •
      c139 S F n k hk hkn p q (ω n p q (B.face n k hk hkn p q u))

namespace CoherentMorseOrientation
variable {S F J f obj B τ} (O : CoherentMorseOrientation S F J f obj B τ)

theorem nonzero (n : ℕ) (p q : P) (u : MorseSpace J f n Λ (obj p) (obj q)) :
    O.ω n p q u ≠ 0 := by
  intro he
  have h := O.primitive n p q u
  rw [IsOrientationGenerator, he, map_zero] at h
  exact h.ne_zero rfl

/-- Evaluation on the oriented point (7.8.1). The geometric equivalence
with the orientation line of a point is supplied at the trajectory. -/
def sign (p q : P) (u : MorseSpace J f 0 Λ (obj p) (obj q))
    (ev : totalLine S F 0 p q ≃ₗ[ℤ] ℤ) : ℤ :=
  orientationSign ev.toLinearMap (O.ω 0 p q u)

theorem sign_generator (p q : P) (u : MorseSpace J f 0 Λ (obj p) (obj q))
    (ev : totalLine S F 0 p q ≃ₗ[ℤ] ℤ) :
    O.sign p q u ev = 1 ∨ O.sign p q u ev = -1 :=
  (generator_iff ev.toLinearMap _).mp
    (generator_change _ ev _ (O.primitive 0 p q u))

/-- Evaluation of dω on a broken pair, not the coordinate of ω in
the uncut line. The order of the two point evaluations is fixed. -/
def boundarySign (p q r : P)
    (w : MorseSpace J f 0 Λ (obj p) (obj r))
    (eu : totalLine S F 0 p q ≃ₗ[ℤ] ℤ) (ev : totalLine S F 0 q r ≃ₗ[ℤ] ℤ) : ℤ :=
  tensorCoord eu ev (c138 S F 0 0 le_rfl p q r (O.ω 0 p r w))

theorem product_sign (p q r : P)
    (u : MorseSpace J f 0 Λ (obj p) (obj q)) (v : MorseSpace J f 0 Λ (obj q) (obj r))
    (eu : totalLine S F 0 p q ≃ₗ[ℤ] ℤ) (ev : totalLine S F 0 q r ≃ₗ[ℤ] ℤ) :
    paritySign (O.gr p) * O.sign p q u eu * O.sign q r v ev =
      O.boundarySign p q r (B.concat 0 0 le_rfl p q r u v) eu ev := by
  have h := congrArg (tensorCoord eu ev) (O.product_law 0 0 le_rfl p q r u v)
  rw [tensorCoord_tmul, map_smul, Nat.cast_zero, zero_add, smul_eq_mul] at h
  change paritySign (O.gr p) * eu (O.ω 0 p q u) * ev (O.ω 0 q r v) = _
  rw [mul_assoc, h, ← mul_assoc, paritySign_sq, one_mul]
  rfl

end CoherentMorseOrientation
end Morse

section RigidSlice
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y)

/-- At a regular isolated point, after removing translation, the kernel
and cokernel frames are empty. Their determinant gives the point ray.
The geometric comparison with this sliced operator is an input. -/
structure RigidSlice (p q : P) where
  regular : Function.Bijective D
  kerFrame : EL.OrientationFrame (EL.operatorKernel D)
  cokerFrame : EL.OrientationFrame (EL.operatorCokernel D)
  comparison : totalLine S F 0 p q ≃ₗ[ℤ] EL.fredholmOrientation D

namespace RigidSlice
variable {S F D} {p q : P} (R : RigidSlice S F D p q)

def pointRay := EL.determinantFrameVector D R.kerFrame R.cokerFrame

theorem pointRay_ne : R.pointRay ≠ 0 := by
  intro he
  have h : R.pointRay R.kerFrame.det R.cokerFrame = 1 :=
    EL.determinantFrameVector_volume D R.kerFrame R.cokerFrame
  simp [he] at h

variable [FiniteDimensional ℝ (EL.determinantModel D)]
def evaluation (h : Module.finrank ℝ (EL.determinantModel D) = 1) :
    totalLine S F 0 p q ≃ₗ[ℤ] ℤ :=
  R.comparison.trans (EL.orientationEvalEquiv h R.pointRay R.pointRay_ne)

theorem evaluation_apply (h : Module.finrank ℝ (EL.determinantModel D) = 1)
    (x : totalLine S F 0 p q) :
    R.evaluation h x = (R.comparison x).val R.pointRay := rfl
end RigidSlice
end RigidSlice

end ImplicitAtlas.Full.MC.MorseOrientation
end
