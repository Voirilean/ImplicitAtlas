import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

/-!
# Complex structures, complex-oriented frames, and complex stabilizations

Linear algebra for real vector spaces and real Banach spaces equipped with a complex structure
`J` (`J² = -id`):
- Every finite-dimensional real vector space with a complex structure carries a `ℂ`-vector space
  structure, has even real dimension, and admits complex-oriented real frames.
- Every `ℂ`-linear endomorphism `T` satisfies `det_ℝ(T) = ‖det_ℂ(T)‖²` (proved by induction on
  complex dimension via existence of a complex eigenvalue), so every `ℂ`-linear automorphism has
  strictly positive real determinant.
- Every `ℂ`-linear Fredholm operator admits a `ℂ`-linear stabilization `Aux (2 * m) →ₗ[ℝ] Y` and
  a `ℂ`-linear right inverse (obtained by averaging any real right inverse over `J`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

/-! ### Algebraic complex structures and `ℂ`-module structure -/

/-- An algebraic complex structure on a real vector space. -/
structure ComplexStruct (V : Type) [AddCommGroup V] [Module ℝ V] where
  J : V →ₗ[ℝ] V
  J_sq : ∀ v, J (J v) = -v

namespace ComplexStruct

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Scalar multiplication by `ℂ` induced by a complex structure. -/
def toModule (c : ComplexStruct V) : Module ℂ V where
  smul z v := z.re • v + z.im • c.J v
  one_smul v := by
    change (1 : ℝ) • v + (0 : ℝ) • c.J v = v
    rw [one_smul, zero_smul, add_zero]
  mul_smul z w v := by
    change (z.re * w.re - z.im * w.im) • v + (z.re * w.im + z.im * w.re) • c.J v =
      z.re • (w.re • v + w.im • c.J v) + z.im • c.J (w.re • v + w.im • c.J v)
    rw [map_add, map_smul, map_smul, c.J_sq, smul_neg]
    module
  smul_zero z := by
    change z.re • (0 : V) + z.im • c.J 0 = 0
    rw [map_zero, smul_zero, smul_zero, add_zero]
  smul_add z u v := by
    change z.re • (u + v) + z.im • c.J (u + v) =
      (z.re • u + z.im • c.J u) + (z.re • v + z.im • c.J v)
    rw [map_add]
    module
  add_smul z w v := by
    change (z.re + w.re) • v + (z.im + w.im) • c.J v =
      (z.re • v + z.im • c.J v) + (w.re • v + w.im • c.J v)
    module
  zero_smul v := by
    change (0 : ℝ) • v + (0 : ℝ) • c.J v = 0
    rw [zero_smul, zero_smul, add_zero]

/-- Compatibility of `toModule` with the existing real scalar multiplication. -/
theorem toIsScalarTower (c : ComplexStruct V) :
    @IsScalarTower ℝ ℂ V _ (c.toModule.toSMul) _ := by
  letI : Module ℂ V := c.toModule
  refine ⟨fun r z v => ?_⟩
  show (r • z).re • v + (r • z).im • c.J v = r • (z.re • v + z.im • c.J v)
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_add, mul_smul]

theorem toModule_I_smul (c : ComplexStruct V) (v : V) :
    c.toModule.smul Complex.I v = c.J v := by
  change (0 : ℝ) • v + (1 : ℝ) • c.J v = c.J v
  rw [zero_smul, one_smul, zero_add]

theorem toModule_real_smul (c : ComplexStruct V) (r : ℝ) (v : V) :
    c.toModule.smul (r : ℂ) v = r • v := by
  change r • v + (0 : ℝ) • c.J v = r • v
  rw [zero_smul, add_zero]

/-- Promote a `J`-commuting `ℝ`-linear map to a `ℂ`-linear map. -/
def toComplexLinearMap (cV : ComplexStruct V) (cW : ComplexStruct W)
    (f : V →ₗ[ℝ] W) (hf : ∀ v, f (cV.J v) = cW.J (f v)) :
    @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) V W _ _ cV.toModule cW.toModule := by
  letI : Module ℂ V := cV.toModule
  letI : Module ℂ W := cW.toModule
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun z v => by
        change f (z.re • v + z.im • cV.J v) = z.re • f v + z.im • cW.J (f v)
        rw [map_add, map_smul, map_smul, hf] }

/-- Promote a `J`-commuting `ℝ`-linear equivalence to a `ℂ`-linear equivalence. -/
def toComplexLinearEquiv (cV : ComplexStruct V) (cW : ComplexStruct W)
    (e : V ≃ₗ[ℝ] W) (he : ∀ v, e (cV.J v) = cW.J (e v)) :
    @LinearEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ V W _ _ cV.toModule cW.toModule := by
  letI : Module ℂ V := cV.toModule
  letI : Module ℂ W := cW.toModule
  exact
    { toLinearMap := toComplexLinearMap cV cW e.toLinearMap he
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

/-- Product complex structure. -/
def prod (cV : ComplexStruct V) (cW : ComplexStruct W) : ComplexStruct (V × W) where
  J := cV.J.prodMap cW.J
  J_sq p := Prod.ext (cV.J_sq p.1) (cW.J_sq p.2)

/-- Restricted complex structure on a `J`-invariant submodule. -/
def restrict (c : ComplexStruct V) (S : Submodule ℝ V)
    (hS : ∀ v ∈ S, c.J v ∈ S) : ComplexStruct S where
  J := (c.J.domRestrict S).codRestrict S (fun x => hS x.val x.property)
  J_sq x := Subtype.ext (c.J_sq x.val)

/-- Quotient complex structure modulo a `J`-invariant submodule. -/
def quotient (c : ComplexStruct V) (S : Submodule ℝ V)
    (hS : ∀ v ∈ S, c.J v ∈ S) : ComplexStruct (V ⧸ S) where
  J := S.mapQ S c.J (fun v hv => hS v hv)
  J_sq q := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective S q
    change S.mkQ (c.J (c.J v)) = -S.mkQ v
    rw [c.J_sq, map_neg]

/-- Averaging an `ℝ`-linear lift of a `ℂ`-linear surjection produces a `ℂ`-linear lift. -/
def averageLift (cV : ComplexStruct V) (cW : ComplexStruct W)
    (q : V →ₗ[ℝ] W) (hq : ∀ v, q (cV.J v) = cW.J (q v)) (s : DetFrame.Lift q) :
    { s' : DetFrame.Lift q // ∀ w : W, s'.val (cW.J w) = cV.J (s'.val w) } := by
  let f : W →ₗ[ℝ] V := (1 / 2 : ℝ) • (s.val - cV.J.comp (s.val.comp cW.J))
  have hqs : ∀ w, q (s.val w) = w := fun w => LinearMap.congr_fun s.property w
  refine ⟨⟨f, LinearMap.ext fun w => ?_⟩, fun w => ?_⟩
  · change q ((1 / 2 : ℝ) • (s.val w - cV.J (s.val (cW.J w)))) = w
    rw [map_smul, map_sub, hqs, hq, hqs, cW.J_sq, sub_neg_eq_add]
    module
  · change (1 / 2 : ℝ) • (s.val (cW.J w) - cV.J (s.val (cW.J (cW.J w)))) =
      cV.J ((1 / 2 : ℝ) • (s.val w - cV.J (s.val (cW.J w))))
    rw [cW.J_sq, map_neg, map_neg, sub_neg_eq_add, map_smul, map_sub, cV.J_sq, sub_neg_eq_add,
      add_comm]

end ComplexStruct

/-! ### Real basis induced by a complex basis -/

section RealOfComplexBasis

/-- From a finite `ℂ`-basis `bC : Basis ι ℂ U`, build the real basis `Basis (ι × Fin 2) ℝ U`
sending `(i, 0) ↦ bC i` and `(i, 1) ↦ Complex.I • bC i`. -/
def realBasisOfComplex {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (bC : Basis ι ℂ U) : Basis (ι × Fin 2) ℝ U := by
  let eFun : U ≃ₗ[ℝ] (ι × Fin 2 → ℝ) :=
    { toFun := fun u p => if p.2 = 0 then (bC.repr u p.1).re else (bC.repr u p.1).im
      invFun := fun f => ∑ i : ι, (⟨f (i, 0), f (i, 1)⟩ : ℂ) • bC i
      left_inv := fun u => by
        dsimp only
        have h : ∀ i : ι, (⟨(bC.repr u i).re, (bC.repr u i).im⟩ : ℂ) = bC.repr u i :=
          fun i => Complex.eta _
        simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, h]
        exact bC.sum_repr u
      right_inv := fun f => by
        funext ⟨i, j⟩
        dsimp only
        rw [map_sum]
        simp only [map_smul, Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        fin_cases j <;> rfl
      map_add' := fun u v => by
        funext ⟨i, j⟩
        dsimp only [Pi.add_apply]
        rw [map_add, Finsupp.add_apply]
        fin_cases j <;> simp
      map_smul' := fun r u => by
        funext ⟨i, j⟩
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hr : r • u = (r : ℂ) • u := by
          rw [← smul_one_smul ℂ r u]; simp
        rw [hr, map_smul, Finsupp.smul_apply, smul_eq_mul]
        fin_cases j <;> simp }
  exact Basis.ofEquivFun eFun

theorem realBasisOfComplex_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (bC : Basis ι ℂ U) (i : ι) (j : Fin 2) :
    realBasisOfComplex bC (i, j) = if j = 0 then bC i else Complex.I • bC i := by
  unfold realBasisOfComplex
  rw [Basis.coe_ofEquivFun]
  change (∑ k : ι, (⟨(Pi.single (i, j) (1 : ℝ) : ι × Fin 2 → ℝ) (k, (0 : Fin 2)),
    (Pi.single (i, j) (1 : ℝ) : ι × Fin 2 → ℝ) (k, (1 : Fin 2))⟩ : ℂ) • bC k) = _
  rw [Finset.sum_eq_single i]
  · fin_cases j
    · simp only [↓reduceIte, Pi.single_apply, Prod.mk.injEq, and_true, Fin.zero_eta, Fin.mk_one,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, and_false, true_and]
      have : (⟨1, 0⟩ : ℂ) = 1 := rfl
      rw [this, one_smul]
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Pi.single_apply,
        Prod.mk.injEq, Fin.zero_eta, and_false, and_true, true_and,
        show ¬((0 : Fin 2) = 1) by decide]
      have : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
      rw [this]
  · intro k _ hki
    have h0 : ¬ ((k, (0 : Fin 2)) = (i, j)) := fun h => hki (congrArg Prod.fst h)
    have h1 : ¬ ((k, (1 : Fin 2)) = (i, j)) := fun h => hki (congrArg Prod.fst h)
    simp only [Pi.single_apply, h0, h1, ↓reduceIte]
    have : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [this, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end RealOfComplexBasis

/-! ### Determinant of the real restriction of a `ℂ`-linear endomorphism -/

section ComplexDet

/-- The `ℝ`-determinant of multiplication by `μ : ℂ` on a `1`-dimensional complex vector space
equals `Complex.normSq μ`. -/
private theorem det_restrictScalars_dim_one {U : Type} [AddCommGroup U] [Module ℂ U]
    [Module ℝ U] [IsScalarTower ℝ ℂ U] (hU : Module.finrank ℂ U = 1) (μ : ℂ) :
    LinearMap.det ((μ • (LinearMap.id : U →ₗ[ℂ] U)).restrictScalars ℝ) = Complex.normSq μ := by
  haveI : FiniteDimensional ℂ U := Module.finite_of_finrank_pos (R := ℂ) (by omega)
  let bC : Basis (Fin 1) ℂ U := Module.finBasisOfFinrankEq ℂ U hU
  let v : U := bC 0
  let bR : Basis (Fin 1 × Fin 2) ℝ U := realBasisOfComplex bC
  let e : Fin 2 ≃ Fin 1 × Fin 2 :=
    { toFun := fun i => (0, i)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl }
  let b2 : Basis (Fin 2) ℝ U := bR.reindex e.symm
  rw [← LinearMap.det_toMatrix b2]
  have hb0 : b2 0 = v := by
    simp only [b2, bR, Basis.reindex_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk]
    simpa [v] using realBasisOfComplex_apply bC 0 0
  have hb1 : b2 1 = Complex.I • v := by
    simp only [b2, bR, Basis.reindex_apply, Equiv.symm_symm, e, Equiv.coe_fn_mk]
    simpa [v] using realBasisOfComplex_apply bC 0 1
  have hreal : ∀ (r : ℝ) (x : U), r • x = (r : ℂ) • x := fun r x => by
    rw [← smul_one_smul ℂ r x]; simp
  have hμv : μ • v = μ.re • b2 0 + μ.im • b2 1 := by
    rw [hb0, hb1, hreal, hreal, smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im μ).symm
  have hμIv : μ • (Complex.I • v) = (-μ.im) • b2 0 + μ.re • b2 1 := by
    rw [hb0, hb1, hreal, hreal, smul_smul, smul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp
  have hM : LinearMap.toMatrix b2 b2 ((μ • (LinearMap.id : U →ₗ[ℂ] U)).restrictScalars ℝ) =
      !![μ.re, -μ.im; μ.im, μ.re] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j
    · change b2.repr (μ • b2 0) i = _
      rw [hb0, hμv, map_add, map_smul, map_smul]
      fin_cases i <;> simp
    · change b2.repr (μ • b2 1) i = _
      rw [hb1, hμIv, map_add, map_smul, map_smul]
      fin_cases i <;> simp
  rw [hM, Matrix.det_fin_two_of, Complex.normSq_apply]
  ring

/-- For any `ℂ`-linear endomorphism `T` of a finite-dimensional complex vector space, the real
determinant of `T.restrictScalars ℝ` equals `Complex.normSq (LinearMap.det T)`. -/
theorem det_restrictScalars_complex {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) :
    LinearMap.det (T.restrictScalars ℝ) = Complex.normSq (LinearMap.det T) := by
  suffices h : ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
      [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ T : V →ₗ[ℂ] V,
        LinearMap.det (T.restrictScalars ℝ) = Complex.normSq (LinearMap.det T) by
    exact h (Module.finrank ℂ V) rfl T
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ _ hV T
    haveI : Subsingleton V := Module.finrank_zero_iff.mp hV
    have h1 : T = LinearMap.id := LinearMap.ext fun x => Subsingleton.elim _ _
    subst h1
    change LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) =
      Complex.normSq (LinearMap.det (LinearMap.id : V →ₗ[ℂ] V))
    rw [LinearMap.det_id, LinearMap.det_id, map_one]
  | succ n ih =>
    intro V _ _ _ _ _ hV T
    haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    let U : Submodule ℂ V := Submodule.span ℂ {v}
    have hUdim : Module.finrank ℂ U = 1 := finrank_span_singleton hv0
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
    let hUW : (U × W) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl U W hW
    have hWdim : Module.finrank ℂ W = n := by
      have h1 := hUW.finrank_eq
      rw [Module.finrank_prod, hUdim, hV] at h1
      omega
    let S : (U × W) →ₗ[ℂ] (U × W) := hUW.symm.conj T
    have hdetC : LinearMap.det S = LinearMap.det T := LinearMap.det_conj T hUW.symm
    have hdetR : LinearMap.det (S.restrictScalars ℝ) = LinearMap.det (T.restrictScalars ℝ) := by
      have hS : S.restrictScalars ℝ =
          (hUW.symm.restrictScalars ℝ).conj (T.restrictScalars ℝ) :=
        LinearMap.ext fun _ => rfl
      rw [hS]
      exact LinearMap.det_conj (T.restrictScalars ℝ) (hUW.symm.restrictScalars ℝ)
    let S_U : U →ₗ[ℂ] U := μ • LinearMap.id
    let S_W : W →ₗ[ℂ] W := (LinearMap.snd ℂ U W).comp (S.comp (LinearMap.inr ℂ U W))
    have hSU : ∀ u : U, S (u, 0) = (S_U u, 0) := by
      intro u
      have hu : T u.val = μ • u.val := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.property
        rw [← hc, map_smul, hv.apply_eq_smul, smul_comm]
      apply hUW.injective
      change hUW (hUW.symm (T (hUW (u, 0)))) = hUW (S_U u, 0)
      rw [hUW.apply_symm_apply]
      have h1 : hUW (u, 0) = u.val := by
        simp [hUW, Submodule.prodEquivOfIsCompl]
      have h2 : hUW (S_U u, 0) = μ • u.val := by
        simp [hUW, Submodule.prodEquivOfIsCompl, S_U]
      rw [h1, h2]
      exact hu
    let bU : Basis (Fin 1) ℂ U := Module.finBasisOfFinrankEq ℂ U hUdim
    let bW : Basis (Fin n) ℂ W := Module.finBasisOfFinrankEq ℂ W hWdim
    have hSC : LinearMap.det S = LinearMap.det S_U * LinearMap.det S_W := by
      rw [← LinearMap.det_toMatrix (bU.prod bW), ← LinearMap.det_toMatrix bU,
        ← LinearMap.det_toMatrix bW]
      have hblk : LinearMap.toMatrix (bU.prod bW) (bU.prod bW) S =
          Matrix.fromBlocks (LinearMap.toMatrix bU bU S_U)
            (Matrix.of fun i j => bU.repr (S (0, bW j)).1 i) 0
            (LinearMap.toMatrix bW bW S_W) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · simp only [LinearMap.toMatrix_apply, Basis.prod_apply, LinearMap.coe_inl,
            Function.comp_apply, Sum.elim_inl, hSU, Basis.prod_repr_inl,
            Matrix.fromBlocks_apply₁₁]
        · simp only [LinearMap.toMatrix_apply, Basis.prod_apply, LinearMap.coe_inr,
            Function.comp_apply, Sum.elim_inr, Basis.prod_repr_inl, Matrix.fromBlocks_apply₁₂,
            Matrix.of_apply]
        · simp only [LinearMap.toMatrix_apply, Basis.prod_apply, LinearMap.coe_inl,
            Function.comp_apply, Sum.elim_inl, hSU, Basis.prod_repr_inr, map_zero, Finsupp.coe_zero,
            Pi.zero_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        · simp only [LinearMap.toMatrix_apply, Basis.prod_apply, LinearMap.coe_inr,
            Function.comp_apply, Sum.elim_inr, Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₂,
            S_W, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁]
    let bUR : Basis (Fin 1 × Fin 2) ℝ U := realBasisOfComplex bU
    let bWR : Basis (Fin n × Fin 2) ℝ W := realBasisOfComplex bW
    have hSR : LinearMap.det (S.restrictScalars ℝ) =
        LinearMap.det (S_U.restrictScalars ℝ) * LinearMap.det (S_W.restrictScalars ℝ) := by
      rw [← LinearMap.det_toMatrix (bUR.prod bWR), ← LinearMap.det_toMatrix bUR,
        ← LinearMap.det_toMatrix bWR]
      have hblk : LinearMap.toMatrix (bUR.prod bWR) (bUR.prod bWR) (S.restrictScalars ℝ) =
          Matrix.fromBlocks (LinearMap.toMatrix bUR bUR (S_U.restrictScalars ℝ))
            (Matrix.of fun i j => bUR.repr (S (0, bWR j)).1 i) 0
            (LinearMap.toMatrix bWR bWR (S_W.restrictScalars ℝ)) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · simp only [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, Basis.prod_apply,
            LinearMap.coe_inl, Function.comp_apply, Sum.elim_inl, hSU, Basis.prod_repr_inl,
            Matrix.fromBlocks_apply₁₁]
        · simp only [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, Basis.prod_apply,
            LinearMap.coe_inr, Function.comp_apply, Sum.elim_inr, Basis.prod_repr_inl,
            Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
        · simp only [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, Basis.prod_apply,
            LinearMap.coe_inl, Function.comp_apply, Sum.elim_inl, hSU, Basis.prod_repr_inr,
            map_zero, Finsupp.coe_zero, Pi.zero_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        · simp only [LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars, Basis.prod_apply,
            LinearMap.coe_inr, Function.comp_apply, Sum.elim_inr, Basis.prod_repr_inr,
            Matrix.fromBlocks_apply₂₂, S_W, LinearMap.comp_apply, LinearMap.inr_apply,
            LinearMap.snd_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁]
    have hdetSU : LinearMap.det S_U = μ := by
      rw [← LinearMap.det_toMatrix bU]
      have hM : LinearMap.toMatrix bU bU S_U = Matrix.diagonal (fun _ => μ) := by
        ext i j
        fin_cases i; fin_cases j
        simp [S_U, LinearMap.toMatrix_apply]
      rw [hM, Matrix.det_diagonal]
      simp
    rw [← hdetR, ← hdetC, hSR, hSC, det_restrictScalars_dim_one hUdim μ, hdetSU,
      ih hWdim S_W, map_mul]

/-- Every `ℂ`-linear automorphism of a finite-dimensional complex vector space has strictly
positive real determinant. -/
theorem det_restrictScalars_complex_pos {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (e : V ≃ₗ[ℂ] V) :
    0 < LinearMap.det (e.toLinearMap.restrictScalars ℝ) := by
  rw [det_restrictScalars_complex]
  exact Complex.normSq_pos.mpr (LinearEquiv.isUnit_det' e).ne_zero

end ComplexDet

/-! ### Complex-oriented real frames -/

section ComplexFrames

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Real dimension of a finite-dimensional space with a complex structure is even. -/
theorem ComplexStruct.finrank_even [FiniteDimensional ℝ V] (c : ComplexStruct V) :
    Even (Module.finrank ℝ V) := by
  letI : Module ℂ V := c.toModule
  haveI : IsScalarTower ℝ ℂ V := c.toIsScalarTower
  haveI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have h := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at h
  exact ⟨Module.finrank ℂ V, by omega⟩

/-- The canonical complex-oriented real frame of `V` with respect to `c : ComplexStruct V`,
obtained from `Module.finBasis ℂ V` by pairing each basis vector `v_j` with `J v_j`. -/
def ComplexStruct.canonicalFrame [FiniteDimensional ℝ V] (c : ComplexStruct V) :
    DetFrame.Frame V := by
  letI : Module ℂ V := c.toModule
  haveI : IsScalarTower ℝ ℂ V := c.toIsScalarTower
  haveI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let bC : Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  let bR : Basis (Fin (Module.finrank ℂ V) × Fin 2) ℝ V := realBasisOfComplex bC
  have hdim : Module.finrank ℂ V * 2 = Module.finrank ℝ V := by
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, mul_comm] at h
    exact h
  exact bR.reindex (finProdFinEquiv.trans (finCongr hdim))

/-- The canonical complex frame of `V` pushed along any `J`-commuting `ℝ`-linear equivalence
`e : V ≃ₗ[ℝ] W` has strictly positive determinant against the canonical complex frame of `W`. -/
theorem ComplexStruct.canonicalFrame_push_det_pos [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (cV : ComplexStruct V) (cW : ComplexStruct W)
    (e : V ≃ₗ[ℝ] W) (he : ∀ v, e (cV.J v) = cW.J (e v)) :
    0 < (cW.canonicalFrame).det (DetFrame.push cV.canonicalFrame e) := by
  letI : Module ℂ V := cV.toModule
  letI : Module ℂ W := cW.toModule
  haveI : IsScalarTower ℝ ℂ V := cV.toIsScalarTower
  haveI : IsScalarTower ℝ ℂ W := cW.toIsScalarTower
  haveI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  haveI : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  let eC : V ≃ₗ[ℂ] W := cV.toComplexLinearEquiv cW e he
  let bV : Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  let bW : Basis (Fin (Module.finrank ℂ W)) ℂ W := Module.finBasis ℂ W
  have hr : Module.finrank ℂ V = Module.finrank ℂ W := eC.finrank_eq
  let bV' : Basis (Fin (Module.finrank ℂ W)) ℂ W := (bV.map eC).reindex (finCongr hr)
  let T : W ≃ₗ[ℂ] W := bW.equiv bV' (Equiv.refl _)
  have hdimV : Module.finrank ℂ V * 2 = Module.finrank ℝ V := by
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, mul_comm] at h
    exact h
  have hdimW : Module.finrank ℂ W * 2 = Module.finrank ℝ W := by
    have h := Module.finrank_mul_finrank ℝ ℂ W
    rw [Complex.finrank_real_complex, mul_comm] at h
    exact h
  let eV := finProdFinEquiv.trans (finCongr hdimV)
  let eW := finProdFinEquiv.trans (finCongr hdimW)
  have hT : ∀ i : Fin (Module.finrank ℝ W),
      DetFrame.push cV.canonicalFrame e i = T (cW.canonicalFrame i) := by
    intro i
    obtain ⟨⟨k, j⟩, rfl⟩ := eW.surjective i
    have hpush : DetFrame.push cV.canonicalFrame e (eW (k, j)) =
        e (cV.canonicalFrame (eV (finCongr hr.symm k, j))) := by
      simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply]
      exact congrArg e (congrArg cV.canonicalFrame (Fin.ext (by simp [eV, eW, finProdFinEquiv])))
    rw [hpush]
    have hL : cV.canonicalFrame (eV (finCongr hr.symm k, j)) =
        if j = 0 then bV (finCongr hr.symm k) else Complex.I • bV (finCongr hr.symm k) := by
      unfold ComplexStruct.canonicalFrame
      rw [Basis.reindex_apply, Equiv.symm_apply_apply, realBasisOfComplex_apply]
    have hR : cW.canonicalFrame (eW (k, j)) =
        if j = 0 then bW k else Complex.I • bW k := by
      unfold ComplexStruct.canonicalFrame
      rw [Basis.reindex_apply, Equiv.symm_apply_apply, realBasisOfComplex_apply]
    rw [hL, hR]
    fin_cases j
    · simp only [↓reduceIte]
      change eC (bV (finCongr hr.symm k)) = T (bW k)
      simp [T, bV', Basis.equiv_apply]
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      change eC (Complex.I • bV (finCongr hr.symm k)) = T (Complex.I • bW k)
      rw [map_smul, map_smul]
      congr 1
      simp [T, bV', Basis.equiv_apply]
  have hdet : (cW.canonicalFrame).det (DetFrame.push cV.canonicalFrame e) =
      LinearMap.det (T.toLinearMap.restrictScalars ℝ) := by
    have hcomp : ⇑(DetFrame.push cV.canonicalFrame e) =
        ⇑(T.toLinearMap.restrictScalars ℝ) ∘ ⇑cW.canonicalFrame := funext hT
    rw [hcomp, Basis.det_comp, Basis.det_self, mul_one]
  rw [hdet]
  exact det_restrictScalars_complex_pos T

/-- Appending two canonical complex frames along a `J`-commuting equivalence has strictly positive
determinant against the target's canonical complex frame. -/
theorem ComplexStruct.append_canonicalFrame_det_pos
    {K : Type} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ K]
    (cV : ComplexStruct V) (cW : ComplexStruct W) (cK : ComplexStruct K)
    (e : (V × W) ≃ₗ[ℝ] K)
    (he : ∀ p, e ((cV.prod cW).J p) = cK.J (e p)) :
    0 < cK.canonicalFrame.det (DetFrame.append cV.canonicalFrame cW.canonicalFrame e) := by
  have hpush := (cV.prod cW).canonicalFrame_push_det_pos cK e he
  have h1 : cK.canonicalFrame.det (DetFrame.append cV.canonicalFrame cW.canonicalFrame e) =
      cK.canonicalFrame.det (DetFrame.push (cV.prod cW).canonicalFrame e) *
        (DetFrame.push (cV.prod cW).canonicalFrame e).det
          (DetFrame.append cV.canonicalFrame cW.canonicalFrame e) :=
    det_frame_mul _ _ _
  have h2 : DetFrame.push (DetFrame.append cV.canonicalFrame cW.canonicalFrame (LinearEquiv.refl ℝ (V × W))) e =
      DetFrame.append cV.canonicalFrame cW.canonicalFrame e := by
    refine Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨s, rfl⟩ := (appendIndex e).surjective i
    rw [append_apply]
    simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply]
    have hidx : (finCongr e.finrank_eq).symm (appendIndex e s) =
        appendIndex (LinearEquiv.refl ℝ (V × W)) s := Fin.ext rfl
    rw [hidx, append_apply]
    rfl
  have h3 : (DetFrame.push (cV.prod cW).canonicalFrame e).det
      (DetFrame.append cV.canonicalFrame cW.canonicalFrame e) =
      (cV.prod cW).canonicalFrame.det
        (DetFrame.append cV.canonicalFrame cW.canonicalFrame (LinearEquiv.refl ℝ (V × W))) := by
    rw [← h2]
    exact det_push _ _ e
  rw [h1, h3]
  refine mul_pos hpush ?_
  letI : Module ℂ V := cV.toModule
  letI : Module ℂ W := cW.toModule
  haveI : IsScalarTower ℝ ℂ V := cV.toIsScalarTower
  haveI : IsScalarTower ℝ ℂ W := cW.toIsScalarTower
  haveI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  haveI : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  have hmod_eq : (cV.prod cW).toModule = (Prod.instModule : Module ℂ (V × W)) := by
    ext z p <;> rfl
  let bV : Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.finBasis ℂ V
  let bW : Basis (Fin (Module.finrank ℂ W)) ℂ W := Module.finBasis ℂ W
  let bP : Basis (Fin (Module.finrank ℂ (V × W))) ℂ (V × W) := Module.finBasis ℂ (V × W)
  have hdimP : Module.finrank ℂ V + Module.finrank ℂ W = Module.finrank ℂ (V × W) :=
    (Module.finrank_prod (R := ℂ)).symm
  let bVW : Basis (Fin (Module.finrank ℂ (V × W))) ℂ (V × W) :=
    (bV.prod bW).reindex (finSumFinEquiv.trans (finCongr hdimP))
  let T : (V × W) ≃ₗ[ℂ] (V × W) := bP.equiv bVW (Equiv.refl _)
  have hdimV : Module.finrank ℂ V * 2 = Module.finrank ℝ V := by
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, mul_comm] at h
    exact h
  have hdimW : Module.finrank ℂ W * 2 = Module.finrank ℝ W := by
    have h := Module.finrank_mul_finrank ℝ ℂ W
    rw [Complex.finrank_real_complex, mul_comm] at h
    exact h
  have hdimPR : Module.finrank ℂ (V × W) * 2 = Module.finrank ℝ (V × W) := by
    have h := Module.finrank_mul_finrank ℝ ℂ (V × W)
    rw [Complex.finrank_real_complex, mul_comm] at h
    exact h
  let eP := finProdFinEquiv.trans (finCongr hdimPR)
  let eV := finProdFinEquiv.trans (finCongr hdimV)
  let eW := finProdFinEquiv.trans (finCongr hdimW)
  have hP_eq : (cV.prod cW).canonicalFrame = (realBasisOfComplex bP).reindex eP := by
    unfold ComplexStruct.canonicalFrame
    simp only [hmod_eq]
    rfl
  have hT : ∀ i : Fin (Module.finrank ℝ (V × W)),
      DetFrame.append cV.canonicalFrame cW.canonicalFrame (LinearEquiv.refl ℝ (V × W)) i =
        T ((cV.prod cW).canonicalFrame i) := by
    intro i
    obtain ⟨⟨k, j⟩, rfl⟩ := eP.surjective i
    have hR : (cV.prod cW).canonicalFrame (eP (k, j)) =
        if j = 0 then bP k else Complex.I • bP k := by
      rw [hP_eq, Basis.reindex_apply, Equiv.symm_apply_apply, realBasisOfComplex_apply]
    rw [hR]
    have hTk : T (bP k) = bVW k := by simp [T, Basis.equiv_apply]
    obtain ⟨s, hs⟩ := (finSumFinEquiv.trans (finCongr hdimP)).surjective k
    subst hs
    rcases s with kv | kw
    · have hbVW : bVW ((finSumFinEquiv.trans (finCongr hdimP)) (Sum.inl kv)) = (bV kv, 0) := by
        simp [bVW]
      have hidx : eP ((finSumFinEquiv.trans (finCongr hdimP)) (Sum.inl kv), j) =
          appendIndex (LinearEquiv.refl ℝ (V × W)) (Sum.inl (eV (kv, j))) := by
        apply Fin.ext
        change (finProdFinEquiv ((finSumFinEquiv.trans (finCongr hdimP)) (Sum.inl kv), j)).val =
          (finSumFinEquiv (m := Module.finrank ℝ V) (n := Module.finrank ℝ W) (Sum.inl (eV (kv, j)))).val
        simp [eV, finProdFinEquiv, finSumFinEquiv]
      rw [hidx, append_apply_inl]
      change (cV.canonicalFrame (eV (kv, j)), (0 : W)) = _
      have hcV : cV.canonicalFrame (eV (kv, j)) =
          if j = 0 then bV kv else Complex.I • bV kv := by
        unfold ComplexStruct.canonicalFrame
        rw [Basis.reindex_apply, Equiv.symm_apply_apply, realBasisOfComplex_apply]
      rw [hcV]
      fin_cases j
      · simp only [Fin.zero_eta, ↓reduceIte, hTk, hbVW]
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, map_smul, hTk,
          hbVW]
        exact Prod.ext rfl (smul_zero _).symm
    · have hbVW : bVW ((finSumFinEquiv.trans (finCongr hdimP)) (Sum.inr kw)) = (0, bW kw) := by
        simp [bVW]
      have hidx : eP ((finSumFinEquiv.trans (finCongr hdimP)) (Sum.inr kw), j) =
          appendIndex (LinearEquiv.refl ℝ (V × W)) (Sum.inr (eW (kw, j))) := by
        apply Fin.ext
        show (finProdFinEquiv ((finSumFinEquiv.trans (finCongr hdimP)) (Sum.inr kw), j)).val =
          (finSumFinEquiv (Sum.inr (eW (kw, j)))).val
        have h1 : (finProdFinEquiv ((finSumFinEquiv.trans (finCongr hdimP)) (Sum.inr kw), j)).val =
            j.val + 2 * (Module.finrank ℂ V + kw.val) := by
          simp [finProdFinEquiv, finSumFinEquiv]
        have h2 : (finSumFinEquiv (m := Module.finrank ℝ V) (n := Module.finrank ℝ W)
            (Sum.inr (eW (kw, j)))).val =
            Module.finrank ℝ V + (j.val + 2 * kw.val) := by
          simp [eW, finProdFinEquiv, finSumFinEquiv]
        rw [h1, h2]
        omega
      rw [hidx, append_apply_inr]
      change ((0 : V), cW.canonicalFrame (eW (kw, j))) = _
      have hcW : cW.canonicalFrame (eW (kw, j)) =
          if j = 0 then bW kw else Complex.I • bW kw := by
        unfold ComplexStruct.canonicalFrame
        rw [Basis.reindex_apply, Equiv.symm_apply_apply, realBasisOfComplex_apply]
      rw [hcW]
      fin_cases j
      · simp only [Fin.zero_eta, ↓reduceIte, hTk, hbVW]
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, map_smul, hTk,
          hbVW]
        exact Prod.ext (smul_zero _).symm rfl
  have hdet : (cV.prod cW).canonicalFrame.det
      (DetFrame.append cV.canonicalFrame cW.canonicalFrame (LinearEquiv.refl ℝ (V × W))) =
      LinearMap.det (T.toLinearMap.restrictScalars ℝ) := by
    have hcomp : ⇑(DetFrame.append cV.canonicalFrame cW.canonicalFrame (LinearEquiv.refl ℝ (V × W))) =
        ⇑(T.toLinearMap.restrictScalars ℝ) ∘ ⇑(cV.prod cW).canonicalFrame := funext hT
    rw [hcomp, Basis.det_comp, Basis.det_self, mul_one]
  rw [hdet]
  exact det_restrictScalars_complex_pos T

end ComplexFrames

/-! ### Continuous complex structures on Banach spaces and complex stabilizations -/

/-- A continuous linear complex structure on a real normed space. -/
structure ContinuousComplexStruct (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  J : W ≃L[ℝ] W
  J_sq : ∀ w, J (J w) = -w

namespace ContinuousComplexStruct

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def toAlg (c : ContinuousComplexStruct W) : ComplexStruct W where
  J := c.J.toLinearMap
  J_sq := c.J_sq

/-- Index equivalence `Fin (2 * m) ≃ Fin m × Fin 2`. -/
def auxIdx (m : ℕ) : Fin (2 * m) ≃ Fin m × Fin 2 :=
  (finCongr (mul_comm 2 m)).trans finProdFinEquiv.symm

/-- Standard complex structure on `Aux (2 * m) = Fin (2 * m) → ℝ`: pairs `2k` and `2k+1`. -/
def auxComplex (m : ℕ) : ContinuousComplexStruct (Aux (2 * m)) := by
  let idx := auxIdx m
  let jFun : Aux (2 * m) →ₗ[ℝ] Aux (2 * m) :=
    { toFun := fun v i =>
        let p := idx i
        if p.2 = 0 then -v (idx.symm (p.1, 1)) else v (idx.symm (p.1, 0))
      map_add' := fun u v => by
        funext i
        dsimp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r v => by
        funext i
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hjSq : ∀ v, jFun (jFun v) = -v := by
    intro v
    funext i
    show (if (idx i).2 = 0 then -(jFun v (idx.symm ((idx i).1, 1)))
      else jFun v (idx.symm ((idx i).1, 0))) = -v i
    have h0 : idx (idx.symm ((idx i).1, 0)) = ((idx i).1, 0) := idx.apply_symm_apply _
    have h1 : idx (idx.symm ((idx i).1, 1)) = ((idx i).1, 1) := idx.apply_symm_apply _
    generalize hj : (idx i).2 = j
    fin_cases j
    · have hi : idx.symm ((idx i).1, 0) = i := by
        have hj' : (idx i).2 = 0 := hj
        rw [← hj']; exact idx.symm_apply_apply i
      simp only [Fin.zero_eta, ↓reduceIte, jFun, LinearMap.coe_mk, AddHom.coe_mk, h1,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, hi]
    · have hi : idx.symm ((idx i).1, 1) = i := by
        have hj' : (idx i).2 = 1 := hj
        rw [← hj']; exact idx.symm_apply_apply i
      simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, jFun,
        LinearMap.coe_mk, AddHom.coe_mk, h0, hi]
  let jEquiv : Aux (2 * m) ≃ₗ[ℝ] Aux (2 * m) :=
    { jFun with
      invFun := fun v => -(jFun v)
      left_inv := fun v => by simp [hjSq]
      right_inv := fun v => by simp [map_neg, hjSq] }
  exact
    { J := jEquiv.toContinuousLinearEquiv
      J_sq := hjSq }

/-- Product continuous complex structure on `W × Y`. -/
def prod (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y) :
    ContinuousComplexStruct (W × Y) where
  J := cW.J.prod cY.J
  J_sq p := Prod.ext (cW.J_sq p.1) (cY.J_sq p.2)

/-- Induced complex structure on `operatorKernel B` for a `ℂ`-linear operator `B`. -/
def kernel (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (B : W →L[ℝ] Y) (hB : ∀ w, B (cW.J w) = cY.J (B w)) :
    ComplexStruct (operatorKernel B) :=
  cW.toAlg.restrict (LinearMap.ker B.toLinearMap) fun w hw => by
    change B (cW.J w) = 0
    rw [hB, show B w = 0 from hw, map_zero]

/-- Induced complex structure on `operatorCokernel B` for a `ℂ`-linear operator `B`. -/
def cokernel (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (B : W →L[ℝ] Y) (hB : ∀ w, B (cW.J w) = cY.J (B w)) :
    ComplexStruct (operatorCokernel B) :=
  cY.toAlg.quotient (LinearMap.range B.toLinearMap) fun y hy => by
    obtain ⟨w, rfl⟩ := hy
    exact ⟨cW.J w, hB w⟩

/-- Induced complex structure on `stabilizedKernel B L` for `ℂ`-linear `B` and `L`. -/
def stabKernel (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (m : ℕ) (B : W →L[ℝ] Y) (L : Aux (2 * m) →ₗ[ℝ] Y)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (hL : ∀ a, L ((auxComplex m).J a) = cY.J (L a)) :
    ComplexStruct (stabilizedKernel B L) :=
  ((auxComplex m).prod cW).toAlg.restrict (LinearMap.ker (stabilizedValue B L)) fun p hp => by
    change L ((auxComplex m).J p.1) + B (cW.J p.2) = 0
    rw [hL, hB, ← map_add]
    have h0 : L p.1 + B p.2 = 0 := hp
    rw [h0, map_zero]

/-- Induced complex structure on `stabilizationImage B L` for `ℂ`-linear `B` and `L`. -/
def stabImage (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (m : ℕ) (B : W →L[ℝ] Y) (L : Aux (2 * m) →ₗ[ℝ] Y)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (hL : ∀ a, L ((auxComplex m).J a) = cY.J (L a)) :
    ComplexStruct (stabilizationImage B L) :=
  (auxComplex m).toAlg.restrict (LinearMap.range (stabilizationProjection B L)) fun a ha => by
    obtain ⟨x, rfl⟩ := ha
    refine ⟨(stabKernel cW cY m B L hB hL).J x, rfl⟩

/-- Every `ℂ`-linear Fredholm operator admits a `ℂ`-linear stabilization `Aux (2 * m) →ₗ[ℝ] Y`. -/
theorem exists_complex_stabilization (cW : ContinuousComplexStruct W)
    (cY : ContinuousComplexStruct Y) (B : W →L[ℝ] Y) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w)) :
    ∃ (m : ℕ) (L : Aux (2 * m) →ₗ[ℝ] Y),
      (∀ a, L ((auxComplex m).J a) = cY.J (L a)) ∧
      Function.Surjective (stabilizedValue B L) := by
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  let cC := cokernel cW cY B hB
  letI : Module ℂ (operatorCokernel B) := cC.toModule
  haveI : IsScalarTower ℝ ℂ (operatorCokernel B) := cC.toIsScalarTower
  haveI : FiniteDimensional ℂ (operatorCokernel B) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (operatorCokernel B)
  let m := Module.finrank ℂ (operatorCokernel B)
  let bC : Basis (Fin m) ℂ (operatorCokernel B) := Module.finBasis ℂ (operatorCokernel B)
  choose rep hrep using fun k : Fin m =>
    (LinearMap.range B.toLinearMap).mkQ_surjective (bC k)
  let idx := auxIdx m
  let L : Aux (2 * m) →ₗ[ℝ] Y :=
    { toFun := fun a => ∑ k : Fin m,
        (a (idx.symm (k, 0)) • rep k + a (idx.symm (k, 1)) • cY.J (rep k))
      map_add' := fun a₁ a₂ => by
        simp only [Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        module
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_add,
          mul_smul] }
  have hL : ∀ a, L ((auxComplex m).J a) = cY.J (L a) := by
    intro a
    change (∑ k : Fin m, (((auxComplex m).J a) (idx.symm (k, 0)) • rep k +
      ((auxComplex m).J a) (idx.symm (k, 1)) • cY.J (rep k))) =
      cY.J (∑ k : Fin m, (a (idx.symm (k, 0)) • rep k + a (idx.symm (k, 1)) • cY.J (rep k)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : ((auxComplex m).J a) (idx.symm (k, 0)) = -a (idx.symm (k, 1)) := by
      show (if (idx (idx.symm (k, 0))).2 = 0 then
          -a (idx.symm ((idx (idx.symm (k, 0))).1, 1))
        else a (idx.symm ((idx (idx.symm (k, 0))).1, 0))) = _
      rw [idx.apply_symm_apply]
      simp
    have h1 : ((auxComplex m).J a) (idx.symm (k, 1)) = a (idx.symm (k, 0)) := by
      show (if (idx (idx.symm (k, 1))).2 = 0 then
          -a (idx.symm ((idx (idx.symm (k, 1))).1, 1))
        else a (idx.symm ((idx (idx.symm (k, 1))).1, 0))) = _
      rw [idx.apply_symm_apply]
      simp
    rw [h0, h1, map_add, map_smul, map_smul, cY.J_sq, neg_smul, smul_neg, add_comm]
  refine ⟨m, L, hL, (stabilization_surjective_iff B L).mpr fun q => ?_⟩
  let a : Aux (2 * m) := fun i =>
    let p := idx i
    if p.2 = 0 then (bC.repr q p.1).re else (bC.repr q p.1).im
  refine ⟨a, ?_⟩
  change (LinearMap.range B.toLinearMap).mkQ (L a) = q
  have hmk : (LinearMap.range B.toLinearMap).mkQ (L a) =
      ∑ k : Fin m, (bC.repr q k) • bC k := by
    change (LinearMap.range B.toLinearMap).mkQ (∑ k : Fin m,
      (a (idx.symm (k, 0)) • rep k + a (idx.symm (k, 1)) • cY.J (rep k))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ha0 : a (idx.symm (k, 0)) = (bC.repr q k).re := by simp [a]
    have ha1 : a (idx.symm (k, 1)) = (bC.repr q k).im := by simp [a]
    rw [ha0, ha1, map_add, map_smul, map_smul, hrep k]
    have hJ : (LinearMap.range B.toLinearMap).mkQ (cY.J (rep k)) = cC.J (bC k) := by
      rw [← hrep k]; rfl
    rw [hJ]
    rfl
  rw [hmk]
  exact bC.sum_repr q

/-- Averaging any bounded right inverse `Q₀` of a `ℂ`-linear surjective `augmented B L` over `J`
produces a `ℂ`-linear bounded right inverse `Q`. -/
theorem exists_complex_right_inverse [CompleteSpace W] [CompleteSpace Y]
    (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (m : ℕ) (B : W →L[ℝ] Y) (L : Aux (2 * m) →ₗ[ℝ] Y)
    (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (hL : ∀ a, L ((auxComplex m).J a) = cY.J (L a))
    (hs : Function.Surjective (stabilizedValue B L)) :
    ∃ Q : Y →L[ℝ] Aux (2 * m) × W,
      SplitBy (augmented B L) Q ∧
      ∀ y, Q (cY.J y) = ((auxComplex m).prod cW).J (Q y) := by
  obtain ⟨_, hCorr, _, _⟩ := determinantFamilyAnalysis
  obtain ⟨Q₀, hQ₀⟩ := (hCorr W Y).2.2.2.2 B hBf (2 * m) L hs
  let Jprod := ((auxComplex m).prod cW).J
  let Q : Y →L[ℝ] Aux (2 * m) × W :=
    (1 / 2 : ℝ) • (Q₀ - Jprod.toContinuousLinearMap.comp (Q₀.comp cY.J.toContinuousLinearMap))
  have hAugJ : ∀ p, augmented B L (Jprod p) = cY.J (augmented B L p) := by
    intro p
    change L ((auxComplex m).J p.1) + B (cW.J p.2) = cY.J (L p.1 + B p.2)
    rw [hL, hB, map_add]
  refine ⟨Q, fun y => ?_, fun y => ?_⟩
  · change augmented B L ((1 / 2 : ℝ) • (Q₀ y - Jprod (Q₀ (cY.J y)))) = y
    rw [map_smul, map_sub, hQ₀ y, hAugJ, hQ₀ (cY.J y), cY.J_sq, sub_neg_eq_add]
    module
  · change (1 / 2 : ℝ) • (Q₀ (cY.J y) - Jprod (Q₀ (cY.J (cY.J y)))) =
      Jprod ((1 / 2 : ℝ) • (Q₀ y - Jprod (Q₀ (cY.J y))))
    rw [cY.J_sq, map_neg, map_neg, sub_neg_eq_add, map_smul, map_sub,
      ((auxComplex m).prod cW).J_sq, sub_neg_eq_add, add_comm]

end ContinuousComplexStruct

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end
