import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Push
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg.Flag
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.Step

/-!
Core algebraic helpers, `betaRel`/`betaRelAt`/`betaTop` extraction, and `localPush` for `StepAlg`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.HA.PureGluingProof
  (exists_cycle d_iCycles_apply homologyπ_eq_zero_iff map_homologyπ iCycles_map)
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg

theorem eqToHom_f_cancel {R : Type} [CommRing R]
    {C D : HomologicalComplex (ModuleCat.{0} R) (ComplexShape.up ℤ)}
    (h1 : C = D) (h2 : D = C) (q : ℤ) (x : D.X q) :
    ((eqToHom h1).f q).hom (((eqToHom h2).f q).hom x) = x := by
  subst h1; rfl

theorem linComp_apply {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] P) (g : M →ₗ[R] N) (x : M) : (f.comp g) x = f (g x) := rfl

theorem hom_comm_apply {R : Type} [CommRing R]
    {C D : CochainComplex (ModuleCat.{0} R) ℤ} (φ : C ⟶ D) (a b : ℤ) (x : C.X a) :
    (φ.f b).hom ((C.d a b).hom x) = (D.d a b).hom ((φ.f a).hom x) :=
  (ConcreteCategory.congr_hom (φ.comm a b) x).symm

theorem d_d_apply {R : Type} [CommRing R]
    {C : CochainComplex (ModuleCat.{0} R) ℤ} (i j k : ℤ) (x : C.X i) :
    (C.d j k).hom ((C.d i j).hom x) = 0 := by
  change ((C.d i j ≫ C.d j k).hom) x = (0 : C.X i ⟶ C.X k).hom x
  rw [C.d_comp_d]

theorem add_d_closed {R : Type} [CommRing R]
    {C : CochainComplex (ModuleCat.{0} R) ℤ} (w : C.cycles 0) (y : C.X (-1)) :
    (C.d 0 (0 + 1)).hom ((C.iCycles 0).hom w + (C.d (-1) 0).hom y) = 0 := by
  rw [map_add, d_iCycles_apply, d_d_apply, add_zero]

theorem homologyπ_add_d {R : Type} [CommRing R]
    {C : CochainComplex (ModuleCat.{0} R) ℤ} (w w' : C.cycles 0) (y : C.X (-1))
    (h : (C.iCycles 0).hom w' = (C.iCycles 0).hom w + (C.d (-1) 0).hom y) :
    (C.homologyπ 0).hom w = (C.homologyπ 0).hom w' := by
  apply eq_of_sub_eq_zero
  rw [← map_sub, homologyπ_eq_zero_iff (C := C) 0 (w - w')]
  refine ⟨-y, ?_⟩
  rw [map_neg, map_sub, h, sub_add_cancel_left]; rfl

theorem sum_smul_sub {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type*} (s : Finset ι) (a : R) (f g : ι → M) (h : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∑ i ∈ s, a • (f i - g i) = 0 := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, h, sub_self, smul_zero]

theorem eq_zero_of_add_smul_sum_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ι : Type*} (s : Finset ι) (a : M) (c : R) (f : ι → M)
    (h : a + c • ∑ i ∈ s, f i = 0) (hf : ∀ i ∈ s, f i = 0) : a = 0 := by
  rw [Finset.sum_eq_zero hf, smul_zero, add_zero] at h
  exact h

theorem comp_eqToHom_d {R : Type} [CommRing R]
    {C D : CochainComplex (ModuleCat.{0} R) ℤ} (h : C = D)
    {a b a' b' : ℤ} (ha : a = a') (hb : b = b') (x : C.X a) :
    ((D.XIsoOfEq hb).hom.hom.comp ((eqToHom h).f b).hom) ((C.d a b).hom x) =
      (D.d a' b').hom ((D.XIsoOfEq ha).hom.hom (((eqToHom h).f a).hom x)) := by
  subst h; subst ha; subst hb; rfl

theorem comp_eqToHom_shiftCx_d {R : Type} [CommRing R]
    {C D : CochainComplex (ModuleCat.{0} R) ℤ} {k : ℤ} (h : C = shiftCx k D)
    {a b a' b' : ℤ} (ha : a - k = a') (hb : b - k = b') (x : C.X a) :
    ((D.XIsoOfEq hb).hom.hom.comp ((eqToHom h).f b).hom) ((C.d a b).hom x) =
      (D.d a' b').hom ((D.XIsoOfEq ha).hom.hom (((eqToHom h).f a).hom x)) := by
  subst h; subst ha; subst hb; rfl

theorem cone_d_neg_fst {R : Type} [CommRing R]
    {A B : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ B) (b : A.X 0) :
    (((HA.cone f).d (-1) 0).hom (-b, 0)).1 = (A.d 0 (0 + 1)).hom b := by
  change (HA.coneD f (-1) (-b, 0)).1 = _
  rw [HA.coneD_apply, HA.shiftSign_one, neg_one_smul, map_neg, neg_neg]
  rfl

theorem cone_fst_add {R : Type} [CommRing R]
    {A B : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ B) (x y : (HA.cone f).X 0) :
    (x + y).1 = x.1 + y.1 := rfl

theorem solve_cons_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : ℕ) (a b c : M) (h : ((-1 : R) ^ (m + 1)) • a + b - c = 0) :
    a = ((-1 : R) ^ m) • (b - c) := by
  have h1 : ((-1 : R) ^ (m + 1)) • a = -(b - c) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_sub_assoc] at h)
  have h2 := congrArg (fun z => ((-1 : R) ^ (m + 1)) • z) h1
  dsimp only at h2
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    smul_neg, ← neg_smul, pow_succ, mul_neg_one, neg_neg] at h2
  exact h2

theorem lin_map_add_symm {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x y : M) : f x + f y = f (x + y) := (f.map_add x y).symm

theorem add_eq_neg_of_add_eq_neg {M : Type*} [AddCommGroup M] {a b c : M}
    (h : a + b = -c) : c + a = -b := by
  have h1 : a + b + c = 0 := by rw [h, neg_add_cancel]
  have h2 : c + a + b = 0 := by abel_nf at h1 ⊢; exact h1
  exact eq_neg_of_add_eq_zero_left h2

theorem lin_map_neg_sum {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι : Type*} (s : Finset ι) (f : M →ₗ[R] N) (g : ι → M) :
    f (- ∑ i ∈ s, g i) = (-1 : R) • ∑ i ∈ s, f (g i) := by
  rw [map_neg, map_sum, neg_one_smul]

theorem comp_map_smul_sub_sum {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (f : N →ₗ[R] P) (g : M →ₗ[R] N) (a : R) (u : ι₁ → M) (v : ι₂ → M) :
    f (g (a • (∑ i ∈ s₁, u i - ∑ j ∈ s₂, v j))) =
      a • (∑ i ∈ s₁, f (g (u i)) - ∑ j ∈ s₂, f (g (v j))) := by
  rw [map_smul, map_smul, map_sub, map_sub, map_sum, map_sum, map_sum, map_sum]

theorem lin_map_smul_sum {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι : Type*} (s : Finset ι) (f : M →ₗ[R] N) (a : R) (g : ι → M) :
    f (a • ∑ i ∈ s, g i) = a • ∑ i ∈ s, f (g i) := by
  rw [map_smul, map_sum]

theorem add_res_eq_zero {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) {x y : N} {u v : M}
    (hx : x = f u) (hy : y = f v) (huv : v + u = 0) : x + y = 0 := by
  rw [hx, hy, ← map_add, add_comm, huv, map_zero]

theorem cone_d_zero_of_closed {R : Type} [CommRing R]
    {A B : CochainComplex (ModuleCat.{0} R) ℤ} (f : A ⟶ B)
    (a : A.X (0 + 1)) (b : B.X 0)
    (ha : (A.d (0 + 1) (0 + 1 + 1)).hom a = 0)
    (hab : (f.f (0 + 1)).hom a + (B.d 0 (0 + 1)).hom b = 0) :
    ((HA.cone f).d 0 (0 + 1)).hom ((a, b) : (HA.cone f).X 0) = 0 := by
  rw [HA.cone_d]
  change HA.coneD f 0 (a, b) = (0, 0)
  rw [HA.coneD_apply, HA.shiftSign_one, neg_one_smul, ha, neg_zero, hab]

theorem sum_congr_univ {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι]
    {f g : ι → M} (h : ∀ i, f i = g i) : ∑ i : ι, f i = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ => h i

theorem sum_double_bij {M : Type*} [AddCommMonoid M]
    {α₁ : Type*} [Fintype α₁] {β₁ : α₁ → Type*} [∀ a, Fintype (β₁ a)]
    {α₂ : Type*} [Fintype α₂] {β₂ : α₂ → Type*} [∀ a, Fintype (β₂ a)]
    (f : (a : α₁) → β₁ a → M) (g : (a : α₂) → β₂ a → M)
    (e : Sigma β₁ ≃ Sigma β₂)
    (hfg : ∀ x : Sigma β₁, f x.1 x.2 = g (e x).1 (e x).2) :
    (∑ a : α₁, ∑ b : β₁ a, f a b) = ∑ a : α₂, ∑ b : β₂ a, g a b := by
  have h1 : (∑ a : α₁, ∑ b : β₁ a, f a b) = ∑ x : Sigma β₁, f x.1 x.2 := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma']
  have h2 : (∑ a : α₂, ∑ b : β₂ a, g a b) = ∑ y : Sigma β₂, g y.1 y.2 := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma']
  rw [h1, h2]
  exact Fintype.sum_equiv e (fun x => f x.1 x.2) (fun y => g y.1 y.2) hfg

theorem lin_map_add_smul_sum_eq_zero {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι : Type*} (s : Finset ι) (f : M →ₗ[R] N) (a : M) (c : R) (g : ι → M)
    (h : a + c • ∑ i ∈ s, g i = 0) (hf : ∀ i ∈ s, f (g i) = 0) :
    f a = 0 := by
  have h1 : f (a + c • ∑ i ∈ s, g i) = 0 := by rw [h, map_zero]
  rw [map_add, map_smul, map_sum, Finset.sum_eq_zero (fun i hi => hf i hi),
    smul_zero, add_zero] at h1
  exact h1

/-! ## Extracting `relV` and `bdV` components of `β` -/
section BetaComponents

variable (c : GeomContext) (t : FlowTriple c.P)

/-- The `σ`-component of `β` in `virtualRel (closedA ...)` (when `σ` is not a top pair). -/
def betaRel {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (hnot : ¬ ((σ 0).codim = 0 ∧ (σ (Fin.last m)).codim = 0))
    (q : ℤ) (hq : (0 : ℤ) + (m : ℤ) - ((σ 0).codim : ℤ) = q)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    ((virtualRel (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last m)))) c.R
      (c.data.units t (σ (Fin.last m)))).obj (fullSupport _)).X q :=
  ((relV c.data t (σ.monotone (Fin.zero_le (Fin.last m)))).XIsoOfEq hq).hom.hom
    (((eqToHom (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last m))) hnot)).f
        (0 + (m : ℤ))).hom
      (component (bdDiag (c.coh t)) 0 m σ β))

/-- Transported version of `betaRel` whose upper stratum is an explicit `u = σ (Fin.last m)`. -/
def betaRelAt {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (u : c.F.X.Strata t) (hu : σ (Fin.last m) = u)
    (hnot : ¬ ((σ 0).codim = 0 ∧ (σ (Fin.last m)).codim = 0))
    (q : ℤ) (hq : (0 : ℤ) + (m : ℤ) - ((σ 0).codim : ℤ) = q)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    ((virtualRel (closedA c.data t (hu ▸ σ.monotone (Fin.zero_le (Fin.last m)))) c.R
      (c.data.units t u)).obj (fullSupport _)).X q :=
  ((eqToHom (by subst hu; rfl :
      (virtualRel (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last m)))) c.R
        (c.data.units t (σ (Fin.last m)))).obj (fullSupport _) =
      (virtualRel (closedA c.data t (hu ▸ σ.monotone (Fin.zero_le (Fin.last m)))) c.R
        (c.data.units t u)).obj (fullSupport _))).f q).hom
    (betaRel c t σ hnot q hq β)

@[simp] theorem betaRelAt_rfl {m : ℕ} (σ : BarFlag (c.F.X.Strata t) m)
    (hnot : ¬ ((σ 0).codim = 0 ∧ (σ (Fin.last m)).codim = 0))
    (q : ℤ) (hq : (0 : ℤ) + (m : ℤ) - ((σ 0).codim : ℤ) = q)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    betaRelAt c t σ (σ (Fin.last m)) rfl hnot q hq β = betaRel c t σ hnot q hq β := by
  unfold betaRelAt
  simp

/-- The `σ`-component of `β` in `virtualBd (closedA ...)` (when `m = 0` and `(σ 0).codim = 0`). -/
def betaTop (σ : BarFlag (c.F.X.Strata t) 0) (htop : (σ 0).codim = 0)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    ((virtualBd (closedA c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))) c.R
      (c.data.units t (σ (Fin.last 0)))).obj (fullSupport _)).X 0 :=
  ((bdV c.data t (σ.monotone (Fin.zero_le (Fin.last 0)))).XIsoOfEq (by simp)).hom.hom
    (((eqToHom (bdTerm_top c.data t (σ.monotone (Fin.zero_le (Fin.last 0))) ⟨htop, htop⟩)).f
        (0 + ((0 : ℕ) : ℤ))).hom
      (component (bdDiag (c.coh t)) 0 0 σ β))

theorem betaRel_eq_cornerComponent {p : ℕ} (hp : 1 ≤ p) (τ : BarFlag (c.F.X.Strata t) p)
    (hc : (τ 0).codim = p) (β : flagSum (bdDiag (c.coh t)) 0) :
    betaRel c t τ (fun H => by have := H.1; omega) 0 (by omega) β =
      cornerComponent c t p hp τ hc β := rfl

end BetaComponents

/-! ## Local push helper for the tower `W_0, ..., W_p` -/

section Tower

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
  {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
  (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
  (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))

/-- Local restriction of `betaRelAt` on `consFlag s (tailFlag τ k _) hlt` pushed to `s_k`. -/
def localPush (β : flagSum (bdDiag (c.coh t)) 0) (k : ℕ) (hk : k ≤ p)
    (s : c.F.X.Strata t) (hlt : s < tailFlag τ k (by omega) 0)
    (hxs : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s) :
    ((virtualBd (closedA c.data t (tailFlag_le_last τ k (by omega))) c.R
      (c.data.units t (τ (Fin.last (p + 1))))).obj
      (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
        (x.val.property.trans (tailFlag_zero_le τ k (by omega)))))).X (0 + 1) :=
  pushBdy (c.subB.atlas t (τ (Fin.last (p + 1)))) (c.data.valid t (τ (Fin.last (p + 1)))) c.R
    (t := ⟨s, hlt.le.trans (tailFlag_le_last τ k (by omega))⟩)
    (s := ⟨tailFlag τ k (by omega) 0, tailFlag_le_last τ k (by omega)⟩) hlt
    (pointK (closedPt c t (hlt.le.trans (tailFlag_le_last τ k (by omega))) x.val.val hxs))
    (pointK (closedPt c t (tailFlag_le_last τ k (by omega)) x.val.val
      (x.val.property.trans (tailFlag_zero_le τ k (by omega)))))
    (pointK_compat _ _ _ rfl)
    ((s.codim : ℤ) - (tailFlag τ k (by omega) 0).codim)
    (codim_dim t hlt.le (tailFlag_le_last τ k (by omega)))
    (c.data.units t (τ (Fin.last (p + 1))))
    (1 - ((s.codim : ℤ) - (tailFlag τ k (by omega) 0).codim)) (0 + 1) (by omega)
    ((((virtualRel (closedA c.data t (hlt.le.trans (tailFlag_le_last τ k (by omega)))) c.R
        (c.data.units t (τ (Fin.last (p + 1))))).res (fullSupport _)
        (pointK (closedPt c t (hlt.le.trans (tailFlag_le_last τ k (by omega))) x.val.val hxs))
        (Set.subset_univ _)).f (1 - ((s.codim : ℤ) - (tailFlag τ k (by omega) 0).codim))).hom
      (betaRelAt c t (consFlag s (tailFlag τ k (by omega)) hlt) (τ (Fin.last (p + 1)))
        (by rw [consFlag_last, tailFlag_last])
        (fun H => by
          have hst := FModule.Strata.codim_strictAnti hlt
          have h0 := H.1
          simp only [consFlag_zero] at h0
          omega)
        (1 - ((s.codim : ℤ) - (tailFlag τ k (by omega) 0).codim))
        (by
          have hkc := tailFlag_codim c t h τ hτ hc k (by omega)
          simp only [consFlag_zero]
          omega) β))

end Tower

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepAlg
