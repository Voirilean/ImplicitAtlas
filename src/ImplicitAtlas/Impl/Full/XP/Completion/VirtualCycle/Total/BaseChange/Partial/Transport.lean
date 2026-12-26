import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Orient

/-! Transport of the base change comparisons through twisted invariant chains,
the reverse regrading and mapping cones. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

theorem ext_one {M : Type} [AddCommGroup M] [Module R M] {N : Type} [AddCommGroup N]
    [Module T N] (f g : T ⊗[R] M →ₗ[T] N)
    (h : ∀ m, f ((1 : T) ⊗ₜ[R] m) = g ((1 : T) ⊗ₜ[R] m)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul t m =>
    have e : t ⊗ₜ[R] m = t • ((1 : T) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-! ## The ambient tensor with the dual orientation line -/

section Ambient
variable {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)
variable {M : Type} [AddCommGroup M] [Module R M] {N : Type} [AddCommGroup N] [Module T N]

def ambEquiv (β : T ⊗[R] M ≃ₗ[T] N) :
    T ⊗[R] (M ⊗[R] Module.Dual R (GA.ObsLine L I R)) ≃ₗ[T]
      N ⊗[T] Module.Dual T (GA.ObsLine L I T) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R T M
    (Module.Dual R (GA.ObsLine L I R))).trans (TensorProduct.congr β (dualEquiv R T L I))

theorem ambEquiv_one (β : T ⊗[R] M ≃ₗ[T] N) (m : M) (φ : Module.Dual R (GA.ObsLine L I R)) :
    ambEquiv R T L I β ((1 : T) ⊗ₜ[R] (m ⊗ₜ[R] φ)) =
      β ((1 : T) ⊗ₜ[R] m) ⊗ₜ[T] dualHom R T L I φ := by
  change β ((1 : T) ⊗ₜ[R] m) ⊗ₜ[T] dualEquiv R T L I ((1 : T) ⊗ₜ[R] φ) = _
  rw [dualEquiv_one]

theorem ambEquiv_coeff (β : T ⊗[R] M ≃ₗ[T] N) (a : M →+ N)
    (ha : ∀ (r : R) m, a (r • m) = algebraMap R T r • a m)
    (hβ : ∀ m, β ((1 : T) ⊗ₜ[R] m) = a m)
    (w : M ⊗[R] Module.Dual R (GA.ObsLine L I R)) :
    ambEquiv R T L I β ((1 : T) ⊗ₜ[R] w) =
      tensorCoeff R T a ha (orient R T L I).dual (orient R T L I).dual_smul w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | tmul m φ =>
    rw [ambEquiv_one, hβ]
    rfl
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

theorem ambEquiv_map {M' : Type} [AddCommGroup M'] [Module R M'] {N' : Type} [AddCommGroup N']
    [Module T N'] (β : T ⊗[R] M ≃ₗ[T] N) (β' : T ⊗[R] M' ≃ₗ[T] N') (f : M →ₗ[R] M')
    (g : N →ₗ[T] N') (hfg : ∀ x, β' ((1 : T) ⊗ₜ[R] f x) = g (β ((1 : T) ⊗ₜ[R] x)))
    (w : M ⊗[R] Module.Dual R (GA.ObsLine L I R)) :
    ambEquiv R T L I β' ((1 : T) ⊗ₜ[R] TensorProduct.map f LinearMap.id w) =
      TensorProduct.map g LinearMap.id (ambEquiv R T L I β ((1 : T) ⊗ₜ[R] w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | tmul m φ =>
    rw [TensorProduct.map_tmul, ambEquiv_one, ambEquiv_one, TensorProduct.map_tmul, hfg]
    rfl
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

end Ambient

/-! ## Twisted invariant chains -/

section Fixed
variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (I : Finset ι)

/-- The data comparing two equivariant chain complexes over `R` and `T`. -/
structure ChainData where
  C : ChainComplex (ModuleCat.{0} R) ℕ
  ρ : GA.Gamma L I → (C ⟶ C)
  one : ρ 1 = 𝟙 C
  mul : ∀ g k, ρ (g * k) = ρ k ≫ ρ g
  D : ChainComplex (ModuleCat.{0} T) ℕ
  σ : GA.Gamma L I → (D ⟶ D)
  β : ∀ n, T ⊗[R] C.X n ≃ₗ[T] D.X n
  act : ∀ n g (x : C.X n),
    β n ((1 : T) ⊗ₜ[R] ((ρ g).f n).hom x) = ((σ g).f n).hom (β n ((1 : T) ⊗ₜ[R] x))
  diff : ∀ n k (x : C.X n),
    β k ((1 : T) ⊗ₜ[R] (C.d n k).hom x) = (D.d n k).hom (β n ((1 : T) ⊗ₜ[R] x))

variable {R T L I}
variable (hu : IsUnit (Fintype.card (GA.Gamma L I) : R))

theorem ChainData.equivariant (P : ChainData R T L I) (n : ℕ) (g : GA.Gamma L I)
    (w : P.C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R)) :
    diagonal T L I P.D P.σ n g (ambEquiv R T L I (P.β n) ((1 : T) ⊗ₜ[R] w)) =
      ambEquiv R T L I (P.β n) ((1 : T) ⊗ₜ[R] diagonal R L I P.C P.ρ n g w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | tmul x φ =>
    unfold diagonal
    rw [TensorProduct.map_tmul, ambEquiv_one, ambEquiv_one, TensorProduct.map_tmul, P.act,
      dualHom_act]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

def ChainData.diagHom (P : ChainData R T L I) (n : ℕ) :
    GA.Gamma L I →* Module.End R (P.C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R)) where
  toFun := diagonal R L I P.C P.ρ n
  map_one' := diagonal_one R L I P.C P.ρ P.one n
  map_mul' := diagonal_mul R L I P.C P.ρ P.mul n

def ChainData.linear (P : ChainData R T L I) (n : ℕ) :
    T ⊗[R] ↥(fixedPart R L I P.C P.ρ n) ≃ₗ[T] ↥(fixedPart T L I P.D P.σ n) :=
  fixedEquiv (G := GA.Gamma L I) (M := P.C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R))
    (N := P.D.X n ⊗[T] Module.Dual T (GA.ObsLine L I T)) R T (P.diagHom n) hu
    (diagonal T L I P.D P.σ n) (ambEquiv R T L I (P.β n)) (P.equivariant n)
    (fixedPart R L I P.C P.ρ n) (fun _ => Iff.rfl) (fixedPart T L I P.D P.σ n) (fun _ => Iff.rfl)

/-- Degreewise comparison of the twisted invariant chains. -/
def ChainData.iso (P : ChainData R T L I) (n : ℕ) :
    DR.extendTerm T ((fixedChains R L I P.C P.ρ).X n) ≅ (fixedChains T L I P.D P.σ).X n :=
  letI : AddCommGroup ↥(fixedPart R L I P.C P.ρ n) := Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup ↥(fixedPart T L I P.D P.σ n) := Module.addCommMonoidToAddCommGroup T
  (P.linear hu n).toModuleIso

theorem ChainData.iso_val (P : ChainData R T L I) (n : ℕ)
    (z : (fixedChains R L I P.C P.ρ).X n) :
    fixedVal T L I P.D P.σ n ((P.iso hu n).hom.hom ((1 : T) ⊗ₜ[R] z)) =
      ambEquiv R T L I (P.β n) ((1 : T) ⊗ₜ[R] fixedVal R L I P.C P.ρ n z) := rfl

theorem ChainData.iso_d (P : ChainData R T L I) (n k : ℕ) :
    DR.extendArrow T ((fixedChains R L I P.C P.ρ).d n k) ≫ (P.iso hu k).hom =
      (P.iso hu n).hom ≫ (fixedChains T L I P.D P.σ).d n k := by
  apply ModuleCat.hom_ext
  refine ext_one R T _ _ (fun z => ?_)
  apply fixedVal_injective T L I P.D P.σ k
  change ambEquiv R T L I (P.β k) ((1 : T) ⊗ₜ[R]
      TensorProduct.map (P.C.d n k).hom LinearMap.id (fixedVal R L I P.C P.ρ n z)) =
    TensorProduct.map (P.D.d n k).hom LinearMap.id
      (ambEquiv R T L I (P.β n) ((1 : T) ⊗ₜ[R] fixedVal R L I P.C P.ρ n z))
  exact ambEquiv_map R T L I _ _ _ _ (P.diff n k) _

theorem ChainData.iso_natural (P Q : ChainData R T L I) (f : P.C ⟶ Q.C)
    (hf : ∀ g, P.ρ g ≫ f = f ≫ Q.ρ g) (f' : P.D ⟶ Q.D)
    (hf' : ∀ g, P.σ g ≫ f' = f' ≫ Q.σ g)
    (hff : ∀ n (x : P.C.X n), Q.β n ((1 : T) ⊗ₜ[R] (f.f n).hom x) =
      (f'.f n).hom (P.β n ((1 : T) ⊗ₜ[R] x))) (n : ℕ) :
    DR.extendArrow T ((fixedMap R L I P.C P.ρ Q.C Q.ρ f hf).f n) ≫ (Q.iso hu n).hom =
      (P.iso hu n).hom ≫ (fixedMap T L I P.D P.σ Q.D Q.σ f' hf').f n := by
  apply ModuleCat.hom_ext
  refine ext_one R T _ _ (fun z => ?_)
  apply fixedVal_injective T L I Q.D Q.σ n
  change ambEquiv R T L I (Q.β n) ((1 : T) ⊗ₜ[R]
      TensorProduct.map (f.f n).hom LinearMap.id (fixedVal R L I P.C P.ρ n z)) =
    TensorProduct.map (f'.f n).hom LinearMap.id
      (ambEquiv R T L I (P.β n) ((1 : T) ⊗ₜ[R] fixedVal R L I P.C P.ρ n z))
  exact ambEquiv_map R T L I _ _ _ _ (hff n) _

end Fixed

/-! ## Reverse regrading -/

section Regrade
variable (m : ℤ) (C : ChainComplex (ModuleCat.{0} R) ℕ)
  (D : ChainComplex (ModuleCat.{0} T) ℕ)
  (θ : ∀ n, DR.extendTerm T (C.X n) ≅ D.X n)

theorem chainIndex_toNat {q : ℤ} (h : q ≤ m) : (chainIndex m).f (m - q).toNat = q := by
  change m - ((m - q).toNat : ℤ) = q
  omega

def regradeX (q : ℤ) :
    DR.extendTerm T (((HA.regradeFunctor R m).obj C).X q) ≅
      ((HA.regradeFunctor T m).obj D).X q :=
  if h : q ≤ m then
    (DR.extendTerms T).mapIso (C.extendXIso (chainIndex m) (chainIndex_toNat m h)) ≪≫
      θ (m - q).toNat ≪≫ (D.extendXIso (chainIndex m) (chainIndex_toNat m h)).symm
  else
    IsZero.iso ((DR.extendTerms T).map_isZero (HA.regrade_isZero_of_lt R m q C (by omega)))
      (HA.regrade_isZero_of_lt T m q D (by omega))

theorem regradeX_eq (q : ℤ) (n : ℕ) (hn : (chainIndex m).f n = q) :
    (regradeX R T m C D θ q).hom =
      DR.extendArrow T (C.extendXIso (chainIndex m) hn).hom ≫ (θ n).hom ≫
        (D.extendXIso (chainIndex m) hn).inv := by
  have h : q ≤ m := by
    rw [← hn]
    change m - (n : ℤ) ≤ m
    omega
  have e : n = (m - q).toNat := by
    rw [← hn]
    change n = (m - (m - (n : ℤ))).toNat
    omega
  subst e
  unfold regradeX
  rw [dif_pos h]
  rfl

variable (hθ : ∀ n k, DR.extendArrow T (C.d n k) ≫ (θ k).hom = (θ n).hom ≫ D.d n k)

/-- Scalar extension commutes with the reverse regrading. -/
def regradeScalar :
    DR.extendComplex T ((HA.regradeFunctor R m).obj C) ≅ (HA.regradeFunctor T m).obj D :=
  HomologicalComplex.Hom.isoOfComponents (regradeX R T m C D θ) (by
    intro i j hij
    change i + 1 = j at hij
    change (regradeX R T m C D θ i).hom ≫ ((HA.regradeFunctor T m).obj D).d i j =
      DR.extendArrow T (((HA.regradeFunctor R m).obj C).d i j) ≫ (regradeX R T m C D θ j).hom
    by_cases hj : j ≤ m
    · have hi : i ≤ m := by omega
      rw [regradeX_eq R T m C D θ i _ (chainIndex_toNat m hi),
        regradeX_eq R T m C D θ j _ (chainIndex_toNat m hj)]
      change _ ≫ (D.extend (chainIndex m)).d i j =
        DR.extendArrow T ((C.extend (chainIndex m)).d i j) ≫ _
      rw [D.extend_d_eq (chainIndex m) (chainIndex_toNat m hi) (chainIndex_toNat m hj),
        C.extend_d_eq (chainIndex m) (chainIndex_toNat m hi) (chainIndex_toNat m hj)]
      have hc : ∀ {X Y Z : ModuleCat.{0} R} (a : X ⟶ Y) (b : Y ⟶ Z),
          DR.extendArrow T (a ≫ b) = DR.extendArrow T a ≫ DR.extendArrow T b :=
        fun a b => (DR.extendTerms T).map_comp a b
      have hid : ∀ {X Y : ModuleCat.{0} R} (e : X ≅ Y),
          DR.extendArrow T e.inv ≫ DR.extendArrow T e.hom = 𝟙 _ :=
        fun e => ((DR.extendTerms T).mapIso e).inv_hom_id
      simp only [hc, Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% (hid (C.extendXIso (chainIndex m) (chainIndex_toNat m hj))),
        reassoc_of% (hθ (m - i).toNat (m - j).toNat)]
    · exact (HA.regrade_isZero_of_lt T m j D (by omega)).eq_of_tgt _ _)

theorem regradeScalar_f (q : ℤ) :
    (regradeScalar R T m C D θ hθ).hom.f q = (regradeX R T m C D θ q).hom := rfl

/-- The formula of the regraded comparison on representatives. -/
theorem regradeScalar_formula (n : ℕ) (x : C.X n) :
    (HA.regradeIso T m D n).hom.hom
        (scalarImage (regradeScalar R T m C D θ hθ).hom (m - (n : ℤ))
          ((HA.regradeIso R m C n).inv.hom x)) =
      (θ n).hom.hom ((1 : T) ⊗ₜ[R] x) := by
  unfold scalarImage
  rw [regradeScalar_f, regradeX_eq R T m C D θ (m - (n : ℤ)) n rfl]
  change (D.extendXIso (chainIndex m) rfl).hom.hom
      ((D.extendXIso (chainIndex m) (i := n) rfl).inv.hom
        ((θ n).hom.hom ((1 : T) ⊗ₜ[R] (C.extendXIso (chainIndex m) (i := n) rfl).hom.hom
          ((C.extendXIso (chainIndex m) (i := n) rfl).inv.hom x)))) =
    (θ n).hom.hom ((1 : T) ⊗ₜ[R] x)
  have h1 : (C.extendXIso (chainIndex m) (i := n) rfl).hom.hom
      ((C.extendXIso (chainIndex m) (i := n) rfl).inv.hom x) = x :=
    ConcreteCategory.congr_hom (C.extendXIso (chainIndex m) (i := n) rfl).inv_hom_id x
  rw [h1]
  exact ConcreteCategory.congr_hom (D.extendXIso (chainIndex m) (i := n) rfl).inv_hom_id _

variable {C D θ}

theorem regradeScalar_natural {C' : ChainComplex (ModuleCat.{0} R) ℕ}
    {D' : ChainComplex (ModuleCat.{0} T) ℕ} {θ' : ∀ n, DR.extendTerm T (C'.X n) ≅ D'.X n}
    (hθ' : ∀ n k, DR.extendArrow T (C'.d n k) ≫ (θ' k).hom = (θ' n).hom ≫ D'.d n k)
    (f : C ⟶ C') (g : D ⟶ D')
    (hfg : ∀ n, DR.extendArrow T (f.f n) ≫ (θ' n).hom = (θ n).hom ≫ g.f n) :
    DR.extendMap T ((HA.regradeFunctor R m).map f) ≫ (regradeScalar R T m C' D' θ' hθ').hom =
      (regradeScalar R T m C D θ hθ).hom ≫ (HA.regradeFunctor T m).map g := by
  apply HomologicalComplex.hom_ext
  intro q
  change DR.extendArrow T (((HA.regradeFunctor R m).map f).f q) ≫
      (regradeX R T m C' D' θ' q).hom =
    (regradeX R T m C D θ q).hom ≫ ((HA.regradeFunctor T m).map g).f q
  by_cases h : q ≤ m
  · rw [regradeX_eq R T m C' D' θ' q _ (chainIndex_toNat m h),
      regradeX_eq R T m C D θ q _ (chainIndex_toNat m h)]
    change DR.extendArrow T ((HomologicalComplex.extendMap f (chainIndex m)).f q) ≫ _ =
      _ ≫ (HomologicalComplex.extendMap g (chainIndex m)).f q
    rw [HomologicalComplex.extendMap_f f (chainIndex m) (chainIndex_toNat m h),
      HomologicalComplex.extendMap_f g (chainIndex m) (chainIndex_toNat m h)]
    have hc : ∀ {X Y Z : ModuleCat.{0} R} (a : X ⟶ Y) (b : Y ⟶ Z),
        DR.extendArrow T (a ≫ b) = DR.extendArrow T a ≫ DR.extendArrow T b :=
      fun a b => (DR.extendTerms T).map_comp a b
    have hid : ∀ {X Y : ModuleCat.{0} R} (e : X ≅ Y),
        DR.extendArrow T e.inv ≫ DR.extendArrow T e.hom = 𝟙 _ :=
      fun e => ((DR.extendTerms T).mapIso e).inv_hom_id
    simp only [hc, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hid (C'.extendXIso (chainIndex m) (chainIndex_toNat m h))),
      reassoc_of% (hfg (m - q).toNat)]
  · exact (HA.regrade_isZero_of_lt T m q D' (by omega)).eq_of_tgt _ _

end Regrade

/-! ## Mapping cones -/

section Cone
variable {F G : HA.ComplexOf R} {F' G' : HA.ComplexOf T} (u : F ⟶ G) (u' : F' ⟶ G')
  (a : DR.extendComplex T F ≅ F') (b : DR.extendComplex T G ≅ G')

def compLinear {F : HA.ComplexOf R} {F' : HA.ComplexOf T} (a : DR.extendComplex T F ≅ F')
    (q : ℤ) : T ⊗[R] F.X q ≃ₗ[T] F'.X q :=
  ((HomologicalComplex.eval (ModuleCat.{0} T) (ComplexShape.up ℤ) q).mapIso a).toLinearEquiv

def prodBC (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    T ⊗[R] (A × B) ≃ₗ[T] ((T ⊗[R] A) × (T ⊗[R] B)) :=
  LinearEquiv.ofLinear
    (LinearMap.prod ((LinearMap.fst R A B).baseChange T) ((LinearMap.snd R A B).baseChange T))
    (LinearMap.coprod ((LinearMap.inl R A B).baseChange T) ((LinearMap.inr R A B).baseChange T))
    (by
      refine LinearMap.prod_ext (ext_one R T _ _ (fun x => ?_)) (ext_one R T _ _ (fun y => ?_))
      · simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply,
          LinearMap.prod_apply, Pi.prod, map_zero, add_zero, LinearMap.baseChange_tmul,
          LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.tmul_zero, LinearMap.id_apply]
      · simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coprod_apply,
          LinearMap.prod_apply, Pi.prod, map_zero, zero_add, LinearMap.baseChange_tmul,
          LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.tmul_zero, LinearMap.id_apply])
    (by
      refine ext_one R T _ _ (fun p => ?_)
      obtain ⟨x, y⟩ := p
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Pi.prod,
        LinearMap.baseChange_tmul, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, LinearMap.id_apply]
      rw [← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add])

theorem prodBC_one (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (x : A) (y : B) : prodBC R T A B ((1 : T) ⊗ₜ[R] (x, y)) =
      ((1 : T) ⊗ₜ[R] x, (1 : T) ⊗ₜ[R] y) := rfl

def coneX (q : ℤ) :
    T ⊗[R] (F.X (q+1) × G.X q) ≃ₗ[T] (F'.X (q+1) × G'.X q) :=
  (prodBC R T (F.X (q+1)) (G.X q)).trans
    (LinearEquiv.prod (compLinear R T a (q+1)) (compLinear R T b q))

theorem coneX_one (q : ℤ) (x : F.X (q+1)) (y : G.X q) :
    coneX R T a b q ((1 : T) ⊗ₜ[R] (x, y)) =
      (compLinear R T a (q+1) ((1 : T) ⊗ₜ[R] x), compLinear R T b q ((1 : T) ⊗ₜ[R] y)) :=
  rfl

theorem compLinear_d {F : HA.ComplexOf R} {F' : HA.ComplexOf T}
    (a : DR.extendComplex T F ≅ F') (i j : ℤ) (x : F.X i) :
    compLinear R T a j ((1 : T) ⊗ₜ[R] (F.d i j).hom x) =
      (F'.d i j).hom (compLinear R T a i ((1 : T) ⊗ₜ[R] x)) :=
  (ConcreteCategory.congr_hom (a.hom.comm i j) ((1 : T) ⊗ₜ[R] x)).symm

variable (h : DR.extendMap T u ≫ b.hom = a.hom ≫ u')

include h in
theorem compLinear_u (q : ℤ) (x : F.X q) :
    compLinear R T b q ((1 : T) ⊗ₜ[R] (u.f q).hom x) =
      (u'.f q).hom (compLinear R T a q ((1 : T) ⊗ₜ[R] x)) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h q) ((1 : T) ⊗ₜ[R] x)

/-- Scalar extension commutes with mapping cones. -/
def coneScalar : DR.extendComplex T (HA.cone u) ≅ HA.cone u' :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (coneX R T a b q).toModuleIso) (by
    intro i j hij
    change i + 1 = j at hij
    subst hij
    apply ModuleCat.hom_ext
    refine ext_one R T _ _ (fun p => ?_)
    obtain ⟨x, y⟩ := p
    change (HA.cone u').d i (i+1) (coneX R T a b i ((1 : T) ⊗ₜ[R] (x, y))) =
      coneX R T a b (i+1) ((1 : T) ⊗ₜ[R] (HA.cone u).d i (i+1) (x, y))
    rw [HA.cone_d, HA.cone_d, coneX_one]
    refine (HA.coneD_apply u' i _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun w => coneX R T a b (i+1) ((1 : T) ⊗ₜ[R] w))
      (HA.coneD_apply u i x y)).symm
    refine Eq.trans ?_ (coneX_one R T a b (i+1) _ _).symm
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [HA.shiftSign_one, HA.shiftSign_one, neg_one_smul, neg_one_smul,
        TensorProduct.tmul_neg, map_neg, compLinear_d]
    · dsimp only
      rw [TensorProduct.tmul_add, map_add, compLinear_u R T u u' a b h, compLinear_d])

theorem coneScalar_one (q : ℤ) (x : F.X (q+1)) (y : G.X q) :
    scalarImage (coneScalar R T u u' a b h).hom q
        (((x, y) : F.X (q+1) × G.X q) : (HA.cone u).X q) =
      (((scalarImage a.hom (q+1) x, scalarImage b.hom q y) :
        F'.X (q+1) × G'.X q) : (HA.cone u').X q) :=
  coneX_one R T a b q x y

end Cone

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
end
