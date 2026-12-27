import ImplicitAtlas.Impl.Full.FA.CycleProduct.Natural
import ImplicitAtlas.Impl.Full.VA.VirtualTotal.Product
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.AtlasTransport

/-!
The product of fundamental chains over finite sets of indices, taken in degree zero of the
reverse-graded obstruction complexes, and its compatibility with identifications of labels.
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### Casts of degrees -/

section Casts
variable {E E' F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Rewriting the degree of a top twisted chain. -/
def castTop {p q : ℕ} (h : p = q) : Top R E p →ₗ[R] Top R E q := by
  subst h
  exact LinearMap.id

theorem castTop_trans {p q r : ℕ} (h : p = q) (h' : q = r) (x : Top R E p) :
    castTop R h' (castTop R h x) = castTop R (h.trans h') x := by
  subst h h'
  rfl

theorem tr_castTop (α : E ≃L[ℝ] E') {p q : ℕ} (h : p = q) (x : Top R E p) :
    tr R α q (castTop R h x) = castTop R h (tr R α p x) := by
  subst h
  rfl

theorem IsTop.cast {p q : ℕ} (h : p = q) {x : Top R E p} (hx : IsTop R x) :
    IsTop R (castTop R h x) := by
  subst h
  exact hx

theorem mul_castTop (Φ : (E × F) ≃L[ℝ] G) {p q n p' q' n' : ℕ} (e₁ : p = p') (e₂ : q = q')
    (e₃ : n = n') (h : p + q = n) (h' : p' + q' = n') (hp : Module.finrank ℝ E = p)
    (hq : Module.finrank ℝ F = q) (hp' : Module.finrank ℝ E = p')
    (hq' : Module.finrank ℝ F = q') (x : Top R E p) (y : Top R F q) :
    mul R Φ p' q' n' h' hp' hq' (castTop R e₁ x) (castTop R e₂ y) =
      castTop R e₃ (mul R Φ p q n h hp hq x y) := by
  subst e₁ e₂ e₃
  rfl

theorem tr_congr (α β : E ≃L[ℝ] E') (h : ∀ e, α e = β e) (p : ℕ) (x : Top R E p) :
    tr R α p x = tr R β p x := by
  have : α = β := ContinuousLinearEquiv.ext (funext h)
  rw [this]

theorem exists_line (p : ℕ) (hp : Module.finrank ℝ E = p) :
    ∃ g : (singularPair R ({0}ᶜ : Set E)).homology p,
      Function.Bijective (fun r : R => r • g) := by
  obtain ⟨g₁, _, h, _, _⟩ :=
    exists_generators R (ContinuousLinearEquiv.refl ℝ (E × E)) p p (p + p) rfl hp hp
  exact ⟨_, h⟩

theorem cast_twist (α : E ≃L[ℝ] E') {d d' : ℕ} (h : d = d') (w : Top R E d) :
    TensorProduct.map (HA.relCast R (congrArg (singularPair R ({0}ᶜ : Set E')).X h))
        LinearMap.id
      (TensorProduct.map ((pm R α).f d).hom'
        (((HomologicalComplex.homologyMap (pm R α.symm) d).hom ∘ₗ
          (eqToIso (congrArg
            (fun k => (singularPair R ({0}ᶜ : Set E')).homology k) h)).inv.hom).dualMap) w) =
      castTop R h (tr R α d w) := by
  subst h
  have e : HA.relCast R (congrArg (singularPair R ({0}ᶜ : Set E')).X (rfl : d = d)) =
      LinearMap.id := rfl
  rw [e, TensorProduct.map_id]
  rfl

end Casts

/-! ### Degree zero of the reverse grading -/

/-- Degree zero of the reverse grading with shift `d` is chain degree `d`. -/
def topEquiv (C : ChainComplex (ModuleCat.{0} R) ℕ) (d : ℕ) :
    ((HA.regradeFunctor R (d : ℤ)).obj C).X 0 ≃ₗ[R] C.X d :=
  (eqToIso (congrArg ((HA.regradeFunctor R (d : ℤ)).obj C).X (sub_self (d : ℤ)).symm) ≪≫
    HA.regradeIso R (d : ℤ) C d).toLinearEquiv

theorem extendXIso_cast (C : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ) (n : ℕ) (a : ℤ)
    (h : (ImplicitAtlas.chainIndex m).f n = a)
    (x : (C.extend (ImplicitAtlas.chainIndex m)).X a) :
    (C.extendXIso (ImplicitAtlas.chainIndex m) h).hom x =
      (C.extendXIso (ImplicitAtlas.chainIndex m) rfl).hom
        ((eqToHom (congrArg (C.extend (ImplicitAtlas.chainIndex m)).X h.symm)).hom x) := by
  subst h
  rfl

theorem topEquiv_map {C D : ChainComplex (ModuleCat.{0} R) ℕ} (F : C ⟶ D) (d : ℕ)
    (x : ((HA.regradeFunctor R (d : ℤ)).obj C).X 0) :
    topEquiv R D d ((((HA.regradeFunctor R (d : ℤ)).map F).f 0).hom x) =
      (F.f d).hom (topEquiv R C d x) := by
  have h0 : (ImplicitAtlas.chainIndex (d : ℤ)).f d = 0 := sub_self (d : ℤ)
  have key : ((HA.regradeFunctor R (d : ℤ)).map F).f 0 ≫ (D.extendXIso _ h0).hom =
      (C.extendXIso _ h0).hom ≫ F.f d := by
    change (HomologicalComplex.extendMap F (ImplicitAtlas.chainIndex (d : ℤ))).f 0 ≫ _ = _
    rw [HomologicalComplex.extendMap_f F (ImplicitAtlas.chainIndex (d : ℤ)) h0,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e₁ : ∀ (K : ChainComplex (ModuleCat.{0} R) ℕ)
      (y : ((HA.regradeFunctor R (d : ℤ)).obj K).X 0),
      topEquiv R K d y = (K.extendXIso (ImplicitAtlas.chainIndex (d : ℤ)) h0).hom y :=
    fun K y => (extendXIso_cast R K (d : ℤ) d 0 h0 y).symm
  rw [e₁, e₁]
  exact ConcreteCategory.congr_hom key x

theorem topEquiv_eqToHom (D : ChainComplex (ModuleCat.{0} R) ℕ) {d d' : ℕ} (h : d = d')
    (y : ((HA.regradeFunctor R (d : ℤ)).obj D).X 0) :
    topEquiv R D d' (((eqToHom (congrArg
        (fun k : ℕ => (HA.regradeFunctor R (k : ℤ)).obj D) h)).f 0).hom y) =
      HA.relCast R (congrArg D.X h) (topEquiv R D d y) := by
  subst h
  rfl

theorem topEquiv_closed (C : ChainComplex (ModuleCat.{0} R) ℕ) (d : ℕ)
    (x : ((HA.regradeFunctor R (d : ℤ)).obj C).X 0) :
    (((HA.regradeFunctor R (d : ℤ)).obj C).d 0 1).hom x = 0 ↔
      ∀ j, (C.d d j).hom (topEquiv R C d x) = 0 := by
  cases d with
  | zero =>
    constructor
    · intro _ j
      have h : C.d 0 j = 0 := C.shape 0 j (fun h => by
        change j + 1 = 0 at h
        omega)
      rw [h]
      rfl
    · intro _
      have hz := HA.regrade_isZero_of_lt R ((0 : ℕ) : ℤ) 1 C (by omega)
      have h : ((HA.regradeFunctor R ((0 : ℕ) : ℤ)).obj C).d 0 1 = 0 := hz.eq_of_tgt _ _
      rw [h]
      rfl
  | succ e =>
    have h0 : (ImplicitAtlas.chainIndex ((e + 1 : ℕ) : ℤ)).f (e + 1) = 0 := by
      change ((e + 1 : ℕ) : ℤ) - ((e + 1 : ℕ) : ℤ) = 0
      omega
    have h1 : (ImplicitAtlas.chainIndex ((e + 1 : ℕ) : ℤ)).f e = 1 := by
      change ((e + 1 : ℕ) : ℤ) - (e : ℤ) = 1
      omega
    have hd : ((HA.regradeFunctor R ((e + 1 : ℕ) : ℤ)).obj C).d 0 1 =
        (C.extendXIso _ h0).hom ≫ C.d (e + 1) e ≫ (C.extendXIso _ h1).inv :=
      HomologicalComplex.extend_d_eq C (ImplicitAtlas.chainIndex ((e + 1 : ℕ) : ℤ)) h0 h1
    have ht : topEquiv R C (e + 1) x = (C.extendXIso _ h0).hom x :=
      (extendXIso_cast R C _ _ 0 h0 x).symm
    have inj : Function.Injective (C.extendXIso _ h1).inv.hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    rw [hd]
    change (C.extendXIso _ h1).inv.hom ((C.d (e + 1) e).hom ((C.extendXIso _ h0).hom x)) = 0 ↔ _
    rw [← ht]
    constructor
    · intro h j
      have h' : (C.d (e + 1) e).hom (topEquiv R C (e + 1) x) = 0 :=
        inj (h.trans (map_zero _).symm)
      by_cases hj : j = e
      · subst hj
        exact h'
      · have hz : C.d (e + 1) j = 0 := C.shape _ _ (fun hr => by
          change j + 1 = e + 1 at hr
          omega)
        rw [hz]
        rfl
    · intro h
      rw [h e, map_zero]

theorem exists_cycle (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (y : C.X n)
    (h : ∀ j, (C.d n j).hom y = 0) : ∃ c : C.cycles n, (C.iCycles n).hom c = y := by
  let k : ModuleCat.of R R ⟶ C.X n := ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight y)
  have hk : k ≫ C.d n ((ComplexShape.down ℕ).next n) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (C.d n ((ComplexShape.down ℕ).next n)).hom ((1 : R) • y) = 0
    rw [one_smul]
    exact h _
  refine ⟨(C.liftCycles k _ rfl hk).hom (1 : R), ?_⟩
  have e := ConcreteCategory.congr_hom (C.liftCycles_i k _ rfl hk) (1 : R)
  exact e.trans (one_smul R y)

/-! ### Degree zero of the obstruction complex -/

section Labels
variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (I : Finset ι)

/-- The underlying top twisted chain of a degree-zero element. -/
def topVal : (vectorMinus R L I).X 0 →ₗ[R] Top R (GA.E L I) (GA.dimE L I) :=
  fixedVal R L I (vectorPair R L I) (vectorAction R L I) (GA.dimE L I) ∘ₗ
    (topEquiv R (vectorChains R L I) (GA.dimE L I)).toLinearMap

theorem topVal_injective : Function.Injective (topVal R L I) :=
  (fixedVal_injective R L I _ _ _).comp (topEquiv R _ _).injective

/-- The action of `g` as a linear identification. -/
def rhoCLE (g : GA.Gamma L I) : GA.E L I ≃L[ℝ] GA.E L I :=
  ContinuousLinearEquiv.equivOfInverse (GA.rhoI L I g) (GA.rhoI L I g⁻¹)
    (fun v => by
      change (GA.rhoI L I g⁻¹ * GA.rhoI L I g) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl)
    (fun v => by
      change (GA.rhoI L I g * GA.rhoI L I g⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl)

theorem rhoCLE_one (v : GA.E L I) : rhoCLE L I 1 v = v := by
  change GA.rhoI L I 1 v = v
  rw [map_one]
  rfl

theorem diagonal_eq_tr (g : GA.Gamma L I) (w : Top R (GA.E L I) (GA.dimE L I)) :
    diagonal R L I (vectorPair R L I) (vectorAction R L I) (GA.dimE L I) g w =
      tr R (rhoCLE L I g) (GA.dimE L I) w := rfl

theorem topVal_invariant (x : (vectorMinus R L I).X 0) (g : GA.Gamma L I) :
    tr R (rhoCLE L I g) (GA.dimE L I) (topVal R L I x) = topVal R L I x :=
  fixedVal_invariant R L I _ _ _ (topEquiv R _ _ x) g

/-- An invariant top twisted chain as a degree-zero element. -/
def ofTop (w : Top R (GA.E L I) (GA.dimE L I))
    (hw : ∀ g, tr R (rhoCLE L I g) (GA.dimE L I) w = w) : (vectorMinus R L I).X 0 :=
  (topEquiv R (vectorChains R L I) (GA.dimE L I)).symm
    (⟨w, hw⟩ : fixedPart R L I (vectorPair R L I) (vectorAction R L I) (GA.dimE L I))

theorem topVal_ofTop (w : Top R (GA.E L I) (GA.dimE L I))
    (hw : ∀ g, tr R (rhoCLE L I g) (GA.dimE L I) w = w) : topVal R L I (ofTop R L I w hw) = w := by
  exact congrArg (fixedVal R L I (vectorPair R L I) (vectorAction R L I) (GA.dimE L I))
    ((topEquiv R (vectorChains R L I) (GA.dimE L I)).apply_symm_apply _)

/-! ### Fundamental elements -/

/-- A closed degree-zero element representing the fundamental class. -/
def IsFund (x : (vectorMinus R L I).X 0) : Prop :=
  ((vectorMinus R L I).d 0 1).hom x = 0 ∧
    ∃ c : (vectorChains R L I).cycles (GA.dimE L I),
      ((vectorChains R L I).iCycles (GA.dimE L I)).hom c =
        (vectorMinusIso R L I (GA.dimE L I)).hom.hom (HA.castX (vectorMinus R L I)
          (show (0 : ℤ) = (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) by omega) x) ∧
      IsVectorFundamental R L I (((vectorChains R L I).homologyπ (GA.dimE L I)).hom c)

theorem tensor_line {M H : Type} [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H]
    (g : H) (hg : Function.Bijective (fun r : R => r • g)) (w : M ⊗[R] Module.Dual R H) :
    w = TensorProduct.rid R M (TensorProduct.map LinearMap.id (Module.Dual.eval R H g) w) ⊗ₜ[R]
      coord R g hg := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add a b ha hb =>
    conv_lhs => rw [ha, hb]
    simp only [map_add, TensorProduct.add_tmul]
  | tmul m u =>
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      Module.Dual.eval_apply, TensorProduct.smul_tmul]
    congr 1
    apply LinearMap.ext
    intro t
    rw [LinearMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [← coord_smul R g hg t]
    rw [map_smul, smul_eq_mul, mul_comm]

theorem isFund_iff (x : (vectorMinus R L I).X 0) :
    IsFund R L I x ↔ IsTop R (topVal R L I x) := by
  obtain ⟨g, hg⟩ := exists_line R (E := GA.E L I) (GA.dimE L I) (finrank_obstruction L I)
  have ev : ∀ v : GA.ObsLine L I R,
      ((vectorEval R L I v).f (GA.dimE L I)).hom (topEquiv R _ _ x) =
        TensorProduct.rid R _ (TensorProduct.map LinearMap.id
          (Module.Dual.eval R (GA.ObsLine L I R) v) (topVal R L I x)) :=
    fun v => vectorEval_apply R L I v _ _
  constructor
  · rintro ⟨_, c, hc, hf⟩
    have hc' : ((vectorChains R L I).iCycles (GA.dimE L I)).hom c =
        topEquiv R (vectorChains R L I) (GA.dimE L I) x := hc
    let z := (HomologicalComplex.cyclesMap (vectorEval R L I g) (GA.dimE L I)).hom c
    refine ⟨z, coord R g hg, ?_, ?_⟩
    · have hz : ((vectorPair R L I).iCycles (GA.dimE L I)).hom z =
          TensorProduct.rid R _ (TensorProduct.map LinearMap.id
            (Module.Dual.eval R (GA.ObsLine L I R) g) (topVal R L I x)) := by
        rw [show z = (HomologicalComplex.cyclesMap (vectorEval R L I g) (GA.dimE L I)).hom c
          from rfl, iCycles_cyclesMap, hc']
        exact ev g
      rw [hz]
      exact tensor_line R g hg _
    · have hz : ((vectorPair R L I).homologyπ (GA.dimE L I)).hom z = g := by
        rw [show z = (HomologicalComplex.cyclesMap (vectorEval R L I g) (GA.dimE L I)).hom c
          from rfl, ← homologyMap_class]
        exact hf g
      rw [hz]
      exact coord_self R g hg
  · rintro ⟨z, φ, hx, hz⟩
    have hd : ∀ j, ((vectorChains R L I).d (GA.dimE L I) j).hom (topEquiv R _ _ x) = 0 := by
      intro j
      apply fixedVal_injective R L I (vectorPair R L I) (vectorAction R L I) j
      rw [map_zero]
      refine (fixedD R L I _ _ _ _ _).trans ?_
      change TensorProduct.map ((vectorPair R L I).d (GA.dimE L I) j).hom LinearMap.id
        (topVal R L I x) = 0
      have h0 : ((vectorPair R L I).d (GA.dimE L I) j).hom
          (((vectorPair R L I).iCycles (GA.dimE L I)).hom z) = 0 :=
        ConcreteCategory.congr_hom ((vectorPair R L I).iCycles_d (GA.dimE L I) j) z
      rw [hx, TensorProduct.map_tmul, h0, TensorProduct.zero_tmul]
    refine ⟨(topEquiv_closed R (vectorChains R L I) (GA.dimE L I) x).mpr hd, ?_⟩
    obtain ⟨c, hc⟩ := exists_cycle R (vectorChains R L I) (GA.dimE L I)
      (topEquiv R (vectorChains R L I) (GA.dimE L I) x) hd
    refine ⟨c, hc, fun v => ?_⟩
    have hcm : (HomologicalComplex.cyclesMap (vectorEval R L I v) (GA.dimE L I)).hom c =
        φ v • z := by
      apply iCycles_injective R (GA.dimE L I)
      rw [iCycles_cyclesMap, hc]
      refine (ev v).trans ?_
      rw [hx, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
        Module.Dual.eval_apply, map_smul]
      rfl
    rw [homologyMap_class, hcm, map_smul]
    have h1 : φ g * coord R g hg (((vectorPair R L I).homologyπ (GA.dimE L I)).hom z) = 1 := by
      rw [← hz]
      conv_rhs => rw [← coord_smul R g hg (((vectorPair R L I).homologyπ (GA.dimE L I)).hom z)]
      rw [map_smul, smul_eq_mul, mul_comm]
    have h2 : φ v = coord R g hg v * φ g := by
      conv_lhs => rw [← coord_smul R g hg v]
      rw [map_smul, smul_eq_mul]
    have h3 : ((vectorPair R L I).homologyπ (GA.dimE L I)).hom z =
        coord R g hg (((vectorPair R L I).homologyπ (GA.dimE L I)).hom z) • g :=
      (coord_smul R g hg _).symm
    change φ v • ((vectorPair R L I).homologyπ (GA.dimE L I)).hom z = v
    rw [h3, smul_smul, h2, mul_assoc, h1, mul_one]
    exact coord_smul R g hg v

end Labels

/-! ### The product of degree-zero elements -/

section Product
variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι)

theorem memSplit {J K U : Finset ι} (hU : U = J ∪ K) {i : ι} (h : i ∈ U) : i ∈ J ∨ i ∈ K := by
  subst hU
  exact Finset.mem_union.mp h

/-- Joining the coordinates of two disjoint sets of indices. -/
def joinEq (J K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K) :
    (GA.E L J × GA.E L K) ≃L[ℝ] GA.E L U :=
  have inL : ∀ a : J, a.val ∈ U := fun a => by
    rw [hU]
    exact Finset.mem_union_left K a.2
  have inR : ∀ a : K, a.val ∈ U := fun a => by
    rw [hU]
    exact Finset.mem_union_right J a.2
  have out : ∀ a : U, a.val ∉ J → a.val ∈ K := fun a h => (memSplit hU a.2).resolve_left h
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z a => if h : a.val ∈ J then z.1 ⟨a.val, h⟩ else z.2 ⟨a.val, out a h⟩
      map_add' := fun z z' => by
        funext a
        by_cases h : a.val ∈ J
        · simp only [dif_pos h, Prod.fst_add, Pi.add_apply]
        · simp only [dif_neg h, Prod.snd_add, Pi.add_apply]
      map_smul' := fun r z => by
        funext a
        by_cases h : a.val ∈ J
        · simp only [dif_pos h, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
        · simp only [dif_neg h, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      invFun := fun u => (fun a => u ⟨a.val, inL a⟩, fun a => u ⟨a.val, inR a⟩)
      left_inv := fun z => by
        apply Prod.ext
        · funext a
          simp only [dif_pos a.2]
        · funext a
          have h : a.val ∉ J := fun h => Finset.disjoint_left.mp hd h a.2
          simp only [dif_neg h]
      right_inv := fun u => by
        funext a
        by_cases h : a.val ∈ J
        · simp only [dif_pos h]
        · simp only [dif_neg h] }

theorem joinEq_left {J K U : Finset ι} {hU : U = J ∪ K} {hd : Disjoint J K}
    (z : GA.E L J × GA.E L K) (a : U) (h : a.val ∈ J) :
    joinEq L J K U hU hd z a = z.1 ⟨a.val, h⟩ := dif_pos h

theorem joinEq_right {J K U : Finset ι} {hU : U = J ∪ K} {hd : Disjoint J K}
    (z : GA.E L J × GA.E L K) (a : U) (h : a.val ∉ J) (h' : a.val ∈ K) :
    joinEq L J K U hU hd z a = z.2 ⟨a.val, h'⟩ := dif_neg h

theorem dim_join {J K U : Finset ι} (hU : U = J ∪ K) (hd : Disjoint J K) :
    GA.dimE L J + GA.dimE L K = GA.dimE L U := by
  unfold GA.dimE
  rw [hU, Finset.sum_union hd]

/-- The product of the underlying chains along the joined coordinates. -/
def mulTop (J K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K) :
    Top R (GA.E L J) (GA.dimE L J) →ₗ[R] Top R (GA.E L K) (GA.dimE L K) →ₗ[R]
      Top R (GA.E L U) (GA.dimE L U) :=
  mul R (joinEq L J K U hU hd) (GA.dimE L J) (GA.dimE L K) (GA.dimE L U) (dim_join L hU hd)
    (finrank_obstruction L J) (finrank_obstruction L K)

theorem mulTop_invariant (J K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K)
    (x : (vectorMinus R L J).X 0) (y : (vectorMinus R L K).X 0) (g : GA.Gamma L U) :
    tr R (rhoCLE L U g) (GA.dimE L U)
        (mulTop R L J K U hU hd (topVal R L J x) (topVal R L K y)) =
      mulTop R L J K U hU hd (topVal R L J x) (topVal R L K y) := by
  have hJ : J ⊆ U := by
    rw [hU]
    exact Finset.subset_union_left
  have hK : K ⊆ U := by
    rw [hU]
    exact Finset.subset_union_right
  have hγ : ∀ e f, rhoCLE L U g (joinEq L J K U hU hd (e, f)) =
      joinEq L J K U hU hd (rhoCLE L J (GA.gammaRes L hJ g) e,
        rhoCLE L K (GA.gammaRes L hK g) f) := by
    intro e f
    funext a
    change L.ρ a.val (g a) (joinEq L J K U hU hd (e, f) a) = _
    by_cases h : a.val ∈ J
    · rw [joinEq_left L _ a h, joinEq_left L _ a h]
      rfl
    · have h' : a.val ∈ K := (memSplit hU a.2).resolve_left h
      rw [joinEq_right L _ a h h', joinEq_right L _ a h h']
      rfl
  unfold mulTop
  rw [← mul_tr R (joinEq L J K U hU hd) (joinEq L J K U hU hd) (rhoCLE L J (GA.gammaRes L hJ g))
    (rhoCLE L K (GA.gammaRes L hK g)) (rhoCLE L U g) hγ (GA.dimE L J) (GA.dimE L K)
    (GA.dimE L U) (dim_join L hU hd) (finrank_obstruction L J) (finrank_obstruction L K)
    (finrank_obstruction L J) (finrank_obstruction L K), topVal_invariant, topVal_invariant]

/-- The product of degree-zero elements over disjoint sets of indices. -/
def mulV (J K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K)
    (x : (vectorMinus R L J).X 0) (y : (vectorMinus R L K).X 0) : (vectorMinus R L U).X 0 :=
  ofTop R L U (mulTop R L J K U hU hd (topVal R L J x) (topVal R L K y))
    (mulTop_invariant R L J K U hU hd x y)

theorem topVal_mulV (J K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K)
    (x : (vectorMinus R L J).X 0) (y : (vectorMinus R L K).X 0) :
    topVal R L U (mulV R L J K U hU hd x y) =
      mulTop R L J K U hU hd (topVal R L J x) (topVal R L K y) :=
  topVal_ofTop R L U _ _

theorem isTop_mulV (J K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K)
    {x : (vectorMinus R L J).X 0} {y : (vectorMinus R L K).X 0}
    (hx : IsTop R (topVal R L J x)) (hy : IsTop R (topVal R L K y)) :
    IsTop R (topVal R L U (mulV R L J K U hU hd x y)) := by
  rw [topVal_mulV]
  exact IsTop.mul R _ _ _ _ hx hy

theorem mulV_comm (J K U : Finset ι) (hU : U = J ∪ K) (hd : Disjoint J K) (hU' : U = K ∪ J)
    (hd' : Disjoint K J) (x : (vectorMinus R L J).X 0) (y : (vectorMinus R L K).X 0) :
    mulV R L J K U hU hd x y = mulV R L K J U hU' hd' y x := by
  apply topVal_injective R L U
  rw [topVal_mulV, topVal_mulV]
  have hΦ : ∀ e f, joinEq L K J U hU' hd' (f, e) = joinEq L J K U hU hd (e, f) := by
    intro e f
    funext a
    by_cases h : a.val ∈ J
    · have h' : a.val ∉ K := fun h' => Finset.disjoint_left.mp hd h h'
      rw [joinEq_left L _ a h, joinEq_right L _ a h' h]
    · have h' : a.val ∈ K := (memSplit hU a.2).resolve_left h
      rw [joinEq_right L _ a h h', joinEq_left L _ a h']
  exact (mul_comm_top R (joinEq L J K U hU hd) (joinEq L K J U hU' hd') hΦ _ _ _ _ _ _ _ _ _).symm

theorem mulV_assoc (J K M S T U : Finset ι) (hS : S = J ∪ K) (dS : Disjoint J K)
    (hT : T = K ∪ M) (dT : Disjoint K M) (hU : U = S ∪ M) (dU : Disjoint S M)
    (hU' : U = J ∪ T) (dU' : Disjoint J T)
    (x : (vectorMinus R L J).X 0) (y : (vectorMinus R L K).X 0) (z : (vectorMinus R L M).X 0) :
    mulV R L S M U hU dU (mulV R L J K S hS dS x y) z =
      mulV R L J T U hU' dU' x (mulV R L K M T hT dT y z) := by
  apply topVal_injective R L U
  rw [topVal_mulV, topVal_mulV, topVal_mulV, topVal_mulV]
  have hΦ : ∀ e f h, joinEq L S M U hU dU (joinEq L J K S hS dS (e, f), h) =
      joinEq L J T U hU' dU' (e, joinEq L K M T hT dT (f, h)) := by
    intro e f h
    funext a
    have ha := memSplit hU' a.2
    by_cases hJ : a.val ∈ J
    · have hS' : a.val ∈ S := by
        rw [hS]
        exact Finset.mem_union_left _ hJ
      rw [joinEq_left L _ a hS', joinEq_left L _ a hJ]
      exact joinEq_left L _ ⟨a.val, hS'⟩ hJ
    · have hT' : a.val ∈ T := ha.resolve_left hJ
      rw [joinEq_right L _ a hJ hT']
      by_cases hK : a.val ∈ K
      · have hS' : a.val ∈ S := by
          rw [hS]
          exact Finset.mem_union_right _ hK
        rw [joinEq_left L _ a hS']
        exact (joinEq_right L (e, f) ⟨a.val, hS'⟩ hJ hK).trans
          (joinEq_left L (hU := hT) (hd := dT) (f, h) ⟨a.val, hT'⟩ hK).symm
      · have hM : a.val ∈ M := (memSplit hT hT').resolve_left hK
        have hS' : a.val ∉ S := by
          rw [hS, Finset.mem_union]
          rintro (h1 | h1)
          exacts [hJ h1, hK h1]
        rw [joinEq_right L _ a hS' hM]
        exact (joinEq_right L (hU := hT) (hd := dT) (f, h) ⟨a.val, hT'⟩ hK hM).symm
  exact mul_assoc_top R _ _ _ _ hΦ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### The unit -/

theorem finrank_empty (I : Finset ι) (hI : I = ∅) : Module.finrank ℝ (GA.E L I) = 0 := by
  rw [finrank_obstruction, hI]
  rfl

theorem dim_empty (I : Finset ι) (hI : I = ∅) : 0 = GA.dimE L I := by
  rw [hI]
  rfl

/-- The unit of the product. -/
def unitV (I : Finset ι) (hI : I = ∅) : (vectorMinus R L I).X 0 :=
  ofTop R L I (castTop R (dim_empty L I hI) (unitTop R (finrank_empty L I hI))) (fun g => by
    have h : g = 1 := by
      funext a
      exact absurd a.2 (Finset.eq_empty_iff_forall_not_mem.mp hI a.val)
    rw [h]
    exact tr_refl R _ (rhoCLE_one L I) _ _)

theorem topVal_unitV (I : Finset ι) (hI : I = ∅) :
    topVal R L I (unitV R L I hI) =
      castTop R (dim_empty L I hI) (unitTop R (finrank_empty L I hI)) :=
  topVal_ofTop R L I _ _

theorem isTop_unitV (I : Finset ι) (hI : I = ∅) : IsTop R (topVal R L I (unitV R L I hI)) := by
  rw [topVal_unitV]
  exact IsTop.cast R _ (isTop_unit R _)

theorem mulV_unit (K : Finset ι) (hK : K = ∅ ∪ K) (hd : Disjoint ∅ K)
    (y : (vectorMinus R L K).X 0) :
    mulV R L ∅ K K hK hd (unitV R L ∅ rfl) y = y := by
  apply topVal_injective R L K
  rw [topVal_mulV, topVal_unitV]
  have hψ : ∀ f, joinEq L ∅ K K hK hd (0, f) = f := by
    intro f
    funext a
    exact joinEq_right L _ a (Finset.not_mem_empty _) a.2
  have h := mul_unit_left R (finrank_empty L ∅ rfl) (joinEq L ∅ K K hK hd)
    (ContinuousLinearEquiv.refl ℝ (GA.E L K)) hψ (GA.dimE L K) (finrank_obstruction L K)
    (topVal R L K y)
  rw [tr_refl R _ (fun _ => rfl)] at h
  exact h

end Product

/-! ### Identifications of labels -/

section Transport
variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {L : GA.Labels.{0,0} ι} {M : GA.Labels.{0,0} κ} {N : GA.Labels.{0,0} μ}
  {I : Finset ι} {K : Finset κ} {J : Finset μ}

/-- The induced map on degree zero. -/
abbrev vt (ψ : FinIso L I M K) (x : (vectorMinus R L I).X 0) : (vectorMinus R M K).X 0 :=
  ((vectorTransport ψ R).f 0).hom x

theorem topVal_vt (ψ : FinIso L I M K) (x : (vectorMinus R L I).X 0) :
    topVal R M K (vt R ψ x) =
      castTop R (dimE_eq ψ) (tr R (obsEq ψ) (GA.dimE L I) (topVal R L I x)) := by
  have h1 : topEquiv R (vectorChains R M K) (GA.dimE M K) (vt R ψ x) =
      HA.relCast R (congrArg (vectorChains R M K).X (dimE_eq ψ))
        (((vectorChainsTransport ψ R).f (GA.dimE L I)).hom
          (topEquiv R (vectorChains R L I) (GA.dimE L I) x)) := by
    unfold vt vectorTransport
    rw [HomologicalComplex.comp_f]
    exact (topEquiv_eqToHom R (vectorChains R M K) (dimE_eq ψ) _).trans
      (congrArg _ (topEquiv_map R (vectorChainsTransport ψ R) (GA.dimE L I) x))
  change fixedVal R M K (vectorPair R M K) (vectorAction R M K) (GA.dimE M K)
    (topEquiv R (vectorChains R M K) (GA.dimE M K) (vt R ψ x)) = _
  rw [h1]
  refine (DeformationProduct.fixedVal_relCast R M K (vectorPair R M K) (vectorAction R M K)
    (dimE_eq ψ) _).trans ?_
  exact cast_twist R (obsEq ψ) (dimE_eq ψ) (topVal R L I x)

theorem vt_congr (ψ ψ' : FinIso L I M K) (h : ∀ v, obsEq ψ v = obsEq ψ' v)
    (x : (vectorMinus R L I).X 0) : vt R ψ x = vt R ψ' x := by
  apply topVal_injective R M K
  rw [topVal_vt, topVal_vt, tr_congr R _ _ h]

/-- Composite of identifications. -/
def finComp (ψ : FinIso L I M K) (χ : FinIso M K N J) : FinIso L I N J where
  idx := ψ.idx.trans χ.idx
  gam a := (ψ.gam a).trans (χ.gam (ψ.idx a))
  obs a := (ψ.obs a).trans (χ.obs (ψ.idx a))
  obs_act a g v := by
    change N.ρ _ (χ.gam _ (ψ.gam a g)) (χ.obs _ (ψ.obs a v)) = χ.obs _ (ψ.obs a (L.ρ a.val g v))
    rw [χ.obs_act, ψ.obs_act]

theorem obsEq_finComp (ψ : FinIso L I M K) (χ : FinIso M K N J) (v : GA.E L I) :
    obsEq (finComp ψ χ) v = obsEq χ (obsEq ψ v) := by
  funext b
  obtain ⟨a, rfl⟩ := (finComp ψ χ).idx.surjective b
  rw [obsEq_apply]
  change _ = obsEq χ (obsEq ψ v) (χ.idx (ψ.idx a))
  rw [obsEq_apply, obsEq_apply]
  rfl

theorem vt_comp (ψ : FinIso L I M K) (χ : FinIso M K N J) (x : (vectorMinus R L I).X 0) :
    vt R χ (vt R ψ x) = vt R (finComp ψ χ) x := by
  apply topVal_injective R N J
  rw [topVal_vt, topVal_vt, topVal_vt, tr_castTop, tr_trans, castTop_trans]
  congr 1
  exact tr_congr R _ _ (fun v => (obsEq_finComp ψ χ v).symm) _ _

theorem isTop_vt (ψ : FinIso L I M K) {x : (vectorMinus R L I).X 0}
    (hx : IsTop R (topVal R L I x)) : IsTop R (topVal R M K (vt R ψ x)) := by
  rw [topVal_vt]
  exact IsTop.cast R _ (IsTop.tr R _ hx)

theorem vt_unitV (ψ : FinIso L I M K) (hI : I = ∅) (hK : K = ∅) :
    vt R ψ (unitV R L I hI) = unitV R M K hK := by
  apply topVal_injective R M K
  rw [topVal_vt, topVal_unitV, topVal_unitV, tr_castTop, castTop_trans,
    tr_unit R (obsEq ψ) (finrank_empty L I hI) (finrank_empty M K hK)]

/-- The image of a subset of the indices. -/
def imgSet (ψ : FinIso L I M K) (S : Finset ι) : Finset κ :=
  (Finset.univ.filter fun b : K => (ψ.idx.symm b).val ∈ S).map
    (Function.Embedding.subtype _)

theorem mem_imgSet (ψ : FinIso L I M K) (S : Finset ι) (b : κ) :
    b ∈ imgSet ψ S ↔ ∃ h : b ∈ K, (ψ.idx.symm ⟨b, h⟩).val ∈ S := by
  unfold imgSet
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.2, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨b, h⟩, hc, rfl⟩

theorem idx_mem_imgSet (ψ : FinIso L I M K) (S : Finset ι) (a : I) :
    (ψ.idx a).val ∈ imgSet ψ S ↔ a.val ∈ S := by
  rw [mem_imgSet]
  constructor
  · rintro ⟨_, h⟩
    rwa [Subtype.coe_eta, ψ.idx.symm_apply_apply] at h
  · intro h
    refine ⟨(ψ.idx a).2, ?_⟩
    rwa [Subtype.coe_eta, ψ.idx.symm_apply_apply]

theorem imgSet_subset (ψ : FinIso L I M K) (S : Finset ι) : imgSet ψ S ⊆ K :=
  fun b hb => ((mem_imgSet ψ S b).mp hb).1

/-- The restriction of an identification to a subset. -/
def finRes (ψ : FinIso L I M K) (S : Finset ι) (hS : S ⊆ I) : FinIso L S M (imgSet ψ S) where
  idx :=
    { toFun := fun a => ⟨(ψ.idx ⟨a.val, hS a.2⟩).val,
        (idx_mem_imgSet ψ S ⟨a.val, hS a.2⟩).mpr a.2⟩
      invFun := fun b => ⟨(ψ.idx.symm ⟨b.val, imgSet_subset ψ S b.2⟩).val,
        ((mem_imgSet ψ S b.val).mp b.2).2⟩
      left_inv := fun a => by
        apply Subtype.ext
        change (ψ.idx.symm ⟨(ψ.idx ⟨a.val, hS a.2⟩).val, _⟩).val = a.val
        rw [Subtype.coe_eta, ψ.idx.symm_apply_apply]
      right_inv := fun b => by
        apply Subtype.ext
        change (ψ.idx ⟨(ψ.idx.symm ⟨b.val, _⟩).val, _⟩).val = b.val
        rw [Subtype.coe_eta, ψ.idx.apply_symm_apply] }
  gam a := ψ.gam ⟨a.val, hS a.2⟩
  obs a := ψ.obs ⟨a.val, hS a.2⟩
  obs_act a := ψ.obs_act ⟨a.val, hS a.2⟩

theorem vt_mulV (ψ : FinIso L I M K) (S T : Finset ι) (hU : I = S ∪ T) (hd : Disjoint S T)
    (hS : S ⊆ I) (hT : T ⊆ I) (hU' : K = imgSet ψ S ∪ imgSet ψ T)
    (hd' : Disjoint (imgSet ψ S) (imgSet ψ T))
    (x : (vectorMinus R L S).X 0) (y : (vectorMinus R L T).X 0) :
    vt R ψ (mulV R L S T I hU hd x y) =
      mulV R M (imgSet ψ S) (imgSet ψ T) K hU' hd' (vt R (finRes ψ S hS) x)
        (vt R (finRes ψ T hT) y) := by
  apply topVal_injective R M K
  rw [topVal_vt, topVal_mulV, topVal_mulV, topVal_vt, topVal_vt]
  have hγ : ∀ e f, obsEq ψ (joinEq L S T I hU hd (e, f)) =
      joinEq M (imgSet ψ S) (imgSet ψ T) K hU' hd'
        (obsEq (finRes ψ S hS) e, obsEq (finRes ψ T hT) f) := by
    intro e f
    funext b
    obtain ⟨a, rfl⟩ := ψ.idx.surjective b
    rw [obsEq_apply]
    by_cases h : a.val ∈ S
    · rw [joinEq_left L _ a h, joinEq_left M _ _ ((idx_mem_imgSet ψ S a).mpr h)]
      exact (obsEq_apply (finRes ψ S hS) e ⟨a.val, h⟩).symm
    · have h' : a.val ∈ T := (memSplit hU a.2).resolve_left h
      rw [joinEq_right L _ a h h', joinEq_right M _ _
        (fun c => h ((idx_mem_imgSet ψ S a).mp c)) ((idx_mem_imgSet ψ T a).mpr h')]
      exact (obsEq_apply (finRes ψ T hT) f ⟨a.val, h'⟩).symm
  have hp : Module.finrank ℝ (GA.E M (imgSet ψ S)) = GA.dimE L S :=
    (finrank_obstruction M _).trans (dimE_eq (finRes ψ S hS)).symm
  have hq : Module.finrank ℝ (GA.E M (imgSet ψ T)) = GA.dimE L T :=
    (finrank_obstruction M _).trans (dimE_eq (finRes ψ T hT)).symm
  unfold mulTop
  rw [← mul_tr R (joinEq L S T I hU hd) (joinEq M (imgSet ψ S) (imgSet ψ T) K hU' hd')
    (obsEq (finRes ψ S hS)) (obsEq (finRes ψ T hT)) (obsEq ψ) hγ (GA.dimE L S) (GA.dimE L T)
    (GA.dimE L I) (dim_join L hU hd) (finrank_obstruction L S) (finrank_obstruction L T) hp hq]
  exact (mul_castTop R _ (dimE_eq (finRes ψ S hS)) (dimE_eq (finRes ψ T hT)) (dimE_eq ψ)
    (dim_join L hU hd) (dim_join M hU' hd') hp hq (finrank_obstruction M _)
    (finrank_obstruction M _) _ _).symm

end Transport

end ImplicitAtlas.Full.FA.CycleProduct
end
