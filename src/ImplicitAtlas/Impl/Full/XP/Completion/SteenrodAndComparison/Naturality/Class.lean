import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.DR.DerivedHom.Evaluation
import ImplicitAtlas.Impl.Full.DR.ProjectiveModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass

/-! # Naturality and additivity of the virtual class (Pardon, Lemmas 5.2.3–5.2.4)

The representative `y = s_* ∘ μ` is read through `τ` on cycles of `vectorMinus`.  Since the
twisted chains of the obstruction space are projective and acyclic below the top degree, `τ`
extends to all of `vectorMinus⁰`, and the comparisons become identities of chain homotopies. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ## Extending the trace from cycles to all cochains of degree zero -/

/-- Relative singular chains are projective. -/
theorem pair_projective {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Module.Projective R ((HA.singularPair R A).X n) := by
  classical
  let proj : (C(HA.stdSimplex n, X) →₀ R) →ₗ[R] (HA.singularPair R A).X n :=
    ((HA.singularPairProj R A).f n).hom
  let v : C(HA.stdSimplex n, X) → (C(HA.stdSimplex n, X) →₀ R) := fun σ =>
    if ∀ u, σ u ∈ A then 0 else Finsupp.single σ 1
  let p := Finsupp.linearCombination R v
  have hsurj : Function.Surjective proj := HA.singularPairProj_surjective R A n
  have hker : ∀ c, proj c = 0 → p c = 0 := by
    intro c hc
    have hr : c ∈ LinearMap.range ((HA.subspaceChain R A).f n).hom :=
      (SetLike.ext_iff.mp (HA.singularPairProj_ker_eq_range R A n) c).mp hc
    obtain ⟨z, rfl⟩ := hr
    have key : p ∘ₗ (show (C(HA.stdSimplex n, ↥A) →₀ R) →ₗ[R] (C(HA.stdSimplex n, X) →₀ R) from
        ((HA.subspaceChain R A).f n).hom) = 0 := by
      refine Finsupp.lhom_ext fun ρ s => ?_
      show p (((HA.subspaceChain R A).f n).hom (Finsupp.single ρ s)) = 0
      have e1 : ((HA.subspaceChain R A).f n).hom (Finsupp.single ρ s) =
          Finsupp.single ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)).comp ρ) s :=
        HA.subspaceChain_apply_single R A n ρ s
      rw [e1]
      simp only [p, v, Finsupp.linearCombination_single]
      rw [if_pos, smul_zero]
      exact fun u => (ρ u).2
    exact LinearMap.congr_fun key z
  have hproj : ∀ c, proj (p c) = proj c := by
    intro c
    have key : proj ∘ₗ p = proj := by
      refine Finsupp.lhom_ext fun σ s => ?_
      show proj (p (Finsupp.single σ s)) = proj (Finsupp.single σ s)
      simp only [p, v, Finsupp.linearCombination_single]
      split_ifs with hσ
      · rw [smul_zero, map_zero]
        exact (HA.singularPairProj_single_of_mem R A n σ hσ s).symm
      · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact LinearMap.congr_fun key c
  let E := LinearMap.quotKerEquivOfSurjective proj hsurj
  let s : (HA.singularPair R A).X n →ₗ[R] (C(HA.stdSimplex n, X) →₀ R) :=
    (Submodule.liftQ (LinearMap.ker proj) p (fun c hc => hker c hc)) ∘ₗ E.symm.toLinearMap
  have hs : proj ∘ₗ s = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, rfl⟩ := hsurj x
    have hE : E.symm (proj c) = Submodule.Quotient.mk c := by
      apply E.injective
      rw [E.apply_symm_apply]
      rfl
    show proj (Submodule.liftQ (LinearMap.ker proj) p (fun c hc => hker c hc)
      (E.symm (proj c))) = proj c
    rw [hE, Submodule.liftQ_apply]
    exact hproj c
  exact Module.Projective.of_split s proj hs

/-- A projective chain complex which is exact below degree `d` retracts onto its `d`-cycles. -/
theorem cycle_retraction (K : ChainComplex (ModuleCat.{0} R) ℕ)
    (hproj : ∀ n, Module.Projective R (K.X n)) (d : ℕ)
    (hvan : ∀ n < d, Subsingleton (K.homology n)) :
    ∃ u : K.X (d-1) →ₗ[R] K.X d, ∀ z : K.X d,
      (K.d d (d-1)).hom (z - u ((K.d d (d-1)).hom z)) = 0 := by
  induction d with
  | zero =>
    refine ⟨0, fun z => ?_⟩
    rw [K.shape 0 (0-1) (by simp [ComplexShape.down_Rel])]
    rfl
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (fun m hm => hvan m (Nat.lt_succ_of_lt hm))
    let Z : Submodule R (K.X n) := LinearMap.ker (K.d n (n-1)).hom
    let r : K.X n →ₗ[R] Z :=
      LinearMap.codRestrict Z (LinearMap.id - u ∘ₗ (K.d n (n-1)).hom) (fun z => hu z)
    have hr : ∀ z : Z, r z.1 = z := by
      intro z
      apply Subtype.ext
      change z.1 - u ((K.d n (n-1)).hom z.1) = z.1
      rw [show (K.d n (n-1)).hom z.1 = 0 from z.2, map_zero, sub_zero]
    haveI := hproj n
    haveI : Module.Projective R Z :=
      Module.Projective.of_split Z.subtype r (LinearMap.ext fun z => hr z)
    have hd : ∀ x : K.X (n+1), (K.d (n+1) n).hom x ∈ Z := by
      intro x
      exact ConcreteCategory.congr_hom (K.d_comp_d (n+1) n (n-1)) x
    let D : K.X (n+1) →ₗ[R] Z := LinearMap.codRestrict Z (K.d (n+1) n).hom hd
    have hD : Function.Surjective D := by
      intro z
      have hnext : (ComplexShape.down ℕ).next n = n - 1 := by
        cases n with
        | zero => simp
        | succ k => simp
      have hz : (K.d n ((ComplexShape.down ℕ).next n)).hom z.1 = 0 := by
        rw [hnext]
        exact z.2
      obtain ⟨c, hc⟩ := VectorClassImpl.exists_cycle R K n z.1 hz
      haveI := hvan n (Nat.lt_succ_self n)
      obtain ⟨b, hb⟩ := VectorClassImpl.exists_bound R K n c (Subsingleton.elim _ _)
      refine ⟨b, Subtype.ext ?_⟩
      change (K.d (n+1) n).hom b = z.1
      rw [hb, hc]
    obtain ⟨t, ht⟩ := Module.projective_lifting_property D LinearMap.id hD
    refine ⟨t ∘ₗ r, fun z => ?_⟩
    change (K.d (n+1) n).hom (z - t (r ((K.d (n+1) n).hom z))) = 0
    have h1 : r ((K.d (n+1) n).hom z) = D z := hr (D z)
    have h2 : (K.d (n+1) n).hom (t (D z)) = (K.d (n+1) n).hom z :=
      congrArg Subtype.val (LinearMap.congr_fun ht (D z))
    rw [h1, map_sub, h2, sub_self]

/-- `τ ∘ π` on the zero cycles of `vectorMinus` extends to all cochains of degree zero. -/
theorem trace_extension {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι)
    (hu : GA.UnitsAt L R) (τ : (VA.vectorMinus R L Finset.univ).homology 0 →ₗ[R] R) :
    ∃ e : (VA.vectorMinus R L Finset.univ).X 0 →ₗ[R] R,
      ∀ c : (VA.vectorMinus R L Finset.univ).cycles 0,
        e (((VA.vectorMinus R L Finset.univ).iCycles 0).hom c) =
          τ (((VA.vectorMinus R L Finset.univ).homologyπ 0).hom c) := by
  classical
  let I : Finset ι := Finset.univ
  let C := VA.vectorPair R L I
  let ρ := VA.vectorAction R L I
  let K := VA.vectorChains R L I
  let V := VA.vectorMinus R L I
  let d := GA.dimE L I
  have hfin : Module.finrank ℝ (GA.E L I) = d := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort I (fun a => L.dim a)
  have hvan : ∀ n < d, Subsingleton (C.homology n) := fun n hn =>
    VectorClassImpl.local_vanish R d hfin n (Nat.ne_of_lt hn)
  obtain ⟨u, hr⟩ := cycle_retraction C (fun n => pair_projective _ n) d hvan
  have hcard := VectorClassImpl.card_unit R L I hu
  let c : R := ((hcard.unit⁻¹ : Rˣ) : R)
  have hc : c * (Fintype.card (GA.Gamma L I) : R) = 1 := hcard.val_inv_mul
  have hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g := VA.vectorAction_mul R L I
  let rr : C.X d →ₗ[R] C.X d := LinearMap.id - u ∘ₗ (C.d d (d-1)).hom
  let T := TensorProduct.map rr (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R)))
  let P : K.X d →ₗ[R] K.X d :=
    { toFun := fun z =>
        (⟨VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d z)),
          VectorClassImpl.avg_mem R L I C ρ c hm d _⟩ : VA.fixedPart R L I C ρ d)
      map_add' := fun x y => by
        apply Subtype.ext
        change VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d (x+y))) =
          VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d x)) +
            VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d y))
        simp only [VectorClassImpl.avg, map_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun a x => by
        apply Subtype.ext
        change VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d (a • x))) =
          a • VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d x))
        simp only [VectorClassImpl.avg, map_smul, ← Finset.smul_sum]
        rw [smul_comm] }
  have hPd : ∀ z : K.X d, (K.d d (d-1)).hom (P z) = 0 := by
    intro z
    apply VA.fixedVal_injective R L I C ρ (d-1)
    rw [map_zero]
    refine (VA.fixedD R L I C ρ d (d-1) (P z)).trans ?_
    change VA.Twisted.onLeft R (GA.ObsLine L I R) (C.d d (d-1))
      (VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d z))) = 0
    rw [VectorClassImpl.d_avg]
    have h0 : VA.Twisted.onLeft R (GA.ObsLine L I R) (C.d d (d-1))
        (T (VA.fixedVal R L I C ρ d z)) = 0 := by
      have hcomp : (TensorProduct.map (C.d d (d-1)).hom
          (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R)))) ∘ₗ T = 0 := by
        have hz : (C.d d (d-1)).hom ∘ₗ rr = 0 := LinearMap.ext hr
        rw [← TensorProduct.map_comp, hz, LinearMap.id_comp]
        exact TensorProduct.ext' fun a b => by
          rw [TensorProduct.map_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul,
            LinearMap.zero_apply]
      exact LinearMap.congr_fun hcomp _
    rw [h0]
    unfold VectorClassImpl.avg
    rw [Finset.sum_eq_zero (fun g _ => map_zero _), smul_zero]
  have hPz : ∀ z : K.X d, (K.d d (d-1)).hom z = 0 → P z = z := by
    intro z hz
    apply VA.fixedVal_injective R L I C ρ d
    change VectorClassImpl.avg R L I C ρ c d (T (VA.fixedVal R L I C ρ d z)) =
      VA.fixedVal R L I C ρ d z
    have h1 : (TensorProduct.map (C.d d (d-1)).hom
        (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R))))
        (VA.fixedVal R L I C ρ d z) = 0 := by
      have h := VA.fixedD R L I C ρ d (d-1) z
      change VA.fixedVal R L I C ρ (d-1) ((K.d d (d-1)).hom z) = _ at h
      rw [hz, map_zero] at h
      exact h.symm
    have hT : ∀ w : C.X d ⊗[R] Module.Dual R (GA.ObsLine L I R),
        T w + TensorProduct.map u (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R)))
          (TensorProduct.map (C.d d (d-1)).hom
            (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R))) w) = w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero]
      | tmul a b =>
        have e : rr a + u ((C.d d (d-1)).hom a) = a := sub_add_cancel _ _
        simp only [T, TensorProduct.map_tmul, LinearMap.id_apply]
        rw [← TensorProduct.add_tmul, e]
      | add x y hx hy =>
        simp only [map_add]
        conv_rhs => rw [← hx, ← hy]
        abel
    have h2 : T (VA.fixedVal R L I C ρ d z) = VA.fixedVal R L I C ρ d z := by
      have h := hT (VA.fixedVal R L I C ρ d z)
      rwa [h1, map_zero, add_zero] at h
    rw [h2]
    exact VectorClassImpl.avg_of_invariant R L I C ρ c hc d _
      (VA.fixedVal_invariant R L I C ρ d z)
  have h0 : (chainIndex (d : ℤ)).f d = 0 := by
    change (d : ℤ) - (d : ℤ) = 0
    omega
  let E : V.X 0 ≅ K.X d := K.extendXIso (chainIndex (d : ℤ)) h0
  let ρV : V.X 0 →ₗ[R] V.X 0 := E.inv.hom ∘ₗ P ∘ₗ E.hom.hom
  have hEinv : ∀ y : K.X d, E.hom (E.inv y) = y := fun y =>
    ConcreteCategory.congr_hom E.inv_hom_id y
  have hEhom : ∀ x : V.X 0, E.inv (E.hom x) = x := fun x =>
    ConcreteCategory.congr_hom E.hom_inv_id x
  have hdV : ∀ x : V.X 0, (V.d 0 1).hom x = 0 ↔ (K.d d (d-1)).hom (E.hom x) = 0 := by
    intro x
    by_cases hd0 : d = 0
    · have h1 : (K.d d (d-1)) = 0 := K.shape _ _ (by
        rw [ComplexShape.down_Rel]; omega)
      have h2 : V.d 0 1 = 0 :=
        (VA.vectorMinus_zero R L I 1 (show (d : ℤ) - 1 < 0 by omega)).eq_of_tgt _ _
      rw [h1, h2]
      exact iff_of_true rfl rfl
    · have h1 : (chainIndex (d : ℤ)).f (d-1) = 1 := by
        change (d : ℤ) - ((d-1 : ℕ) : ℤ) = 1
        omega
      have h2 : V.d 0 1 = E.hom ≫ K.d d (d-1) ≫ (K.extendXIso (chainIndex (d : ℤ)) h1).inv :=
        K.extend_d_eq (chainIndex (d : ℤ)) h0 h1
      rw [h2]
      change (K.extendXIso (chainIndex (d : ℤ)) h1).inv ((K.d d (d-1)) (E.hom x)) = 0 ↔ _
      constructor
      · intro h
        have h' := congrArg (K.extendXIso (chainIndex (d : ℤ)) h1).hom h
        rw [map_zero] at h'
        exact (ConcreteCategory.congr_hom
          (K.extendXIso (chainIndex (d : ℤ)) h1).inv_hom_id _).symm.trans h'
      · intro h
        change (K.extendXIso (chainIndex (d : ℤ)) h1).inv ((K.d d (d-1)).hom (E.hom x)) = 0
        rw [h, map_zero]
  have hρd : ∀ x : V.X 0, (V.d 0 1).hom (ρV x) = 0 := by
    intro x
    rw [hdV]
    change (K.d d (d-1)).hom (E.hom (E.inv (P (E.hom x)))) = 0
    rw [hEinv]
    exact hPd _
  have hρz : ∀ x : V.X 0, (V.d 0 1).hom x = 0 → ρV x = x := by
    intro x hx
    change E.inv (P (E.hom x)) = x
    rw [hPz _ ((hdV x).mp hx), hEhom]
  have hnext : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have hk : ModuleCat.ofHom ρV ≫ V.d 0 1 = 0 :=
    ModuleCat.hom_ext (LinearMap.ext hρd)
  let l := V.liftCycles (ModuleCat.ofHom ρV) 1 hnext hk
  refine ⟨τ ∘ₗ (V.homologyπ 0).hom ∘ₗ l.hom, fun z => ?_⟩
  have hl : l.hom ((V.iCycles 0).hom z) = z := by
    have hmono : Function.Injective (V.iCycles 0).hom :=
      (ModuleCat.mono_iff_injective (V.iCycles 0)).mp inferInstance
    apply hmono
    have h1 := ConcreteCategory.congr_hom
      (V.liftCycles_i (ModuleCat.ofHom ρV) 1 hnext hk) ((V.iCycles 0).hom z)
    refine h1.trans ?_
    exact hρz _ (ConcreteCategory.congr_hom (V.iCycles_d 0 1) z)
  change τ ((V.homologyπ 0).hom (l.hom ((V.iCycles 0).hom z))) = τ ((V.homologyπ 0).hom z)
  rw [hl]

/-! ## Homotopies -/

theorem null_apply {K L : DR.Cochains R} {f : K ⟶ L} {k : ∀ i j : ℤ, K.X i →ₗ[R] L.X j}
    (hk : ∀ (i : ℤ) (x : K.X i),
      f.f i x = L.d (i-1) i (k i (i-1) x) + k (i+1) i (K.d i (i+1) x))
    (j i l : ℤ) (h1 : j+1 = i) (h2 : i+1 = l) (x : K.X i) :
    f.f i x = L.d j i (k i j x) + k l i (K.d i l x) := by
  subst h2
  obtain rfl : j = i - 1 := by omega
  exact hk i x

theorem translate_homotopic {K L : DR.Cochains R} {f g : K ⟶ L} (d : ℤ) (h : DR.Homotopic f g) :
    DR.Homotopic (VA.Offset.translateMap d f) (VA.Offset.translateMap d g) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨fun i j => k (d+i) (d+j), fun i x => ?_⟩
  exact null_apply hk (d+(i-1)) (d+i) (d+(i+1)) (by omega) (by omega) x

theorem homotopic_add {K L : DR.Cochains R} {f f' g g' : K ⟶ L} (h : DR.Homotopic f f')
    (h' : DR.Homotopic g g') : DR.Homotopic (f + g) (f' + g') := by
  change DR.nullChain (f + g - (f' + g'))
  rw [add_sub_add_comm]
  exact DR.nullChain_add h h'

theorem degreeRead_bijective (M : ModuleCat.{0} R) (d : ℤ) :
    Function.Bijective (DR.degreeRead M d) := by
  have h1 : Function.Bijective (DR.HomProduct.move (DR.coefficientZero M)
      (show d + -d = 0 by omega)) :=
    ConcreteCategory.bijective_of_isIso (eqToHom (congrArg (DR.coefficientZero M).X
      (show d + -d = 0 by omega)))
  have h2 : Function.Bijective (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 M).hom.hom :=
    ConcreteCategory.bijective_of_isIso (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 M).hom
  exact h2.comp h1

/-- Chain maps to a module placed in one degree are homotopic if their forms differ by a
coboundary. -/
theorem homotopic_of_read {P : DR.Cochains R} {M : ModuleCat.{0} R} {d : ℤ}
    {f g : P ⟶ DR.placed M d} (v : P.X (d+1) →ₗ[R] M)
    (hv : ∀ x, DR.readForm f x - DR.readForm g x = v (P.d d (d+1) x)) : DR.Homotopic f g := by
  let E := LinearEquiv.ofBijective (DR.degreeRead M d) (degreeRead_bijective M d)
  let H : ∀ i j : ℤ, P.X i →ₗ[R] (DR.placed M d).X j := fun i j =>
    if h : i = d+1 ∧ j = d then
      DR.HomProduct.move (DR.placed M d) h.2.symm ∘ₗ E.symm.toLinearMap ∘ₗ v ∘ₗ
        DR.HomProduct.move P h.1
    else 0
  have hH : H (d+1) d = E.symm.toLinearMap ∘ₗ v := by
    refine LinearMap.ext fun y => ?_
    simp only [H, and_self, dif_pos]
    rfl
  refine ⟨H, fun i x => ?_⟩
  have h0 : ∀ y, (DR.placed M d).d (i-1) i y = 0 := fun y => by
    rw [DR.placed_d _ _ _ _ (sub_add_cancel i 1)]
    rfl
  rw [h0, zero_add]
  by_cases hid : i = d
  · subst hid
    rw [hH]
    apply E.injective
    change E (f.f i x - g.f i x) = E (E.symm (v (P.d i (i+1) x)))
    rw [E.apply_symm_apply, map_sub]
    exact hv x
  · have hz : IsZero ((DR.placed M d).X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M (i + -d) (by omega)
    have h0 : ∀ y : (DR.placed M d).X i, y = 0 := fun y =>
      ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) y
    exact (h0 _).trans (h0 _).symm

theorem XIso_naturality {K L : DR.Cochains R} (a : K ⟶ L) {p q : ℤ} (h : p = q) (z : K.X p) :
    a.f q ((K.XIsoOfEq h).hom z) = (L.XIsoOfEq h).hom (a.f p z) := by
  subst h
  rfl

theorem XIso_d (K : DR.Cochains R) {p q r : ℤ} (h : p = q) (z : K.X p) :
    K.d q r ((K.XIsoOfEq h).hom z) = K.d p r z := by
  subst h
  rfl

/-- A boundary of degree zero is killed by an extension of `τ ∘ π`. -/
theorem extension_boundary (V : DR.Cochains R) (τ : V.homology 0 →ₗ[R] R) (e : V.X 0 →ₗ[R] R)
    (he : ∀ c : V.cycles 0, e ((V.iCycles 0).hom c) = τ ((V.homologyπ 0).hom c))
    (y : V.X (-1)) : e ((V.d (-1) 0).hom y) = 0 := by
  have h1 : (V.iCycles 0).hom ((V.toCycles (-1) 0).hom y) = (V.d (-1) 0).hom y :=
    ConcreteCategory.congr_hom (V.toCycles_i (-1) 0) y
  have h2 : (V.homologyπ 0).hom ((V.toCycles (-1) 0).hom y) = 0 :=
    ConcreteCategory.congr_hom (V.toCycles_comp_homologyπ (-1) 0) y
  rw [← h1, he, h2, map_zero]

/-! ## Naturality and additivity -/

section Functoriality
variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι'] {d : ℤ}
  {A : GA.Atlas X ι d} {A' : GA.Atlas X' ι' d}
  {h : GA.UnitsAt A.lab R} {h' : GA.UnitsAt A'.lab R}
  {O : GA.OrientationSystem X R} {O' : GA.OrientationSystem X' R}
  [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
  {I : VirtualInput A R h O} {I' : VirtualInput A' R h' O'}

/-- The form of a representative, transported along a comparison of the obstruction cochains. -/
theorem read_push (W' : VirtualResolution I')
    (e : (VA.vectorMinus R A.lab Finset.univ).X 0 →ₗ[R] R)
    (he : ∀ c : (VA.vectorMinus R A.lab Finset.univ).cycles 0,
      e (((VA.vectorMinus R A.lab Finset.univ).iCycles 0).hom c) =
        I.τ (((VA.vectorMinus R A.lab Finset.univ).homologyπ 0).hom c))
    (m : VA.vectorMinus R A'.lab Finset.univ ⟶ VA.vectorMinus R A.lab Finset.univ)
    (hτ : ∀ x, I.τ (HomologicalComplex.homologyMap m 0 x) = I'.τ x) :
    ∃ g' : VA.Offset.translate d (DR.relativeFiber W'.res) ⟶ VA.vectorMinus R A'.lab Finset.univ,
      DR.Homotopic g' (VA.Offset.translateMap d W'.μ ≫ VA.virtualPush A' R h') ∧
      ∀ z : (DR.relativeFiber W'.res).X d,
        DR.readForm W'.y z = e (m.f 0 (g'.f 0
          (((DR.relativeFiber W'.res).XIsoOfEq (add_zero d).symm).hom z))) := by
  obtain ⟨g', hg', hread⟩ := W'.reads
  refine ⟨g', hg', fun z => ?_⟩
  obtain ⟨c, hc, hy⟩ := hread z
  rw [hy, ← hc, ← hτ]
  have e1 : m.f 0 (((VA.vectorMinus R A'.lab Finset.univ).iCycles 0).hom c) =
      ((VA.vectorMinus R A.lab Finset.univ).iCycles 0).hom
        ((HomologicalComplex.cyclesMap m 0).hom c) :=
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i m 0) c).symm
  have e2 : (HomologicalComplex.homologyMap m 0).hom
        (((VA.vectorMinus R A'.lab Finset.univ).homologyπ 0).hom c) =
      ((VA.vectorMinus R A.lab Finset.univ).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap m 0).hom c) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m 0) c
  rw [e1, he]
  exact congrArg I.τ e2

theorem class_naturality (W : VirtualResolution I) (W' : VirtualResolution I') :
    ClassNaturalityStatement W W' := by
  intro r m a hpush hτ hμ
  rw [DR.KHom.mk_eq_mk]
  obtain ⟨e, he⟩ := trace_extension A.lab h I.τ
  obtain ⟨g, hg, hread⟩ := W.reads
  obtain ⟨g', hg', hread'⟩ := read_push W' e he m hτ
  have key : DR.Homotopic (g' ≫ m) (VA.Offset.translateMap d a ≫ g) := by
    have k1 : DR.Homotopic (g' ≫ m)
        (VA.Offset.translateMap d W'.μ ≫ VA.virtualPush A' R h' ≫ m) := by
      rw [← Category.assoc]
      exact hg'.comp (DR.homotopic_refl m)
    have k2 : DR.Homotopic (VA.Offset.translateMap d W'.μ ≫ VA.virtualPush A' R h' ≫ m)
        (VA.Offset.translateMap d (W'.μ ≫ r) ≫ VA.virtualPush A R h) := by
      have := (DR.homotopic_refl (VA.Offset.translateMap d W'.μ)).comp (DR.homotopic_symm hpush)
      rwa [← Category.assoc (VA.Offset.translateMap d W'.μ) (VA.Offset.translateMap d r)] at this
    have k3 : DR.Homotopic (VA.Offset.translateMap d (W'.μ ≫ r) ≫ VA.virtualPush A R h)
        (VA.Offset.translateMap d (a ≫ W.μ) ≫ VA.virtualPush A R h) :=
      (translate_homotopic d (DR.homotopic_symm hμ)).comp (DR.homotopic_refl _)
    have k4 : DR.Homotopic (VA.Offset.translateMap d (a ≫ W.μ) ≫ VA.virtualPush A R h)
        (VA.Offset.translateMap d a ≫ g) := by
      have := (DR.homotopic_refl (VA.Offset.translateMap d a)).comp (DR.homotopic_symm hg)
      rwa [← Category.assoc (VA.Offset.translateMap d a) (VA.Offset.translateMap d W.μ)] at this
    exact DR.homotopic_trans k1 (DR.homotopic_trans k2 (DR.homotopic_trans k3 k4))
  obtain ⟨k, hk⟩ := key
  let v : (DR.relativeFiber W'.res).X (d+1) →ₗ[R] R := e ∘ₗ k 1 0
  refine homotopic_of_read v fun z => ?_
  let w : (DR.relativeFiber W'.res).X (d+0) :=
    ((DR.relativeFiber W'.res).XIsoOfEq (add_zero d).symm).hom z
  have h2 : DR.readForm (a ≫ W.y) z = e (g.f 0 ((VA.Offset.translateMap d a).f 0 w)) := by
    obtain ⟨c, hc, hy⟩ := hread (a.f d z)
    change DR.readForm W.y (a.f d z) = _
    rw [hy, ← he, hc]
    exact congrArg (fun t => e (g.f 0 t)) (XIso_naturality a (add_zero d).symm z).symm
  rw [hread' z, h2, ← map_sub]
  have h3 := null_apply hk (-1) 0 1 (by norm_num) (by norm_num) w
  change m.f 0 (g'.f 0 w) - g.f 0 ((VA.Offset.translateMap d a).f 0 w) =
    (VA.vectorMinus R A.lab Finset.univ).d (-1) 0 (k 0 (-1) w) +
      k 1 0 ((DR.relativeFiber W'.res).d (d+0) (d+1) w) at h3
  rw [h3, map_add, extension_boundary _ I.τ e he, zero_add]
  exact congrArg (fun t => e (k 1 0 t)) (XIso_d _ (add_zero d).symm z)

variable {X'' : Type} [TopologicalSpace X''] [CompactSpace X''] [T2Space X'']
  {ι'' : Type} [DecidableEq ι''] [Fintype ι''] {A'' : GA.Atlas X'' ι'' d}
  {h'' : GA.UnitsAt A''.lab R} {O'' : GA.OrientationSystem X'' R}
  [CompactSpace ↥A''.boundary] {I'' : VirtualInput A'' R h'' O''}

theorem class_additivity (W : VirtualResolution I) (W' : VirtualResolution I')
    (W'' : VirtualResolution I'') : ClassAdditivityStatement W W' W'' := by
  intro r' r'' m' m'' a' a'' hpush hτ' hτ'' hμ' hμ''
  rw [DR.KHom.mk_eq_mk]
  obtain ⟨e, he⟩ := trace_extension A.lab h I.τ
  obtain ⟨g, hg, hread⟩ := W.reads
  obtain ⟨g', hg', hread'⟩ := read_push W' e he m' hτ'
  obtain ⟨g'', hg'', hread''⟩ := read_push W'' e he m'' hτ''
  have piece : ∀ {P' : DR.Cochains R} {V' : DR.Cochains R}
      (a : DR.relativeFiber W.res ⟶ P')
      (μ' : P' ⟶ V') (r : (VA.virtualRel A R h).obj (VA.fullSupport X) ⟶ V')
      (s : VA.Offset.translate d V' ⟶ VA.vectorMinus R A.lab Finset.univ)
      (g₁ : VA.Offset.translate d P' ⟶ VA.vectorMinus R A.lab Finset.univ),
      DR.Homotopic (a ≫ μ') (W.μ ≫ r) →
      DR.Homotopic g₁ (VA.Offset.translateMap d μ' ≫ s) →
      DR.Homotopic (VA.Offset.translateMap d W.μ ≫ VA.Offset.translateMap d r ≫ s)
        (VA.Offset.translateMap d a ≫ g₁) := by
    intro P' V' a μ' r s g₁ hμ h₁
    have k3 : DR.Homotopic (VA.Offset.translateMap d (W.μ ≫ r) ≫ s)
        (VA.Offset.translateMap d (a ≫ μ') ≫ s) :=
      (translate_homotopic d (DR.homotopic_symm hμ)).comp (DR.homotopic_refl _)
    have k4 := (DR.homotopic_refl (VA.Offset.translateMap d a)).comp (DR.homotopic_symm h₁)
    rw [← Category.assoc (VA.Offset.translateMap d a) (VA.Offset.translateMap d μ')] at k4
    have k5 := DR.homotopic_trans k3 k4
    rwa [show VA.Offset.translateMap d (W.μ ≫ r) ≫ s =
      VA.Offset.translateMap d W.μ ≫ VA.Offset.translateMap d r ≫ s from
        Category.assoc (VA.Offset.translateMap d W.μ) (VA.Offset.translateMap d r) s] at k5
  have key : DR.Homotopic g
      (VA.Offset.translateMap d a' ≫ g' ≫ m' + VA.Offset.translateMap d a'' ≫ g'' ≫ m'') := by
    have k1 : DR.Homotopic g (VA.Offset.translateMap d W.μ ≫
        (VA.Offset.translateMap d r' ≫ VA.virtualPush A' R h' ≫ m' +
          VA.Offset.translateMap d r'' ≫ VA.virtualPush A'' R h'' ≫ m'')) :=
      DR.homotopic_trans hg ((DR.homotopic_refl _).comp hpush)
    rw [Preadditive.comp_add] at k1
    have p1 := piece a' W'.μ r' (VA.virtualPush A' R h' ≫ m') (g' ≫ m') hμ'
      (by
        rw [← Category.assoc]
        exact hg'.comp (DR.homotopic_refl m'))
    have p2 := piece a'' W''.μ r'' (VA.virtualPush A'' R h'' ≫ m'') (g'' ≫ m'') hμ''
      (by
        rw [← Category.assoc]
        exact hg''.comp (DR.homotopic_refl m''))
    exact DR.homotopic_trans k1 (homotopic_add p1 p2)
  obtain ⟨k, hk⟩ := key
  let v : (DR.relativeFiber W.res).X (d+1) →ₗ[R] R := e ∘ₗ k 1 0
  refine homotopic_of_read v fun z => ?_
  let w : (DR.relativeFiber W.res).X (d+0) :=
    ((DR.relativeFiber W.res).XIsoOfEq (add_zero d).symm).hom z
  have h1 : DR.readForm W.y z = e (g.f 0 w) := by
    obtain ⟨c, hc, hy⟩ := hread z
    rw [hy, ← he, hc]
  have h2 : DR.readForm (a' ≫ W'.y + a'' ≫ W''.y) z =
      e (m'.f 0 (g'.f 0 ((VA.Offset.translateMap d a').f 0 w))) +
        e (m''.f 0 (g''.f 0 ((VA.Offset.translateMap d a'').f 0 w))) := by
    have hsum : DR.readForm (a' ≫ W'.y + a'' ≫ W''.y) z =
        DR.readForm W'.y (a'.f d z) + DR.readForm W''.y (a''.f d z) := by
      change DR.degreeRead _ d (W'.y.f d (a'.f d z) + W''.y.f d (a''.f d z)) = _
      rw [map_add]
      rfl
    rw [hsum, hread' (a'.f d z), hread'' (a''.f d z)]
    exact congrArg₂ (· + ·)
      (congrArg (fun t => e (m'.f 0 (g'.f 0 t))) (XIso_naturality a' (add_zero d).symm z).symm)
      (congrArg (fun t => e (m''.f 0 (g''.f 0 t))) (XIso_naturality a'' (add_zero d).symm z).symm)
  rw [h1, h2]
  have h3 := null_apply hk (-1) 0 1 (by norm_num) (by norm_num) w
  change g.f 0 w - (m'.f 0 (g'.f 0 ((VA.Offset.translateMap d a').f 0 w)) +
      m''.f 0 (g''.f 0 ((VA.Offset.translateMap d a'').f 0 w))) =
    (VA.vectorMinus R A.lab Finset.univ).d (-1) 0 (k 0 (-1) w) +
      k 1 0 ((DR.relativeFiber W.res).d (d+0) (d+1) w) at h3
  rw [← map_add, ← map_sub, h3, map_add, extension_boundary _ I.τ e he, zero_add]
  exact congrArg (fun t => e (k 1 0 t)) (XIso_d _ (add_zero d).symm z)

end Functoriality

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality
end
