import Mathlib
import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison
import ImplicitAtlas.Impl.Full.MC.RationalCoefficients.Proof

/-! Pardon, proof of Theorem 10.7.1 and (10.7.5): the algebraic part of the comparison between
the Morse complex and singular homology. -/

open CategoryTheory AlgebraicTopology
open scoped Classical TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Computation

open ImplicitAtlas.Full ImplicitAtlas.Full.MC ImplicitAtlas.Full.MC.Comparison
open ImplicitAtlas.Impl.Full.MC.RationalCoefficients

/-! ### Lifting homology maps out of finite free complexes -/

/-- An additive map is `ℤ`-linear for any `ℤ`-module structures. -/
def toZ {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := map_add f
  map_smul' a x := (congrArg f (int_smul_eq_zsmul _ a x)).trans
    ((map_zsmul f a x).trans (int_smul_eq_zsmul _ a _).symm)

section
attribute [local instance 2000] ModuleCat.isModule Submodule.module

theorem free_of_injective {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (f : M →ₗ[ℤ] N) (hf : Function.Injective f) : Module.Free ℤ M ∧ Module.Finite ℤ M := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ N) (LinearMap.range f)
  have c := b.map (LinearEquiv.ofInjective f hf).symm
  exact ⟨Module.Free.of_basis c, Module.Finite.of_basis c⟩

section Lift

variable (C D : ChainComplex (ModuleCat.{0} ℤ) ℕ)
  [∀ n, Module.Free ℤ (C.X n)] [∀ n, Module.Finite ℤ (C.X n)]

theorem cycles_ff (n : ℕ) : Module.Free ℤ (C.cycles n) ∧ Module.Finite ℤ (C.cycles n) :=
  free_of_injective (C.iCycles n).hom (iC_injective C n)

instance cycles_free (n : ℕ) : Module.Free ℤ (C.cycles n) := (cycles_ff C n).1
instance cycles_finite (n : ℕ) : Module.Finite ℤ (C.cycles n) := (cycles_ff C n).2

abbrev bdry (n : ℕ) := LinearMap.range (C.toCycles (n+1) n).hom

instance bdry_free (n : ℕ) : Module.Free ℤ (bdry C n) :=
  (free_of_injective (bdry C n).subtype (Submodule.injective_subtype _)).1

/-- A section of `d` onto the boundaries. -/
theorem exists_section (n : ℕ) : ∃ s : bdry C n →ₗ[ℤ] C.X (n+1),
    ∀ b, C.toCycles (n+1) n (s b) = b.val := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (C.toCycles (n+1) n).hom.rangeRestrict LinearMap.id
    (C.toCycles (n+1) n).hom.surjective_rangeRestrict
  exact ⟨s, fun b => congrArg Subtype.val (LinearMap.congr_fun hs b)⟩

def sec (n : ℕ) : bdry C n →ₗ[ℤ] C.X (n+1) := (exists_section C n).choose
theorem sec_spec (n : ℕ) (b : bdry C n) : C.toCycles (n+1) n (sec C n b) = b.val :=
  (exists_section C n).choose_spec b

def res (n : ℕ) : C.X (n+1) →ₗ[ℤ] bdry C n := (C.toCycles (n+1) n).hom.rangeRestrict

omit [∀ n, Module.Free ℤ (C.X n)] [∀ n, Module.Finite ℤ (C.X n)] in
theorem d_eq (n : ℕ) (x : C.X (n+1)) :
    C.d (n+1) n x = C.iCycles n (C.toCycles (n+1) n x) := (iC_toCycles C n x).symm

/-- Retraction of the chains onto the cycles. -/
theorem exists_proj (n : ℕ) : ∃ p : C.X n →+ C.cycles n,
    ∀ z : C.cycles n, p (C.iCycles n z) = z := by
  obtain ⟨g, hg⟩ : ∃ g : C.X n →ₗ[ℤ] C.X n, (∀ x, g x ∈ LinearMap.range (C.iCycles n).hom) ∧
      ∀ z : C.cycles n, g (C.iCycles n z) = C.iCycles n z := by
    cases n with
    | zero =>
      refine ⟨LinearMap.id, fun x => ?_, fun _ => rfl⟩
      have h0 : C.d 0 ((ComplexShape.down ℕ).next 0) = 0 := by
        apply C.shape
        simp
      exact exists_cycle C 0 x (by rw [h0]; rfl)
    | succ m =>
      refine ⟨LinearMap.id - (sec C m).comp (res C m), fun x => ?_, fun z => ?_⟩
      · refine exists_cycle C (m+1) _ ?_
        rw [ChainComplex.next_nat_succ]
        change C.d (m+1) m (x - sec C m (res C m x)) = 0
        rw [map_sub, d_eq, d_eq, sec_spec]
        exact sub_self _
      · have h0 : res C m (C.iCycles (m+1) z) = 0 := by
          apply Subtype.ext
          apply iC_injective C m
          change C.iCycles m (C.toCycles (m+1) m (C.iCycles (m+1) z)) = C.iCycles m 0
          rw [map_zero, ← d_eq]
          have := d_iC C (m+1) z
          rwa [ChainComplex.next_nat_succ] at this
        change C.iCycles (m+1) z - sec C m (res C m (C.iCycles (m+1) z)) = _
        rw [h0, map_zero, sub_zero]
  refine ⟨((LinearEquiv.ofInjective (C.iCycles n).hom (iC_injective C n)).symm.toLinearMap.comp
    (g.codRestrict _ hg.1)).toAddMonoidHom, fun z => ?_⟩
  apply iC_injective C n
  have h := (LinearEquiv.ofInjective (C.iCycles n).hom (iC_injective C n)).apply_symm_apply
    (g.codRestrict _ hg.1 (C.iCycles n z))
  exact (congrArg Subtype.val h).trans (hg.2 z)

def proj (n : ℕ) : C.X n →+ C.cycles n := (exists_proj C n).choose
theorem proj_iC (n : ℕ) (z : C.cycles n) : proj C n (C.iCycles n z) = z :=
  (exists_proj C n).choose_spec z

variable (α : ∀ n, C.homology n →+ D.homology n)

theorem exists_psi (n : ℕ) : ∃ ψ : C.cycles n →ₗ[ℤ] D.cycles n,
    ∀ z, D.homologyπ n (ψ z) = α n (C.homologyπ n z) := by
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (D.homologyπ n).hom
    ((toZ (α n)).comp (C.homologyπ n).hom) (pi_surjective D n)
  exact ⟨ψ, fun z => LinearMap.congr_fun hψ z⟩

def psi (n : ℕ) : C.cycles n →ₗ[ℤ] D.cycles n := (exists_psi C D α n).choose
theorem psi_spec (n : ℕ) (z : C.cycles n) :
    D.homologyπ n (psi C D α n z) = α n (C.homologyπ n z) :=
  (exists_psi C D α n).choose_spec z

theorem exists_tau (n : ℕ) : ∃ t : bdry C n →ₗ[ℤ] D.X (n+1),
    ∀ b, D.toCycles (n+1) n (t b) = psi C D α n b.val := by
  have hmem : ∀ b : bdry C n,
      psi C D α n b.val ∈ LinearMap.range (D.toCycles (n+1) n).hom := by
    intro b
    refine (pi_eq_zero_iff D n _).mp ?_
    rw [psi_spec, (pi_eq_zero_iff C n _).mpr b.2, map_zero]
  obtain ⟨t, ht⟩ := Module.projective_lifting_property
    (D.toCycles (n+1) n).hom.rangeRestrict
    (((psi C D α n).comp (bdry C n).subtype).codRestrict _ hmem)
    (D.toCycles (n+1) n).hom.surjective_rangeRestrict
  exact ⟨t, fun b => congrArg Subtype.val (LinearMap.congr_fun ht b)⟩

def tau (n : ℕ) : bdry C n →ₗ[ℤ] D.X (n+1) := (exists_tau C D α n).choose
theorem tau_spec (n : ℕ) (b : bdry C n) : D.toCycles (n+1) n (tau C D α n b) = psi C D α n b.val :=
  (exists_tau C D α n).choose_spec b

def phi : ∀ n, C.X n →ₗ[ℤ] D.X n
  | 0 => (D.iCycles 0).hom.comp ((psi C D α 0).comp (toZ (proj C 0)))
  | n+1 => (D.iCycles (n+1)).hom.comp ((psi C D α (n+1)).comp (toZ (proj C (n+1)))) +
      (tau C D α n).comp (res C n)

theorem phi_iC (n : ℕ) (z : C.cycles n) :
    phi C D α n (C.iCycles n z) = D.iCycles n (psi C D α n z) := by
  cases n with
  | zero =>
    change D.iCycles 0 (psi C D α 0 (proj C 0 (C.iCycles 0 z))) = _
    rw [proj_iC]
  | succ m =>
    change D.iCycles (m+1) (psi C D α (m+1) (proj C (m+1) (C.iCycles (m+1) z))) +
      tau C D α m (res C m (C.iCycles (m+1) z)) = _
    have h0 : res C m (C.iCycles (m+1) z) = 0 := by
      apply Subtype.ext
      apply iC_injective C m
      change C.iCycles m (C.toCycles (m+1) m (C.iCycles (m+1) z)) = C.iCycles m 0
      rw [map_zero, ← d_eq]
      have := d_iC C (m+1) z
      rwa [ChainComplex.next_nat_succ] at this
    rw [proj_iC, h0, map_zero, add_zero]

theorem phi_comm (n : ℕ) (x : C.X (n+1)) :
    D.d (n+1) n (phi C D α (n+1) x) = phi C D α n (C.d (n+1) n x) := by
  have hz : D.d (n+1) n (D.iCycles (n+1) (psi C D α (n+1) (proj C (n+1) x))) = 0 := by
    have := d_iC D (n+1) (psi C D α (n+1) (proj C (n+1) x))
    rwa [ChainComplex.next_nat_succ] at this
  have e : D.d (n+1) n (phi C D α (n+1) x) =
      D.iCycles n (psi C D α n (res C n x).val) := by
    change D.d (n+1) n (D.iCycles (n+1) (psi C D α (n+1) (proj C (n+1) x)) +
      tau C D α n (res C n x)) = _
    rw [map_add, hz, zero_add, d_eq, tau_spec]
  rw [e, d_eq, phi_iC]
  rfl

def chainMap : C ⟶ D where
  f n := ModuleCat.ofHom (phi C D α n)
  comm' i j h := by
    have e : j + 1 = i := h
    subst e
    exact ModuleCat.hom_ext (LinearMap.ext fun x => phi_comm C D α j x)

theorem chainMap_homology (n : ℕ) (x : C.homology n) :
    HomologicalComplex.homologyMap (chainMap C D α) n x = α n x := by
  obtain ⟨z, rfl⟩ := pi_surjective C n x
  have n1 : HomologicalComplex.homologyMap (chainMap C D α) n (C.homologyπ n z) =
      D.homologyπ n (HomologicalComplex.cyclesMap (chainMap C D α) n z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (chainMap C D α) n) z
  have c : HomologicalComplex.cyclesMap (chainMap C D α) n z = psi C D α n z := by
    apply iC_injective D n
    have c1 : D.iCycles n (HomologicalComplex.cyclesMap (chainMap C D α) n z) =
        phi C D α n (C.iCycles n z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainMap C D α) n) z
    rw [c1, phi_iC]
  rw [n1, c, psi_spec]

end Lift

end

/-! ### The cochain side -/

variable {P : Type} [Fintype P] {ind : P → ℤ} (D : RigidTrajectoryData P ind)

def dMat : Matrix P P ℚ := fun q p => (morseEntry ind (morseCoefficient D) p q : ℚ)

theorem up_rat (v : P → ℚ) : up D ℚ v = (dMat D).mulVec v := by
  funext q
  change ∑ p, morseEntry ind (morseCoefficient D) p q • v p =
    ∑ p, (morseEntry ind (morseCoefficient D) p q : ℚ) * v p
  exact Finset.sum_congr rfl fun p _ => zsmul_eq_mul _ _

theorem dMat_ne {q p : P} (h : dMat D q p ≠ 0) : ind q = ind p + 1 := by
  unfold dMat morseEntry at h
  by_cases e : ind q - ind p = 1
  · omega
  · rw [if_neg e, Int.cast_zero] at h
    exact absurd rfl h

theorem dMat_sq (hc : CancellationStatement D) : dMat D * dMat D = 0 := by
  ext r p
  have h := morseSquare_eq_zero D hc p r
  unfold morseSquare at h
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have := congrArg (fun z : ℤ => (z : ℚ)) h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) this
  exact mul_comm _ _

theorem eval_up (v : P → ℚ) (i : ℤ) (x : morseGroup D (i+1)) :
    Finsupp.linearCombination ℤ (fun p : {p : P // ind p = i+1} => up D ℚ v p.val) x =
      Finsupp.linearCombination ℤ (fun p : {p : P // ind p = i} => v p.val)
        (descendingDifferential D (reverseCount D) i x) := by
  have h : Finsupp.linearCombination ℤ (fun p : {p : P // ind p = i+1} => up D ℚ v p.val) =
      (Finsupp.linearCombination ℤ (fun p : {p : P // ind p = i} => v p.val)).comp
        (descendingDifferential D (reverseCount D) i) := by
    apply Finsupp.lhom_ext'
    intro q
    apply LinearMap.ext_ring
    change Finsupp.linearCombination ℤ (fun p : {p : P // ind p = i+1} => up D ℚ v p.val)
        (Finsupp.single q 1) =
      Finsupp.linearCombination ℤ (fun p : {p : P // ind p = i} => v p.val)
        (descendingDifferential D (reverseCount D) i (Finsupp.single q 1))
    have e : descendingDifferential D (reverseCount D) i (Finsupp.single q 1) =
        ∑ p : {p : P // ind p = i},
          descendingEntry ind (reverseCount D) q.val p.val • Finsupp.single p (1 : ℤ) := by
      rw [descendingDifferential, Finsupp.linearCombination_single, one_smul]
    rw [e, map_sum, Finsupp.linearCombination_single, one_smul]
    simp only [map_smul, Finsupp.linearCombination_single, one_smul]
    have t : ∀ p : P, descendingEntry ind (reverseCount D) q.val p =
        morseEntry ind (morseCoefficient D) p q.val := fun p => rfl
    simp only [t]
    change ∑ p, morseEntry ind (morseCoefficient D) p q.val • v p = _
    let b := fun p : P => morseEntry ind (morseCoefficient D) p q.val • v p
    change ∑ p, b p = ∑ p : {p : P // ind p = i}, b p.val
    have hz : ∑ p : {p : P // ¬ind p = i}, b p.val = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      have hh : ind q.val - ind p.val ≠ 1 := by
        have hp := p.property
        have hq := q.property
        omega
      simp only [b, morseEntry, if_neg hh, zero_smul]
    have hs := Fintype.sum_subtype_add_sum_subtype (fun p => ind p = i) b
    rw [hz, add_zero] at hs
    exact hs.symm
  exact LinearMap.congr_fun h x

theorem eval_smul (k : ℕ) (a : ℚ) (v : P → ℚ) (x : morseGroup D k) :
    evalAt D k (a • v) x = a * evalAt D k v x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | hsingle p c =>
    unfold evalAt
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, Pi.smul_apply,
      smul_eq_mul, mul_smul_comm]

theorem eval_add (k : ℕ) (v w : P → ℚ) (x : morseGroup D k) :
    evalAt D k (v + w) x = evalAt D k v x + evalAt D k w x := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  | hsingle p c =>
    unfold evalAt
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Pi.add_apply, smul_add]

theorem eval_eq_of_single (k : ℕ) (v : P → ℚ) (h : morseGroup D k →ₗ[ℤ] ℚ)
    (e : ∀ p : {p : P // ind p = k}, h (Finsupp.single p 1) = v p.val) : evalAt D k v = h := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  change evalAt D k v (Finsupp.single p 1) = h (Finsupp.single p 1)
  rw [evalAt_generator, e]

section
attribute [local instance 2000] ModuleCat.isModule

theorem free_X (hc : CancellationStatement D) (n : ℕ) : Module.Free ℤ ((down D hc).X n) :=
  inferInstanceAs (Module.Free ℤ (morseGroup D n))

theorem finite_X (hc : CancellationStatement D) (n : ℕ) : Module.Finite ℤ ((down D hc).X n) :=
  inferInstanceAs (Module.Finite ℤ ({p : P // ind p = n} →₀ ℤ))

end

theorem down_d (hc : CancellationStatement D) (n : ℕ) :
    (down D hc).d (n+1) n = ModuleCat.ofHom (descendingDifferential D (reverseCount D) n) :=
  ChainComplex.of_d _ _ _ n

theorem duality (hc : CancellationStatement D) (h0 : ∀ p, 0 ≤ ind p) : Duality D hc := by
  intro k
  haveI := free_X D hc
  haveI := finite_X D hc
  set C := down D hc with hC
  let ev : (P → ℚ) → (C.cycles k →+ ℚ) := fun v =>
    AddMonoidHom.mk' (fun z => evalAt D k v (C.iCycles k z))
      (fun a b => by simp only [map_add])
  let π : C.cycles k →+ C.homology k :=
    AddMonoidHom.mk' (fun z => C.homologyπ k z) (fun a b => map_add _ a b)
  have evb : ∀ v : qCycles D k, π.ker ≤ (ev v.val).ker := by
    intro v z hz
    obtain ⟨b, hb⟩ := (pi_eq_zero_iff C k z).mp (AddMonoidHom.mem_ker.mp hz)
    rw [AddMonoidHom.mem_ker]
    change evalAt D k v.val (C.iCycles k z) = 0
    rw [← hb, iC_toCycles, down_d D hc]
    change evalAt D k v.val (descendingDifferential D (reverseCount D) k b) = 0
    have h := eval_up D v.val k b
    rw [v.2.1] at h
    refine h.symm.trans ?_
    rw [Finsupp.linearCombination_apply]
    exact Finset.sum_eq_zero fun i _ => smul_zero _
  have πs : Function.Surjective π := pi_surjective C k
  let F : qCycles D k → (C.homology k →+ ℚ) := fun v =>
    π.liftOfSurjective πs ⟨ev v.val, evb v⟩
  have Fπ : ∀ (v : qCycles D k) (z : C.cycles k),
      F v (C.homologyπ k z) = evalAt D k v.val (C.iCycles k z) := fun v z => by
    change (π.liftOfSurjective πs ⟨ev v.val, evb v⟩) (π z) = ev v.val z
    exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  let Φ : qCycles D k →ₗ[ℚ] Module.Dual ℚ (ℚ ⊗[ℤ] C.homology k) :=
    { toFun := fun v => (toZ (F v)).liftBaseChange ℚ
      map_add' := fun v w => by
        apply TensorProduct.AlgebraTensorModule.ext
        intro a x
        obtain ⟨z, rfl⟩ := pi_surjective C k x
        rw [LinearMap.add_apply, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.liftBaseChange_tmul]
        change a • F (v + w) (C.homologyπ k z) =
          a • F v (C.homologyπ k z) + a • F w (C.homologyπ k z)
        rw [Fπ, Fπ, Fπ, Submodule.coe_add, eval_add, smul_add]
      map_smul' := fun a v => by
        apply TensorProduct.AlgebraTensorModule.ext
        intro b x
        obtain ⟨z, rfl⟩ := pi_surjective C k x
        rw [RingHom.id_apply, LinearMap.smul_apply, LinearMap.liftBaseChange_tmul,
          LinearMap.liftBaseChange_tmul]
        change b • F (a • v) (C.homologyπ k z) = a • (b • F v (C.homologyπ k z))
        rw [Fπ, Fπ, Submodule.coe_smul, eval_smul]
        simp only [smul_eq_mul]
        ring }
  have Φπ : ∀ (v : qCycles D k) (z : C.cycles k),
      Φ v ((1 : ℚ) ⊗ₜ[ℤ] C.homologyπ k z) = evalAt D k v.val (C.iCycles k z) := by
    intro v z
    change (toZ (F v)).liftBaseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] C.homologyπ k z) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    exact Fπ v z
  have surj : Function.Surjective Φ := by
    intro g
    let g' : C.homology k →+ ℚ :=
      g.toAddMonoidHom.comp (TensorProduct.mk ℤ ℚ (C.homology k) 1).toAddMonoidHom
    let h : morseGroup D k →ₗ[ℤ] ℚ := toZ (g'.comp (π.comp (proj C k)))
    let v : P → ℚ := fun p => if e : ind p = k then h (Finsupp.single ⟨p, e⟩ 1) else 0
    have hv : evalAt D k v = h := eval_eq_of_single D k v h fun p => by
      change _ = if e : ind p.val = k then h (Finsupp.single ⟨p.val, e⟩ 1) else 0
      rw [dif_pos p.2]
    have vsupp : ∀ p, ind p ≠ k → v p = 0 := fun p hp => dif_neg hp
    have vup : up D ℚ v = 0 := by
      funext r
      by_cases hr : ind r = (k : ℤ) + 1
      · have e1 := eval_up D v k (Finsupp.single ⟨r, hr⟩ 1)
        rw [Finsupp.linearCombination_single, one_smul] at e1
        rw [e1]
        change evalAt D k v (descendingDifferential D (reverseCount D) k
          (Finsupp.single ⟨r, hr⟩ 1)) = 0
        rw [hv]
        have e2 : descendingDifferential D (reverseCount D) k (Finsupp.single ⟨r, hr⟩ 1) =
            C.iCycles k (C.toCycles (k+1) k (Finsupp.single ⟨r, hr⟩ (1 : ℤ))) := by
          rw [iC_toCycles, down_d D hc]
          rfl
        rw [e2]
        change g' (C.homologyπ k (proj C k (C.iCycles k _))) = 0
        rw [proj_iC, (pi_eq_zero_iff C k _).mpr ⟨_, rfl⟩, map_zero]
      · change ∑ p, morseEntry ind (morseCoefficient D) p r • v p = 0
        apply Finset.sum_eq_zero
        intro p _
        by_cases hp : ind p = k
        · have : ind r - ind p ≠ 1 := by omega
          simp only [morseEntry, if_neg this, zero_smul]
        · rw [vsupp p hp, smul_zero]
    refine ⟨⟨v, vup, vsupp⟩, ?_⟩
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    obtain ⟨z, rfl⟩ := pi_surjective C k x
    change (toZ (F ⟨v, vup, vsupp⟩)).liftBaseChange ℚ (a ⊗ₜ[ℤ] C.homologyπ k z) = _
    rw [LinearMap.liftBaseChange_tmul]
    change a • F ⟨v, vup, vsupp⟩ (C.homologyπ k z) = g (a ⊗ₜ[ℤ] C.homologyπ k z)
    rw [Fπ]
    change a • evalAt D k v (C.iCycles k z) = g (a ⊗ₜ[ℤ] C.homologyπ k z)
    rw [hv]
    change a • g' (C.homologyπ k (proj C k (C.iCycles k z))) = _
    rw [proj_iC]
    change a • g ((1 : ℚ) ⊗ₜ[ℤ] C.homologyπ k z) = _
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have kerΦ : LinearMap.ker Φ = qBoundaries D k := by
    ext v
    constructor
    · intro hv
      have hz : ∀ z : C.cycles k, evalAt D k v.val (C.iCycles k z) = 0 := by
        intro z
        rw [← Φπ, LinearMap.mem_ker.mp hv, LinearMap.zero_apply]
      change v.val ∈ LinearMap.range (up D ℚ)
      cases k with
      | zero =>
        have hv0 : v.val = 0 := by
          funext p
          by_cases hp : ind p = ((0 : ℕ) : ℤ)
          · have hd : C.d 0 ((ComplexShape.down ℕ).next 0) = 0 := by
              apply C.shape
              simp
            obtain ⟨z, hz'⟩ := exists_cycle C 0 (Finsupp.single ⟨p, hp⟩ (1 : ℤ)) (by rw [hd]; rfl)
            have := hz z
            rw [hz'] at this
            exact (evalAt_generator D 0 v.val ⟨p, hp⟩).symm.trans this
          · exact v.2.2 p hp
        rw [hv0]
        exact zero_mem _
      | succ m =>
        let δ : morseGroup D (m+1 : ℕ) →ₗ[ℤ] morseGroup D m :=
          descendingDifferential D (reverseCount D) m
        have hker : LinearMap.ker δ ≤ LinearMap.ker (evalAt D (m+1) v.val) := by
          intro x hx
          have hx' : C.d (m+1) ((ComplexShape.down ℕ).next (m+1)) x = 0 := by
            rw [ChainComplex.next_nat_succ, down_d D hc]
            exact hx
          obtain ⟨z, hz'⟩ := exists_cycle C (m+1) x hx'
          have := hz z
          rw [hz'] at this
          exact this
        let h1 : LinearMap.range δ →ₗ[ℤ] ℚ :=
          (Submodule.liftQ _ (evalAt D (m+1) v.val) hker).comp
            δ.quotKerEquivRange.symm.toLinearMap
        have h1d : ∀ x, h1 ⟨δ x, LinearMap.mem_range_self δ x⟩ = evalAt D (m+1) v.val x := by
          intro x
          have e : δ.quotKerEquivRange.symm ⟨δ x, LinearMap.mem_range_self δ x⟩ =
              Submodule.Quotient.mk x := by
            apply δ.quotKerEquivRange.injective
            rw [δ.quotKerEquivRange.apply_symm_apply]
            rfl
          change Submodule.liftQ _ (evalAt D (m+1) v.val) hker (δ.quotKerEquivRange.symm _) = _
          rw [e]
          rfl
        obtain ⟨H, hH⟩ := Module.Baer.extension_property (Module.Baer.of_divisible ℚ)
          (LinearMap.range δ).subtype (Submodule.injective_subtype _) h1
        let w : P → ℚ := fun p => if e : ind p = m then H (Finsupp.single ⟨p, e⟩ 1) else 0
        have hw : evalAt D m w = H := eval_eq_of_single D m w H fun p => by
          change _ = if e : ind p.val = m then H (Finsupp.single ⟨p.val, e⟩ 1) else 0
          rw [dif_pos p.2]
        refine ⟨w, ?_⟩
        funext r
        by_cases hr : ind r = (m : ℤ) + 1
        · have e1 := eval_up D w m (Finsupp.single ⟨r, hr⟩ 1)
          rw [Finsupp.linearCombination_single, one_smul] at e1
          rw [e1]
          change evalAt D m w (δ (Finsupp.single ⟨r, hr⟩ 1)) = v.val r
          rw [hw]
          have e2 := LinearMap.congr_fun hH ⟨δ (Finsupp.single ⟨r, hr⟩ 1),
            LinearMap.mem_range_self δ _⟩
          change H (δ (Finsupp.single ⟨r, hr⟩ 1)) = _ at e2
          rw [e2, h1d]
          exact evalAt_generator D (m+1) v.val ⟨r, by push_cast; exact hr⟩
        · rw [v.2.2 r (by push_cast; exact hr)]
          change ∑ p, morseEntry ind (morseCoefficient D) p r • w p = 0
          apply Finset.sum_eq_zero
          intro p _
          by_cases hp : ind p = m
          · have : ind r - ind p ≠ 1 := by omega
            simp only [morseEntry, if_neg this, zero_smul]
          · rw [show w p = 0 from dif_neg hp, smul_zero]
    · intro hv
      obtain ⟨w, hw⟩ := (show v.val ∈ LinearMap.range (up D ℚ) from hv)
      rw [LinearMap.mem_ker]
      apply TensorProduct.AlgebraTensorModule.ext
      intro a x
      obtain ⟨z, rfl⟩ := pi_surjective C k x
      change (toZ (F v)).liftBaseChange ℚ (a ⊗ₜ[ℤ] C.homologyπ k z) = 0
      rw [LinearMap.liftBaseChange_tmul]
      change a • F v (C.homologyπ k z) = 0
      rw [Fπ]
      have key : evalAt D k v.val (C.iCycles k z) = 0 := by
        cases k with
        | zero =>
          have hv0 : ∀ p : {p : P // ind p = ((0 : ℕ) : ℤ)}, v.val p.val = 0 := by
            intro p
            rw [← hw]
            change ∑ t, morseEntry ind (morseCoefficient D) t p.val • w t = 0
            apply Finset.sum_eq_zero
            intro t _
            have : ind p.val - ind t ≠ 1 := by
              have := p.2
              have := h0 t
              omega
            simp only [morseEntry, if_neg this, zero_smul]
          have : evalAt D 0 v.val = 0 :=
            eval_eq_of_single D 0 v.val 0 fun p => by rw [hv0 p]; rfl
          rw [this]
          rfl
        | succ m =>
          have e1 := eval_up D w m (C.iCycles (m+1) z)
          rw [hw] at e1
          have d0 : descendingDifferential D (reverseCount D) m (C.iCycles (m+1) z) = 0 := by
            have := d_iC C (m+1) z
            rw [ChainComplex.next_nat_succ, down_d D hc] at this
            exact this
          rw [d0, map_zero] at e1
          exact e1
      rw [key, smul_zero]
  refine ⟨(Submodule.quotEquivOfEq _ _ kerΦ.symm).trans (Φ.quotKerEquivOfSurjective surj),
    fun v z => ?_⟩
  change Φ v ((1 : ℚ) ⊗ₜ[ℤ] C.homologyπ k z) = _
  exact Φπ v z

/-! ### Novikov coefficients -/

section Novikov

variable {H : Type} [Group H] (Γ : FA.GradedActionGroup H)

theorem conv_smul_left (a : ℚ) (c d : H → ℚ) :
    FA.novikovConv (a • c) d = a • FA.novikovConv c d := by
  funext t
  unfold FA.novikovConv
  rw [Pi.smul_apply, smul_finsum]
  apply finsum_congr
  intro g
  simp [mul_assoc]

theorem conv_smul_right (a : ℚ) (c d : H → ℚ) :
    FA.novikovConv c (a • d) = a • FA.novikovConv c d := by
  funext t
  unfold FA.novikovConv
  rw [Pi.smul_apply, smul_finsum]
  apply finsum_congr
  intro g
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

@[local instance] def algQ : Algebra ℚ (Coeff Γ) :=
  Algebra.ofModule (fun a c d => Subtype.ext (conv_smul_left a c.val d.val))
    (fun a c d => Subtype.ext (conv_smul_right a c.val d.val))

/-- A rational matrix acting on vectors with Novikov coefficients. -/
def act {α β : Type} [Fintype β] (M : Matrix α β ℚ) : (β → Coeff Γ) →ₗ[Coeff Γ] (α → Coeff Γ) where
  toFun x i := ∑ j, M i j • x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]

theorem act_apply {α β : Type} [Fintype β] (M : Matrix α β ℚ) (x : β → Coeff Γ) (i : α) :
    act Γ M x i = ∑ j, M i j • x j := rfl

theorem act_mul {α β γ : Type} [Fintype β] [Fintype γ] (M : Matrix α β ℚ) (N : Matrix β γ ℚ)
    (x : γ → Coeff Γ) : act Γ (M * N) x = act Γ M (act Γ N x) := by
  funext i
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem act_one {α : Type} [Fintype α] [DecidableEq α] (x : α → Coeff Γ) :
    act Γ (1 : Matrix α α ℚ) x = x := by
  funext i
  rw [act_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Matrix.one_apply_eq, one_smul]
  · intro j _ h
    rw [Matrix.one_apply_ne' h, zero_smul]

theorem act_add {α β : Type} [Fintype β] (M N : Matrix α β ℚ) (x : β → Coeff Γ) :
    act Γ (M + N) x = act Γ M x + act Γ N x := by
  funext i
  simp only [act_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib, Pi.add_apply]

theorem act_zero {α β : Type} [Fintype β] (x : β → Coeff Γ) :
    act Γ (0 : Matrix α β ℚ) x = 0 := by
  funext i
  simp only [act_apply, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Pi.zero_apply]

theorem up_eq_act (x : P → Coeff Γ) : up D (Coeff Γ) x = act Γ (dMat D) x := by
  funext q
  change ∑ p, morseEntry ind (morseCoefficient D) p q • x p =
    ∑ p, (morseEntry ind (morseCoefficient D) p q : ℚ) • x p
  exact Finset.sum_congr rfl fun p _ => (Int.cast_smul_eq_zsmul ℚ _ _).symm

theorem act_piece {α β : Type} [Fintype β] (M : Matrix α β ℚ) (x : β → Coeff Γ) (i : α) (m : ℤ)
    (h : ∀ j, M i j ≠ 0 → x j ∈ FA.novikovPieceSub ℚ Γ.gr Γ.a m) :
    act Γ M x i ∈ FA.novikovPieceSub ℚ Γ.gr Γ.a m := by
  rw [act_apply]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : M i j = 0
  · rw [hj, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (h j hj)

theorem homog_iff (n : ℤ) (x : P → Coeff Γ) :
    Homogeneous Γ ind n x ↔ ∀ p, x p ∈ FA.novikovPieceSub ℚ Γ.gr Γ.a (n - ind p) := by
  constructor
  · intro h p
    refine ⟨(x p).2, fun g hg => h p g ?_⟩
    simp only [cappedIndex]
    omega
  · intro h p g hg
    refine (h p).2 g ?_
    simp only [cappedIndex] at hg
    omega

/-- Extension of scalars of an abelian group whose rationalisation has a finite basis. -/
def scal {A ι : Type} [AddCommGroup A] [Fintype ι] (B : Basis ι ℚ (ℚ ⊗[ℤ] A)) :
    (Coeff Γ ⊗[ℤ] A) ≃ₗ[Coeff Γ] (ι → Coeff Γ) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ (Coeff Γ) (Coeff Γ) A).symm.trans
    (B.baseChange (Coeff Γ)).equivFun

theorem scal_tmul {A ι : Type} [AddCommGroup A] [Fintype ι] (B : Basis ι ℚ (ℚ ⊗[ℤ] A))
    (c : Coeff Γ) (a : A) (i : ι) :
    scal Γ B (c ⊗ₜ[ℤ] a) i = B.repr ((1 : ℚ) ⊗ₜ[ℤ] a) i • c := by
  unfold scal
  rw [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    Basis.equivFun_apply, Basis.baseChange_repr_tmul]

theorem exists_den {A : Type} [AddCommGroup A] (x : ℚ ⊗[ℤ] A) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ a : A, (d : ℚ) • x = (1 : ℚ) ⊗ₜ[ℤ] a := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [smul_zero, TensorProduct.tmul_zero]⟩
  | tmul q a =>
    refine ⟨q.den, Int.natCast_ne_zero.mpr q.den_ne_zero, q.num • a, ?_⟩
    rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_eq_mul]
    congr 1
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
  | add x y hx hy =>
    obtain ⟨d, hd, a, ha⟩ := hx
    obtain ⟨e, he, b, hb⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, e • a + d • b, ?_⟩
    have h1 : ((d * e : ℤ) : ℚ) • x = (1 : ℚ) ⊗ₜ[ℤ] (e • a) := by
      rw [Int.cast_mul, mul_comm, ← smul_smul, ha, Int.cast_smul_eq_zsmul,
        TensorProduct.tmul_smul]
    have h2 : ((d * e : ℤ) : ℚ) • y = (1 : ℚ) ⊗ₜ[ℤ] (d • b) := by
      rw [Int.cast_mul, ← smul_smul, hb, Int.cast_smul_eq_zsmul, TensorProduct.tmul_smul]
    rw [smul_add, h1, h2, TensorProduct.tmul_add]

theorem mem_tensorDegree_iff {A ι : Type} [AddCommGroup A] [Fintype ι]
    (B : Basis ι ℚ (ℚ ⊗[ℤ] A)) (m : ℤ) (y : Coeff Γ ⊗[ℤ] A) :
    y ∈ TensorDegree Γ A m ↔ ∀ i, scal Γ B y i ∈ FA.novikovPieceSub ℚ Γ.gr Γ.a m := by
  constructor
  · intro hy
    unfold TensorDegree at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨c, a, hc, rfl⟩ := hz
      intro i
      rw [scal_tmul]
      exact Submodule.smul_mem _ _ hc
    | zero => intro i; rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro i; rw [map_add]; exact add_mem (hx i) (hy i)
    | smul n x _ hx =>
      intro i
      rw [map_zsmul]
      exact zsmul_mem (hx i) n
  · intro h
    have e : y = ∑ i, TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ (Coeff Γ) (Coeff Γ) A
        (scal Γ B y i ⊗ₜ[ℚ] B i) := by
      apply (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ (Coeff Γ) (Coeff Γ) A).symm.injective
      rw [map_sum]
      simp only [LinearEquiv.symm_apply_apply]
      have s := (B.baseChange (Coeff Γ)).sum_equivFun
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ (Coeff Γ) (Coeff Γ) A).symm y)
      refine s.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [e]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨d, hd, a, ha⟩ := exists_den (B i)
    have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have e2 : scal Γ B y i ⊗ₜ[ℚ] B i =
        ((d : ℚ)⁻¹ • scal Γ B y i) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℤ] a) := by
      rw [← ha, TensorProduct.smul_tmul, smul_smul, inv_mul_cancel₀ hd', one_smul]
    rw [e2, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    exact Submodule.subset_span ⟨_, a, Submodule.smul_mem _ _ (h i), rfl⟩

/-- The projection onto the vectors of one index. -/
def pmat (k : ℤ) : Matrix P P ℚ := Matrix.diagonal fun p => if ind p = k then 1 else 0

theorem pmat_mulVec (k : ℤ) (v : P → ℚ) (p : P) :
    (pmat (ind := ind) k).mulVec v p = if ind p = k then v p else 0 := by
  rw [pmat, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- The graded splitting of the rational cochain complex, hence of the Novikov complex. -/
theorem novikov (hc : CancellationStatement D) (N : ℕ) (h0 : ∀ p, 0 ≤ ind p)
    (h1 : ∀ p, ind p ≤ N) (n : Fin (N+1) → ℕ)
    (β : ∀ k : Fin (N+1), Basis (Fin (n k)) ℚ (QH D k.val)) :
    ∃ e : HNov D Γ ≃ₗ[Coeff Γ] ((Σ k : Fin (N+1), Fin (n k)) → Coeff Γ),
      ∀ m z, ClassDegree D Γ m z ↔
        ∀ h, e z h ∈ FA.novikovPieceSub ℚ Γ.gr Γ.a (m - (h.1.val : ℤ)) := by
  set d := dMat D with hd
  have dd : d * d = 0 := dMat_sq D hc
  -- a degree-compatible generalised inverse
  obtain ⟨S0, hS0⟩ : ∃ S0 : Matrix P P ℚ, d * S0 * d = d := by
    let f : (P → ℚ) →ₗ[ℚ] (P → ℚ) := d.mulVecLin
    obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
      f.range_rangeRestrict
    obtain ⟨g, hg⟩ := LinearMap.exists_extend s
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun x => ?_
    have e1 : g (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
    have e2 := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
    change f (g (f x)) = f x
    rw [e1]
    exact e2
  let S : Matrix P P ℚ := fun p q => if ind q = ind p + 1 then S0 p q else 0
  have Sne : ∀ p q, S p q ≠ 0 → ind q = ind p + 1 := by
    intro p q h
    by_contra hc'
    exact h (if_neg hc')
  have dSd : d * S * d = d := by
    ext q p
    conv_rhs => rw [← hS0]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hqp : ind q = ind p + 1
    · refine Finset.sum_congr rfl fun q' _ => ?_
      by_cases hq' : d q' p = 0
      · rw [hq', mul_zero, mul_zero]
      · have e1 := dMat_ne D hq'
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun p' _ => ?_
        by_cases hp' : d q p' = 0
        · rw [hp', zero_mul, zero_mul]
        · have e2 := dMat_ne D hp'
          have : ind q' = ind p' + 1 := by omega
          rw [show S p' q' = S0 p' q' from if_pos this]
    · have z : ∀ T : Matrix P P ℚ, (∀ p' q', T p' q' ≠ 0 → ind q' = ind p' + 1) →
          (∑ q', (d * T) q q' * d q' p) = 0 := by
        intro T hT
        apply Finset.sum_eq_zero
        intro q' _
        rw [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro p' _
        by_contra hne
        have a1 : d q p' ≠ 0 := fun h => hne (by rw [h, zero_mul, zero_mul])
        have a2 : T p' q' ≠ 0 := fun h => hne (by rw [h, mul_zero, zero_mul])
        have a3 : d q' p ≠ 0 := fun h => hne (by rw [h, mul_zero])
        have := dMat_ne D a1
        have := hT _ _ a2
        have := dMat_ne D a3
        omega
      have l := z S Sne
      have r : (∑ q', (d * S0) q q' * d q' p) = 0 := by
        have h := congrArg (fun M : Matrix P P ℚ => M q p) hS0
        simp only [Matrix.mul_apply] at h ⊢
        rw [h]
        by_contra hne
        exact hqp (dMat_ne D hne)
      rw [l, r]
  let E : Matrix P P ℚ := 1 - d * S - S * d
  have dE : d * E = 0 := by
    change d * (1 - d * S - S * d) = 0
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      dd, Matrix.zero_mul, dSd, sub_zero, sub_self]
  have Ed : E * d = 0 := by
    change (1 - d * S - S * d) * d = 0
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, dSd, sub_self, Matrix.mul_assoc, dd,
      Matrix.mul_zero, sub_zero]
  -- the grading of the three operators
  have dp : ∀ (k : ℤ) (u : P → ℚ),
      (pmat (ind := ind) (k+1)).mulVec (d.mulVec u) = d.mulVec ((pmat (ind := ind) k).mulVec u) := by
    intro k u
    funext q
    rw [pmat_mulVec]
    change (if ind q = k+1 then ∑ p, d q p * u p else 0) =
      ∑ p, d q p * (pmat (ind := ind) k).mulVec u p
    simp only [pmat_mulVec]
    split_ifs with hq
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : d q p = 0
      · rw [hp, zero_mul, zero_mul]
      · have := dMat_ne D hp
        rw [if_pos (show ind p = k by omega)]
    · symm
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp : d q p = 0
      · rw [hp, zero_mul]
      · have := dMat_ne D hp
        rw [if_neg (show ind p ≠ k by omega), mul_zero]
  have Sp : ∀ (k : ℤ) (u : P → ℚ),
      (pmat (ind := ind) k).mulVec (S.mulVec u) = S.mulVec ((pmat (ind := ind) (k+1)).mulVec u) := by
    intro k u
    funext q
    rw [pmat_mulVec]
    change (if ind q = k then ∑ p, S q p * u p else 0) =
      ∑ p, S q p * (pmat (ind := ind) (k+1)).mulVec u p
    simp only [pmat_mulVec]
    split_ifs with hq
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : S q p = 0
      · rw [hp, zero_mul, zero_mul]
      · have := Sne _ _ hp
        rw [if_pos (show ind p = k+1 by omega)]
    · symm
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp : S q p = 0
      · rw [hp, zero_mul]
      · have := Sne _ _ hp
        rw [if_neg (show ind p ≠ k+1 by omega), mul_zero]
  have Ep : ∀ (k : ℤ) (u : P → ℚ),
      (pmat (ind := ind) k).mulVec (E.mulVec u) = E.mulVec ((pmat (ind := ind) k).mulVec u) := by
    intro k u
    have a : (pmat (ind := ind) k).mulVec (d.mulVec (S.mulVec u)) =
        d.mulVec (S.mulVec ((pmat (ind := ind) k).mulVec u)) := by
      have h := dp (k-1) (S.mulVec u)
      rw [sub_add_cancel] at h
      rw [h, Sp (k-1), sub_add_cancel]
    have b : (pmat (ind := ind) k).mulVec (S.mulVec (d.mulVec u)) =
        S.mulVec (d.mulVec ((pmat (ind := ind) k).mulVec u)) := by
      rw [Sp k, dp k]
    change (pmat (ind := ind) k).mulVec ((1 - d * S - S * d).mulVec u) =
      (1 - d * S - S * d).mulVec ((pmat (ind := ind) k).mulVec u)
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
      a, b]
  -- classes
  have memC : ∀ (k : ℕ) (u : P → ℚ), (pmat (ind := ind) k).mulVec (E.mulVec u) ∈ qCycles D k := by
    intro k u
    refine ⟨?_, fun p hp => ?_⟩
    · rw [up_rat, ← hd, ← dp, show d.mulVec (E.mulVec u) = 0 by
        rw [Matrix.mulVec_mulVec, dE, Matrix.zero_mulVec], Matrix.mulVec_zero]
    · rw [pmat_mulVec, if_neg hp]
  let cl : ∀ k : ℕ, (P → ℚ) →ₗ[ℚ] QH D k := fun k =>
    (qBoundaries D k).mkQ.comp
      (((pmat (ind := ind) k).mulVecLin.comp E.mulVecLin).codRestrict (qCycles D k) (memC k))
  have cl_cycle : ∀ (k : ℕ) (z : qCycles D k), cl k z.val = (qBoundaries D k).mkQ z := by
    intro k z
    apply (Submodule.Quotient.eq _).mpr
    have hz : (pmat (ind := ind) k).mulVec z.val = z.val := by
      funext p
      rw [pmat_mulVec]
      split_ifs with h
      · rfl
      · exact (z.2.2 p h).symm
    have dz : d.mulVec z.val = 0 := by rw [hd, ← up_rat]; exact z.2.1
    have e : (pmat (ind := ind) k).mulVec (E.mulVec z.val) - z.val =
        d.mulVec (-((pmat (ind := ind) (k-1)).mulVec (S.mulVec z.val))) := by
      have h := dp (k-1) (S.mulVec z.val)
      rw [sub_add_cancel] at h
      rw [Matrix.mulVec_neg, ← h]
      have : E.mulVec z.val = z.val - d.mulVec (S.mulVec z.val) := by
        change (1 - d * S - S * d).mulVec z.val = _
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, dz,
          Matrix.mulVec_zero, sub_zero]
      rw [this, Matrix.mulVec_sub, hz]
      abel
    change (pmat (ind := ind) k).mulVec (E.mulVec z.val) - z.val ∈ LinearMap.range (up D ℚ)
    exact ⟨_, (up_rat D _).trans (hd ▸ e.symm)⟩
  choose rep hrep using fun (k : Fin (N+1)) (i : Fin (n k)) =>
    (qBoundaries D k.val).mkQ_surjective (β k i)
  let I : Matrix P (Σ k : Fin (N+1), Fin (n k)) ℚ := fun p h => (rep h.1 h.2).val p
  let R : Matrix (Σ k : Fin (N+1), Fin (n k)) P ℚ := fun h p =>
    (β h.1).repr (cl h.1.val (Pi.single p 1)) h.2
  have Ine : ∀ p h, I p h ≠ 0 → ind p = (h.1.val : ℤ) := by
    intro p h hne
    by_contra hc'
    exact hne ((rep h.1 h.2).2.2 p hc')
  have Rv : ∀ (u : P → ℚ) (h : Σ k : Fin (N+1), Fin (n k)),
      R.mulVec u h = (β h.1).repr (cl h.1.val u) h.2 := by
    intro u h
    have e : u = ∑ p, u p • (Pi.single p (1 : ℚ) : P → ℚ) := by
      funext r
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [e]
    rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    change ∑ p, R h p * u p = _
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have Rne : ∀ h p, R h p ≠ 0 → ind p = (h.1.val : ℤ) := by
    intro h p hne
    by_contra hc'
    apply hne
    have z : (pmat (ind := ind) h.1.val).mulVec (E.mulVec (Pi.single p 1)) = 0 := by
      rw [Ep]
      have : (pmat (ind := ind) h.1.val).mulVec (Pi.single p (1 : ℚ)) = 0 := by
        funext r
        rw [pmat_mulVec, Pi.zero_apply]
        split_ifs with hr
        · rw [Pi.single_eq_of_ne]
          intro e
          subst e
          exact hc' hr
        · rfl
      rw [this, Matrix.mulVec_zero]
    have : cl h.1.val (Pi.single p 1) = 0 := by
      change (qBoundaries D h.1.val).mkQ _ = 0
      refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
      exact z
    change (β h.1).repr (cl h.1.val (Pi.single p 1)) h.2 = 0
    rw [this, map_zero, Finsupp.zero_apply]
  have dI : d * I = 0 := by
    ext q h
    have e := (rep h.1 h.2).2.1
    rw [up_rat] at e
    exact congrFun e q
  have Rd : R * d = 0 := by
    apply Matrix.toLin'.injective
    rw [map_zero]
    refine LinearMap.ext fun u => ?_
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.zero_apply]
    funext h
    rw [Rv, Pi.zero_apply]
    have z : E.mulVec (d.mulVec u) = 0 := by
      rw [Matrix.mulVec_mulVec, Ed, Matrix.zero_mulVec]
    have : cl h.1.val (d.mulVec u) = 0 := by
      change (qBoundaries D h.1.val).mkQ _ = 0
      refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
      change (pmat (ind := ind) h.1.val).mulVec (E.mulVec (d.mulVec u)) = 0
      rw [z, Matrix.mulVec_zero]
    rw [this, map_zero, Finsupp.zero_apply]
  -- the value of `cl` on representatives
  have clI : ∀ (k : Fin (N+1)) (c : (Σ k : Fin (N+1), Fin (n k)) → ℚ),
      cl k.val (I.mulVec c) = ∑ i, c ⟨k, i⟩ • β k i := by
    intro k c
    have e : I.mulVec c = ∑ k' : Fin (N+1), ∑ i, c ⟨k', i⟩ • (rep k' i).val := by
      funext p
      change ∑ h, I p h * c h = _
      rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e, map_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, cl_cycle, hrep]
    · intro k' _ hk
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul]
      have z : (pmat (ind := ind) k.val).mulVec (rep k' i).val = 0 := by
        funext p
        rw [pmat_mulVec, Pi.zero_apply]
        split_ifs with hp
        · refine (rep k' i).2.2 p ?_
          rw [hp]
          intro h
          exact hk (Fin.ext (by omega))
        · rfl
      have : cl k.val (rep k' i).val = 0 := by
        change (qBoundaries D k.val).mkQ _ = 0
        refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
        change (pmat (ind := ind) k.val).mulVec (E.mulVec (rep k' i).val) = 0
        rw [Ep, z, Matrix.mulVec_zero]
      rw [this, smul_zero]
  have RI : R * I = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_one]
    refine LinearMap.ext fun c => ?_
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.id_apply]
    funext h
    obtain ⟨k, i⟩ := h
    rw [Rv, clI, Basis.repr_sum_self]
  -- the homotopy
  let f : Matrix P P ℚ := 1 - I * R
  let g : Matrix P P ℚ := (1 - d * S) * f
  have gz : ∀ z : P → ℚ, d.mulVec z = 0 → g.mulVec z = 0 := by
    intro z hz
    have fz : f.mulVec z = z - I.mulVec (R.mulVec z) := by
      change (1 - I * R).mulVec z = _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have dfz : d.mulVec (f.mulVec z) = 0 := by
      rw [fz, Matrix.mulVec_sub, hz, Matrix.mulVec_mulVec, dI, Matrix.zero_mulVec, sub_zero]
    have pk : ∀ k : Fin (N+1), (pmat (ind := ind) k.val).mulVec (f.mulVec z) ∈
        LinearMap.range d.mulVecLin := by
      intro k
      have c0 : cl k.val (f.mulVec z) = 0 := by
        rw [fz, map_sub, clI]
        have e : (∑ i, R.mulVec z ⟨k, i⟩ • β k i) = cl k.val z := by
          conv_rhs => rw [← (β k).sum_repr (cl k.val z)]
          exact Finset.sum_congr rfl fun i _ => by rw [Rv]
        rw [e, sub_self]
      have c1 := (Submodule.Quotient.mk_eq_zero _).mp c0
      obtain ⟨u, hu⟩ := (show (pmat (ind := ind) k.val).mulVec (E.mulVec (f.mulVec z)) ∈
        LinearMap.range (up D ℚ) from c1)
      rw [up_rat, ← hd] at hu
      have eE : E.mulVec (f.mulVec z) = f.mulVec z - d.mulVec (S.mulVec (f.mulVec z)) := by
        change (1 - d * S - S * d).mulVec (f.mulVec z) = _
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, dfz,
          Matrix.mulVec_zero, sub_zero]
      have h2 := dp ((k.val : ℤ) - 1) (S.mulVec (f.mulVec z))
      rw [sub_add_cancel] at h2
      rw [eE, Matrix.mulVec_sub, h2] at hu
      refine ⟨u + (pmat (ind := ind) ((k.val : ℤ) - 1)).mulVec (S.mulVec (f.mulVec z)), ?_⟩
      change d.mulVec _ = _
      rw [Matrix.mulVec_add, hu]
      abel
    have total : (∑ k : Fin (N+1), (pmat (ind := ind) k.val).mulVec (f.mulVec z)) =
        f.mulVec z := by
      funext p
      rw [Finset.sum_apply]
      have hp : (ind p).toNat < N+1 := by
        have := h0 p
        have := h1 p
        omega
      have hp' : ((ind p).toNat : ℤ) = ind p := Int.toNat_of_nonneg (h0 p)
      rw [Finset.sum_eq_single_of_mem ⟨(ind p).toNat, hp⟩ (Finset.mem_univ _)]
      · rw [pmat_mulVec, if_pos hp'.symm]
      · intro b _ hb
        rw [pmat_mulVec, if_neg]
        intro e
        apply hb
        apply Fin.ext
        change b.val = (ind p).toNat
        omega
    have fr : f.mulVec z ∈ LinearMap.range d.mulVecLin := by
      rw [← total]
      exact Submodule.sum_mem _ fun k _ => pk k
    obtain ⟨u, hu⟩ := fr
    change d.mulVec u = f.mulVec z at hu
    change ((1 - d * S) * f).mulVec z = 0
    rw [← Matrix.mulVec_mulVec, ← hu, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, dSd, sub_self]
  have gSd : g * S * d = g := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun u => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h := gz (S.mulVec (d.mulVec u) - u) (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dSd, sub_self])
    rw [Matrix.mulVec_sub, sub_eq_zero] at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h
  have split : (1 : Matrix P P ℚ) = I * R + d * (S * f) + (g * S) * d := by
    rw [gSd]
    change 1 = I * R + d * (S * (1 - I * R)) + (1 - d * S) * (1 - I * R)
    rw [Matrix.sub_mul (1 : Matrix P P ℚ) (d * S), Matrix.one_mul, ← Matrix.mul_assoc]
    abel
  -- transport to the Novikov ring
  have upd : ∀ x : P → Coeff Γ, up D (Coeff Γ) x = act Γ d x := fun x => up_eq_act D Γ x
  have AdI : ∀ c, act Γ d (act Γ I c) = 0 := fun c => by rw [← act_mul, dI, act_zero]
  have ARd : ∀ y, act Γ R (act Γ d y) = 0 := fun y => by rw [← act_mul, Rd, act_zero]
  have ARI : ∀ c, act Γ R (act Γ I c) = c := fun c => by rw [← act_mul, RI, act_one]
  have cyc : ∀ c, act Γ I c ∈ LinearMap.ker (up D (Coeff Γ)) := fun c => by
    rw [LinearMap.mem_ker, upd, AdI]
  have low : boundaries D Γ ≤
      LinearMap.ker ((act Γ R).comp (LinearMap.ker (up D (Coeff Γ))).subtype) := by
    intro x hx
    obtain ⟨y, hy⟩ := (show x.val ∈ LinearMap.range (up D (Coeff Γ)) from hx)
    change act Γ R x.val = 0
    rw [← hy, upd, ARd]
  let toF : HNov D Γ →ₗ[Coeff Γ] ((Σ k : Fin (N+1), Fin (n k)) → Coeff Γ) :=
    Submodule.liftQ _ _ low
  let invF : ((Σ k : Fin (N+1), Fin (n k)) → Coeff Γ) →ₗ[Coeff Γ] HNov D Γ :=
    (boundaries D Γ).mkQ.comp ((act Γ I).codRestrict _ cyc)
  have left : ∀ z, invF (toF z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := (boundaries D Γ).mkQ_surjective z
    apply (Submodule.Quotient.eq _).mpr
    change act Γ I (act Γ R x.val) - x.val ∈ LinearMap.range (up D (Coeff Γ))
    have dx : act Γ d x.val = 0 := by rw [← upd]; exact x.2
    have h := congrArg (fun M : Matrix P P ℚ => act Γ M x.val) split
    simp only [act_one, act_add, act_mul] at h
    rw [dx, map_zero, map_zero, add_zero] at h
    refine ⟨-(act Γ (S * f) x.val), ?_⟩
    rw [upd, map_neg, act_mul]
    conv_rhs => arg 2; rw [h]
    abel
  have right : ∀ c, toF (invF c) = c := fun c => ARI c
  refine ⟨{ toF with invFun := invF, left_inv := left, right_inv := right }, fun m z => ?_⟩
  change _ ↔ ∀ h, toF z h ∈ _
  constructor
  · rintro ⟨v, hv, rfl⟩ h
    change act Γ R v.val h ∈ _
    refine act_piece Γ R v.val h _ fun p hp => ?_
    have := (homog_iff Γ m v.val).mp hv p
    rwa [Rne h p hp] at this
  · intro h
    refine ⟨(act Γ I).codRestrict _ cyc (toF z), ?_, left z⟩
    refine (homog_iff Γ m _).mpr fun p => ?_
    change act Γ I (toF z) p ∈ _
    refine act_piece Γ I _ p _ fun j hj => ?_
    rw [Ine p j hj]
    exact h j

end Novikov

/-! ### Assembly -/

theorem proved : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type)
      [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (P : Type)
      [Fintype P] (ind : P → ℤ),
      (∀ p, 0 ≤ ind p) → (∀ p, ind p ≤ (Module.finrank ℝ E : ℤ)) →
      ∀ (D : RigidTrajectoryData P ind) (hc : CancellationStatement D),
      (∀ n : ℕ, Nonempty (↥((Comparison.down D hc).homology n) ≃+ ↥(Comparison.HZ X n))) →
      Comparison.Computation M D := by
  intro E _ _ X _ _ M P _ ind h0 h1 D hc hH
  haveI := free_X D hc
  haveI := finite_X D hc
  let e : ∀ n, ↥((down D hc).homology n) ≃+ ↥(HZ X n) := fun n => (hH n).some
  let α : ∀ n, (down D hc).homology n →+ (chains X ℤ).homology n := fun n =>
    AddMonoidHom.mk' (fun x => e n x) (fun x y => map_add (e n) x y)
  have integral : Integral D X hc := by
    refine ⟨chainMap (down D hc) (chains X ℤ) α, fun k => ?_⟩
    have h : ⇑(induced D X (chainMap (down D hc) (chains X ℤ) α) k) = ⇑(e k) := by
      funext x
      exact chainMap_homology (down D hc) (chains X ℤ) α k x
    rw [h]
    exact (e k).bijective
  have dual : Duality D hc := duality D hc h0
  -- finiteness of the rational homology
  have hfinZ : ∀ k, Module.Finite ℤ ((integralSingularH k).obj (TopCat.of X)) := by
    intro k
    letI := ((down D hc).cycles k).isModule
    haveI := (cycles_ff (down D hc) k).2
    let t : (down D hc).cycles k →+ (integralSingularH k).obj (TopCat.of X) :=
      AddMonoidHom.mk' (fun z => α k ((down D hc).homologyπ k z))
        (fun a b => by simp only [map_add])
    have s : Function.Surjective (toZ t) := by
      intro y
      obtain ⟨x, hx⟩ := (e k).surjective y
      obtain ⟨z, hz⟩ := pi_surjective (down D hc) k x
      exact ⟨z, (congrArg (α k) hz).trans hx⟩
    exact Module.Finite.of_surjective _ s
  have hfin : ∀ k, FiniteDimensional ℚ ↥(VFC.HQ k X) := by
    intro k
    haveI := hfinZ k
    exact Module.Finite.equiv (eY X k)
  have hvan : ∀ k, Module.finrank ℝ E < k → Subsingleton ↥(VFC.HQ k X) := by
    intro k hk
    haveI : IsEmpty {p : P // ind p = (k : ℤ)} := ⟨fun p => by
      have := h1 p.val
      have := p.2
      omega⟩
    haveI : Subsingleton ((down D hc).X k) :=
      inferInstanceAs (Subsingleton ({p : P // ind p = (k : ℤ)} →₀ ℤ))
    haveI : Subsingleton ((down D hc).cycles k) :=
      (iC_injective (down D hc) k).subsingleton
    haveI : Subsingleton ((down D hc).homology k) :=
      (pi_surjective (down D hc) k).subsingleton
    haveI : Subsingleton ((integralSingularH k).obj (TopCat.of X)) :=
      (e k).symm.injective.subsingleton
    haveI : Subsingleton (ℚ ⊗[ℤ] ((integralSingularH k).obj (TopCat.of X))) := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul q a => rw [Subsingleton.elim a 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact (eY X k).symm.injective.subsingleton
  have betti : BettiConditions X (Module.finrank ℝ E) := ⟨hfin, hvan⟩
  refine ⟨⟨hc, integral, dual⟩, betti, fun disk x c a _ _ => ?_⟩
  set Γ := sphereGrading c a
  set N := Module.finrank ℝ E with hN
  haveI := hfin
  let n : Fin (N+1) → ℕ := fun k => Module.finrank ℚ ↥(VFC.HQ k.val X)
  have rc : RationalComparison D X :=
    rational_of_integral D X hc integral
      ImplicitAtlas.Impl.Full.MC.RationalCoefficients.proved dual
  have finQ : ∀ k, Module.Finite ℚ (QH D k) := fun k =>
    Module.Finite.equiv (rc k).some.symm
  have rankQ : ∀ k : Fin (N+1), Module.finrank ℚ (QH D k.val) = n k := fun k =>
    (rc k.val).some.finrank_eq.trans Subspace.dual_finrank_eq
  haveI := finQ
  let βQ : ∀ k : Fin (N+1), Basis (Fin (n k)) ℚ (QH D k.val) := fun k =>
    Module.finBasisOfFinrankEq ℚ (QH D k.val) (rankQ k)
  let lidQ : ∀ k : ℕ, ℚ ⊗[ℤ] (QH D k) ≃ₗ[ℚ] QH D k := fun k =>
    haveI := IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors ℤ) ℚ ℚ (QH D k)
    TensorProduct.lidOfCompatibleSMul ℤ ℚ (QH D k)
  let B1 : ∀ k : Fin (N+1), Basis (Fin (n k)) ℚ (ℚ ⊗[ℤ] (QH D k.val)) := fun k =>
    (βQ k).map (lidQ k.val).symm
  have finH : ∀ k, Module.Finite ℚ (ℚ ⊗[ℤ] ((integralSingularH k).obj (TopCat.of X))) := by
    intro k
    haveI := hfinZ k
    infer_instance
  haveI := finH
  let B2 : ∀ k : Fin (N+1), Basis (Fin (n k)) ℚ (ℚ ⊗[ℤ] (HZ X k.val)) := fun k =>
    Module.finBasisOfFinrankEq ℚ _ (eY X k.val).finrank_eq
  obtain ⟨e0, he0⟩ := novikov D Γ hc N h0 (fun p => by rw [hN]; exact h1 p) n βQ
  let e1 := e0.trans (LinearEquiv.piCurry (Coeff Γ) (fun (k : Fin (N+1)) (_ : Fin (n k)) => Coeff Γ))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨e1.trans (LinearEquiv.piCongrRight fun k => (scal Γ (B1 k)).symm), fun m z => ?_⟩
    rw [he0]
    constructor
    · intro h k
      refine (mem_tensorDegree_iff Γ (B1 k) _ _).mpr fun i => ?_
      change scal Γ (B1 k) ((scal Γ (B1 k)).symm (fun i => e0 z ⟨k, i⟩)) i ∈ _
      rw [LinearEquiv.apply_symm_apply]
      exact h ⟨k, i⟩
    · rintro h ⟨k, i⟩
      have := (mem_tensorDegree_iff Γ (B1 k) _ _).mp (h k) i
      change scal Γ (B1 k) ((scal Γ (B1 k)).symm (fun i => e0 z ⟨k, i⟩)) i ∈ _ at this
      rwa [LinearEquiv.apply_symm_apply] at this
  · refine ⟨e1.trans (LinearEquiv.piCongrRight fun k => (scal Γ (B2 k)).symm), fun m z => ?_⟩
    rw [he0]
    constructor
    · intro h k
      refine (mem_tensorDegree_iff Γ (B2 k) _ _).mpr fun i => ?_
      change scal Γ (B2 k) ((scal Γ (B2 k)).symm (fun i => e0 z ⟨k, i⟩)) i ∈ _
      rw [LinearEquiv.apply_symm_apply]
      exact h ⟨k, i⟩
    · rintro h ⟨k, i⟩
      have := (mem_tensorDegree_iff Γ (B2 k) _ _).mp (h k) i
      change scal Γ (B2 k) ((scal Γ (B2 k)).symm (fun i => e0 z ⟨k, i⟩)) i ∈ _ at this
      rwa [LinearEquiv.apply_symm_apply] at this
  · exact ⟨e0.trans (LinearEquiv.funCongrLeft (Coeff Γ) (Coeff Γ) finSigmaFinEquiv.symm)⟩

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Computation
end
