import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.VA.VirtualScalars.ChainCoeff
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.Basic

/-! # Degreewise freeness of the virtual cochains (Pardon v6, end of Definition 4.2.7)

The twisted fixed chains are the invariants of a signed permutation module on the
relative singular simplices: the group permutes the simplices not contained in the
subspace and acts on the obstruction line by a sign.  Since the group order is a
unit, these invariants are free on the signed orbit sums of the orbits whose
stabilizers act trivially.  Regrading, mapping cones and the direct sum of flag
columns preserve degreewise freeness.
-/
open CategoryTheory
open scoped TensorProduct DirectSum
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.SmallChains

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Invariants of signed permutation modules -/

section SignedPermutation

variable (R : Type) [CommRing R] {Γ T : Type} [Group Γ] [Finite Γ] [MulAction Γ T]

/-- The invariants of the permutation module on `T` twisted by the character `χ`. -/
def signedFixed (χ : Γ →* R) : Submodule R (T →₀ R) where
  carrier := {x | ∀ g t, χ g * x (g⁻¹ • t) = x t}
  zero_mem' := fun g t => by simp
  add_mem' := by
    intro x y hx hy g t
    simp only [Finsupp.add_apply, mul_add, hx g t, hy g t]
  smul_mem' := by
    intro r x hx g t
    simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hx g t]

/-- If a sign `χ h = -1` differs from `1`, the order of `h` is even, so `2` is a unit. -/
theorem two_unit_of_sign (χ : Γ →* R) (h : Γ) (hh : χ h = -1) (hne : χ h ≠ 1)
    (hΓ : IsUnit ((Nat.card Γ : ℕ) : R)) : IsUnit (2 : R) := by
  have hpow : (-1 : R) ^ orderOf h = 1 := by
    rw [← hh, ← map_pow, pow_orderOf_eq_one, map_one]
  have heven : Even (orderOf h) := by
    rcases Nat.even_or_odd (orderOf h) with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hpow
      exact absurd (hh.trans hpow) hne
  obtain ⟨m, hm⟩ : 2 ∣ Nat.card Γ := (heven.two_dvd).trans (orderOf_dvd_natCard h)
  rw [hm, Nat.cast_mul, Nat.cast_ofNat] at hΓ
  exact isUnit_of_mul_isUnit_left hΓ

theorem signedFixed_free (χ : Γ →* R) (hχ : ∀ g, χ g = 1 ∨ χ g = -1)
    (hΓ : IsUnit ((Nat.card Γ : ℕ) : R)) : Module.Free R (signedFixed R (T := T) χ) := by
  classical
  let Ω := MulAction.orbitRel.Quotient Γ T
  let rep : Ω → T := Quotient.out
  have hrep : ∀ ω : Ω, (Quotient.mk'' (rep ω) : Ω) = ω := fun ω => Quotient.out_eq' ω
  have horb : ∀ (ω ω' : Ω) (g : Γ), g • rep ω = rep ω' → ω' = ω := by
    intro ω ω' g hg
    have h1 : (Quotient.mk'' (rep ω') : Ω) = Quotient.mk'' (rep ω) :=
      Quotient.sound' (show MulAction.orbitRel Γ T (rep ω') (rep ω) from ⟨g, hg⟩)
    exact (hrep ω').symm.trans (h1.trans (hrep ω))
  have hex : ∀ t : T, ∃ g : Γ, g • rep (Quotient.mk'' t) = t := by
    intro t
    have h' : MulAction.orbitRel Γ T (rep (Quotient.mk'' t)) t :=
      Quotient.exact' (hrep (Quotient.mk'' t : Ω))
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h'
    refine ⟨g⁻¹, ?_⟩
    have hg' : g • t = rep (Quotient.mk'' t) := hg
    rw [← hg', inv_smul_smul]
  let good : Ω → Prop := fun ω => ∀ g : Γ, g • rep ω = rep ω → χ g = 1
  let G := {ω : Ω // good ω}
  have hinj : Function.Injective (fun ω : G => rep ω.1) := fun a b h =>
    Subtype.ext (Quotient.out_injective h)
  let φ : signedFixed R (T := T) χ →ₗ[R] (G →₀ R) :=
    (Finsupp.lcomapDomain (fun ω : G => rep ω.1) hinj).comp (signedFixed R (T := T) χ).subtype
  have φ_apply : ∀ (x : signedFixed R (T := T) χ) (ω : G), φ x ω = x.1 (rep ω.1) :=
    fun _ _ => rfl
  have φinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : ∀ ω : Ω, x.1 (rep ω) = 0 := by
      intro ω
      by_cases hg : good ω
      · exact (φ_apply x ⟨ω, hg⟩).symm.trans (by rw [hx]; rfl)
      · simp only [good, not_forall] at hg
        obtain ⟨h, hstab, hne⟩ := hg
        have hm : χ h = -1 := (hχ h).resolve_left hne
        have h2 := x.2 h (rep ω)
        have hstab' : h⁻¹ • rep ω = rep ω := by rw [inv_smul_eq_iff, hstab]
        rw [hstab', hm] at h2
        have h3 : (2 : R) * x.1 (rep ω) = 0 := by linear_combination (-1 : R) * h2
        exact (two_unit_of_sign R χ h hm hne hΓ).mul_right_inj.mp
          (h3.trans (mul_zero _).symm)
    apply Subtype.ext
    ext t
    obtain ⟨g, hg⟩ := hex t
    have h2 := x.2 g t
    have e : g⁻¹ • t = rep (Quotient.mk'' t) := by rw [inv_smul_eq_iff, hg]
    rw [e, h0, mul_zero] at h2
    exact h2.symm
  have φsurj : Function.Surjective φ := by
    have key : ∀ ω : G, Finsupp.single ω (1 : R) ∈ LinearMap.range φ := by
      intro ω
      let e : T → R := fun t => if ht : ∃ g : Γ, g • rep ω.1 = t then χ ht.choose else 0
      have wd : ∀ g g' : Γ, g • rep ω.1 = g' • rep ω.1 → χ g = χ g' := by
        intro g g' h
        have hs : (g'⁻¹ * g) • rep ω.1 = rep ω.1 := by rw [mul_smul, h, inv_smul_smul]
        have h1 := ω.2 _ hs
        calc χ g = χ (g' * (g'⁻¹ * g)) := by rw [mul_inv_cancel_left]
          _ = χ g' := by rw [map_mul, h1, mul_one]
      have e_orbit : ∀ g : Γ, e (g • rep ω.1) = χ g := by
        intro g
        have ht : ∃ g' : Γ, g' • rep ω.1 = g • rep ω.1 := ⟨g, rfl⟩
        simp only [e, dif_pos ht]
        exact wd _ _ ht.choose_spec
      have e_off : ∀ t, (¬ ∃ g : Γ, g • rep ω.1 = t) → e t = 0 := fun t ht => dif_neg ht
      have hfin : (Set.range fun g : Γ => g • rep ω.1).Finite := Set.finite_range _
      let y : T →₀ R := Finsupp.onFinset hfin.toFinset e (fun t ht => by
        rw [Set.Finite.mem_toFinset]
        by_contra h
        exact ht (e_off t h))
      have yv : ∀ t, y t = e t := fun _ => rfl
      have hy : y ∈ signedFixed R (T := T) χ := by
        intro g t
        rw [yv, yv]
        by_cases ht : ∃ k : Γ, k • rep ω.1 = t
        · obtain ⟨k, rfl⟩ := ht
          rw [← mul_smul, e_orbit, e_orbit, ← map_mul, mul_inv_cancel_left]
        · have ht' : ¬ ∃ k : Γ, k • rep ω.1 = g⁻¹ • t := by
            rintro ⟨k, hk⟩
            exact ht ⟨g * k, by rw [mul_smul, hk, smul_inv_smul]⟩
          rw [e_off _ ht', e_off _ ht, mul_zero]
      refine ⟨⟨y, hy⟩, ?_⟩
      ext ω'
      rw [φ_apply]
      change e (rep ω'.1) = _
      by_cases h : ω' = ω
      · rw [h, Finsupp.single_eq_same]
        have h1 := e_orbit 1
        rw [one_smul, map_one] at h1
        exact h1
      · rw [Finsupp.single_apply, if_neg (fun e' => h e'.symm), e_off]
        rintro ⟨g, hg⟩
        exact h (Subtype.ext (horb _ _ g hg))
    intro c
    have hc : c ∈ LinearMap.range φ := by
      refine Finsupp.induction_linear (p := fun c => c ∈ LinearMap.range φ) c
        (zero_mem _) (fun a b ha hb => add_mem ha hb) (fun ω r => ?_)
      have e : Finsupp.single ω r = r • Finsupp.single ω (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ _ (key ω)
    exact hc
  exact Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨φinj, φsurj⟩).symm

/-- The same freeness after tensoring with the dual of a free line on which the group
acts by the sign `χ`. -/
theorem fixedTerm_free {M L : ModuleCat.{0} R} (b : M ≃ₗ[R] (T →₀ R))
    (a : Γ → (M →ₗ[R] M)) (hb : ∀ g x t, b (a g x) t = b x (g⁻¹ • t))
    (l : L ≃ₗ[R] R) (χ : Γ →* R) (hχ : ∀ g, χ g = 1 ∨ χ g = -1)
    (δ : Γ → Module.End R (Module.Dual R L)) (hδ : ∀ g φ, δ g φ = χ g • φ)
    (hΓ : IsUnit ((Nat.card Γ : ℕ) : R)) :
    Module.Free R (fixedTerm R M L Γ (fun g => TensorProduct.map (a g) (δ g))) := by
  let ψ : Module.Dual R L ≃ₗ[R] R := l.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  let E : (M ⊗[R] Module.Dual R L) ≃ₗ[R] M :=
    (TensorProduct.congr (LinearEquiv.refl R M) ψ).trans (TensorProduct.rid R M)
  have Etmul : ∀ (m : M) (φ : Module.Dual R L), E (m ⊗ₜ φ) = ψ φ • m := fun _ _ => rfl
  have E_int : ∀ g (z : M ⊗[R] Module.Dual R L),
      E (TensorProduct.map (a g) (δ g) z) = χ g • a g (E z) := by
    intro g z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m φ =>
      rw [TensorProduct.map_tmul, Etmul, Etmul, hδ, map_smul, smul_eq_mul, map_smul, mul_smul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  have hmap : (fixedTerm R M L Γ (fun g => TensorProduct.map (a g) (δ g))).map
      ((E.trans b : (M ⊗[R] Module.Dual R L) ≃ₗ[R] (T →₀ R)) :
        (M ⊗[R] Module.Dual R L) →ₗ[R] (T →₀ R)) = signedFixed R (T := T) χ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro g t
      have h1 := congrArg (fun w => b (E w) t) (hx g)
      simp only [E_int, map_smul, Finsupp.smul_apply, smul_eq_mul, hb] at h1
      exact h1
    · intro hy
      refine ⟨E.symm (b.symm y), ?_, ?_⟩
      · intro g
        apply E.injective
        rw [E_int, E.apply_symm_apply]
        apply b.injective
        ext t
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hb, b.apply_symm_apply]
        exact hy g t
      · change b (E (E.symm (b.symm y))) = y
        rw [E.apply_symm_apply, b.apply_symm_apply]
  haveI := signedFixed_free R (T := T) χ hχ hΓ
  exact Module.Free.of_equiv
    (((E.trans b).submoduleMap _).trans (LinearEquiv.ofEq _ _ hmap)).symm

end SignedPermutation

/-! ## The sign of the group action on the obstruction line -/

variable (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0, 0} ι) (I : Finset ι)

/-- Two mutually inverse scalar actions on a free generator have inverse scalars. -/
theorem scalar_mul_eq_one {K M : Type} [CommRing K] [AddCommGroup M] {_ : Module K M}
    (f g : M →ₗ[K] M) (m m' : K) (a : M) (hf : ∀ x, f x = m • x) (hg : ∀ x, g x = m' • x)
    (hcomp : f (g a) = a) (ha : Function.Injective fun s : K => s • a) : m' * m = 1 := by
  apply ha
  change (m' * m) • a = (1 : K) • a
  rw [one_smul, mul_smul, ← hf, ← map_smul, ← hg]
  exact hcomp

theorem obs_sign (g : GA.Gamma L I) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
      ∀ c : GA.ObsLine L I R, (GA.obsLineAction (R := R) L I g).hom c = (m : R) • c := by
  obtain ⟨m, hmZ, hmR⟩ := GA.Impl.ScalarOrient.scalar_of_good ℤ R _ _
    (GA.Impl.ScalarOrient.good_obs ℤ R L I) (GA.rhoMap L I g) (GA.rhoMap_mapsTo L I g)
  obtain ⟨m', hm'Z, -⟩ := GA.Impl.ScalarOrient.scalar_of_good ℤ R _ _
    (GA.Impl.ScalarOrient.good_obs ℤ R L I) (GA.rhoMap L I g⁻¹) (GA.rhoMap_mapsTo L I g⁻¹)
  obtain ⟨a, _, _, ha, _⟩ := GA.Impl.ScalarOrient.good_obs ℤ R L I
  have hcomp : (GA.obsLineAction (R := ℤ) L I g).hom
      ((GA.obsLineAction (R := ℤ) L I g⁻¹).hom a) = a := by
    have h := GA.obsLineAction_mul (R := ℤ) L I g g⁻¹
    rw [mul_inv_cancel, GA.obsLineAction_one] at h
    exact (ConcreteCategory.congr_hom h a).symm
  have hmm : m' * m = 1 := scalar_mul_eq_one
    (GA.obsLineAction (R := ℤ) L I g).hom (GA.obsLineAction (R := ℤ) L I g⁻¹).hom
    m m' a hmZ hm'Z hcomp ha.1
  refine ⟨m, Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm m m').trans hmm), fun c => ?_⟩
  rw [← eq_intCast (algebraMap ℤ R) m]
  exact hmR c

/-- The obstruction action is given by a `±1` valued character. -/
theorem obs_char [DecidableEq ι] :
    ∃ χ : GA.Gamma L I →* R, (∀ g, χ g = 1 ∨ χ g = -1) ∧
      ∀ g (c : GA.ObsLine L I R), (GA.obsLineAction (R := R) L I g).hom c = χ g • c := by
  obtain ⟨l⟩ := VA.PartialPurity.obsLine_free L I R
  choose m hm hact using obs_sign R L I
  have hfaith : ∀ r s : R, (∀ c : GA.ObsLine L I R, r • c = s • c) → r = s := by
    intro r s h
    have h1 := congrArg l (h (l.symm 1))
    simpa using h1
  refine ⟨{ toFun := fun g => (m g : R), map_one' := ?_, map_mul' := ?_ }, ?_, hact⟩
  · apply hfaith
    intro c
    rw [← hact, GA.obsLineAction_one, one_smul]
    rfl
  · intro g h
    apply hfaith
    intro c
    have h1 : (GA.obsLineAction (R := R) L I (g * h)).hom c =
        (GA.obsLineAction (R := R) L I g).hom ((GA.obsLineAction (R := R) L I h).hom c) := by
      rw [GA.obsLineAction_mul]
      rfl
    rw [hact, hact, hact] at h1
    rw [mul_smul]
    exact h1
  · intro g
    rcases hm g with e | e
    · left
      show ((m g : ℤ) : R) = 1
      rw [e, Int.cast_one]
    · right
      show ((m g : ℤ) : R) = -1
      rw [e, Int.cast_neg, Int.cast_one]

/-! ## Fixed relative chains are free -/

theorem fixedChains_free [DecidableEq ι] (hL : GA.UnitsAt L R) {Y : Type} [TopologicalSpace Y]
    (B : Set Y) (f : GA.Gamma L I → C(Y, Y)) (hf : ∀ g, Set.MapsTo (f g) B B)
    (h1 : ∀ y, f 1 y = y) (hm : ∀ g h y, f (g * h) y = f g (f h y))
    (ρ : GA.Gamma L I → (HA.singularPair R B ⟶ HA.singularPair R B))
    (hρ : ∀ g, ρ g = HA.pairMap R B B (f g) (hf g)) (n : ℕ) :
    Module.Free R ((fixedChains R L I (HA.singularPair R B) ρ).X n) := by
  classical
  let s : Set (C(Pt n, Y)) := {σ | ¬ ∀ p, σ p ∈ B}
  have hff : ∀ g y, f g⁻¹ (f g y) = y := fun g y => by rw [← hm, inv_mul_cancel, h1]
  have hff' : ∀ g y, f g (f g⁻¹ y) = y := fun g y => by rw [← hm, mul_inv_cancel, h1]
  letI : MulAction (GA.Gamma L I) s :=
    { smul := fun g σ => ⟨(f g).comp σ.1, fun h => σ.2 fun p => by
        have h2 : f g⁻¹ (f g (σ.1 p)) ∈ B := hf g⁻¹ (h p)
        rwa [hff] at h2⟩
      one_smul := fun σ => Subtype.ext (ContinuousMap.ext fun p => h1 _)
      mul_smul := fun g h σ => Subtype.ext (ContinuousMap.ext fun p => hm _ _ _) }
  let β : (C(Pt n, Y) →₀ R) →ₗ[R] (s →₀ R) := Finsupp.lsubtypeDomain s
  let p : (C(Pt n, Y) →₀ R) →ₗ[R] (HA.singularPair R B).X n :=
    ((HA.singularPairProj R B).f n).hom
  have hp : Function.Surjective p := VA.pairProj_surjective R B n
  have hβ : Function.Surjective β := by
    intro y
    refine ⟨Finsupp.mapDomain Subtype.val y, ?_⟩
    ext σ
    change Finsupp.mapDomain Subtype.val y σ.1 = y σ
    exact Finsupp.mapDomain_apply Subtype.val_injective y σ
  let incl : C(↥B, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let ic : (C(Pt n, ↥B) →₀ R) →ₗ[R] (C(Pt n, Y) →₀ R) := push R n incl
  have hrange : LinearMap.range ic = LinearMap.ker β := by
    apply le_antisymm
    · rintro x ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      change β (ic z) = 0
      refine chain_induction R n (X := ↥B) (P := fun z => β (ic z) = 0) ?_ ?_ ?_ z
      · show β (ic 0) = 0
        rw [map_zero, map_zero]
      · intro a c ha hc
        show β (ic (a + c : C(Pt n, ↥B) →₀ R)) = 0
        have e : ic (a + c : C(Pt n, ↥B) →₀ R) = ic a + ic c := map_add ic _ _
        rw [e, map_add, ha, hc, add_zero]
      · intro σ a
        have e : ic (single R σ a) = Finsupp.single (incl.comp σ) a := push_single R n incl σ a
        show β (ic (single R σ a)) = 0
        rw [e]
        ext τ
        change Finsupp.single (incl.comp σ) a τ.1 = 0
        rw [Finsupp.single_apply, if_neg]
        intro e
        apply τ.2
        intro q
        rw [← e]
        exact (σ q).2
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have key : ∀ σ ∈ x.support, (Finsupp.single σ (x σ) : C(Pt n, Y) →₀ R) ∈
          LinearMap.range ic := by
        intro σ hσ
        have hB : ∀ q, σ q ∈ B := by
          by_contra hno
          have h0 := DFunLike.congr_fun hx (⟨σ, hno⟩ : s)
          exact (Finsupp.mem_support_iff.mp hσ) h0
        let σ' : C(Pt n, ↥B) := ⟨fun q => ⟨σ q, hB q⟩, σ.continuous.subtype_mk _⟩
        refine ⟨single R σ' (x σ), ?_⟩
        exact (push_single R n incl σ' (x σ)).trans rfl
      have h2 := Submodule.sum_mem (LinearMap.range ic) key
      have e : (∑ σ ∈ x.support, Finsupp.single σ (x σ)) = x := Finsupp.sum_single x
      rw [e] at h2
      exact h2
  have hk : LinearMap.ker p = LinearMap.ker β := (VA.ker_pairProj R B n).trans hrange
  let b : (HA.singularPair R B).X n ≃ₗ[R] (s →₀ R) :=
    (p.quotKerEquivOfSurjective hp).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans (β.quotKerEquivOfSurjective hβ))
  have hbp : ∀ x, b (p x) = β x := by
    intro x
    have e : (p.quotKerEquivOfSurjective hp).symm (p x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    change (β.quotKerEquivOfSurjective hβ) (Submodule.quotEquivOfEq _ _ hk
      ((p.quotKerEquivOfSurjective hp).symm (p x))) = β x
    rw [e, Submodule.quotEquivOfEq_mk]
    rfl
  let pushF : GA.Gamma L I → ((C(Pt n, Y) →₀ R) →ₗ[R] (C(Pt n, Y) →₀ R)) :=
    fun g => push R n (f g)
  let a : GA.Gamma L I → ((HA.singularPair R B).X n →ₗ[R] (HA.singularPair R B).X n) :=
    fun g => ((ρ g).f n).hom
  have hap : ∀ g x, a g (p x) = p (pushF g x) := by
    intro g x
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom (HA.pairMap_proj R B B (f g) (hf g)) n) x
    change ((ρ g).f n).hom (p x) = _
    rw [hρ]
    exact h
  have hpush : ∀ g (y : C(Pt n, Y) →₀ R) (t : s), β (pushF g y) t = β y (g⁻¹ • t) := by
    intro g y t
    change pushF g y t.1 = y ((f g⁻¹).comp t.1)
    have key : (Finsupp.lapply t.1 : (C(Pt n, Y) →₀ R) →ₗ[R] R).comp (pushF g) =
        Finsupp.lapply ((f g⁻¹).comp t.1) := by
      refine Finsupp.lhom_ext fun σ c => ?_
      have e : pushF g (Finsupp.single σ c) = Finsupp.single ((f g).comp σ) c :=
        push_single R n (f g) σ c
      rw [LinearMap.comp_apply, e, Finsupp.lapply_apply, Finsupp.lapply_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · intro e
        rw [← e]
        exact ContinuousMap.ext fun q => (hff g (σ q)).symm
      · intro e
        rw [e]
        exact ContinuousMap.ext fun q => hff' g (t.1 q)
    exact LinearMap.congr_fun key y
  have hb : ∀ g x t, b (a g x) t = b x (g⁻¹ • t) := by
    intro g x t
    obtain ⟨y, rfl⟩ := hp x
    rw [hap, hbp, hbp]
    exact hpush g y t
  obtain ⟨l⟩ := VA.PartialPurity.obsLine_free L I R
  obtain ⟨χ, hχ, hact⟩ := obs_char R L I
  have hinv : ∀ g, χ g⁻¹ = χ g := by
    intro g
    have h : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rcases hχ g with e | e <;> rw [e] at h ⊢
    · rwa [one_mul] at h
    · rw [neg_one_mul] at h
      rw [← h, neg_neg]
  have hδ : ∀ g φ, dualObs R L I g φ = χ g • φ := by
    intro g φ
    refine LinearMap.ext fun c => ?_
    change φ ((GA.obsLineAction (R := R) L I g⁻¹).hom c) = χ g * φ c
    rw [hact, hinv, map_smul, smul_eq_mul]
  have hΓ : IsUnit ((Nat.card (GA.Gamma L I) : ℕ) : R) := by
    rw [Nat.card_eq_fintype_card]
    exact GA.label_unitsAtGamma L I R hL
  exact fixedTerm_free R (T := s) b a hb l χ hχ (dualObs R L I) hδ hΓ

/-! ## Regrading and the direct sum of flag columns -/

theorem regrade_free (m : ℤ) (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (h : ∀ n, Module.Free R (C.X n)) (q : ℤ) :
    Module.Free R (((HA.regradeFunctor R m).obj C).X q) := by
  change Module.Free R ((C.extend (ImplicitAtlas.chainIndex m)).X q)
  by_cases hq : ∃ n, (ImplicitAtlas.chainIndex m).f n = q
  · obtain ⟨n, hn⟩ := hq
    haveI := h n
    exact Module.Free.of_equiv
      (C.extendXIso (ImplicitAtlas.chainIndex m) hn).toLinearEquiv.symm
  · have hz := C.isZero_extend_X (ImplicitAtlas.chainIndex m) q fun n hn => hq ⟨n, hn⟩
    have h0 : 𝟙 ((C.extend (ImplicitAtlas.chainIndex m)).X q) = 0 := hz.eq_of_src _ _
    haveI : Subsingleton ((C.extend (ImplicitAtlas.chainIndex m)).X q) := ⟨fun a b => by
      have e : ∀ z : (C.extend (ImplicitAtlas.chainIndex m)).X q, z = 0 := fun z =>
        ConcreteCategory.congr_hom h0 z
      rw [e a, e b]⟩
    exact Module.Free.of_subsingleton R _

theorem directSum_free {κ : Type} (M : κ → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (h : ∀ i, Module.Free R (M i)) : Module.Free R (⨁ i, M i) := by
  classical
  haveI := h
  exact Module.Free.of_basis (DFinsupp.basis fun i => Module.Free.chooseBasis R (M i))

theorem flagSum_free {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram R S)
    (h : ∀ (a b : S) (hab : a ≤ b) (n : ℤ), Module.Free R ((F.obj a b hab).X n)) (q : ℤ) :
    Module.Free R (HA.flagSum F q) :=
  directSum_free R _ fun _ => directSum_free R _ fun _ => h _ _ _ _

/-! ## The statement -/

theorem proved : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (_h : GA.UnitsAt A.lab R), VirtualFreeStatement A R := by
  intro X _ _ _ ι _ _ d A R _ _ u
  have htw : ∀ (I J : Finset ι) (K : KSet X) (n : ℕ),
      Module.Free R ((twistedChains A R I J K).X n) := fun I J K n =>
    fixedChains_free R A.lab Finset.univ u (supp A I J K)ᶜ
      (fun g => ⟨deformAct A I J g, continuous_deformAct A I J g⟩)
      (fun g p hp h => hp ((deformAct_mem_supp_iff A I J g K p).mp h))
      (fun y => deformAct_one A I J y) (fun g h y => deformAct_mul A I J g h y)
      (deformChainAct A R I J K) (fun _ => rfl) n
  have hbc : ∀ (I J : Finset ι) (K : KSet X) (n : ℕ),
      Module.Free R ((boundaryChains A R I J K).X n) := fun I J K n =>
    fixedChains_free R A.lab Finset.univ u (boundarySupport A I J K)ᶜ (fun g => boundaryAct A I J g)
      (fun g p hp h => hp ((deformAct_mem_supp_iff A I J g K p.val).mp h))
      (fun y => Subtype.ext (deformAct_one A I J y.val))
      (fun g h y => Subtype.ext (deformAct_mul A I J g h y.val))
      (boundaryChainAct A R I J K) (fun _ => rfl) n
  have hvec : ∀ (I : Finset ι) (n : ℕ), Module.Free R ((vectorChains R A.lab I).X n) :=
    fun I n =>
    fixedChains_free R A.lab I u ({0}ᶜ : Set (GA.E A.lab I)) (fun g => GA.rhoMap A.lab I g)
      (fun g => GA.rhoMap_mapsTo A.lab I g)
      (fun y => by show GA.rhoMap A.lab I 1 y = y; rw [GA.rhoMap_one]; rfl)
      (fun g h y => by
        show GA.rhoMap A.lab I (g * h) y = GA.rhoMap A.lab I g (GA.rhoMap A.lab I h y)
        rw [GA.rhoMap_mul]; rfl)
      (vectorAction R A.lab I) (fun _ => rfl) n
  have hrel : ∀ (I J : Finset ι) (K : KSet X) (q : ℤ),
      Module.Free R (((partialRel A R I J).obj K).X q) := fun I J K q =>
    regrade_free R _ _ (htw I J K) q
  have hbd : ∀ (I J : Finset ι) (K : KSet X) (q : ℤ),
      Module.Free R (((boundaryK A R I J).obj K).X q) := fun I J K q =>
    regrade_free R _ _ (hbc I J K) q
  have habs : ∀ (I J : Finset ι) (K : KSet X) (q : ℤ),
      Module.Free R (((partialAbs A R I J).obj K).X q) := by
    intro I J K q
    haveI := hbd I J K (q + 1)
    haveI := hrel I J K q
    exact inferInstanceAs (Module.Free R
      (↥(((boundaryK A R I J).obj K).X (q + 1)) × ↥(((partialRel A R I J).obj K).X q)))
  refine ⟨fun K q => ⟨?_, ?_⟩, fun I J _ K q => ⟨hrel I J K q, habs I J K q⟩,
    fun I J _ K q => hbd I J K q, fun I q => regrade_free R _ _ (hvec I) q⟩
  · exact flagSum_free R (relDiagram A R u K) (fun a b _ n => hrel a b K n) q
  · exact flagSum_free R (absDiagram A R u K) (fun a b _ n => habs a b K n) q

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness
