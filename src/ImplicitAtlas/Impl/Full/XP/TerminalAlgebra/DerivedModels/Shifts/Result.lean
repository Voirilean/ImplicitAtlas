import Mathlib
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.DR.ProjectiveModels.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

/-!
# Shifts in `K(R)`: K-projectivity, quasi-isomorphisms and full faithfulness

The four `Shift*` interface statements of
`ImplicitAtlas.Specs.Full.DR.ProjectiveModels` (bookkeeping of the shifts used in the proof of
Pardon, Lemma A.9.12).  The differential of `C[n]` is `(-1)^n d_C`; since `((-1)^n)^2 = 1` the
sign never affects kernels or images, and it is absorbed into homotopies and primitives.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Shifts

variable {R : Type} [CommRing R]

/-! ## Signs and differentials -/

private theorem sign_sq (n : ℤ) : shiftSign R n * shiftSign R n = 1 := by
  unfold shiftSign
  split <;> simp

private theorem sign_opp {n m : ℤ} (h : n + m = 0) : shiftSign R m = shiftSign R n := by
  have hm : m = -n := by omega
  have hp : parityOf m = parityOf n := by
    subst hm
    unfold parityOf
    rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]
  unfold shiftSign
  rw [hp]

private theorem sign_smul_sign {M : Type*} [AddCommGroup M] [Module R M] (n : ℤ) (x : M) :
    shiftSign R n • shiftSign R n • x = x := by
  rw [smul_smul, sign_sq, one_smul]

private theorem eq_zero_of_sign_smul {M : Type*} [AddCommGroup M] [Module R M] (n : ℤ) {x : M}
    (h : shiftSign R n • x = 0) : x = 0 := by
  have h' := congrArg (fun y : M => shiftSign R n • y) h
  simpa only [sign_smul_sign, smul_zero] using h'

private theorem shift_d (C : Cochains R) (n a b : ℤ) (h : a + 1 = b) (x : C.X (a + n)) :
    (shiftComplex C n).d a b x = shiftSign R n • C.d (a + n) (b + n) x := by
  subst h
  rw [shiftComplex_d]
  rfl

/-! ## Homotopies shift -/

private theorem null_eq {P D : Cochains R} {f : P ⟶ D} (h : ∀ i j : ℤ, P.X i →ₗ[R] D.X j)
    (e : ∀ (i : ℤ) (x : P.X i),
      f.f i x = D.d (i-1) i (h i (i-1) x) + h (i+1) i (P.d i (i+1) x))
    (i j k : ℤ) (hj : j = i - 1) (hk : k = i + 1) (x : P.X i) :
    f.f i x = D.d j i (h i j x) + h k i (P.d i k x) := by
  subst hj hk
  exact e i x

private theorem null_shift {P D : Cochains R} {f : P ⟶ D} (hf : nullChain f) (n : ℤ) :
    nullChain (shiftMap f n) := by
  obtain ⟨h, e⟩ := hf
  refine ⟨fun i j => shiftSign R n • h (i + n) (j + n), fun i x => ?_⟩
  have e1 : (shiftComplex D n).d (i-1) i (shiftSign R n • h (i + n) (i - 1 + n) x) =
      D.d (i - 1 + n) (i + n) (h (i + n) (i - 1 + n) x) := by
    rw [shift_d D n (i-1) i (by omega), (D.d (i - 1 + n) (i + n)).hom.map_smul, sign_smul_sign]
  have e2 : shiftSign R n • h (i + 1 + n) (i + n) ((shiftComplex P n).d i (i+1) x) =
      h (i + 1 + n) (i + n) (P.d (i + n) (i + 1 + n) x) := by
    rw [shift_d P n i (i+1) rfl, (h (i + 1 + n) (i + n)).map_smul, sign_smul_sign]
  exact (null_eq h e (i + n) (i - 1 + n) (i + 1 + n) (by omega) (by omega) x).trans
    (congrArg₂ (fun a b : D.X (i + n) => a + b) e1.symm e2.symm)

/-! ## The double shift -/

/-- `C[n][m] ≅ C` for `n + m = 0`. -/
private def unshift (C : Cochains R) (n m : ℤ) (h : n + m = 0) :
    shiftComplex (shiftComplex C n) m ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => C.XIsoOfEq (show i + m + n = i by omega))
    (fun i j hij => by
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change C.d i (i+1) ((C.XIsoOfEq (show i + m + n = i by omega)).hom x) =
        (C.XIsoOfEq (show i + 1 + m + n = i + 1 by omega)).hom
          ((shiftComplex (shiftComplex C n) m).d i (i+1) x)
      rw [shift_d (shiftComplex C n) m i (i+1) rfl,
        shift_d C n (i + m) (i + 1 + m) (by omega)]
      rw [sign_opp h, sign_smul_sign]
      have h1 := congrArg (fun g => g x)
        (C.XIsoOfEq_hom_comp_d (show i + m + n = i by omega) (i+1))
      have h2 := congrArg (fun g => g x)
        (C.d_comp_XIsoOfEq_hom (show i + 1 + m + n = i + 1 by omega) (i + m + n))
      exact h1.trans h2.symm)

private theorem unshift_natural {C D : Cochains R} (u : C ⟶ D) (n m : ℤ) (h : n + m = 0) :
    shiftMap (shiftMap u n) m ≫ (unshift D n m h).hom = (unshift C n m h).hom ≫ u := by
  apply HomologicalComplex.hom_ext
  intro i
  exact HomologicalComplex.XIsoOfEq_hom_naturality u (show i + m + n = i by omega)

private theorem unshift_triangle (C : Cochains R) (n : ℤ) :
    shiftMap (unshift C n (-n) (by omega)).inv n ≫
      (unshift (shiftComplex C n) (-n) n (by omega)).hom = 𝟙 (shiftComplex C n) := by
  apply HomologicalComplex.hom_ext
  intro i
  change (C.XIsoOfEq (show i + n + -n + n = i + n by omega)).inv ≫
    (C.XIsoOfEq (show i + n + -n + n = i + n by omega)).hom = 𝟙 (C.X (i + n))
  exact Iso.inv_hom_id _

/-! ## Acyclicity is shift invariant -/

private theorem subsingleton_iff (C : Cochains R) (i j k : ℤ) (hi : i + 1 = j) (hk : j + 1 = k) :
    Subsingleton ↥(C.homology j) ↔
      ∀ z : C.X j, C.d j k z = 0 → ∃ y : C.X i, C.d i j y = z := by
  have hz : Subsingleton ↥(C.homology j) ↔ IsZero (C.homology j) :=
    ⟨fun _ => ModuleCat.isZero_of_subsingleton _, fun h => ⟨fun a b => by
      have h0 : ∀ c : C.homology j, c = 0 := fun c =>
        congrArg (fun φ : C.homology j ⟶ C.homology j => φ c) (h.eq_of_src (𝟙 _) 0)
      rw [h0 a, h0 b]⟩⟩
  rw [hz, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' C i j k (by simp; omega) (by simp; omega),
    ShortComplex.moduleCat_exact_iff]
  rfl

private theorem acyclic_shift {D : Cochains R} (hD : ∀ i : ℤ, Subsingleton ↥(D.homology i))
    (n i : ℤ) : Subsingleton ↥((shiftComplex D n).homology i) := by
  rw [subsingleton_iff (shiftComplex D n) (i-1) i (i+1) (by omega) rfl]
  intro z hz
  rw [shift_d D n i (i+1) rfl] at hz
  have hz' := eq_zero_of_sign_smul n hz
  obtain ⟨y, hy⟩ := (subsingleton_iff D (i - 1 + n) (i + n) (i + 1 + n) (by omega) (by omega)).1
    (hD (i + n)) z hz'
  refine ⟨shiftSign R n • y, ?_⟩
  rw [shift_d D n (i-1) i (by omega), (D.d (i - 1 + n) (i + n)).hom.map_smul, sign_smul_sign]
  exact hy

/-! ## The four statements -/

theorem shiftKProjective : ShiftKProjectiveStatement R := by
  intro P n hP D hD f
  have hg : nullChain ((unshift P n (-n) (by omega)).inv ≫ shiftMap f (-n)) :=
    hP (shiftComplex D (-n)) (acyclic_shift hD (-n)) _
  have h2 := nullChain_comp_right (null_shift hg n) (unshift D (-n) n (by omega)).hom
  have e : shiftMap ((unshift P n (-n) (by omega)).inv ≫ shiftMap f (-n)) n ≫
      (unshift D (-n) n (by omega)).hom = f := by
    rw [shiftMap_comp, Category.assoc, unshift_natural f (-n) n (by omega), ← Category.assoc,
      unshift_triangle, Category.id_comp]
  rwa [e] at h2

theorem shiftQuasiIso : ShiftQuasiIsoStatement R := by
  intro C D u n hu
  obtain ⟨h1, h2⟩ := (quasi_iff_cycle_criteria u).1 hu
  have crit : ∀ i j k : ℤ, i + 1 = j → j + 1 = k →
      (∀ a : C.X j, C.d j k a = 0 → (∃ b : D.X i, D.d i j b = u.f j a) →
        ∃ a' : C.X i, C.d i j a' = a) ∧
      (∀ b : D.X j, D.d j k b = 0 →
        ∃ a : C.X j, C.d j k a = 0 ∧ ∃ b' : D.X i, u.f j a + D.d i j b' = b) := by
    intro i j k hi hk
    obtain rfl : i = j - 1 := by omega
    subst hk
    exact ⟨h1 j, h2 j⟩
  apply (quasi_iff_cycle_criteria (shiftMap u n)).2
  constructor
  · intro m a ha hb
    obtain ⟨b, hb⟩ := hb
    rw [shift_d C n m (m+1) rfl] at ha
    have ha' := eq_zero_of_sign_smul n ha
    rw [shift_d D n (m-1) m (by omega)] at hb
    obtain ⟨a', ha''⟩ := (crit (m - 1 + n) (m + n) (m + 1 + n) (by omega) (by omega)).1 a ha'
      ⟨shiftSign R n • b, by
        rw [(D.d (m - 1 + n) (m + n)).hom.map_smul]
        exact hb⟩
    refine ⟨shiftSign R n • a', ?_⟩
    rw [shift_d C n (m-1) m (by omega), (C.d (m - 1 + n) (m + n)).hom.map_smul, sign_smul_sign]
    exact ha''
  · intro m b hb
    rw [shift_d D n m (m+1) rfl] at hb
    have hb' := eq_zero_of_sign_smul n hb
    obtain ⟨a, ha, b', hab⟩ :=
      (crit (m - 1 + n) (m + n) (m + 1 + n) (by omega) (by omega)).2 b hb'
    refine ⟨a, ?_, shiftSign R n • b', ?_⟩
    · rw [shift_d C n m (m+1) rfl, ha, smul_zero]
    · rw [shift_d D n (m-1) m (by omega), (D.d (m - 1 + n) (m + n)).hom.map_smul, sign_smul_sign]
      exact hab

private theorem null_of_null_shift {P D : Cochains R} {f : P ⟶ D} {n : ℤ}
    (hf : nullChain (shiftMap f n)) : nullChain f := by
  have h := nullChain_comp_left (unshift P n (-n) (by omega)).inv
    (nullChain_comp_right (null_shift hf (-n)) (unshift D n (-n) (by omega)).hom)
  rwa [unshift_natural f n (-n) (by omega), Iso.inv_hom_id_assoc] at h

private theorem shift_surjective {P D : Cochains R} (n : ℤ)
    (f' : shiftComplex P n ⟶ shiftComplex D n) : ∃ f : P ⟶ D, shiftMap f n = f' := by
  refine ⟨(unshift P n (-n) (by omega)).inv ≫ shiftMap f' (-n) ≫
    (unshift D n (-n) (by omega)).hom, ?_⟩
  apply HomologicalComplex.hom_ext
  intro i
  have key : ∀ (j : ℤ) (_ : j = i) (h : j + n = i + n),
      (P.XIsoOfEq h).inv ≫ f'.f j ≫ (D.XIsoOfEq h).hom = f'.f i := by
    intro j hj h
    subst hj
    simp [HomologicalComplex.XIsoOfEq]
    exact Category.comp_id _
  exact key (i + n + -n) (by omega) (by omega)

theorem shiftKHom : ShiftKHomStatement R := by
  intro P D n
  refine ⟨fun f g => ?_, fun f' => ?_⟩
  · have e : shiftMap f n - shiftMap g n = shiftMap (f - g) n :=
      HomologicalComplex.hom_ext _ _ fun _ => rfl
    unfold Homotopic
    rw [e]
    exact ⟨fun h => null_shift h n, fun h => null_of_null_shift h⟩
  · obtain ⟨f, hf⟩ := shift_surjective n f'
    refine ⟨f, ?_⟩
    rw [hf]
    exact homotopic_refl f'

private def zeroIso (D : Cochains R) : shiftComplex D 0 ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => D.XIsoOfEq (show i + 0 = i by omega))
    (fun i j hij => by
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change D.d i (i+1) ((D.XIsoOfEq (show i + 0 = i by omega)).hom x) =
        (D.XIsoOfEq (show i + 1 + 0 = i + 1 by omega)).hom ((shiftComplex D 0).d i (i+1) x)
      have hs : shiftSign R 0 = 1 := by simp [shiftSign, parityOf]
      rw [shift_d D 0 i (i+1) rfl, hs, one_smul]
      have h1 := congrArg (fun g => g x) (D.XIsoOfEq_hom_comp_d (show i + 0 = i by omega) (i+1))
      have h2 := congrArg (fun g => g x)
        (D.d_comp_XIsoOfEq_hom (show i + 1 + 0 = i + 1 by omega) (i + 0))
      exact h1.trans h2.symm)

theorem kProjectiveAllShifts : KProjectiveAllShiftsStatement R := by
  intro P
  constructor
  · intro hP D hD n f
    exact hP _ (acyclic_shift hD n) f
  · intro h D hD f
    have h0 := nullChain_comp_right (h D hD 0 (f ≫ (zeroIso D).inv)) (zeroIso D).hom
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h0

/-- The four shift statements of the K-projective interface. -/
theorem shifts_main (R : Type) [CommRing R] :
    ShiftKProjectiveStatement R ∧ ShiftQuasiIsoStatement R ∧ ShiftKHomStatement R ∧
      KProjectiveAllShiftsStatement R :=
  ⟨shiftKProjective, shiftQuasiIso, shiftKHom, kProjectiveAllShifts⟩

end ImplicitAtlas.Full.DR.Shifts
