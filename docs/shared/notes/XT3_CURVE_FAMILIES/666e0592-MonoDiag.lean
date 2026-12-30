import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSample
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic

-- file: CoverPeriod
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {F : Type*} (P : Equiv.Perm F)

theorem perm_iterate (n : ℕ) (i : F) : (P ^ n) i = (P : F → F)^[n] i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,Function.iterate_succ_apply]
    exact ih (P i)

def degreeAt (i : F) := Function.minimalPeriod (P : F → F) i

theorem degreeAt_pos [Finite F] (i : F) : 0 < degreeAt P i := by
  have h : Function.IsPeriodicPt (P : F → F) (orderOf P) i := by
    change (P : F → F)^[orderOf P] i = i
    rw [← perm_iterate,pow_orderOf_eq_one]
    rfl
  exact h.minimalPeriod_pos (orderOf_pos P)

theorem power_return (n : ℕ) (i : F) : (P ^ n) i = i ↔ degreeAt P i ∣ n := by
  constructor
  · intro h
    rw [perm_iterate] at h
    exact Function.IsPeriodicPt.minimalPeriod_dvd
      (show Function.IsPeriodicPt (P : F → F) n i from h)
  rintro ⟨k,rfl⟩
  have he : (P ^ degreeAt P i) i = i := by
    rw [perm_iterate]
    exact Function.isPeriodicPt_minimalPeriod _ _
  rw [pow_mul]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    change ((P ^ degreeAt P i) ^ k) ((P ^ degreeAt P i) i) = _
    rw [he,ih]

theorem zpower_return (k : ℤ) (i : F) : (P ^ k) i = i ↔ (degreeAt P i : ℤ) ∣ k := by
  have h : ∀ n : ℕ, (P ^ (n : ℤ)) i = i ↔ (degreeAt P i : ℤ) ∣ (n : ℤ) := by
    intro n
    rw [zpow_natCast,power_return]
    norm_cast
  cases k with
  | ofNat n => exact h n
  | negSucc n =>
    change (P ^ (-((n + 1 : ℕ) : ℤ))) i = i ↔ _ ∣ -((n+1 : ℕ) : ℤ)
    rw [zpow_neg,dvd_neg,← h]
    let Q := P ^ ((n+1 : ℕ) : ℤ)
    change Q.symm i = i ↔ Q i = i
    rw [Equiv.symm_apply_eq,eq_comm]

def shift (k : ℤ) (z : ℂ) := z + (k : ℂ) * (2 * Real.pi * Complex.I)

theorem exp_shift (k : ℤ) (z : ℂ) : Complex.exp (shift k z) = Complex.exp z :=
  Complex.exp_periodic.int_mul k z

theorem shift_iff {z w : ℂ} :
    Complex.exp z = Complex.exp w ↔ ∃ k : ℤ, z = shift k w :=
  Complex.exp_eq_exp_iff_exists_int

theorem shift_add (m n : ℤ) (z : ℂ) :
    shift (m+n) z = shift m (shift n z) := by
  simp only [shift,Int.cast_add]
  ring

@[simp] theorem shift_zero (z : ℂ) : shift 0 z = z := by simp [shift]

theorem shift_cont (k : ℤ) : Continuous (shift k) := continuous_id.add continuous_const

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverRoot
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

def rootExp (e : ℕ) (z : ℂ) := Complex.exp (z / e)

theorem rootExp_ne (e : ℕ) (z : ℂ) : rootExp e z ≠ 0 := Complex.exp_ne_zero _

theorem rootExp_pow {e : ℕ} (h : 0 < e) (z : ℂ) : rootExp e z ^ e = Complex.exp z := by
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [rootExp,← Complex.exp_nat_mul,mul_div_cancel₀ _ he]

theorem rootExp_cont (e : ℕ) : Continuous (rootExp e) :=
  Complex.continuous_exp.comp (continuous_id.div_const _)

theorem rootExp_open {e : ℕ} (h : 0 < e) : IsOpenMap (rootExp e) := by
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  let d : ℂ ≃ₜ ℂ :=
    { toEquiv :=
        { toFun := fun z => z / (e : ℂ)
          invFun := fun z => z * (e : ℂ)
          left_inv := fun z => div_mul_cancel₀ z he
          right_inv := fun z => mul_div_cancel_right₀ z he }
      continuous_toFun := continuous_id.div_const _
      continuous_invFun := continuous_id.mul continuous_const }
  exact Complex.isOpenMap_exp.comp d.isOpenMap

theorem rootExp_eq {e : ℕ} (h : 0 < e) {z w : ℂ} :
    rootExp e z = rootExp e w ↔ ∃ k : ℤ, z = shift ((e : ℤ) * k) w := by
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [rootExp,rootExp,shift_iff]
  apply exists_congr
  intro k
  rw [div_eq_iff he]
  simp only [shift,Int.cast_mul,Int.cast_natCast]
  field_simp
  ring

theorem shift_inj (z : ℂ) : Function.Injective fun k : ℤ => shift k z := by
  intro i j h
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact Int.cast_injective (mul_right_cancel₀ hp (add_left_cancel h))

theorem rootExp_return {e : ℕ} (h : 0 < e) (k : ℤ) (z : ℂ) :
    rootExp e (shift k z) = rootExp e z ↔ (e : ℤ) ∣ k := by
  rw [rootExp_eq h]
  exact ⟨fun ⟨m,hm⟩ => ⟨m,shift_inj z hm⟩,fun ⟨m,hm⟩ => ⟨m,congrArg (fun a => shift a z) hm⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverTurn
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X F : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {A : Set ℂ} {s : F → ℂ → E} {f : ℂ → X}

theorem shift_mem (k : ℤ) {z : ℂ} (hz : z ∈ Complex.exp ⁻¹' A) :
    shift k z ∈ Complex.exp ⁻¹' A := by
  rw [mem_preimage,exp_shift]
  exact hz

theorem turn_perm (hp : IsCoveringMap p) (hA : IsConnected (Complex.exp ⁻¹' A))
    (hc : ∀ i, ContinuousOn (s i) (Complex.exp ⁻¹' A))
    (hf : ∀ i z, z ∈ Complex.exp ⁻¹' A → p (s i z) = f (Complex.exp z))
    (hi : ∀ z ∈ Complex.exp ⁻¹' A, Function.Injective (fun i => s i z))
    (hs : ∀ z ∈ Complex.exp ⁻¹' A, ∀ y, p y = f (Complex.exp z) → ∃ i, s i z = y) :
    ∃ P : Equiv.Perm F, ∀ i z, z ∈ Complex.exp ⁻¹' A → s i (shift 1 z) = s (P i) z := by
  obtain ⟨a,ha⟩ := hA.nonempty
  have h1 := shift_mem 1 ha
  have ht : ∀ i : F, ∃ j : F, s j a = s i (shift 1 a) := by
    intro i
    apply hs a ha
    rw [hf i _ h1,exp_shift]
  choose t ht using ht
  have hb : Function.Bijective t := by
    refine ⟨fun i j hij => hi _ h1 ((ht i).symm.trans
      ((congrArg (fun l => s l a) hij).trans (ht j))),?_⟩
    intro j
    obtain ⟨i,hi'⟩ := hs _ h1 (s j a) (by rw [hf j _ ha,exp_shift])
    exact ⟨i,hi _ ha ((ht i).trans hi')⟩
  refine ⟨Equiv.ofBijective t hb,?_⟩
  intro i z hz
  refine lift_equal (u := s i ∘ shift 1) (v := s (t i)) (f := f ∘ Complex.exp)
    hp hA.isPreconnected ((hc i).comp (shift_cont 1).continuousOn fun _ h => shift_mem 1 h)
    (hc _) ?_ (hf _) ha hz (ht i).symm
  intro w hw
  rw [Function.comp_apply,hf i _ (shift_mem 1 hw),exp_shift]
  rfl

omit [TopologicalSpace E] in
theorem turn_iterate (P : Equiv.Perm F)
    (ht : ∀ i z, z ∈ Complex.exp ⁻¹' A → s i (shift 1 z) = s (P i) z) :
    ∀ (k : ℤ) i z, z ∈ Complex.exp ⁻¹' A → s i (shift k z) = s ((P ^ k) i) z := by
  have h : ∀ (n : ℕ) i z, z ∈ Complex.exp ⁻¹' A →
      s i (shift (n : ℤ) z) = s ((P ^ (n : ℤ)) i) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i z hz
      rw [Nat.cast_succ,add_comm,shift_add,ht _ _ (shift_mem _ hz),ih _ _ hz,
        add_comm,zpow_add,zpow_one]
      rfl
  intro k i z hz
  cases k with
  | ofNat n => exact h n i z hz
  | negSucc n =>
    let m : ℤ := ((n+1 : ℕ) : ℤ)
    change s i (shift (-m) z) = s ((P ^ (-m)) i) z
    have he := h (n+1) ((P ^ (-m)) i) (shift (-m) z) (shift_mem _ hz)
    have hh : (P ^ m) ((P ^ (-m)) i) = i := by
      change (P ^ m * P ^ (-m)) i = _
      rw [← zpow_add,add_neg_cancel,zpow_zero]
      rfl
    change s _ (shift m (shift (-m) z)) = s ((P ^ m) ((P ^ (-m)) i)) _ at he
    rw [← shift_add,add_neg_cancel,shift_zero,hh] at he
    exact he.symm

omit [TopologicalSpace E] [TopologicalSpace X] in
theorem lift_same_sheet [Finite F] (P : Equiv.Perm F)
    (ht : ∀ (k : ℤ) i z, z ∈ Complex.exp ⁻¹' A → s i (shift k z) = s ((P ^ k) i) z)
    (hf : ∀ i z, z ∈ Complex.exp ⁻¹' A → p (s i z) = f (Complex.exp z))
    (hi : ∀ z ∈ Complex.exp ⁻¹' A, Function.Injective (fun i => s i z))
    (hinj : InjOn f A) (i : F) {z w : ℂ} (hz : z ∈ Complex.exp ⁻¹' A)
    (hw : w ∈ Complex.exp ⁻¹' A) :
    s i z = s i w ↔ rootExp (degreeAt P i) z = rootExp (degreeAt P i) w := by
  constructor
  · intro he
    have hp := congrArg p he
    rw [hf _ _ hz,hf _ _ hw] at hp
    obtain ⟨k,rfl⟩ := shift_iff.mp (hinj hz hw hp)
    rw [ht k i w hw] at he
    exact (rootExp_return (degreeAt_pos P i) k w).mpr ((zpower_return P k i).mp (hi w hw he))
  intro he
  obtain ⟨k,rfl⟩ := (rootExp_eq (degreeAt_pos P i)).mp he
  rw [ht _ _ _ hw,(zpower_return P _ i).mpr (dvd_mul_right _ _)]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverDescent
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {A : Set ℂ} {e : ℕ} {E : Type*}

def rootDomain (e : ℕ) (A : Set ℂ) := {w : ℂ | w ≠ 0 ∧ w^e ∈ A}

def rootLog (e : ℕ) (w : ℂ) := (e : ℂ) * Complex.log w

theorem exp_rootLog {w : ℂ} (hw : w ≠ 0) : Complex.exp (rootLog e w) = w ^ e := by
  rw [rootLog,Complex.exp_nat_mul,Complex.exp_log hw]

theorem rootExp_rootLog (he : 0 < e) {w : ℂ} (hw : w ≠ 0) :
    rootExp e (rootLog e w) = w := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [rootExp,rootLog,mul_div_cancel_left₀ _ he',Complex.exp_log hw]

theorem rootLog_mem {w : ℂ} (hw : w ∈ rootDomain e A) :
    rootLog e w ∈ Complex.exp ⁻¹' A := by
  rw [mem_preimage,exp_rootLog hw.1]
  exact hw.2

theorem rootExp_mem (he : 0 < e) {z : ℂ} (hz : z ∈ Complex.exp ⁻¹' A) :
    rootExp e z ∈ rootDomain e A :=
  ⟨rootExp_ne e z,by rw [rootExp_pow he];exact hz⟩

theorem rootDomain_open (hA : IsOpen A) : IsOpen (rootDomain e A) :=
  isClosed_singleton.isOpen_compl.inter (hA.preimage (continuous_id.pow e))

theorem descends (he : 0 < e) (s : ℂ → E)
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w)
    {z : ℂ} (hz : z ∈ Complex.exp ⁻¹' A) :
    s (rootLog e (rootExp e z)) = s z :=
  (hh _ (rootLog_mem (rootExp_mem he hz)) _ hz).mpr (rootExp_rootLog he (rootExp_ne _ _))

theorem descent_injective (he : 0 < e) (s : ℂ → E)
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w) :
    InjOn (s ∘ rootLog e) (rootDomain e A) := by
  intro u hu v hv huv
  have h := (hh _ (rootLog_mem hu) _ (rootLog_mem hv)).mp huv
  rwa [rootExp_rootLog he hu.1,rootExp_rootLog he hv.1] at h

theorem descent_cont [TopologicalSpace E] (hA : IsOpen A) (he : 0 < e) (s : ℂ → E)
    (hc : ContinuousOn s (Complex.exp ⁻¹' A))
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w) :
    ContinuousOn (s ∘ rootLog e) (rootDomain e A) := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  have hU := hA.preimage Complex.continuous_exp
  have hm := hU.mem_nhds (rootLog_mem hw)
  intro V hV
  have h : s ⁻¹' V ∈ 𝓝 (rootLog e w) := (hc.continuousAt hm) hV
  have hr := (rootExp_open he).image_mem_nhds (inter_mem hm h)
  rw [rootExp_rootLog he hw.1] at hr
  apply mem_of_superset hr
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  change s (rootLog e (rootExp e z)) ∈ V
  rw [descends he s hh hz]
  exact hz'

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverOrbits
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X F : Type*} {p : E → X}
  {A : Set ℂ} {s : F → ℂ → E} {f : ℂ → X}

theorem turn_images (P : Equiv.Perm F)
    (ht : ∀ (k : ℤ) i z, z ∈ Complex.exp ⁻¹' A → s i (shift k z) = s ((P ^ k) i) z)
    {i j : F} {k : ℤ} (hij : (P ^ k) i = j) :
    s i '' (Complex.exp ⁻¹' A) = s j '' (Complex.exp ⁻¹' A) := by
  subst j
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨_,shift_mem (-k) hz,?_⟩
    rw [← ht _ _ _ (shift_mem _ hz),← shift_add,add_neg_cancel,shift_zero]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,shift_mem k hz,ht k i z hz⟩

theorem turn_disjoint (P : Equiv.Perm F)
    (ht : ∀ (k : ℤ) i z, z ∈ Complex.exp ⁻¹' A → s i (shift k z) = s ((P ^ k) i) z)
    (hf : ∀ i z, z ∈ Complex.exp ⁻¹' A → p (s i z) = f (Complex.exp z))
    (hi : ∀ z ∈ Complex.exp ⁻¹' A, Function.Injective (fun i => s i z))
    (hinj : InjOn f A) (i j : F)
    (hne : s i '' (Complex.exp ⁻¹' A) ≠ s j '' (Complex.exp ⁻¹' A)) :
    Disjoint (s i '' (Complex.exp ⁻¹' A)) (s j '' (Complex.exp ⁻¹' A)) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have hp := congrArg p he.symm
  rw [hf _ _ hz,hf _ _ hw] at hp
  obtain ⟨k,rfl⟩ := shift_iff.mp (hinj hz hw hp)
  rw [ht k i w hw] at he
  exact hne (turn_images P ht (hi w hw he.symm))

theorem representatives [Finite F] (u : F → Set E) :
    ∃ t : Finset F, InjOn u (↑t : Set F) ∧ ∀ i, ∃ j ∈ t, u j = u i := by
  classical
  choose v hv using fun S : Set.range u => S.property
  have he : ∀ i, u (v ⟨u i,mem_range_self i⟩) = u i := fun i => hv _
  letI := Fintype.ofFinite (Set.range u)
  refine ⟨Finset.univ.image v,?_,fun i =>
    ⟨v ⟨u i,mem_range_self i⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),he i⟩⟩
  intro i hi j hj he'
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg v (Subtype.ext ((hv x).symm.trans (he'.trans (hv y))))

theorem descent_image {e : ℕ} (he : 0 < e) (s : ℂ → E)
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w) :
    (s ∘ rootLog e) '' rootDomain e A = s '' (Complex.exp ⁻¹' A) := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,rootLog_mem hz,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,rootExp_mem he hz,descends he s hh hz⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverCylinder
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped unitInterval

theorem radial_convex {U : Set ℂ} (hc : Convex ℝ U) (hne : U.Nonempty) : radial U := by
  obtain ⟨a,ha⟩ := hne
  let H := fun b : U × I => (1 - b.2.val) • a + b.2.val • b.1.val
  have hm : ∀ b, H b ∈ U := fun b =>
    hc ha b.1.property (sub_nonneg.mpr b.2.property.2) b.2.property.1 (sub_add_cancel _ _)
  have ht : Continuous (fun b : U × I => b.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hv : Continuous (fun b : U × I => b.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous H :=
    ((continuous_const.sub ht).smul continuous_const).add (ht.smul hv)
  refine ⟨⟨a,ha⟩,fun b => ⟨H b,hm b⟩,hu.subtype_mk _,?_,?_⟩
  · intro z
    apply Subtype.ext
    change H (z,0) = a
    simp [H]
  intro z
  apply Subtype.ext
  change H (z,1) = z.val
  simp [H]

def ringDomain (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

theorem ringDomain_open (a b : ℝ) : IsOpen (ringDomain a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem ringDomain_nonzero {a b : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ ringDomain a b) : z ≠ 0 :=
  norm_pos_iff.mp (ha.trans_lt hz.1)

theorem ring_log_convex (a b : ℝ) : Convex ℝ (Complex.exp ⁻¹' ringDomain a b) := by
  intro x hx y hy r t hr ht hs
  simp only [mem_preimage,ringDomain,mem_setOf_eq,Complex.norm_eq_abs,Complex.abs_exp,Complex.add_re,
    Complex.smul_re,smul_eq_mul] at hx hy ⊢
  by_cases h : x.re ≤ y.re
  · have h1 : x.re ≤ r * x.re + t * y.re := by
      nlinarith [mul_le_mul_of_nonneg_left h ht,congrArg (fun u => u * x.re) hs]
    have h2 : r * x.re + t * y.re ≤ y.re := by
      nlinarith [mul_le_mul_of_nonneg_left h hr,congrArg (fun u => u * y.re) hs]
    exact ⟨hx.1.trans_le (Real.exp_le_exp.mpr h1),(Real.exp_le_exp.mpr h2).trans_lt hy.2⟩
  have h' := le_of_not_ge h
  have h1 : y.re ≤ r * x.re + t * y.re := by
    nlinarith [mul_le_mul_of_nonneg_left h' hr,congrArg (fun u => u * y.re) hs]
  have h2 : r * x.re + t * y.re ≤ x.re := by
    nlinarith [mul_le_mul_of_nonneg_left h' ht,congrArg (fun u => u * x.re) hs]
  exact ⟨hy.1.trans_le (Real.exp_le_exp.mpr h1),(Real.exp_le_exp.mpr h2).trans_lt hx.2⟩

theorem ring_log_nonempty {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    (Complex.exp ⁻¹' ringDomain a b).Nonempty := by
  obtain ⟨r,har,hrb⟩ := exists_between hb
  have hr := ha.trans_lt har
  have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨Complex.log (r : ℂ),?_⟩
  rw [mem_preimage,Complex.exp_log h]
  simpa only [ringDomain,mem_setOf_eq,Complex.norm_real,Real.norm_of_nonneg hr.le] using
    (show a < r ∧ r < b from ⟨har,hrb⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverAnnulus
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X F : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  [TopologicalSpace F] [DiscreteTopology F] [Finite F]

/-- The inverse image of an embedded annulus in a finite covering splits
into power maps. The inner radius can be zero (a punctured disc). -/
theorem annular_cover (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) {f : ℂ → X}
    (hf : ContinuousOn f (ringDomain a b)) (hi : InjOn f (ringDomain a b)) :
    ∃ (P : Equiv.Perm F) (t : Finset F) (u : F → ℂ → E),
      (∀ i, ContinuousOn (u i) (rootDomain (degreeAt P i) (ringDomain a b))) ∧
      (∀ i, InjOn (u i) (rootDomain (degreeAt P i) (ringDomain a b))) ∧
      (∀ i z, z ∈ rootDomain (degreeAt P i) (ringDomain a b) →
        p (u i z) = f (z ^ degreeAt P i)) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint
        (u i '' rootDomain (degreeAt P i) (ringDomain a b))
        (u j '' rootDomain (degreeAt P j) (ringDomain a b))) ∧
      p ⁻¹' (f '' ringDomain a b) =
        ⋃ i ∈ t, u i '' rootDomain (degreeAt P i) (ringDomain a b) := by
  classical
  let A := ringDomain a b
  let U := Complex.exp ⁻¹' A
  have hc : IsConnected U := ⟨ring_log_nonempty ha hb,(ring_log_convex a b).isPreconnected⟩
  have hcov : IsCoveringMap p := IsCoveringMap.mk _ (fun _ => F) T hT
  obtain ⟨s,hs,hp,hj,he⟩ := radial_lifts T hT
    (radial_convex (ring_log_convex a b) hc.nonempty)
    (hf.comp Complex.continuous_exp.continuousOn (fun _ h => h))
  obtain ⟨P,hP⟩ := turn_perm (f := f) hcov hc hs hp hj he
  have ht := turn_iterate P hP
  have hh := fun i z hz w hw => lift_same_sheet (f := f) P ht hp hj hi i (z := z) (w := w) hz hw
  let u := fun i => s i ∘ rootLog (degreeAt P i)
  have hu : ∀ i, u i '' rootDomain (degreeAt P i) A = s i '' U :=
    fun i => descent_image (degreeAt_pos P i) (s i) (hh i)
  obtain ⟨t,hit,hts⟩ := representatives (fun i => s i '' U)
  refine ⟨P,t,u,fun i => descent_cont (ringDomain_open a b) (degreeAt_pos P i) (s i) (hs i)
    (hh i),fun i => descent_injective (degreeAt_pos P i) (s i) (hh i),?_,?_,?_⟩
  · intro i z hz
    exact (hp i _ (rootLog_mem hz)).trans (congrArg f (exp_rootLog hz.1))
  · intro i hi' j hj' hne
    rw [hu,hu]
    exact turn_disjoint (f := f) P ht hp hj hi i j fun h => hne (hit hi' hj' h)
  apply Subset.antisymm
  · rintro y ⟨z,hz,hzy⟩
    have hlog : Complex.exp (Complex.log z) = z := Complex.exp_log (ringDomain_nonzero ha hz)
    have hm : Complex.log z ∈ U := by change Complex.exp _ ∈ A;rw [hlog];exact hz
    obtain ⟨i,hi'⟩ := he _ hm y (by rw [Function.comp_apply,hlog,hzy])
    obtain ⟨j,hjt,hji⟩ := hts i
    refine mem_iUnion₂.mpr ⟨j,hjt,?_⟩
    rw [hu,hji]
    exact ⟨_,hm,hi'⟩
  intro y hy
  obtain ⟨i,_,hy⟩ := mem_iUnion₂.mp hy
  rw [hu] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact ⟨_,hz,(hp i z hz).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverEnd
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] [T2Space X]
  [CompactSpace E] {p : E → X} {s : ℂ → E} {x : X}

theorem ring_connected {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    IsConnected (ringDomain a b) := by
  have he : Complex.exp '' (Complex.exp ⁻¹' ringDomain a b) = ringDomain a b := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro z hz
    have he := Complex.exp_log (ringDomain_nonzero ha hz)
    exact ⟨_,show Complex.log z ∈ Complex.exp ⁻¹' ringDomain a b by
      rw [mem_preimage,he];exact hz,he⟩
  rw [← he]
  exact (show IsConnected (Complex.exp ⁻¹' ringDomain a b) from
    ⟨ring_log_nonempty ha hb,(ring_log_convex a b).isPreconnected⟩).image _
      Complex.continuous_exp.continuousOn

theorem basis_ring {U : Set ℂ} (hu : U ∈ 𝓝[≠] (0 : ℂ)) :
    ∃ r > 0, ringDomain 0 r ⊆ U ∧ ringDomain 0 r ∈ 𝓝[≠] (0 : ℂ) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp hu
  have he : ringDomain 0 r = Metric.ball (0 : ℂ) r ∩ {0}ᶜ := by
    ext z
    simp [ringDomain,mem_ball_zero_iff,norm_pos_iff,and_comm]
  exact ⟨r,hr,he ▸ h,by rw [he,inter_comm];exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hr)⟩

/-- A punctured inverse branch above a convergent point has a unique end.
Only properness near the fibre, its finiteness and connected punctured
neighbourhoods are needed. -/
theorem end_limit (hp : Continuous p) (hx : (p ⁻¹' {x}).Finite)
    (hf : Tendsto (p ∘ s) (𝓝[≠] (0 : ℂ)) (𝓝 x))
    (hs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt s z) :
    ∃ a, p a = x ∧ Tendsto s (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
  let l := map s (𝓝[≠] (0 : ℂ))
  obtain ⟨a,_,hcl⟩ := isCompact_univ (f := l) (le_principal_iff.mpr univ_mem)
  haveI : (𝓝 a ⊓ l).NeBot := hcl
  have hp' : Tendsto p l (𝓝 x) := by
    intro S hS
    exact hf hS
  have he := tendsto_nhds_unique ((hp.tendsto a).mono_left (inf_le_left (b := l)))
    (hp'.mono_left inf_le_right)
  refine ⟨a,he,?_⟩
  intro U hU
  let D := (p ⁻¹' {x}) \ {a}
  have hD : IsClosed D := (hx.diff (t := {a})).isClosed
  have hM : a ∈ Dᶜ := fun h => h.2 rfl
  obtain ⟨K,hK,hak,hsub⟩ := exists_compact_subset (isOpen_interior.inter hD.isOpen_compl)
    (show a ∈ interior U ∩ Dᶜ from ⟨mem_interior_iff_mem_nhds.mpr hU,hM⟩)
  have hk := (hK.inter_right (isOpen_interior (s := K)).isClosed_compl).image hp
  have hxo : x ∈ (p '' (K \ interior K))ᶜ := by
    rintro ⟨y,⟨hy,hy'⟩,he'⟩
    exact (hsub hy).2 ⟨he',fun h => hy' ((show y = a from h).symm ▸ hak)⟩
  obtain ⟨r,hr,hh,hn⟩ := basis_ring (inter_mem hs (hf (hk.isClosed.isOpen_compl.mem_nhds hxo)))
  have hc := (ring_connected le_rfl hr).isPreconnected.image s
    (fun z hz => (show ContinuousAt s z from (hh hz).1).continuousWithinAt)
  have hss : s '' ringDomain 0 r ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : s z ∈ K
    · exact Or.inl (Classical.byContradiction fun h' => (hh hz).2 ⟨s z,⟨h,h'⟩,rfl⟩)
    exact Or.inr h
  have him : s '' ringDomain 0 r ∈ l := image_mem_map hn
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := Filter.nonempty_of_mem
    (show (s '' ringDomain 0 r ∩ interior K) ∈ 𝓝 a ⊓ l from
      inter_mem (mem_inf_of_right him) (mem_inf_of_left (isOpen_interior.mem_nhds hak)))
  apply mem_of_superset hn
  intro z hz
  have hkz : s z ∈ K := by
    by_contra h
    obtain ⟨_,_,h1,h2⟩ := hc _ _ isOpen_interior hK.isClosed.isOpen_compl hss
      ⟨s w,⟨w,hw,rfl⟩,hw'⟩ ⟨s z,⟨z,hz,rfl⟩,h⟩
    exact h2 (interior_subset h1)
  exact (show s z ∈ U from interior_subset (hsub hkz).1)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverHolLift
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

/- Adapt the punctured derivative argument of DM.RiemannDegreeOne.Basic,
lines 283–309 and 435–462 (SHA256
c6411931349604c70a6562322f2428ce297f7e5368cc8c5e7c48fa4571215375),
to continuous parametrized lifts, including ramification. -/
open scoped ContDiff

theorem punctured_derivative {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a)
    (hn : ¬ ∀ᶠ z in 𝓝 a, f z = f a) : ∀ᶠ z in 𝓝[≠] a, deriv f z ≠ 0 := by
  have hd : AnalyticAt ℂ (deriv f) a := by
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
    have hh : AnalyticOnNhd ℂ f (Metric.ball a r) := h
    exact hh.deriv _ (Metric.mem_ball_self hr)
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h|h
  · exfalso
    apply hn
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp (h.and ha.eventually_analyticAt)
    filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
    have ht := (convex_ball a r).norm_image_sub_le_of_norm_deriv_le
      (f := f) (C := 0) (fun w hw => (hb w hw).2.differentiableAt)
      (fun w hw => by rw [(hb w hw).1];simp) (Metric.mem_ball_self hr) hz
    rwa [zero_mul,norm_le_zero_iff,sub_eq_zero] at ht
  exact h

theorem regular_lift {f s : ℂ → ℂ} {a : ℂ} (hc : ContinuousAt s a)
    (ha : AnalyticAt ℂ f (s a)) (hd : deriv f (s a) ≠ 0)
    (hh : DifferentiableAt ℂ (f ∘ s) a) : DifferentiableAt ℂ s a := by
  have h := ha.contDiffAt (n := ω)
  have hs := ((ha.contDiffAt (n := 1)).hasStrictDerivAt le_rfl).hasStrictFDerivAt_equiv hd
  let e := h.toPartialHomeomorph f hs.hasFDerivAt le_top
  have he : s a ∈ e.source := h.mem_toPartialHomeomorph_source hs.hasFDerivAt le_top
  have ht : f (s a) ∈ e.target := e.map_source he
  have hi : DifferentiableAt ℂ e.symm (f (s a)) := by
    have hder : HasDerivAt f (deriv f (s a)) (e.symm (f (s a))) := by
      rw [show e.symm (f (s a)) = s a from e.left_inv he]
      exact ha.differentiableAt.hasDerivAt
    refine (HasDerivAt.of_local_left_inverse (f := f) (g := e.symm)
      (e.continuousAt_symm ht) hder hd ?_).differentiableAt
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact e.right_inv hz
  apply (hi.comp a hh).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds he)] with z hz
  exact (e.left_inv hz).symm

theorem analytic_lift {f s : ℂ → ℂ} {a : ℂ}
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt s z)
    (ha : AnalyticAt ℂ f (s a)) (hh : AnalyticAt ℂ (f ∘ s) a)
    (hn : ∀ᶠ z in 𝓝[≠] a, f (s z) ≠ f (s a)) :
    AnalyticAt ℂ s a := by
  have hs := hc.self_of_nhds
  have hf : ¬ ∀ᶠ z in 𝓝 (s a), f z = f (s a) := by
    intro h
    obtain ⟨z,hz,hz'⟩ := ((hs.eventually h).filter_mono nhdsWithin_le_nhds |>.and hn).exists
    exact hz' hz
  have hd := eventually_nhdsWithin_iff.mp (punctured_derivative ha hf)
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hs
  filter_upwards [hn,hc.filter_mono nhdsWithin_le_nhds,
    (hs.eventually ha.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hs.eventually hd).filter_mono nhdsWithin_le_nhds,
    hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hne h1 h2 h3 h4
  exact regular_lift h1 h2 (h3 fun h => hne (congrArg f h)) h4.differentiableAt

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverSurfaceLift
noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

variable {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace N] [ChartedSpace ℂ N]

theorem surface_lift {F : M → N} {s : ℂ → M} {a : ℂ}
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt s z)
    (ha : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F (s a))
    (hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (F ∘ s) a)
    (hn : ∀ᶠ z in 𝓝[≠] a, F (s z) ≠ F (s a)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s a := by
  let e := chartAt ℂ (s a)
  let d := chartAt ℂ (F (s a))
  have he : s a ∈ e.source := mem_chart_source ℂ _
  have hd : F (s a) ∈ d.source := mem_chart_source ℂ _
  have hs := hc.self_of_nhds
  have hm := hs.preimage_mem_nhds (e.open_source.mem_nhds he)
  have hm' := hh.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd)
  have h1 : ∀ᶠ z in 𝓝 a, ContinuousAt (e ∘ s) z := by
    filter_upwards [hm,hc] with z hz h
    exact (e.continuousAt hz).comp h
  have h2 : localRep (F ∘ s) a =ᶠ[𝓝 a] localRep F (s a) ∘ (e ∘ s) := by
    filter_upwards [hm] with z hz
    change d (F (s z)) = d (F (e.symm (e (s z))))
    rw [e.left_inv hz]
  have h3 : ∀ᶠ z in 𝓝[≠] a, localRep F (s a) (e (s z)) ≠ localRep F (s a) (e (s a)) := by
    filter_upwards [hn,nhdsWithin_le_nhds hm,nhdsWithin_le_nhds hm'] with z hz hz' hz''
    change d (F (e.symm (e (s z)))) ≠ d (F (e.symm (e (s a))))
    rw [e.left_inv hz',e.left_inv he]
    exact fun h => hz (d.injOn hz'' hd h)
  exact contMDiffAt_of_rep hs (analytic_lift (s := e ∘ s) (f := localRep F (s a)) h1
    (localRep_analyticAt ha) ((localRep_analyticAt hh).congr h2) h3)

theorem surface_sheet [T2Space M] {F : M → N} {s : ℂ → M} {U : Set ℂ} {a : ℂ}
    (ho : IsOpen U) (hu : a ∈ U) (hc : ContinuousOn s U) (hi : InjOn s U)
    (hf : (F ⁻¹' {F (s a)}).Finite)
    (ha : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F (s a))
    (hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (F ∘ s) a) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s a := by
  have he : (F ⁻¹' {F (s a)} \ {s a})ᶜ ∈ 𝓝 (s a) :=
    (hf.diff (t := {s a})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  refine surface_lift ?_ ha hh ?_
  · filter_upwards [ho.mem_nhds hu] with z hz
    exact hc.continuousAt (ho.mem_nhds hz)
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hu),
    nhdsWithin_le_nhds ((hc.continuousAt (ho.mem_nhds hu)).preimage_mem_nhds he),
    self_mem_nhdsWithin] with z hz hz' hne h
  exact hz' ⟨h,fun hx => hne (hi hz hu hx)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
#print axioms degreeAt_pos
#print axioms zpower_return
#print axioms rootExp_eq
#print axioms turn_perm
#print axioms turn_iterate
#print axioms lift_same_sheet
#print axioms descent_cont
#print axioms turn_disjoint
#print axioms ring_log_convex
#print axioms annular_cover
#print axioms end_limit
#print axioms analytic_lift
#print axioms surface_sheet
