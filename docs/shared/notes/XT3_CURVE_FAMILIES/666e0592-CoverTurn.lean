import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRoot
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSample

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
