import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPeriod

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
