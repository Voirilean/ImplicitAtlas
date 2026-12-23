import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.Periodic

/-! The recurrence has a unique extension once bijectivity of time one
is provided by the actual ODE. The smoothness and ODE for the constructed
piecewise formula are kept as a precise remaining geometric obligation. -/

noncomputable section
open scoped Manifold Topology ContDiff Classical
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

theorem recurrence_integer {H : Hamiltonian M} (F : Flow H)
    (e : Equiv.Perm X) (he : ∀ x, e x = timeOne F x)
    (flow : ℝ → X → X) (hg : ∀ x t, flow (t+1) x = flow t (timeOne F x))
    (n : ℤ) : ∀ (t : ℝ) (x : X), flow (t + n) x = flow t ((e ^ n) x) := by
  apply Int.induction_on (p := fun n : ℤ => ∀ (t : ℝ) (x : X), flow (t + n) x = flow t ((e ^ n) x)) n
  · intro t x
    simp
  · intro i ih t x
    simp only [Int.cast_neg, Int.cast_natCast] at ih
    push_cast
    rw [show t + ((i:ℝ) + 1) = (t+i)+1 by ring, hg, ih t]
    rw [zpow_add]
    simp [Equiv.Perm.mul_apply, he]
  · intro i ih t x
    simp only [Int.cast_neg, Int.cast_natCast] at ih
    push_cast
    have h := hg (e.symm x) (t + -(i:ℝ) - 1)
    have h1 : timeOne F (e.symm x) = x := by rw [← he, e.apply_symm_apply]
    rw [h1, show t + -(i:ℝ) - 1 + 1 = t + -(i:ℝ) by ring] at h
    calc
      flow (t + (-(i:ℝ) - 1)) x = flow (t + -(i:ℝ) - 1) x := by
        congr 1 <;> ring
      _ = flow (t + -(i:ℝ)) (e.symm x) := h.symm
      _ = flow t ((e ^ (-(i:ℤ))) (e.symm x)) := ih t (e.symm x)
      _ = flow t ((e ^ (-(i:ℤ) - 1)) x) := by
        rw [sub_eq_add_neg,zpow_add]
        simp only [zpow_neg_one, Equiv.Perm.mul_apply]
        rfl

theorem recurrence_unique {H : Hamiltonian M} (F : Flow H)
    (e : Equiv.Perm X) (he : ∀ x, e x = timeOne F x)
    (flow : ℝ → X → X) (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, flow t = F.evolution t)
    (hg : ∀ x t, flow (t+1) x = flow t (timeOne F x)) :
    flow = periodicEvolution F e := by
  funext t x
  let r := t - (⌊t⌋ : ℤ)
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by
    change t - ↑⌊t⌋ ≤ 1
    linarith [Int.lt_floor_add_one t]⟩
  have h := recurrence_integer F e he flow hg (⌊t⌋ : ℤ) r x
  rw [show r + ↑⌊t⌋ = t by change t - ↑⌊t⌋ + ↑⌊t⌋ = t; ring, hi r hr] at h
  exact h

/-- Analytic existence of the actual time-one diffeomorphism and
global extension of the time-periodic Hamilton equation. The candidate
is not arbitrary; it uses the true one-period evolution with inverse
iterates at negative times. -/
def HF08PeriodicConstructionStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (H : Hamiltonian M) (F : Flow H),
  ∃ e : Equiv.Perm X, (∀ x, e x = timeOne F x) ∧
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e.symm : X → X) ∧
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × X => periodicEvolution F e p.1 p.2) ∧
    ∀ x t, AN.IsFloerSolutionAt M.symp H.value (fun s => periodicEvolution F e s x) t

theorem globalFlow_of_construction (M : GW.ClosedSymplectic E X)
    (hc : HF08PeriodicConstructionStatement M) : HF08GlobalFlowStatement M := by
  intro H F
  obtain ⟨e,he,_,hs,ho⟩ := hc H F
  refine ⟨periodicEvolution F e, ?_, ?_⟩
  · exact globalExtension_of_ode F _ (periodicEvolution_interval F e he) hs ho
      (periodicEvolution_succ F e he)
  · intro φ hφ
    exact recurrence_unique F e he φ hφ.1 hφ.2.2.2.1

end ImplicitAtlas.Full.HF
end
