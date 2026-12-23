import ImplicitAtlas.Specs.Full.HF.ArnoldFlow

/-! The periodic algebra of the global flow, independent of the unresolved smooth ODE existence theorem. -/
noncomputable section
open scoped Classical Manifold Topology ContDiff
open Filter
set_option maxHeartbeats 2000000
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- Once the actual time-one map has been shown bijective, the recurrence
determines every time including negative times, using inverse iterates. -/
def periodicEvolution {H : Hamiltonian M} (F : Flow H) (e : Equiv.Perm X)
    (t : ℝ) (x : X) : X :=
  F.evolution (t - (⌊t⌋ : ℤ)) ((e ^ (⌊t⌋ : ℤ)) x)

theorem periodicEvolution_interval {H : Hamiltonian M} (F : Flow H)
    (e : Equiv.Perm X) (he : ∀ x, e x = timeOne F x)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    periodicEvolution F e t = F.evolution t := by
  funext x
  rcases lt_or_eq_of_le ht.2 with hl | rfl
  · have hf : ⌊t⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro ht.1 hl)
    simp [periodicEvolution, hf]
  · simp [periodicEvolution, F.initial, he, timeOne]

theorem periodicEvolution_succ {H : Hamiltonian M} (F : Flow H)
    (e : Equiv.Perm X) (he : ∀ x, e x = timeOne F x)
    (x : X) (t : ℝ) :
    periodicEvolution F e (t+1) x = periodicEvolution F e t (timeOne F x) := by
  unfold periodicEvolution
  rw [Int.floor_add_one, Int.cast_add, Int.cast_one]
  rw [show t + 1 - (↑⌊t⌋ + 1) = t - ↑⌊t⌋ by ring]
  rw [zpow_add]
  simp [Equiv.Perm.mul_apply, he]

/-- A true recurrence implies the fixed branch is periodic, independent
of smoothness or any additional arbitrary extension of the old flow. -/
theorem global_fixed_periodic {H : Hamiltonian M} (F : Flow H) (flow : ℝ → X → X)
    (hg : ∀ x t, flow (t+1) x = flow t (timeOne F x))
    (x : X) (hx : timeOne F x = x) :
    ∀ t : ℝ, flow (t+1) x = flow t x := by
  intro t
  rw [hg, hx]

/-- arg/(2π) is a representative of the same period circle as HF01's turn. -/
theorem turn_arg (z : LoopCircle) :
    turn ((Complex.arg z.val / (2*Real.pi) : ℝ) : AN.FloerTime) = z := by
  rw [turn_real]
  rw [show 2 * Real.pi * (Complex.arg z.val / (2*Real.pi)) = Complex.arg z.val by
    field_simp [Real.pi_ne_zero]]
  have hh := Circle.exp_arg (circleModel.symm z)
  change Circle.exp (Complex.arg z.val) = circleModel.symm z at hh
  rw [hh, circleModel.apply_symm_apply]

theorem global_periodLoop_eq {H : Hamiltonian M} (F : Flow H) (flow : ℝ → X → X)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, flow t = F.evolution t)
    (hg : ∀ x t, flow (t+1) x = flow t (timeOne F x))
    (x : X) (hx : timeOne F x = x) :
    periodLoop flow x = flowLoop F x := by
  funext z
  let u : ℝ := Complex.arg z.val / (2*Real.pi)
  have hpos : (0:ℝ) < 2*Real.pi := by positivity
  have hb := Complex.arg_mem_Ioc z.val
  have hlow : -(1/2:ℝ) < u := (lt_div_iff₀ hpos).2 (by linarith [hb.1])
  have hhigh : u ≤ (1/2:ℝ) := (div_le_iff₀ hpos).2 (by linarith [hb.2])
  have hu : (u : AN.FloerTime) = turn.symm z := by
    apply turn.injective
    rw [turn.apply_symm_apply]
    exact turn_arg z
  let r := if u < 0 then u+1 else u
  have hr : r ∈ Set.Ico (0:ℝ) (0+1) := by
    change 0 ≤ r ∧ r < 0+1
    dsimp [r]
    split <;> constructor <;> linarith
  have hrc : (r : AN.FloerTime) = turn.symm z := by
    dsimp [r]
    split
    · rw [AddCircle.coe_add (1:ℝ) u 1, AddCircle.coe_period (1:ℝ), add_zero, hu]
    · exact hu
  have hrep : AddCircle.equivIco (1:ℝ) 0 (turn.symm z) = ⟨r,hr⟩ := by
    apply (AddCircle.equivIco (1:ℝ) 0).symm.injective
    rw [Equiv.symm_apply_apply]
    change turn.symm z = (r : AN.FloerTime)
    exact hrc.symm
  have hri : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  change flow u x = F.evolution (AddCircle.equivIco (1:ℝ) 0 (turn.symm z)).val x
  rw [hrep]
  change flow u x = F.evolution r x
  rw [← hi r hri]
  dsimp [r]
  split
  · rw [hg, hx]
  · rfl

theorem globalExtension_of_ode {H : Hamiltonian M} (F : Flow H) (flow : ℝ → X → X)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, flow t = F.evolution t)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × X => flow p.1 p.2))
    (ho : ∀ x t, AN.IsFloerSolutionAt M.symp H.value (fun s => flow s x) t)
    (hg : ∀ x t, flow (t+1) x = flow t (timeOne F x)) :
    HF08GlobalExtension F flow :=
  ⟨hi, hs, ho, hg, global_periodLoop_eq F flow hi hg⟩

theorem extension_fixedSet_eq {H : Hamiltonian M} (F : Flow H)
    (flow : ℝ → X → X) (h : HF08GlobalExtension F flow) :
    contractibleFixed (flow 1) (periodLoop flow) = fixedSet F := by
  have h1 : flow 1 = timeOne F := h.1 1 (by simp)
  ext x
  unfold fixedSet contractibleFixed
  rw [h1]
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨hx, by simpa [h.2.2.2.2 x hx] using hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨hx, by simpa [h.2.2.2.2 x hx] using hc⟩

end ImplicitAtlas.Full.HF
end

