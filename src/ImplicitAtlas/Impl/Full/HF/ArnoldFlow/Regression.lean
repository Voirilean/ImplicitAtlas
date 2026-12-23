import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.Periodic
import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.FixedPoints

/-! A concrete regression against interpreting unconstrained negative
values of HF01's one-period Flow as the periodicized solution. -/
noncomputable section
open scoped Manifold Topology ContDiff Classical
open Filter
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

def overrideNegative {H : Hamiltonian M} (F : Flow H) (y : X) (t : ℝ) (x : X) : X :=
  if t < -(1/8:ℝ) then y else F.evolution t x

theorem overrideNegative_eq {H : Hamiltonian M} (F : Flow H) (y : X)
    (t : ℝ) (ht : -(1/8:ℝ) ≤ t) :
    overrideNegative F y t = F.evolution t := by
  funext x
  unfold overrideNegative
  exact if_neg (not_lt.mpr ht)

/-- Changing the flow at sufficiently negative times leaves every field of
HF01's checked one-period solution valid. -/
def negativeOverride {H : Hamiltonian M} (F : Flow H) (y : X) : Flow H where
  evolution := overrideNegative F y
  initial x := by rw [overrideNegative_eq F y 0 (by norm_num)]; exact F.initial x
  smooth := by
    apply F.smooth.congr
    intro p hp
    have h : -(1/8:ℝ) ≤ p.1 := by linarith [hp.1.1]
    rw [overrideNegative_eq F y p.1 h]
  solves x t ht := by
    have ht' : -(1/8:ℝ) < t := by linarith [ht.1]
    have he : (fun s => overrideNegative F y s x) =ᶠ[𝓝 t] (fun s => F.evolution s x) := by
      filter_upwards [Ioi_mem_nhds ht'] with s hs
      rw [overrideNegative_eq F y s (le_of_lt hs)]
    obtain ⟨hd,hder⟩ := F.solves x t ht
    refine ⟨?_,?_⟩
    · exact hd.congr_of_eventuallyEq he
    · rw [he.mfderiv_eq]
      change _ = AN.hamiltonianField M.symp (fun x => H.value x (t : AN.FloerTime)) (overrideNegative F y t x)
      rw [overrideNegative_eq F y t (le_of_lt ht')]
      exact hder
  slice t ht := by
    rw [overrideNegative_eq F y t (by linarith [ht.1])]
    exact F.slice t ht

theorem negativeOverride_value {H : Hamiltonian M} (F : Flow H) (x y : X) :
    (negativeOverride F y).evolution (-(1/4:ℝ)) x = y := by
  norm_num [negativeOverride, overrideNegative]

theorem negativeOverride_timeOne {H : Hamiltonian M} (F : Flow H) (y : X) :
    timeOne (negativeOverride F y) = timeOne F := by
  unfold timeOne
  exact overrideNegative_eq F y 1 (by norm_num)

theorem negativeOrbitRepresentative {H : Hamiltonian M} (F : Flow H) (x y : X) :
    periodLoop (negativeOverride F y).evolution x
      ⟨-Complex.I, by simp⟩ = y := by
  unfold periodLoop
  rw [Complex.arg_neg_I]
  have he : (-(Real.pi / 2)) / (2 * Real.pi) = -(1/4:ℝ) := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [he, negativeOverride_value]

/-- In contrast, the actual constructed negative integer value is the
inverse of the true time-one map, not an arbitrary point. -/
example {H : Hamiltonian M} (F : Flow H) (e : Equiv.Perm X) (x : X) :
    periodicEvolution F e (-1) x = e.symm x := by
  norm_num [periodicEvolution, F.initial]
  rfl

end ImplicitAtlas.Full.HF
end

