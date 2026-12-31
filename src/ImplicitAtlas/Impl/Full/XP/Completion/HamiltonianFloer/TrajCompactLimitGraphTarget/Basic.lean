import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.EnergyCompare

/-!
# Stage 2 Entrypoint: `TrajCompactLimitGraphTargetStep`

Assembles the closed symplectic graph target `FloerGraphTarget σ` for any Hamiltonian Floer
simplex `σ : AN.FloerHamiltonianSimplex M.symp n` and proves `TrajCompactLimitGraphTargetStep`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget

/-- Explicit construction of the closed symplectic graph target `FloerGraphTarget σ`. -/
def floerGraphTarget {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n) : FloerGraphTarget σ where
  E_big := EBig E n
  X_big := XBig X n
  M_big := M_big M n (weightK σ) (weightK_ne_zero σ)
  J_big := JBigTame σ
  T_param := TParam n
  paramMap := paramMap n
  paramMap_cont := continuous_paramMap n
  paramMap_surj := paramMap_surjective n
  mkPoint := mkPoint
  mkPoint_cont := mkPoint_cont n
  projX := projX
  projX_smooth := projX_smooth M n
  projX_mkPoint := projX_mkPoint
  projAngle := projAngle
  projAngle_cont := projAngle_cont n
  projAngle_mkPoint := projAngle_mkPoint
  projParam := projParam
  projParam_cont := projParam_cont n
  projParam_mkPoint := projParam_mkPoint
  mkPoint_inj := mkPoint_inj
  C_upper := C_upper σ
  C_upper_pos := C_upper_pos σ
  C_lower := C_lower
  C_lower_pos := C_lower_pos
  holomorphic_and_energy := fun a i s₀ θ hθ c hc U hU φ hφ hinj hdom hs =>
    holomorphic_and_energy_proof σ a i s₀ θ hθ c hc U hU φ hφ hinj hdom hs
  floerEq_of_holomorphic := fun T p i c hc s₀ θ hθ W hW hW_sub hs u hholo =>
    floerEq_of_holomorphic_proof σ T p i c hc s₀ θ hθ W hW hW_sub hs u hholo
  bubble_energy_eq := fun T p i c hc hbub s₀ θ hθ U hU φ hφ hs u K hKU =>
    bubble_energy_eq_proof σ T p i c hc hbub s₀ θ hθ U hU φ hφ hs u K hKU

/-- Final theorem proving `TrajCompactLimitGraphTargetStep`. -/
theorem proved : TrajCompactLimitGraphTargetStep :=
  fun _ _ _ _ _ _ _ _ _ _ σ => ⟨floerGraphTarget σ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.Basic
end
