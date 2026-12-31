import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergyCylGapSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.PeriodicFlow
import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.FixedPoints

/-!
# Vertex Hamiltonian flow and uncapped periodic orbit identification

For a vertex `v` of a Floer Hamiltonian simplex `σ`, wraps `σ.hamiltonian (vertex v)` as an
`HF.Hamiltonian M`, links its `FlowStatement M` flow to `(σ.flow v).evolution` on `[0, 1]` via
interval ODE uniqueness, extracts finiteness of the time-one fixed point set, and extends to the
global smooth two-sided periodicized flow `φ : ℝ → X → X`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
/-- Package the vertex Hamiltonian `σ.hamiltonian (vertex v)` as an `HF.Hamiltonian M`. -/
def vertexHamiltonian {M : GW.ClosedSymplectic E X} {n : ℕ}
    (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) : Hamiltonian M where
  value := σ.hamiltonian (AN.FloerSimplex.vertex v)
  smooth := by
    letI := M.symp.manifold
    obtain ⟨F, hF, hFeq⟩ := σ.hamiltonian_smooth
    have hmap : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
        (fun p : X × ℝ => ((AN.FloerSimplex.vertex v).val, p)) :=
      contMDiff_const.prod_mk contMDiff_id
    have hcomp : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : X × ℝ => F ((AN.FloerSimplex.vertex v).val, p)) :=
      hF.comp_contMDiff hmap fun p => ⟨(AN.FloerSimplex.vertex v).property, mem_univ p⟩
    have hfun : (fun p : X × ℝ => σ.hamiltonian (AN.FloerSimplex.vertex v) p.1 (p.2 : AN.FloerTime)) =
        (fun p : X × ℝ => F ((AN.FloerSimplex.vertex v).val, p)) :=
      funext fun p => (hFeq (AN.FloerSimplex.vertex v) p.1 p.2).symm
    rw [hfun]
    exact hcomp

/-- Any `Flow (vertexHamiltonian σ v)` agrees with `(σ.flow v).evolution` on `[0, 1]`. -/
theorem flow_eq_vertexFlow_on_Icc {M : GW.ClosedSymplectic E X} {n : ℕ}
    (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (F : Flow (vertexHamiltonian σ v)) (x : X) :
    ∀ t ∈ Icc (0 : ℝ) 1, F.evolution t x = (σ.flow v).evolution t x := by
  refine floerSolution_eq_on_Icc M (vertexHamiltonian σ v) zero_le_one
    (fun t ht => F.solves x t ht) (fun t ht => (σ.flow v).solves x t ht) ?_
  rw [F.initial x, (σ.flow v).initial x]

/-- Any `Flow (vertexHamiltonian σ v)` is regular by `(σ.flow v).nondegenerate`. -/
theorem flow_regular {M : GW.ClosedSymplectic E X} {n : ℕ}
    (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (F : Flow (vertexHamiltonian σ v)) : Regular F := by
  have heq1 : F.evolution 1 = (σ.flow v).evolution 1 :=
    funext fun x => flow_eq_vertexFlow_on_Icc σ v F x 1 ⟨zero_le_one, le_rfl⟩
  intro x hx w hw
  have hx' : (σ.flow v).evolution 1 x = x := by
    change F.evolution 1 x = x at hx
    rwa [heq1] at hx
  apply (σ.flow v).nondegenerate x hx' w
  change (hx ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution 1) x w : TangentSpace 𝓘(ℝ, E) x) = w at hw
  rw [castTangent] at hw ⊢
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((σ.flow v).evolution 1) x w : E) = w
  rw [← heq1]
  exact hw

/-- Package the global two-sided smooth flow and regularity data at vertex `v`. -/
structure VertexFlowData {M : GW.ClosedSymplectic E X} {n : ℕ}
    (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) where
  F : Flow (vertexHamiltonian σ v)
  regular : Regular F
  phi : ℝ → X → X
  ext : HF08GlobalExtension F phi

/-- Construct `VertexFlowData` from `FlowStatement M`. -/
def mkVertexFlowData {M : GW.ClosedSymplectic E X} {n : ℕ}
    (hflow : FlowStatement M) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (v : Fin (n + 1)) : VertexFlowData σ v :=
  let F : Flow (vertexHamiltonian σ v) := Classical.choice (hflow (vertexHamiltonian σ v)).1
  let hglob := globalFlow_of_flowStatement hflow (vertexHamiltonian σ v) F
  { F := F
    regular := flow_regular σ v F
    phi := Classical.choose hglob
    ext := (Classical.choose_spec hglob).1 }

namespace VertexFlowData

variable {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
  (D : VertexFlowData σ v)

omit [FiniteDimensional ℝ E] in
theorem phi_zero (x : X) : D.phi 0 x = x := by
  rw [D.ext.1 0 ⟨le_rfl, zero_le_one⟩, D.F.initial x]

omit [FiniteDimensional ℝ E] in
theorem phi_one (x : X) : D.phi 1 x = timeOne D.F x := by
  rw [D.ext.1 1 ⟨zero_le_one, le_rfl⟩]; rfl

omit [FiniteDimensional ℝ E] in
theorem phi_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × X => D.phi p.1 p.2) :=
  D.ext.2.1

omit [FiniteDimensional ℝ E] in
theorem phi_slice_smooth (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.phi t) :=
  D.phi_smooth.comp (contMDiff_const.prod_mk contMDiff_id)

omit [FiniteDimensional ℝ E] in
theorem phi_solves (x : X) (t : ℝ) :
    AN.IsFloerSolutionAt M.symp (vertexHamiltonian σ v).value (fun s => D.phi s x) t :=
  D.ext.2.2.1 x t

omit [FiniteDimensional ℝ E] in
theorem phi_add_one (x : X) (t : ℝ) : D.phi (t + 1) x = D.phi t (D.phi 1 x) := by
  rw [D.phi_one]
  exact D.ext.2.2.2.1 x t

omit [FiniteDimensional ℝ E] in
theorem phi_add_int_of_fixed {x : X} (hx : D.phi 1 x = x) (k : ℤ) (t : ℝ) :
    D.phi (t + (k : ℝ)) x = D.phi t x := by
  induction k using Int.induction_on generalizing t with
  | hz => simp
  | hp m ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, D.phi_add_one, hx, ih]
  | hn m ih =>
    have h1 : D.phi (t + ((-m : ℤ) : ℝ) - 1 + 1) x = D.phi (t + ((-m : ℤ) : ℝ) - 1) x := by
      rw [D.phi_add_one, hx]
    rw [sub_add_cancel, ih] at h1
    have h3 : t + ((-m - 1 : ℤ) : ℝ) = t + ((-m : ℤ) : ℝ) - 1 := by push_cast; ring
    rw [h3]
    exact h1.symm

/-- The set of time-one fixed points is finite. -/
theorem fixed_finite : {x : X | D.phi 1 x = x}.Finite := by
  have hset : {x : X | D.phi 1 x = x} = {x : X | timeOne D.F x = x} := by
    ext x; simp [D.phi_one]
  rw [hset]
  exact timeOne_fixed_finite D.F D.regular

/-- Any uncapped 1-periodic orbit starts at a fixed point of `D.phi 1` and equals `τ ↦ D.phi τ x₀`. -/
theorem uncappedOrbit_eq_phi (γ : UncappedOrbit σ v) :
    D.phi 1 (γ.loop 0) = γ.loop 0 ∧
    ∀ τ : ℝ, D.phi τ (γ.loop 0) = γ.loop (τ : AN.FloerTime) := by
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, D.phi t (γ.loop 0) = γ.loop (t : AN.FloerTime) := by
    refine floerSolution_eq_on_Icc M (vertexHamiltonian σ v) zero_le_one
      (fun t _ => D.phi_solves (γ.loop 0) t) (fun t _ => γ.ode t) ?_
    rw [D.phi_zero, QuotientAddGroup.mk_zero]
  have hfix : D.phi 1 (γ.loop 0) = γ.loop 0 := by
    have h1 := hIcc 1 ⟨zero_le_one, le_rfl⟩
    rw [show ((1 : ℝ) : AN.FloerTime) = 0 from AddCircle.coe_period 1] at h1
    exact h1
  refine ⟨hfix, fun τ => ?_⟩
  let k : ℤ := ⌊τ⌋
  let r : ℝ := τ - (k : ℝ)
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le τ), by
    dsimp only [r, k]; have := Int.lt_floor_add_one τ; linarith⟩
  have hτ : τ = r + (k : ℝ) := by dsimp [r]; ring
  rw [hτ, D.phi_add_int_of_fixed hfix k r, hIcc r hr, floerTime_add_int]

/-- In angular coordinates, `γ.angleLoop (2π τ) = D.phi τ (γ.loop 0)`. -/
theorem uncappedOrbit_angleLoop_eq_phi (γ : UncappedOrbit σ v) (τ : ℝ) :
    γ.angleLoop ((2 * Real.pi * τ : ℝ) : AN.AngleCircle) = D.phi τ (γ.loop 0) := by
  rw [UncappedOrbit.angleLoop, ← AN.unitCircleToAngle_mk τ, AddEquiv.symm_apply_apply]
  exact ((D.uncappedOrbit_eq_phi γ).2 τ).symm

end VertexFlowData

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
