import ImplicitAtlas.Specs.Full.HF.TrajCompactLocalSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.ODEUniqueness
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Basic
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.CoarseMetrization

/-!
# Autonomous vertex orbits, finiteness, and zero-energy characterization

Establishes the foundational orbit and autonomous-cylinder lemmas for
`XT3_HF_TRAJ_COMPACT_LOCAL_BREAKING_NECK`:
1. Constant Morse path `vertexPath v` satisfies `IsRescaledMorsePath 1 (vertexPath v)`.
2. `exists_constantNear_open` extracts an open neighborhood `W ∋ vertex v` where
   `σ.hamiltonian` and `σ.almostComplex` are constant.
3. Exact agreement between `AN.floerEnergyDensity` and `rescaledFloerDensity`, nonnegativity,
   translation invariance, and continuity of `rescaledFloerDensity` on smooth strips.
4. Finiteness of `UncappedOrbit σ v` (up to `.angleLoop`) via `σ.flow v` nondegeneracy and
   `GlobalFlow.floerSolution_eq_on_Icc`, yielding a uniform separation `sep > 0`.
5. `zero_energy_eq_orbit`: a `2π`-periodic smooth autonomous Floer map with zero energy density
   on a strip `{a < w.re < b}` is independent of `s` and equals `γ.angleLoop` for an
   `UncappedOrbit σ v`.
-/

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Orbits

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

private def t2Space_of_normed {V : Type} [NormedAddCommGroup V] : T2Space V :=
  ⟨fun x y hxy => by
    have hr : 0 < dist x y / 2 := half_pos (dist_pos.mpr hxy)
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hr, Metric.mem_ball_self hr,
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 : dist z x < dist x y / 2 := Metric.mem_ball.mp hzx
    have h2 : dist z y < dist x y / 2 := Metric.mem_ball.mp hzy
    have h3 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at h3
    linarith⟩

/-! ### Constant vertex Morse path and `constantNear` neighborhood -/

/-- The constant Morse path sitting at vertex `v`. -/
def vertexPath (v : Fin (n + 1)) : ℝ → AN.FloerSimplex n :=
  fun _ => AN.FloerSimplex.vertex v

theorem velocity_vertex_eq_zero (v : Fin (n + 1)) (j : Fin n) :
    AN.FloerSimplex.velocity (AN.FloerSimplex.vertex v).val j = 0 := by
  unfold AN.FloerSimplex.velocity AN.FloerSimplex.vertex
  dsimp only
  split_ifs
  · rw [mul_one, Real.sin_pi, mul_zero]
  · rw [mul_zero, Real.sin_zero, mul_zero]

theorem isRescaledMorsePath_vertexPath (v : Fin (n + 1)) :
    IsRescaledMorsePath 1 (vertexPath (n := n) v) := by
  refine ⟨zero_le_one, le_rfl, contDiff_const, fun s j => ?_⟩
  dsimp only [vertexPath]
  rw [velocity_vertex_eq_zero, mul_zero]
  exact hasDerivAt_const s _

/-- Open neighborhood `W` of `vertex v` on which `σ.hamiltonian` and `σ.almostComplex` are constant. -/
theorem exists_constantNear_open (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) :
    ∃ W : Set (AN.FloerSimplex n), IsOpen W ∧ AN.FloerSimplex.vertex v ∈ W ∧
      ∀ p ∈ W, σ.hamiltonian p = σ.hamiltonian (AN.FloerSimplex.vertex v) ∧
        σ.almostComplex p = σ.almostComplex (AN.FloerSimplex.vertex v) := by
  have h := σ.constantNear v
  rw [Filter.Eventually, mem_nhds_iff] at h
  obtain ⟨W, hWsub, hWopen, hvW⟩ := h
  exact ⟨W, hWopen, hvW, fun p hp => hWsub hp⟩

/-- Package `σ.hamiltonian (vertex v)` as a `HF.Hamiltonian M`. -/
def vertexHamiltonian (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) :
    Hamiltonian M where
  value := σ.hamiltonian (AN.FloerSimplex.vertex v)
  smooth := by
    letI := M.symp.manifold
    obtain ⟨F, hF, hFeq⟩ := σ.hamiltonian_smooth
    have hcomp : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : X × ℝ => F ((AN.FloerSimplex.vertex v).val, p)) :=
      hF.comp_contMDiff (contMDiff_const.prod_mk contMDiff_id)
        (fun p => ⟨(AN.FloerSimplex.vertex v).property, Set.mem_univ p⟩)
    have hfun : (fun p : X × ℝ => σ.hamiltonian (AN.FloerSimplex.vertex v) p.1 (p.2 : AN.FloerTime)) =
        (fun p : X × ℝ => F ((AN.FloerSimplex.vertex v).val, p)) :=
      funext fun p => (hFeq (AN.FloerSimplex.vertex v) p.1 p.2).symm
    rw [hfun]
    exact hcomp

/-! ### Autonomous reduction, density identity, and translation invariance -/

theorem isRescaledFloerOn_vertexPath_of_mem_W
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {W : Set (AN.FloerSimplex n)}
    (hW : ∀ p ∈ W, σ.hamiltonian p = σ.hamiltonian (AN.FloerSimplex.vertex v) ∧
      σ.almostComplex p = σ.almostComplex (AN.FloerSimplex.vertex v))
    {ℓ : ℝ → AN.FloerSimplex n} {uC : ℂ → X} {U : Set ℂ}
    (hℓW : ∀ w ∈ U, ℓ w.re ∈ W)
    (hFl : IsRescaledFloerOn σ ℓ 0 1 uC U) :
    IsRescaledFloerOn σ (vertexPath v) 0 1 uC U := by
  refine ⟨hFl.1, fun w hw => ?_⟩
  have hEq := hFl.2 w hw
  obtain ⟨hH, hJ⟩ := hW (ℓ w.re) (hℓW w hw)
  simpa only [vertexPath, hH, hJ] using hEq

theorem rescaledFloerDensity_eq_vertexPath
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {W : Set (AN.FloerSimplex n)}
    (hW : ∀ p ∈ W, σ.hamiltonian p = σ.hamiltonian (AN.FloerSimplex.vertex v) ∧
      σ.almostComplex p = σ.almostComplex (AN.FloerSimplex.vertex v))
    {ℓ : ℝ → AN.FloerSimplex n} {uC : ℂ → X} {w : ℂ}
    (hℓW : ℓ w.re ∈ W) :
    rescaledFloerDensity σ ℓ 0 1 uC w = rescaledFloerDensity σ (vertexPath v) 0 1 uC w := by
  obtain ⟨hH, hJ⟩ := hW (ℓ w.re) hℓW
  simp only [rescaledFloerDensity, vertexPath, hH, hJ]

/-- Pointwise nonnegativity of `rescaledFloerDensity` from tameness `σ.tame`. -/
theorem rescaledFloerDensity_nonneg (σ : AN.FloerHamiltonianSimplex M.symp n)
    (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (w : ℂ) :
    0 ≤ rescaledFloerDensity σ ℓ t₀ r u w := by
  unfold rescaledFloerDensity
  dsimp only
  have h1 : ∀ ξ : TangentSpace 𝓘(ℝ, E) (u w),
      0 ≤ M.symp.omega (u w) ξ ((σ.almostComplex (ℓ w.re)).endo (u w) ξ) := by
    intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ]
    · exact (σ.tame (ℓ w.re) (u w) ξ hξ).le
  have ha := h1 (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))
  have hb := h1 (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I -
    (r / (2 * Real.pi)) • AN.hamiltonianField M.symp
      (fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime))
      (u w))
  linarith

/-- Exact pointwise equality between `AN.floerEnergyDensity` and `rescaledFloerDensity` at `t₀ = 0, r = 1`. -/
theorem floerEnergyDensity_eq_rescaledFloerDensity
    (σ : AN.FloerHamiltonianSimplex M.symp n) (ℓ : ℝ → AN.FloerSimplex n)
    (u : AN.Cylinder → X) {U : Set ℂ} (hU : IsOpen U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun w : ℂ => u ((w.im : AN.AngleCircle), w.re)) U)
    {t s : ℝ} (hw : (s : ℂ) + (t : ℂ) * Complex.I ∈ U) :
    AN.floerEnergyDensity σ ℓ (fun r : ℝ × ℝ => u ((r.1 : AN.AngleCircle), r.2)) t s =
      rescaledFloerDensity σ ℓ 0 1 (fun w : ℂ => u ((w.im : AN.AngleCircle), w.re))
        ((s : ℂ) + (t : ℂ) * Complex.I) := by
  letI := M.symp.manifold
  set uC : ℂ → X := fun w => u ((w.im : AN.AngleCircle), w.re)
  set w₀ : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w₀.re = s := by simp [w₀]
  have hw_im : w₀.im = t := by simp [w₀]
  have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ :=
    (hsm.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
  -- s-derivative
  let ιs : ℝ → ℂ := fun s' => (s' : ℂ) + (t : ℂ) * Complex.I
  have hιs_d : HasDerivAt ιs (1 : ℂ) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
  have hιs_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s := hιs_d.differentiableAt.mdifferentiableAt
  have hcomp_s : (fun s' : ℝ => u ((t : AN.AngleCircle), s')) = uC ∘ ιs := by
    funext s'; simp [uC, ιs]
  have hvs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ (1 : ℂ) := by
    rw [hcomp_s]
    have h1 := mfderiv_comp s (g := uC) (f := ιs) huC_md hιs_md
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s (1 : ℝ) = (1 : ℂ) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ ιs s (1 : ℝ) = (1 : ℂ)
      rw [hιs_d.hasFDerivAt.fderiv]; simp
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ ιs) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (ιs s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιs s (1 : ℝ)) := by
      rw [h1]; rfl
    exact h3.trans (by rw [h2])
  -- t-derivative
  let ιt : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
  have hιt_d : HasDerivAt ιt Complex.I t := by
    have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h1.const_add (s : ℂ)
  have hιt_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιt t := hιt_d.differentiableAt.mdifferentiableAt
  have hcomp_t : (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) = uC ∘ ιt := by
    funext t'; simp [uC, ιt]
  have hvt : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w₀ Complex.I := by
    rw [hcomp_t]
    have h1 := mfderiv_comp t (g := uC) (f := ιt) huC_md hιt_md
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιt t (1 : ℝ) = Complex.I := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ ιt t (1 : ℝ) = Complex.I
      rw [hιt_d.hasFDerivAt.fderiv]; simp
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ ιt) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (ιt t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ιt t (1 : ℝ)) := by
      rw [h1]; rfl
    exact h3.trans (by rw [h2])
  have hu_eq : u ((t : AN.AngleCircle), s) = uC w₀ := by simp [uC, w₀]
  unfold AN.floerEnergyDensity rescaledFloerDensity
  dsimp only
  simp only [hw_re, hw_im, zero_add, one_mul]
  change (M.symp.omega (u ((t : AN.AngleCircle), s))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => u ((t : AN.AngleCircle), s')) s (1 : ℝ)) _ + _) / 2 = _
  rw [hvs, hvt, hu_eq]

/-- Translation in the `s`-direction preserves autonomous `IsRescaledFloerOn` and shifts density. -/
theorem isRescaledFloerOn_shift {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X} {U : Set ℂ} (hU : IsOpen U) (s₀ : ℝ)
    (hFl : IsRescaledFloerOn σ (vertexPath v) 0 1 uC U) :
    IsRescaledFloerOn σ (vertexPath v) 0 1 (fun w => uC (w + (s₀ : ℂ)))
      {w : ℂ | w + (s₀ : ℂ) ∈ U} := by
  letI := M.symp.manifold
  let sh : ℂ → ℂ := fun w => w + (s₀ : ℂ)
  have hsh_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ sh :=
    (contDiff_id.add contDiff_const).contMDiff
  have hsh_md : ∀ w, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) sh w :=
    fun w => hsh_sm.mdifferentiableAt (by simp)
  have hsh_deriv : ∀ w z : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) sh w z = z := by
    intro w z
    rw [mfderiv_eq_fderiv]
    have h1 : HasFDerivAt sh (ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).add_const (s₀ : ℂ)
    rw [h1.fderiv]
    rfl
  refine ⟨hFl.1.comp hsh_sm.contMDiffOn (fun w hw => hw), fun w hw => ?_⟩
  have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + (s₀ : ℂ)) :=
    (hFl.1.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
  have hcomp : ∀ z : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w' => uC (w' + (s₀ : ℂ))) w z =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + (s₀ : ℂ)) z := by
    intro z
    have h1 := mfderiv_comp w (g := uC) (f := sh) huC_md (hsh_md w)
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ sh) w z =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (sh w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) sh w z) := by
      rw [h1]; rfl
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ sh) w z = _
    rw [h2, hsh_deriv w z]
  have him : (w + (s₀ : ℂ)).im = w.im := by simp
  have heq := hFl.2 (w + (s₀ : ℂ)) hw
  simp only [vertexPath, him] at heq ⊢
  rw [hcomp (1 : ℂ), hcomp Complex.I]
  exact heq

theorem rescaledFloerDensity_shift {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X} {U : Set ℂ} (hU : IsOpen U) (s₀ : ℝ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC U)
    {w : ℂ} (hw : w + (s₀ : ℂ) ∈ U) :
    rescaledFloerDensity σ (vertexPath v) 0 1 (fun w' => uC (w' + (s₀ : ℂ))) w =
      rescaledFloerDensity σ (vertexPath v) 0 1 uC (w + (s₀ : ℂ)) := by
  letI := M.symp.manifold
  let sh : ℂ → ℂ := fun w' => w' + (s₀ : ℂ)
  have hsh_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ sh :=
    (contDiff_id.add contDiff_const).contMDiff
  have hsh_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) sh w :=
    hsh_sm.mdifferentiableAt (by simp)
  have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + (s₀ : ℂ)) :=
    (hsm.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by simp)
  have hcomp : ∀ z : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w' => uC (w' + (s₀ : ℂ))) w z =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + (s₀ : ℂ)) z := by
    intro z
    have h1 := mfderiv_comp w (g := uC) (f := sh) huC_md hsh_md
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) sh w z = z := by
      have hsh_fderiv : HasFDerivAt sh (ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).add_const (s₀ : ℂ)
      rw [mfderiv_eq_fderiv, hsh_fderiv.fderiv]; rfl
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ sh) w z =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (sh w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) sh w z) := by
      rw [h1]; rfl
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ sh) w z = _
    rw [h3, h2]
  have him : (w + (s₀ : ℂ)).im = w.im := by simp
  unfold rescaledFloerDensity
  dsimp only
  simp only [vertexPath, him, hcomp (1 : ℂ), hcomp Complex.I]

/-! ### Finiteness of `UncappedOrbit σ v` -/

/-- Two `UncappedOrbit σ v` agreeing at `0` have the same loop. -/
theorem uncappedOrbit_loop_eq_of_zero (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    {γ₁ γ₂ : UncappedOrbit σ v} (h0 : γ₁.loop 0 = γ₂.loop 0) :
    γ₁.loop = γ₂.loop := by
  let H := vertexHamiltonian σ v
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ₁.loop (t : AN.FloerTime) = γ₂.loop (t : AN.FloerTime) :=
    floerSolution_eq_on_Icc M H zero_le_one (fun t _ => γ₁.ode t) (fun t _ => γ₂.ode t)
      (by simpa using h0)
  funext z
  set r := (AddCircle.equivIco (1 : ℝ) 0 z).val
  have hr_ico : r ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 z).property
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr_ico.1, by linarith [hr_ico.2]⟩
  have hrz : (r : AN.FloerTime) = z := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
  rw [← hrz]
  exact hIcc r hr_icc

/-- Every `UncappedOrbit σ v` starts at a time-1 fixed point of `σ.flow v`. -/
theorem uncappedOrbit_fixed (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (γ : UncappedOrbit σ v) :
    (σ.flow v).evolution 1 (γ.loop 0) = γ.loop 0 := by
  let H := vertexHamiltonian σ v
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (σ.flow v).evolution t (γ.loop 0) = γ.loop (t : AN.FloerTime) :=
    floerSolution_eq_on_Icc M H zero_le_one
      ((σ.flow v).solves (γ.loop 0)) (fun t _ => γ.ode t)
      (by rw [(σ.flow v).initial]; rfl)
  have h1 := hIcc 1 ⟨zero_le_one, le_rfl⟩
  rw [h1]
  congr 1
  exact AddCircle.coe_period (1 : ℝ)

/-- The set of time-1 fixed points of `σ.flow v` is finite (isolated by nondegeneracy in compact `X`). -/
theorem finite_fixedPoints_timeOne (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) :
    Set.Finite {x : X | (σ.flow v).evolution 1 x = x} := by
  letI := M.compact
  letI := M.hausdorff
  letI := M.symp.manifold
  set φ : X → X := (σ.flow v).evolution 1
  set S : Set X := {x : X | φ x = x}
  have hφ_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := (σ.flow v).timeOne_smooth
  have hS_closed : IsClosed S := isClosed_eq hφ_sm.continuous continuous_id
  have hS_comp : IsCompact S := hS_closed.isCompact
  -- Show every point `x ∈ S` is isolated in `S` (i.e. `∃ U open, x ∈ U ∧ U ∩ S = {x}`).
  have hisol : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ S ⊆ {x} := by
    intro x hx
    set c := extChartAt 𝓘(ℝ, E) x
    set y₀ : E := c x
    let g : E → E := fun y => c (φ (c.symm y)) - y
    have hφx : φ x = x := hx
    have hφ_cont : ContinuousAt φ x := hφ_sm.continuous.continuousAt
    have hdom : {y : E | y ∈ c.target ∧ φ (c.symm y) ∈ c.source} ∈ 𝓝 y₀ := by
      have h1 : c.target ∈ 𝓝 y₀ := (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
      have h2 : c.symm ⁻¹' (φ ⁻¹' c.source) ∈ 𝓝 y₀ := by
        have hc_inv : c.symm y₀ = x := c.left_inv (mem_extChartAt_source x)
        have hsrc : c.source ∈ 𝓝 (φ (c.symm y₀)) := by
          rw [hc_inv, hφx]; exact extChartAt_source_mem_nhds x
        have hφ_at : ContinuousAt φ (c.symm y₀) := by rw [hc_inv]; exact hφ_cont
        have hcs_at : ContinuousAt c.symm y₀ := continuousAt_extChartAt_symm x
        exact (hφ_at.comp hcs_at).preimage_mem_nhds hsrc
      exact Filter.inter_mem h1 h2
    -- `g` is differentiable at `y₀` with derivative `L = fderiv ℝ (c ∘ φ ∘ c.symm) y₀ - id`.
    have hg_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => c (φ (c.symm y))) y₀ := by
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y₀ :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (c.symm y₀) :=
        hφ_sm.mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (φ (c.symm y₀)) := by
        have hc_inv : c.symm y₀ = x := c.left_inv (mem_extChartAt_source x)
        rw [hc_inv, hφx]
        exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).mdifferentiableAt (by simp)
      exact h3.comp y₀ (h2.comp y₀ h1)
    have hg_diff : DifferentiableAt ℝ (fun y => c (φ (c.symm y))) y₀ :=
      mdifferentiableAt_iff_differentiableAt.mp hg_md
    have hgd : HasFDerivAt g (fderiv ℝ (fun y => c (φ (c.symm y))) y₀ - ContinuousLinearMap.id ℝ E) y₀ :=
      hg_diff.hasFDerivAt.sub (hasFDerivAt_id y₀)
    -- Show `L := fderiv ℝ (c ∘ φ ∘ c.symm) y₀ - id` is injective using `(σ.flow v).nondegenerate x hx`.
    set L : E →L[ℝ] E := fderiv ℝ (fun y => c (φ (c.symm y))) y₀ - ContinuousLinearMap.id ℝ E
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hLw : fderiv ℝ (fun y => c (φ (c.symm y))) y₀ w = w := sub_eq_zero.mp hw
      -- Identify `fderiv ℝ (c ∘ φ ∘ c.symm) y₀` with `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x` (on `TangentSpace 𝓘(ℝ, E) x = E`).
      have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x = fderiv ℝ (fun y => c (φ (c.symm y))) y₀ := by
        simp only [mfderiv, if_pos (hφ_sm.mdifferentiableAt (by simp)), writtenInExtChartAt, hφx,
          modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
        rfl
      have hnd := (σ.flow v).nondegenerate x hx w
      apply hnd
      have heq_w : ∀ {z : X} (h : z = x) (v : E), (h ▸ v : TangentSpace 𝓘(ℝ, E) x) = v := by
        rintro z rfl v; rfl
      rw [heq_w hx (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w), hmf_eq]
      exact hLw
    -- On finite-dimensional `E`, an injective CLM `L` has a positive lower bound `c₀ > 0`.
    haveI : T2Space E := t2Space_of_normed
    let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo L.toLinearMap hL_inj
    let Linv : E →L[ℝ] E := e.symm.toLinearMap.toContinuousLinearMap
    have hinv_pos : 0 < ‖Linv‖ + 1 := by positivity
    set c₀ : ℝ := (‖Linv‖ + 1)⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.mpr hinv_pos
    have hL_lb : ∀ w : E, c₀ * ‖w‖ ≤ ‖L w‖ := by
      intro w
      have h1 : ‖w‖ = ‖Linv (L w)‖ := by
        have hLinv : Linv (L w) = e.symm (e w) := rfl
        rw [hLinv, e.symm_apply_apply]
      have h2 : ‖Linv (L w)‖ ≤ ‖Linv‖ * ‖L w‖ := ContinuousLinearMap.le_opNorm Linv (L w)
      have h3 : ‖w‖ ≤ ‖L w‖ * (‖Linv‖ + 1) := by
        nlinarith [norm_nonneg (L w)]
      rw [← div_le_iff₀ hinv_pos] at h3
      simpa only [c₀, div_eq_inv_mul] using h3
    -- From `hgd : HasFDerivAt g L y₀`, `‖g y - g y₀ - L (y - y₀)‖ ≤ (c₀ / 2) * ‖y - y₀‖` near `y₀`.
    have hsmall : ∀ᶠ y in 𝓝 y₀, ‖g y - g y₀ - L (y - y₀)‖ ≤ (c₀ / 2) * ‖y - y₀‖ :=
      hgd.isLittleO.bound (half_pos hc₀_pos)
    have hgy₀ : g y₀ = 0 := by
      simp only [g, c.left_inv (mem_extChartAt_source x), hφx, y₀, sub_self]
    obtain ⟨V, hVsub, hVopen, hy₀V⟩ := mem_nhds_iff.mp (hsmall.and hdom)
    let U : Set X := c.source ∩ c ⁻¹' V
    have hUopen : IsOpen U :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hVopen
    have hxU : x ∈ U := ⟨mem_extChartAt_source x, hy₀V⟩
    refine ⟨U, hUopen, hxU, fun x' ⟨hx'U, hx'S⟩ => ?_⟩
    have hcx'V : c x' ∈ V := hx'U.2
    have ⟨hbound, hdom'⟩ := hVsub hcx'V
    have hcx'_inv : c.symm (c x') = x' := c.left_inv hx'U.1
    have hφx' : φ x' = x' := hx'S
    have hgx' : g (c x') = 0 := by
      simp only [g, hcx'_inv, hφx', sub_self]
    have h1 : ‖L (c x' - y₀)‖ ≤ (c₀ / 2) * ‖c x' - y₀‖ := by
      simpa only [hgx', hgy₀, sub_zero, zero_sub, norm_neg] using hbound
    have h2 : c₀ * ‖c x' - y₀‖ ≤ ‖L (c x' - y₀)‖ := hL_lb (c x' - y₀)
    have hnorm0 : ‖c x' - y₀‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖c x' - y₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    have hcy : c x' = y₀ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hx'eq : x' = x := by
      calc x' = c.symm (c x') := hcx'_inv.symm
        _ = c.symm y₀ := by rw [hcy]
        _ = x := c.left_inv (mem_extChartAt_source x)
    exact hx'eq
  -- Compactness + open cover of `S` by `{U_x}` with `U_x ∩ S ⊆ {x}` yields finiteness of `S`.
  choose U hUopen hxU hUS using hisol
  obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover (fun x : S => U x.1 x.2)
    (fun x => hUopen x.1 x.2) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩)
  refine (t.image Subtype.val).finite_toSet.subset fun x hx => ?_
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (ht hx)
  have hxeq : x = z.1 := hUS z.1 z.2 ⟨hxz, hx⟩
  rw [hxeq]
  exact Finset.mem_image.mpr ⟨z, hz, rfl⟩

/-- Every `ClosedSymplectic` manifold admits a compatible metric space structure. -/
theorem exists_metricSpace_of_closedSymplectic (M : GW.ClosedSymplectic E X) :
    ∃ d : MetricSpace X, d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› := by
  haveI := M.compact
  haveI := M.hausdorff
  have hsc : SecondCountableTopology X :=
    ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.secondCountable_charted E X
  exact ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.metricOfCompactCoarseTopology
    X ‹TopologicalSpace X› M.compact M.hausdorff hsc

/-- There is a finite set of `UncappedOrbit σ v` realizing every `γ.angleLoop`. -/
theorem exists_finite_uncappedOrbits (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)) :
    ∃ S : Finset (UncappedOrbit σ v), ∀ γ : UncappedOrbit σ v,
      ∃ γ₀ ∈ S, γ.angleLoop = γ₀.angleLoop := by
  set F : Set X := {x : X | (σ.flow v).evolution 1 x = x}
  have hF : F.Finite := finite_fixedPoints_timeOne σ v
  set img : Set X := {x : X | ∃ γ : UncappedOrbit σ v, γ.loop 0 = x}
  have himg_sub : img ⊆ F := by
    rintro x ⟨γ, rfl⟩
    exact uncappedOrbit_fixed σ v γ
  have himg_fin : img.Finite := hF.subset himg_sub
  haveI : DecidableEq (UncappedOrbit σ v) := Classical.decEq _
  let pick : img → UncappedOrbit σ v := fun x => Classical.choose x.2
  have hpick : ∀ x : img, (pick x).loop 0 = x.1 := fun x => Classical.choose_spec x.2
  refine ⟨himg_fin.toFinset.attach.image (fun x => pick ⟨x.1, himg_fin.mem_toFinset.mp x.2⟩), ?_⟩
  intro γ
  have hmem : γ.loop 0 ∈ img := ⟨γ, rfl⟩
  let x : img := ⟨γ.loop 0, hmem⟩
  refine ⟨pick x, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨⟨γ.loop 0, himg_fin.mem_toFinset.mpr hmem⟩,
      Finset.mem_attach _ _, rfl⟩
  · have hloop : γ.loop = (pick x).loop := uncappedOrbit_loop_eq_of_zero σ v (hpick x).symm
    funext t
    simp only [UncappedOrbit.angleLoop, hloop]

/-- Distinct `UncappedOrbit σ v` (by `.angleLoop`) are uniformly separated in any compatible metric. -/
theorem exists_orbit_sep (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (d : MetricSpace X) (_hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›) :
    ∃ sep : ℝ, 0 < sep ∧ ∀ γ₁ γ₂ : UncappedOrbit σ v,
      (∀ t : AN.AngleCircle, @dist X d.toDist (γ₁.angleLoop t) (γ₂.angleLoop t) < sep) →
      γ₁.angleLoop = γ₂.angleLoop := by
  have hdist_pos : ∀ (γ₁ γ₂ : UncappedOrbit σ v), γ₁.angleLoop ≠ γ₂.angleLoop →
      ∃ t : AN.AngleCircle, 0 < @dist X d.toDist (γ₁.angleLoop t) (γ₂.angleLoop t) := by
    intro γ₁ γ₂ hne
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    exact ⟨t, (@dist_pos X d (γ₁.angleLoop t) (γ₂.angleLoop t)).mpr ht⟩
  obtain ⟨S, hS⟩ := exists_finite_uncappedOrbits σ v
  haveI : ∀ p : UncappedOrbit σ v × UncappedOrbit σ v,
      Decidable (p.1.angleLoop = p.2.angleLoop) := fun _ => Classical.propDecidable _
  let δ : UncappedOrbit σ v × UncappedOrbit σ v → ℝ := fun p =>
    if h : p.1.angleLoop = p.2.angleLoop then 1
    else @dist X d.toDist (p.1.angleLoop (Classical.choose (hdist_pos p.1 p.2 h)))
      (p.2.angleLoop (Classical.choose (hdist_pos p.1 p.2 h)))
  have hδ_pos : ∀ p, 0 < δ p := by
    intro p
    dsimp only [δ]
    split_ifs with h
    · exact zero_lt_one
    · exact Classical.choose_spec (hdist_pos p.1 p.2 h)
  by_cases hS0 : (S ×ˢ S).Nonempty
  · set sep : ℝ := (S ×ˢ S).inf' hS0 δ
    have hsep_pos : 0 < sep := (Finset.lt_inf'_iff hS0).mpr fun p _ => hδ_pos p
    refine ⟨sep, hsep_pos, fun γ₁ γ₂ hclose => ?_⟩
    obtain ⟨g₁, hg₁, heq₁⟩ := hS γ₁
    obtain ⟨g₂, hg₂, heq₂⟩ := hS γ₂
    by_contra hne
    have hne' : g₁.angleLoop ≠ g₂.angleLoop := by rwa [← heq₁, ← heq₂]
    have hmem_prod : (g₁, g₂) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hg₁, hg₂⟩
    have hle : sep ≤ δ (g₁, g₂) := Finset.inf'_le δ hmem_prod
    have hδ_eq : δ (g₁, g₂) =
        @dist X d.toDist (g₁.angleLoop (Classical.choose (hdist_pos g₁ g₂ hne')))
          (g₂.angleLoop (Classical.choose (hdist_pos g₁ g₂ hne'))) := by
      dsimp only [δ]
      rw [dif_neg hne']
    have hlt := hclose (Classical.choose (hdist_pos g₁ g₂ hne'))
    rw [heq₁, heq₂] at hlt
    linarith
  · refine ⟨1, zero_lt_one, fun γ₁ γ₂ _ => ?_⟩
    obtain ⟨g₁, hg₁, _⟩ := hS γ₁
    obtain ⟨g₂, hg₂, _⟩ := hS γ₂
    exact absurd ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩⟩ hS0

/-! ### Exact density formula, continuity, and zero-energy characterization -/

/-- On any autonomous Floer solution at vertex `v`, the energy density equals
`ω(∂_s u, ∂_t u) + (1 / 2π) dH_v(∂_s u)`. -/
theorem rescaledFloerDensity_eq_omega_add_dH
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X} {U : Set ℂ}
    (hFl : IsRescaledFloerOn σ (vertexPath v) 0 1 uC U)
    {w : ℂ} (hw : w ∈ U) :
    rescaledFloerDensity σ (vertexPath v) 0 1 uC w =
      M.symp.omega (uC w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I) +
      (1 / (2 * Real.pi)) *
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
            ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (uC w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ))) := by
  have hEq := hFl.2 w hw
  simp only [vertexPath, zero_add, one_mul] at hEq
  set x := uC w
  set J := (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x
  set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ)
  set vt0 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I
  set Hw : X → ℝ := fun y =>
    σ.hamiltonian (AN.FloerSimplex.vertex v) y ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime)
  set XH := AN.hamiltonianField M.symp Hw x
  set vt := vt0 - (1 / (2 * Real.pi)) • XH
  have hvt : vt = J vs := by
    change vt0 - (1 / (2 * Real.pi)) • XH = J vs
    rw [← hEq]
    abel
  have hJvt : J vt = -vs := by
    rw [hvt]
    exact (σ.almostComplex (AN.FloerSimplex.vertex v)).sq x vs
  have hsym : M.symp.omega x vt (J vt) = M.symp.omega x vs (J vs) := by
    rw [hJvt, hvt, map_neg, M.symp.skew x (J vs) vs, neg_neg]
  have hdens : rescaledFloerDensity σ (vertexPath v) 0 1 uC w = M.symp.omega x vs (J vs) := by
    unfold rescaledFloerDensity
    dsimp only [vertexPath]
    simp only [zero_add, one_mul]
    change (M.symp.omega x vs (J vs) + M.symp.omega x vt (J vt)) / 2 = M.symp.omega x vs (J vs)
    rw [hsym]
    ring
  rw [hdens, ← hvt]
  change M.symp.omega x vs (vt0 - (1 / (2 * Real.pi)) • XH) = _
  rw [map_sub, _root_.map_smul, smul_eq_mul, M.symp.skew x vs XH,
    AN.hamiltonianField_spec M.symp Hw x vs]
  ring

/-- `rescaledFloerDensity` is continuous on `U` for any autonomous Floer solution on open `U`. -/
theorem rescaledFloerDensity_continuousOn
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (hFl : IsRescaledFloerOn σ (vertexPath v) 0 1 uC U) :
    ContinuousOn (rescaledFloerDensity σ (vertexPath v) 0 1 uC) U := by
  letI := M.symp.manifold
  rw [continuousOn_iff_continuous_restrict]
  -- Check continuity at each `w₀ ∈ U` by rewriting in the extended chart at `x₀ = uC w₀`.
  rw [continuous_iff_continuousAt]
  rintro ⟨w₀, hw₀⟩
  suffices h : ContinuousAt (rescaledFloerDensity σ (vertexPath v) 0 1 uC) w₀ from
    h.comp continuousAt_subtype_val
  set x₀ := uC w₀
  set c := extChartAt 𝓘(ℝ, E) x₀
  have huC_cont : ContinuousAt uC w₀ := (hFl.1.continuousOn.continuousAt (hU.mem_nhds hw₀))
  have hnb : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ uC w ∈ c.source :=
    Filter.inter_mem (hU.mem_nhds hw₀) (huC_cont.preimage_mem_nhds (extChartAt_source_mem_nhds x₀))
  -- Smoothness of `f := c ∘ uC` near `w₀`.
  have hf_sm : ContDiffAt ℝ ∞ (fun w => c (uC w)) w₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC w₀ := hFl.1.contMDiffAt (hU.mem_nhds hw₀)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x₀ :=
      contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp w₀ h1)
  have hds_cont : ContinuousAt (fun w => fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ)) w₀ :=
    ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.continuousAt).comp
      ((hf_sm.fderiv_right (m := 0) (by simp)).continuousAt)
  have hdt_cont : ContinuousAt (fun w => fderiv ℝ (fun w' => c (uC w')) w Complex.I) w₀ :=
    ((ContinuousLinearMap.apply ℝ E Complex.I).continuous.continuousAt).comp
      ((hf_sm.fderiv_right (m := 0) (by simp)).continuousAt)
  -- Express `ω(uC w)(∂_s uC w, ∂_t uC w)` via `chartTwoForm` and a basis of `E`.
  let b := Module.finBasis ℝ E
  have hω_cont : ContinuousAt (fun w =>
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (c (uC w))
        (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ))
        (fderiv ℝ (fun w' => c (uC w')) w Complex.I)) w₀ := by
    have hexpand : ∀ w,
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (c (uC w))
          (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ))
          (fderiv ℝ (fun w' => c (uC w')) w Complex.I) =
        ∑ i, ∑ j,
          (b.repr (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ)) i) *
          (b.repr (fderiv ℝ (fun w' => c (uC w')) w Complex.I) j) *
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (c (uC w)) (b i) (b j) := by
      intro w
      set y := c (uC w)
      set ξ := fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ)
      set η := fderiv ℝ (fun w' => c (uC w')) w Complex.I
      have hξ : ξ = ∑ i, (b.repr ξ i) • b i := (b.sum_repr ξ).symm
      have hη : η = ∑ j, (b.repr η j) • b j := (b.sum_repr η).symm
      conv_lhs => rw [hξ, hη]
      simp only [AN.chartTwoForm, map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexpand]
    haveI : T2Space E := t2Space_of_normed
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
    have h1 : ContinuousAt (fun w => b.repr (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ)) i) w₀ :=
      ((b.coord i).continuous_of_finiteDimensional.continuousAt).comp hds_cont
    have h2 : ContinuousAt (fun w => b.repr (fderiv ℝ (fun w' => c (uC w')) w Complex.I) j) w₀ :=
      ((b.coord j).continuous_of_finiteDimensional.continuousAt).comp hdt_cont
    have h3 : ContinuousAt (fun w =>
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (c (uC w)) (b i) (b j)) w₀ := by
      have hsm := (M.symp.smooth x₀ (b i) (b j)).continuousOn.continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
      exact ContinuousAt.comp
        (g := fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ y (b i) (b j))
        (f := fun w => c (uC w)) hsm hf_sm.continuousAt
    exact (h1.mul h2).mul h3
  -- Express `dH_v(∂_s uC w)` in chart `c` using `(vertexHamiltonian σ v).smooth`.
  let Hchart : E × ℝ → ℝ := fun p =>
    σ.hamiltonian (AN.FloerSimplex.vertex v) (c.symm p.1) (p.2 : AN.FloerTime)
  have hHchart_sm : ContDiffAt ℝ ∞ Hchart (c x₀, w₀.im / (2 * Real.pi)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : E × ℝ => (c.symm p.1, p.2)) (c x₀, w₀.im / (2 * Real.pi)) := by
      have hc_symm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (c x₀) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
      exact (hc_symm.comp (c x₀, w₀.im / (2 * Real.pi)) contMDiffAt_fst).prod_mk contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : X × ℝ => σ.hamiltonian (AN.FloerSimplex.vertex v) p.1 (p.2 : AN.FloerTime))
        (c.symm (c x₀), w₀.im / (2 * Real.pi)) :=
      (vertexHamiltonian σ v).smooth.contMDiffAt
    have hcomp := h2.comp (c x₀, w₀.im / (2 * Real.pi)) h1
    have h2' := (contMDiffAt_iff.mp hcomp).2
    have hrange : Set.range (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) = Set.univ := by
      ext ⟨a, b⟩; exact ⟨fun _ => trivial, fun _ => ⟨⟨a, b⟩, rfl⟩⟩
    rw [hrange, contDiffWithinAt_univ] at h2'
    simpa only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_symm,
      PartialEquiv.prod_coe, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_def, id_eq] using h2'
  have hH_cont : ContinuousAt (fun w =>
      fderiv ℝ Hchart (c (uC w), w.im / (2 * Real.pi))
        (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ), (0 : ℝ))) w₀ := by
    have harg1 : ContinuousAt (fun w => (c (uC w), w.im / (2 * Real.pi))) w₀ :=
      hf_sm.continuousAt.prod ((Complex.continuous_im.continuousAt).div_const _)
    have hdf : ContinuousAt (fun w => fderiv ℝ Hchart (c (uC w), w.im / (2 * Real.pi))) w₀ :=
      ContinuousAt.comp (g := fderiv ℝ Hchart) (f := fun w => (c (uC w), w.im / (2 * Real.pi)))
        ((hHchart_sm.fderiv_right (m := 0) (by simp)).continuousAt) harg1
    exact (isBoundedBilinearMap_apply.continuous.continuousAt).comp
      (hdf.prod (hds_cont.prod continuousAt_const))
  have hsum_cont : ContinuousAt (fun w =>
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (c (uC w))
        (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ))
        (fderiv ℝ (fun w' => c (uC w')) w Complex.I) +
      (1 / (2 * Real.pi)) *
        fderiv ℝ Hchart (c (uC w), w.im / (2 * Real.pi))
          (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ), (0 : ℝ))) w₀ :=
    hω_cont.add (continuousAt_const.mul hH_cont)
  refine hsum_cont.congr ?_
  filter_upwards [hnb] with w ⟨hwU, hwu⟩
  rw [rescaledFloerDensity_eq_omega_add_dH hFl hwU]
  have huC_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w :=
    (hFl.1.contMDiffAt (hU.mem_nhds hwU)).mdifferentiableAt (by simp)
  have hwu_chart : uC w ∈ (chartAt E x₀).source := by
    simpa only [c, extChartAt_source] using hwu
  have hc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (uC w) :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀) |>.contMDiffAt
      ((chartAt E x₀).open_source.mem_nhds hwu_chart)).mdifferentiableAt (by simp)
  have hctgt : c (uC w) ∈ c.target := c.map_source hwu
  have hcsymm_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (uC w)) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀) |>.contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hctgt)).mdifferentiableAt (by simp)
  -- `c.symm (c (uC w')) = uC w'` near `w`, so `d(c.symm) (d(c ∘ uC) z) = d uC z`.
  have hinv_ev : (fun w' => c.symm (c (uC w'))) =ᶠ[𝓝 w] uC := by
    have hcont : ContinuousAt uC w := (hFl.1.continuousOn.continuousAt (hU.mem_nhds hwU))
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hwu)] with w' hw'
    exact c.left_inv hw'
  have hduC : ∀ z : ℂ,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (uC w)) (fderiv ℝ (fun w' => c (uC w')) w z) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w z := by
    intro z
    have hcu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w' => c (uC w')) w :=
      hc_md.comp w huC_md
    have h1 := mfderiv_comp w (g := c.symm) (f := fun w' => c (uC w')) hcsymm_md hcu_md
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w' => c.symm (c (uC w'))) w =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w := hinv_ev.mfderiv_eq
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w' => c (uC w')) w =
        fderiv ℝ (fun w' => c (uC w')) w := mfderiv_eq_fderiv
    have h4 := DFunLike.congr_fun (h2.symm.trans h1) z
    simpa only [ContinuousLinearMap.comp_apply, h3] using h4.symm
  -- Identify `chartTwoForm` with `M.symp.omega (uC w)`.
  have hω_eq :
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (c (uC w))
        (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ))
        (fderiv ℝ (fun w' => c (uC w')) w Complex.I) =
      M.symp.omega (uC w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I) := by
    unfold AN.chartTwoForm
    dsimp only
    have hmd_eq : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c (uC w)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (uC w)) :=
      mfderivWithin_eq_mfderiv ((isOpen_extChartAt_target x₀).uniqueMDiffWithinAt hctgt) hcsymm_md
    rw [hmd_eq, c.left_inv hwu]
    congr 1
    · exact congrArg (M.symp.omega (uC w)) (hduC (1 : ℂ))
    · exact hduC Complex.I
  -- Identify `fderiv ℝ Hchart ... (v, 0)` with `mfderiv H_v (uC w) (d uC w 1)`.
  have hdH_eq :
      fderiv ℝ Hchart (c (uC w), w.im / (2 * Real.pi))
        (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ), (0 : ℝ)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
          ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime))
        (uC w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ)) := by
    set t₀ := w.im / (2 * Real.pi)
    let ι : E → E × ℝ := fun y => (y, t₀)
    have hι_d : HasFDerivAt ι (ContinuousLinearMap.inl ℝ E ℝ) (c (uC w)) :=
      (hasFDerivAt_id (c (uC w))).prod (hasFDerivAt_const t₀ (c (uC w)))
    have hHchart_sm_w : ContDiffAt ℝ ∞ Hchart (c (uC w), t₀) := by
      have hc_symm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (c (uC w)) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀)).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hctgt)
      have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : E × ℝ => (c.symm p.1, p.2)) (c (uC w), t₀) :=
        (hc_symm.comp (c (uC w), t₀) contMDiffAt_fst).prod_mk contMDiffAt_snd
      have hcomp := ((vertexHamiltonian σ v).smooth.contMDiffAt).comp (c (uC w), t₀) h1
      have h2' := (contMDiffAt_iff.mp hcomp).2
      have hrange : Set.range (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) = Set.univ := by
        ext ⟨a, b⟩; exact ⟨fun _ => trivial, fun _ => ⟨⟨a, b⟩, rfl⟩⟩
      rw [hrange, contDiffWithinAt_univ] at h2'
      simpa only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_symm,
        PartialEquiv.prod_coe, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_def, id_eq] using h2'
    have hHchart_d : DifferentiableAt ℝ Hchart (c (uC w), t₀) :=
      hHchart_sm_w.differentiableAt (by simp)
    have hcomp1 : fderiv ℝ (Hchart ∘ ι) (c (uC w)) =
        (fderiv ℝ Hchart (c (uC w), t₀)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
      (hHchart_d.hasFDerivAt.comp (c (uC w)) hι_d).fderiv
    have hHy_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y (t₀ : AN.FloerTime)) (uC w) :=
      ((vertexHamiltonian σ v).smooth.contMDiffAt.comp (uC w)
        (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by simp)
    have hcomp2 := mfderiv_comp (c (uC w))
      (g := fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y (t₀ : AN.FloerTime))
      (f := c.symm) (by rw [c.left_inv hwu]; exact hHy_md) hcsymm_md
    rw [← hduC (1 : ℂ)]
    have hstep : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        ((fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y (t₀ : AN.FloerTime)) ∘ c.symm)
        (c (uC w)) (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y (t₀ : AN.FloerTime))
          (c.symm (c (uC w)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (uC w)) (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ))) := by
      rw [hcomp2]; rfl
    rw [c.left_inv hwu] at hstep
    have hstep1 :
        fderiv ℝ Hchart (c (uC w), t₀) (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ), (0 : ℝ)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Hchart ∘ ι) (c (uC w))
          (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ)) := by
      change (fderiv ℝ Hchart (c (uC w), t₀)).comp (ContinuousLinearMap.inl ℝ E ℝ)
          (fderiv ℝ (fun w' => c (uC w')) w (1 : ℂ)) = _
      rw [mfderiv_eq_fderiv, hcomp1]
      rfl
    exact hstep1.trans hstep
  rw [hω_eq, hdH_eq]

/-- Zero-energy autonomous Floer strip is independent of `s` and equals an `UncappedOrbit σ v`. -/
theorem zero_energy_eq_orbit
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {a b : ℝ} (hab : a < b) {uC : ℂ → X}
    (hper : ∀ w : ℂ, uC (w + (2 * Real.pi : ℝ) * Complex.I) = uC w)
    (hFl : IsRescaledFloerOn σ (vertexPath v) 0 1 uC {w : ℂ | a < w.re ∧ w.re < b})
    (hE0 : rescaledFloerEnergy σ (vertexPath v) 0 1 uC {w : ℂ | a < w.re ∧ w.re < b} = 0) :
    ∃ γ : UncappedOrbit σ v, ∀ w : ℂ, a < w.re → w.re < b →
      uC w = γ.angleLoop (w.im : AN.AngleCircle) := by
  letI := M.symp.manifold
  let U : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hcont : ContinuousOn (rescaledFloerDensity σ (vertexPath v) 0 1 uC) U :=
    rescaledFloerDensity_continuousOn hU hFl
  -- Step 1: `rescaledFloerDensity = 0` everywhere on `U`.
  have hdens0 : ∀ w ∈ U, rescaledFloerDensity σ (vertexPath v) 0 1 uC w = 0 := by
    intro w₀ hw₀
    by_contra hne
    have hpos : 0 < rescaledFloerDensity σ (vertexPath v) 0 1 uC w₀ :=
      lt_of_le_of_ne (rescaledFloerDensity_nonneg σ (vertexPath v) 0 1 uC w₀) (Ne.symm hne)
    set d₀ := rescaledFloerDensity σ (vertexPath v) 0 1 uC w₀
    have hca : ContinuousAt (rescaledFloerDensity σ (vertexPath v) 0 1 uC) w₀ :=
      hcont.continuousAt (hU.mem_nhds hw₀)
    have hnhds : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ d₀ / 2 < rescaledFloerDensity σ (vertexPath v) 0 1 uC w :=
      Filter.inter_mem (hU.mem_nhds hw₀) (hca.eventually (Ioi_mem_nhds (half_lt_self hpos)))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hball_sub : Metric.ball w₀ ε ⊆ U := fun w hw => (hε hw).1
    have hball_le : ENNReal.ofReal (d₀ / 2) * volume (Metric.ball w₀ ε) ≤
        rescaledFloerEnergy σ (vertexPath v) 0 1 uC U := by
      calc ENNReal.ofReal (d₀ / 2) * volume (Metric.ball w₀ ε)
          = ∫⁻ _ in Metric.ball w₀ ε, ENNReal.ofReal (d₀ / 2) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ w in Metric.ball w₀ ε,
              ENNReal.ofReal (rescaledFloerDensity σ (vertexPath v) 0 1 uC w) :=
            setLIntegral_mono' measurableSet_ball fun w hw =>
              ENNReal.ofReal_le_ofReal (hε hw).2.le
        _ ≤ rescaledFloerEnergy σ (vertexPath v) 0 1 uC U :=
            lintegral_mono_set hball_sub
    rw [hE0] at hball_le
    have hvol_pos : 0 < volume (Metric.ball w₀ ε) := Metric.measure_ball_pos volume w₀ hε_pos
    have hd_pos : 0 < ENNReal.ofReal (d₀ / 2) := ENNReal.ofReal_pos.mpr (half_pos hpos)
    have hmul_pos : 0 < ENNReal.ofReal (d₀ / 2) * volume (Metric.ball w₀ ε) :=
      ENNReal.mul_pos hd_pos.ne' hvol_pos.ne'
    exact absurd hball_le (not_le_of_gt hmul_pos)
  -- Step 2: `∂_s uC = 0` and `∂_t uC = (1/2π) X_H` on `U`.
  have hds0 : ∀ w ∈ U, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ) = 0 := by
    intro w hw
    have h0 := hdens0 w hw
    by_contra hne
    have htame : 0 < M.symp.omega (uC w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ))
        ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uC w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ))) :=
      σ.tame (AN.FloerSimplex.vertex v) (uC w) _ hne
    set ξ : TangentSpace 𝓘(ℝ, E) (uC w) :=
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I -
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
            (((0 + 1 * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)) (uC w)
    have hvt_nn : 0 ≤ M.symp.omega (uC w) ξ
        ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uC w) ξ) := by
      by_cases hξ : ξ = 0
      · simp [hξ]
      · exact (σ.tame (AN.FloerSimplex.vertex v) (uC w) ξ hξ).le
    unfold rescaledFloerDensity at h0
    dsimp only [vertexPath] at h0
    linarith
  -- Step 3: For each fixed `t : ℝ`, `s ↦ uC (s + t * I)` is constant on `Ioo a b`.
  have hconst_s : ∀ t s₁ s₂ : ℝ, a < s₁ → s₁ < b → a < s₂ → s₂ < b →
      uC ((s₁ : ℂ) + (t : ℂ) * Complex.I) = uC ((s₂ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t s₁ s₂ hs₁a hs₁b hs₂a hs₂b
    let f : ℝ → X := fun s => uC ((s : ℂ) + (t : ℂ) * Complex.I)
    let ι : ℝ → ℂ := fun s => (s : ℂ) + (t : ℂ) * Complex.I
    have hι_mem : ∀ s ∈ Set.Ioo a b, ι s ∈ U := fun s hs => by simp [U, ι, hs.1, hs.2]
    have hf_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ f (Set.Ioo a b) :=
      hFl.1.comp ((Complex.ofRealCLM.contDiff.add contDiff_const).contMDiff.contMDiffOn) hι_mem
    -- `f` is locally constant on `Ioo a b` since `deriv (c ∘ f) = 0` near every `s₀ ∈ Ioo a b`.
    have hloc : ∀ s₀ ∈ Set.Ioo a b, ∀ᶠ s in 𝓝 s₀, f s = f s₀ := by
      intro s₀ hs₀
      set c := extChartAt 𝓘(ℝ, E) (f s₀)
      have hf_cont : ContinuousAt f s₀ := hf_sm.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs₀)
      have hnb : ∀ᶠ s in 𝓝 s₀, s ∈ Set.Ioo a b ∧ f s ∈ c.source :=
        Filter.inter_mem (isOpen_Ioo.mem_nhds hs₀) (hf_cont.preimage_mem_nhds (extChartAt_source_mem_nhds (f s₀)))
      obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hnb
      have hcf_d : ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (fun s' => c (f s')) 0 s := by
        intro s hs
        have ⟨hsI, hfs⟩ := hε hs
        have hι_d : HasDerivAt ι (1 : ℂ) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
        have hι_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι s := hι_d.differentiableAt.mdifferentiableAt
        have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (ι s) :=
          (hFl.1.contMDiffAt (hU.mem_nhds (hι_mem s hsI))).mdifferentiableAt (by simp)
        have hfs_chart : f s ∈ (chartAt E (f s₀)).source := by
          simpa only [c, extChartAt_source] using hfs
        have hc_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (f s) :=
          (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := f s₀) |>.contMDiffAt
            ((chartAt E (f s₀)).open_source.mem_nhds hfs_chart)).mdifferentiableAt (by simp)
        have hcf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => c (f s')) s :=
          hc_md.comp s (hu_md.comp s hι_md)
        have hcf_diff : DifferentiableAt ℝ (fun s' => c (f s')) s :=
          mdifferentiableAt_iff_differentiableAt.mp hcf_md
        have hderiv0 : deriv (fun s' => c (f s')) s = 0 := by
          have h1 := mfderiv_comp s (g := c) (f := f) hc_md (hu_md.comp s hι_md)
          have h2 := mfderiv_comp s (g := uC) (f := ι) hu_md hι_md
          have hι1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι s (1 : ℝ) = (1 : ℂ) := by
            rw [mfderiv_eq_fderiv]
            change fderiv ℝ ι s (1 : ℝ) = (1 : ℂ)
            rw [hι_d.hasFDerivAt.fderiv]; simp
          have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f s (1 : ℝ) = 0 := by
            have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ ι) s (1 : ℝ) =
                mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (ι s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ι s (1 : ℝ)) := by
              rw [h2]; rfl
            change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ ι) s (1 : ℝ) = 0
            rw [h, hι1, hds0 (ι s) (hι_mem s hsI)]
          have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ f) s (1 : ℝ) = 0 := by
            have h4' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c ∘ f) s (1 : ℝ) =
                mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f s (1 : ℝ)) := by
              rw [h1]; rfl
            rw [h4', h3, map_zero]
          have h5 : fderiv ℝ (fun s' => c (f s')) s (1 : ℝ) = 0 := by
            simpa only [mfderiv_eq_fderiv] using h4
          have h6 : fderiv ℝ (fun s' => c (f s')) s (1 : ℝ) = deriv (fun s' => c (f s')) s := by
            rw [hcf_diff.hasDerivAt.hasFDerivAt.fderiv]; simp
          rw [← h6, h5]
        rw [← hderiv0]
        exact hcf_diff.hasDerivAt
      have hcf_const : ∀ s ∈ Metric.ball s₀ ε, c (f s) = c (f s₀) := fun s hs =>
        (convex_ball s₀ ε).is_const_of_fderivWithin_eq_zero
          (fun x hx => (hcf_d x hx).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hx)
              (hcf_d x hx).differentiableAt, (hcf_d x hx).hasFDerivAt.fderiv]
            ext; simp)
          hs (Metric.mem_ball_self hε_pos)
      filter_upwards [Metric.ball_mem_nhds s₀ hε_pos] with s hs
      have hfs := (hε hs).2
      calc f s = c.symm (c (f s)) := (c.left_inv hfs).symm
        _ = c.symm (c (f s₀)) := by rw [hcf_const s hs]
        _ = f s₀ := c.left_inv (mem_extChartAt_source (f s₀))
    -- Connectedness of `Ioo a b`: the fiber `{s ∈ Ioo a b | f s = f s₁}` is clopen in `Ioo a b`.
    let A : Set (Set.Ioo a b) := {s | f s.1 = f s₁}
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      rintro x hfx
      have h1 : ∀ᶠ s' in 𝓝 x.1, f s' = f x.1 := hloc x.1 x.2
      exact continuousAt_subtype_val.eventually (h1.mono fun s' hs' => hs'.trans hfx)
    have hA_closed : IsClosed A := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro x hfx
      have h1 : ∀ᶠ s' in 𝓝 x.1, f s' = f x.1 := hloc x.1 x.2
      exact continuousAt_subtype_val.eventually (h1.mono fun s' hs' h => hfx (hs'.symm.trans h))
    haveI : PreconnectedSpace (Set.Ioo a b) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have hA_univ : A = Set.univ :=
      isClopen_iff.mp ⟨hA_closed, hA_open⟩ |>.resolve_left
        (Set.Nonempty.ne_empty ⟨⟨s₁, hs₁a, hs₁b⟩, rfl⟩)
    have hs₂A : (⟨s₂, hs₂a, hs₂b⟩ : Set.Ioo a b) ∈ A := hA_univ ▸ Set.mem_univ _
    exact hs₂A.symm
  -- Step 4: Construct `γ : UncappedOrbit σ v` from slice `s₀ = (a + b) / 2`.
  set s₀ : ℝ := (a + b) / 2
  have hs₀a : a < s₀ := by dsimp only [s₀]; linarith
  have hs₀b : s₀ < b := by dsimp only [s₀]; linarith
  have hper_int : ∀ (k : ℤ) (w : ℂ), uC (w + ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = uC w := by
    intro k
    induction k using Int.induction_on with
    | hz => intro w; simp
    | hp n ih =>
      intro w
      have heq : w + ((((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I =
          (w + (((n : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) + (2 * Real.pi : ℝ) * Complex.I := by
        push_cast; ring
      rw [heq, hper, ih]
    | hn n ih =>
      intro w
      have heq : (w + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) +
          (2 * Real.pi : ℝ) * Complex.I =
          w + (((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
        push_cast; ring
      rw [← hper, heq, ih]
  let loop : AN.FloerTime → X := fun z =>
    uC ((s₀ : ℂ) + ((2 * Real.pi * (AddCircle.equivIco (1 : ℝ) 0 z).val : ℝ) : ℂ) * Complex.I)
  have hloop_real : ∀ t : ℝ, loop (t : AN.FloerTime) =
      uC ((s₀ : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    dsimp only [loop]
    set r := (AddCircle.equivIco (1 : ℝ) 0 (t : AN.FloerTime)).val
    have hcoe : (r : AN.FloerTime) = (t : AN.FloerTime) :=
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (t : AN.FloerTime)
    have hmem : -r + t ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp hcoe
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    simp only [zsmul_eq_mul, mul_one] at hk
    have hr : r = t + ((-k : ℤ) : ℝ) := by push_cast; linarith
    have heq : (s₀ : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I =
        ((s₀ : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) +
          (((-k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      rw [hr]; push_cast; ring
    rw [heq, hper_int]
  have hloop_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => loop (t : AN.FloerTime)) := by
    simp_rw [hloop_real]
    let g : ℝ → ℂ := fun t => (s₀ : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
    have hg_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ g :=
      (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const)).contMDiff
    exact hFl.1.comp_contMDiff hg_sm (fun t => by simp [U, g, hs₀a, hs₀b])
  have hloop_ode : ∀ t : ℝ, AN.IsFloerSolutionAt M.symp
      (σ.hamiltonian (AN.FloerSimplex.vertex v)) (fun s : ℝ => loop (s : AN.FloerTime)) t := by
    intro t
    refine ⟨hloop_sm.mdifferentiableAt (by simp), ?_⟩
    let g : ℝ → ℂ := fun s => (s₀ : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I
    have hfun : (fun s : ℝ => loop (s : AN.FloerTime)) = uC ∘ g := funext fun s => hloop_real s
    rw [hfun]
    have hg_d : HasDerivAt g (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s : ℝ)) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h2 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ)) ((2 * Real.pi : ℝ) : ℂ) t :=
        h1.ofReal_comp
      exact (h2.mul_const Complex.I).const_add (s₀ : ℂ)
    have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t := hg_d.differentiableAt.mdifferentiableAt
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (g t) :=
      (hFl.1.contMDiffAt (hU.mem_nhds (by simp [U, g, hs₀a, hs₀b]))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t (g := uC) (f := g) hu_md hg_md
    have hg1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t (1 : ℝ) = (2 * Real.pi) • Complex.I := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ g t (1 : ℝ) = (2 * Real.pi) • Complex.I
      rw [hg_d.hasFDerivAt.fderiv, Complex.real_smul]; simp
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ g) t (1 : ℝ) =
        (2 * Real.pi) • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (g t) Complex.I := by
      have h1' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (uC ∘ g) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (g t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t (1 : ℝ)) := by
        rw [hcomp]; rfl
      rw [h1', hg1, _root_.map_smul]
    rw [h1]
    have hEq := hFl.2 (g t) (by simp [U, g, hs₀a, hs₀b])
    have hds_gt : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (g t) (1 : ℂ) = 0 :=
      hds0 (g t) (by simp [U, g, hs₀a, hs₀b])
    simp only [vertexPath, hds_gt, map_zero, zero_add, one_mul] at hEq
    have hgt_im : (g t).im / (2 * Real.pi) = t := by
      simp [g, Real.pi_ne_zero]
    rw [hgt_im] at hEq
    rw [← hEq, smul_smul, mul_one_div_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]
    rfl
  refine ⟨⟨loop, hloop_sm, hloop_ode⟩, fun w hwa hwb => ?_⟩
  have h1 : uC w = uC ((s₀ : ℂ) + (w.im : ℂ) * Complex.I) := by
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    conv_lhs => rw [hw_eq]
    exact hconst_s w.im w.re s₀ hwa hwb hs₀a hs₀b
  rw [h1]
  have hang : AN.unitCircleToAngle.symm (w.im : AN.AngleCircle) =
      ((w.im / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    apply AN.unitCircleToAngle.injective
    rw [AddEquiv.apply_symm_apply, AN.unitCircleToAngle_mk,
      mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  change uC ((s₀ : ℂ) + (w.im : ℂ) * Complex.I) =
    loop (AN.unitCircleToAngle.symm (w.im : AN.AngleCircle))
  rw [hang, hloop_real, mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Orbits
end
