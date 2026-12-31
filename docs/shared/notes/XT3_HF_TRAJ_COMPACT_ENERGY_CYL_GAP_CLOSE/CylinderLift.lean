import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergyCylGapSplit
import ImplicitAtlas.Specs.Full.HF.TrajCompactLocalSplit

/-!
# Lifting Autonomous Vertex Floer Cylinders to Rescaled Floer Maps on `ℂ`

Connects `IsAutonomousVertexFloerCylinder σ v u` to the rescaled Floer interface
(`IsRescaledMorsePath`, `IsRescaledFloerOn`, `rescaledFloerDensity`) for arbitrary `s`-shifts
`cylLift u s₀ w = u ((w.im : AN.AngleCircle), w.re + s₀)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit

/-- Constant vertex path is a rescaled Morse path at scale `r = 1`. -/
theorem isRescaledMorsePath_const_vertex {n : ℕ} (v : Fin (n + 1)) :
    IsRescaledMorsePath 1 (fun _ : ℝ => AN.FloerSimplex.vertex v) := by
  refine ⟨zero_le_one, le_rfl, contDiff_const, fun s j => ?_⟩
  have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.vertex v).val j = 0 := by
    unfold AN.FloerSimplex.velocity AN.FloerSimplex.vertex
    dsimp only
    split_ifs
    · simp [Real.sin_pi]
    · simp
  rw [hvel, mul_zero]
  exact hasDerivAt_const s _

/-- Shifted planar lift of a cylinder map `u : AN.Cylinder → X` by `s₀ ∈ ℝ`. -/
def cylLift {X : Type} (u : AN.Cylinder → X) (s₀ : ℝ) (w : ℂ) : X :=
  u ((w.im : AN.AngleCircle), w.re + s₀)

/-- `cylLift u s₀` is `2πi`-periodic. -/
theorem cylLift_periodic {X : Type} (u : AN.Cylinder → X) (s₀ : ℝ) (w : ℂ) :
    cylLift u s₀ (w + (2 * Real.pi : ℝ) * Complex.I) = cylLift u s₀ w := by
  unfold cylLift
  have hre : (w + (2 * Real.pi : ℝ) * Complex.I).re = w.re := by simp
  have him : (w + (2 * Real.pi : ℝ) * Complex.I).im = w.im + 2 * Real.pi := by simp
  rw [hre, him]
  congr 1
  exact Prod.ext (AddCircle.coe_add_period (2 * Real.pi) w.im) rfl

/-- `cylLift u s₀ w` equals `(fun z => u (AN.Cylinder.ofC z)) (Complex.exp (w + s₀))`. -/
theorem cylLift_eq_ofC_exp {X : Type} (u : AN.Cylinder → X) (s₀ : ℝ) (w : ℂ) :
    cylLift u s₀ w = u (AN.Cylinder.ofC (Complex.exp (w + (s₀ : ℂ)))) := by
  have hexp : Complex.exp (w + (s₀ : ℂ)) =
      AN.Cylinder.coord ((w.im : AN.AngleCircle), w.re + s₀) := by
    rw [AN.Cylinder.coord_mk]
    congr 1
    apply Complex.ext <;> simp
  rw [hexp, AN.Cylinder.ofC_coord]
  rfl

section SmoothLift

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Smoothness of `cylLift u s₀` on all of `ℂ` from smoothness of `z ↦ u (ofC z)` on `{0}ᶜ`. -/
theorem contMDiff_cylLift {u : AN.Cylinder → X}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ))
    (s₀ : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cylLift u s₀) := by
  have hexp_diff : ContDiff ℝ ∞ (fun w : ℂ => Complex.exp (w + (s₀ : ℂ))) :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
      (contDiff_id.add contDiff_const)
  have hfun : cylLift u s₀ = (fun z : ℂ => u (AN.Cylinder.ofC z)) ∘
      (fun w : ℂ => Complex.exp (w + (s₀ : ℂ))) :=
    funext (cylLift_eq_ofC_exp u s₀)
  rw [hfun]
  exact hu.comp_contMDiff hexp_diff.contMDiff fun w => Complex.exp_ne_zero _

/-- Horizontal (`1`) directional derivative of `cylLift u s₀`. -/
theorem mfderiv_cylLift_one {u : AN.Cylinder → X} {s₀ : ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cylLift u s₀)) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) w (1 : ℂ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((w.im : AN.AngleCircle), s')) (w.re + s₀) (1 : ℝ) := by
  let g : ℝ → ℂ := fun s' => ((s' - s₀ : ℝ) : ℂ) + (w.im : ℂ) * Complex.I
  have hgw : g (w.re + s₀) = w := by
    apply Complex.ext <;> simp [g]
  have hg_has : HasDerivAt g (1 : ℂ) (w.re + s₀) := by
    have h1 : HasDerivAt (fun s' : ℝ => s' - s₀) (1 : ℝ) (w.re + s₀) :=
      (hasDerivAt_id (w.re + s₀)).sub_const s₀
    have h2 : HasDerivAt (fun s' : ℝ => ((s' - s₀ : ℝ) : ℂ)) (1 : ℂ) (w.re + s₀) := by
      simpa using h1.ofReal_comp
    simpa [g] using h2.add_const ((w.im : ℂ) * Complex.I)
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (w.re + s₀) :=
    hg_has.differentiableAt.mdifferentiableAt
  have hfd_g : fderiv ℝ g (w.re + s₀) (1 : ℝ) = (1 : ℂ) := by
    rw [fderiv_deriv, hg_has.deriv]
  have hcomp_eq : (cylLift u s₀) ∘ g = fun s' : ℝ => u ((w.im : AN.AngleCircle), s') := by
    funext s'
    simp [Function.comp, cylLift, g]
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) (g (w.re + s₀)) :=
    hu.mdifferentiable (by exact_mod_cast le_top) _
  have hcomp := mfderiv_comp (w.re + s₀) hu_md hg_md
  rw [hcomp_eq, hgw] at hcomp
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((w.im : AN.AngleCircle), s')) (w.re + s₀) (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (w.re + s₀) (1 : ℝ)) :=
    DFunLike.congr_fun hcomp (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g (w.re + s₀) (1 : ℝ) = (1 : ℂ) := by
    rw [mfderiv_eq_fderiv]; exact hfd_g
  exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) w) h2.symm).trans h1.symm

/-- Vertical (`I`) directional derivative of `cylLift u s₀`. -/
theorem mfderiv_cylLift_I {u : AN.Cylinder → X} {s₀ : ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cylLift u s₀)) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) w Complex.I =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), w.re + s₀)) w.im (1 : ℝ) := by
  let g : ℝ → ℂ := fun t' => (w.re : ℂ) + (t' : ℂ) * Complex.I
  have hgw : g w.im = w := by
    apply Complex.ext <;> simp [g]
  have hg_has : HasDerivAt g Complex.I w.im := by
    have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ)) (1 : ℂ) w.im := by
      simpa using (hasDerivAt_id w.im).ofReal_comp
    have h2 : HasDerivAt (fun t' : ℝ => (t' : ℂ) * Complex.I) Complex.I w.im := by
      simpa using h1.mul_const Complex.I
    simpa [g] using h2.const_add (w.re : ℂ)
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g w.im :=
    hg_has.differentiableAt.mdifferentiableAt
  have hfd_g : fderiv ℝ g w.im (1 : ℝ) = Complex.I := by
    rw [fderiv_deriv, hg_has.deriv]
  have hcomp_eq : (cylLift u s₀) ∘ g = fun t' : ℝ => u ((t' : AN.AngleCircle), w.re + s₀) := by
    funext t'
    simp [Function.comp, cylLift, g]
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) (g w.im) :=
    hu.mdifferentiable (by exact_mod_cast le_top) _
  have hcomp := mfderiv_comp w.im hu_md hg_md
  rw [hcomp_eq, hgw] at hcomp
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), w.re + s₀)) w.im (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g w.im (1 : ℝ)) :=
    DFunLike.congr_fun hcomp (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g w.im (1 : ℝ) = Complex.I := by
    rw [mfderiv_eq_fderiv]; exact hfd_g
  exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (cylLift u s₀) w) h2.symm).trans h1.symm

end SmoothLift

section FloerLift

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Every `s₀`-shifted lift of an autonomous vertex Floer cylinder solves `IsRescaledFloerOn`
at `(const (vertex v), 0, 1)` on `Set.univ`. -/
theorem isRescaledFloerOn_cylLift {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {u : AN.Cylinder → X} (hu : IsAutonomousVertexFloerCylinder σ v u) (s₀ : ℝ) :
    IsRescaledFloerOn σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) Set.univ := by
  letI := M.symp.manifold
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cylLift u s₀) := contMDiff_cylLift hu.1 s₀
  refine ⟨hsm.contMDiffOn, fun w _ => ?_⟩
  rw [mfderiv_cylLift_one hsm w, mfderiv_cylLift_I hsm w]
  simpa [cylLift] using hu.2 w.im (w.re + s₀)

/-- Pointwise energy density of `cylLift u s₀` equals `AN.floerEnergyDensity` at `(w.im, w.re + s₀)`. -/
theorem rescaledFloerDensity_cylLift {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {u : AN.Cylinder → X} (hu : IsAutonomousVertexFloerCylinder σ v u) (s₀ : ℝ) (w : ℂ) :
    rescaledFloerDensity σ (fun _ => AN.FloerSimplex.vertex v) 0 1 (cylLift u s₀) w =
      AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) w.im (w.re + s₀) := by
  letI := M.symp.manifold
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cylLift u s₀) := contMDiff_cylLift hu.1 s₀
  unfold rescaledFloerDensity AN.floerEnergyDensity
  dsimp only
  rw [mfderiv_cylLift_one hsm w, mfderiv_cylLift_I hsm w]
  simp [cylLift]

omit [FiniteDimensional ℝ E] in
/-- `AN.floerEnergyDensity` of an autonomous cylinder is `2π`-periodic in `t`. -/
theorem floerEnergyDensity_periodic (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    {u : AN.Cylinder → X}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ))
    (t s : ℝ) :
    AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) (t + 2 * Real.pi) s =
      AN.floerEnergyDensity σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) t s := by
  letI := M.symp.manifold
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (cylLift u 0) := contMDiff_cylLift hu 0
  have hper_ang : ((t + 2 * Real.pi : ℝ) : AN.AngleCircle) = (t : AN.AngleCircle) :=
    AddCircle.coe_add_period (2 * Real.pi) t
  have hper_time : (((t + 2 * Real.pi) / (2 * Real.pi) : ℝ) : AN.FloerTime) =
      ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    have hdiv : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
      field_simp [Real.pi_ne_zero]
    rw [hdiv]
    exact AddCircle.coe_add_period (1 : ℝ) (t / (2 * Real.pi))
  have hvt :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) (t + 2 * Real.pi) (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ) := by
    let f : ℝ → X := fun t' => u ((t' : AN.AngleCircle), s)
    let sh : ℝ → ℝ := fun t' => t' + 2 * Real.pi
    have hf_eq : f ∘ sh = f := by
      funext t'
      simp [f, sh, AddCircle.coe_add_period]
    have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f (t + 2 * Real.pi) := by
      let g : ℝ → ℂ := fun t' => (s : ℂ) + (t' : ℂ) * Complex.I
      have hfg : f = (cylLift u 0) ∘ g := by
        funext t'
        simp [f, cylLift, g]
      rw [hfg]
      exact (hsm.mdifferentiable (by exact_mod_cast le_top) _).comp _
        (((hasDerivAt_id (t + 2 * Real.pi)).ofReal_comp.mul_const Complex.I).const_add
          (s : ℂ)).differentiableAt.mdifferentiableAt
    have hsh_has : HasDerivAt sh 1 t := (hasDerivAt_id t).add_const (2 * Real.pi)
    have hcomp := mfderiv_comp t hf_md hsh_has.differentiableAt.mdifferentiableAt
    rw [hf_eq] at hcomp
    have hsh_fd : fderiv ℝ sh t (1 : ℝ) = (1 : ℝ) := by
      rw [fderiv_deriv, hsh_has.deriv]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f (sh t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) sh t (1 : ℝ)) :=
      DFunLike.congr_fun hcomp (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) sh t (1 : ℝ) = (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]; exact hsh_fd
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f (sh t)) h2.symm).trans h1.symm
  unfold AN.floerEnergyDensity
  dsimp only
  rw [hvt, hper_time]
  generalize ((t + 2 * Real.pi : ℝ) : AN.AngleCircle) = θ at hper_ang ⊢
  subst hper_ang
  rfl

end FloerLift

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose
end
