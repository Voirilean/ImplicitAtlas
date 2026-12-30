import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Submersion
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothParameters
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchGerm

/-! Integrating the smoothing equation along an arbitrary tangent
direction. Nonlinear changes of both axes act on the base parameter
through the product of their two derivatives at the origin. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
open Smoothing BranchUnit
section Abstract
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]

theorem lift_path (f : E → T) (hf : ContDiffAt ℂ ω f 0) (hf0 : f 0 = 0)
    (hs : Function.Surjective (fderiv ℂ f 0)) (v : E) (σ : ℂ → T)
    (hσ : ContDiffAt ℂ ω σ 0) (h0 : σ 0 = 0)
    (hd : HasDerivAt σ (fderiv ℂ f 0 v) 0) :
    ∃ a : ℂ → E, a 0 = 0 ∧ ContDiffAt ℂ ω a 0 ∧ HasDerivAt a v 0 ∧
      ∀ᶠ t in 𝓝 0, f (a t) = σ t := by
  obtain ⟨R,H,_,hh0,hh,hg,hder⟩ := adjustment f hf hf0 hs
  let k := fun t : ℂ => (t • v,σ t)
  have hk0 : k 0 = 0 := by simp [k,h0]
  have hk : ContDiffAt ℂ ω k 0 := (contDiffAt_id.smul contDiffAt_const).prod hσ
  have hkd : HasDerivAt k (v,fderiv ℂ f 0 v) 0 :=
    HasDerivAt.prod (by simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).smul_const v) hd
  have hh' : ContDiffAt ℂ ω H (k 0) := by rwa [hk0]
  refine ⟨H ∘ k,by simp [hk0,hh0],hh'.comp 0 hk,?_,?_⟩
  · have h := (hh'.differentiableAt le_top).hasFDerivAt.comp_hasDerivAt 0 hkd
    rw [hk0,hder,sub_self,map_zero,add_zero] at h
    exact h
  have ht := hk.continuousAt.tendsto
  rw [hk0] at ht
  exact (ht.eventually hg).mono fun _ h => h.1
end Abstract

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
local notation "E" => BaseModel g n

theorem centred_deriv (v : E) (j : Fin D.δ) : fderiv ℂ (centred D) 0 v j = D.dτ v j := by
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin D.δ => ℂ) j).hasFDerivAt.comp
    (0 : E) ((hol D).differentiableAt le_top).hasFDerivAt
  have hg' : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (D.τ j) b :=
    ((D.hτ j).contMDiffAt (D.hVn.mem_nhds D.hbVn)).mdifferentiableAt le_top
  exact (congrArg (fun L : E →L[ℂ] ℂ => L v) hp.fderiv.symm).trans
    (fderiv_centred D (D.τ j) hg' v)

theorem compensate (hg : stableRange g n) (hks : KSInjective F b)
    (σ : Fin D.δ → E → ℂ) (hσ : ∀ j, AnalyticAt ℂ (σ j) 0)
    (h0 : ∀ j, σ j 0 = 0) (v : E) (x : Sol D)
    (h : ∀ j, D.dτ x.v j = fderiv ℂ (σ j) 0 v) :
    ∃ a : ℂ → E, a 0 = 0 ∧ ContDiffAt ℂ ω a 0 ∧ HasDerivAt a x.v 0 ∧
      ∀ᶠ t in 𝓝 0, ∀ j, centred D (a t) j = σ j (t • v) * scale (x.u j) (x.uy j) t := by
  let k := fun t : ℂ => t • v
  have hk0 : k 0 = 0 := zero_smul ℂ _
  have hk : ContDiffAt ℂ ω k 0 := contDiffAt_id.smul contDiffAt_const
  have hk' : HasDerivAt k v 0 := by simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).smul_const v
  have hs : ∀ i, AnalyticAt ℂ (σ i) (k 0) := by rw [hk0]; exact hσ
  let l := fun t i => σ i (k t) * scale (x.u i) (x.uy i) t
  have hl : ContDiffAt ℂ ω l 0 := by
    apply contDiffAt_pi.mpr
    exact fun i => ((hs i).contDiffAt.comp 0 hk).mul ((scale_hol _ _ _ (mem_univ _)).contDiffAt)
  have hl0 : l 0 = 0 := funext fun i => by simp [l,hk0,h0]
  have hd : HasDerivAt l (fderiv ℂ (centred D) 0 x.v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    rw [centred_deriv,h]
    have h1 := (hs i).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hk'
    rw [hk0] at h1
    exact scale_deriv _ _ (σ i ∘ k) h1 (by simp [hk0,h0])
  obtain ⟨a,h1,h2,h3,h4⟩ :=
    lift_path (centred D) (hol D) (centred_zero D) (submersion D hg hks) x.v l hl hl0 hd
  exact ⟨a,h1,h2,h3,h4.mono fun t ht j => congrFun ht j⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
