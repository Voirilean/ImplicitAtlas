import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothParameters
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Submersion
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Strata

/-! Smoothing slice through the given fibre of a KS-injective family.
The transverse coordinates are zero. Every prescribed nearby smoothing
vector occurs, with its zero entries indexing exactly the residual nodes. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

def base (v : BaseModel g n) : F.B := (chartAt (BaseModel g n) b).symm (D.s0 + v)

theorem base_zero : base D 0 = b := by rw [base,add_zero,chart_symm_s0]

theorem base_hol : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (base D) 0 := by
  have hs : D.s0 ∈ (chartAt (BaseModel g n) b).target :=
    (chartAt (BaseModel g n) b).map_source (mem_chart_source _ b)
  have h := (contMDiffOn_chartAt_symm (F := F) (b := b)).contMDiffAt
    ((chartAt (BaseModel g n) b).open_target.mem_nhds hs)
  have ht : ContDiffAt ℂ ω (fun v : BaseModel g n => D.s0 + v) 0 :=
    contDiffAt_const.add contDiffAt_id
  exact (show ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
    (chartAt (BaseModel g n) b).symm (D.s0 + 0) by rwa [add_zero]).comp 0 ht.contMDiffAt

theorem slice (hg : stableRange g n) (hks : KSInjective F b) :
    ∃ φ : (Fin D.δ → ℂ) → F.B, φ 0 = b ∧
      ContMDiffAt 𝓘(ℂ, Fin D.δ → ℂ) 𝓘(ℂ, BaseModel g n) ω φ 0 ∧
      ∀ᶠ t in 𝓝 (0 : Fin D.δ → ℂ), (∀ j, D.τ j (φ t) = t j) ∧
        ∃ e : {j : Fin D.δ // t j = 0} ≃ ↥(F.obj (φ t)).val.curve.nodes,
          ∀ j, (F.realise (φ t) (e j).val).val = D.Z j.val (φ t) 0 0 := by
  obtain ⟨R,H,hR,hx,hy,h0,_,hi,_,_,hl⟩ := straighten (centred D) (hol D) (centred_zero D)
    (submersion D hg hks)
  let ψ := H.symm ∘ R
  have hψ : ψ 0 = 0 := by
    change H.symm (R 0) = _
    rw [map_zero]
    exact (congrArg H.symm h0.symm).trans (H.left_inv hx)
  have hψ' : ContDiffAt ℂ ω ψ 0 :=
    (show ContDiffAt ℂ ω H.symm (R 0) by rwa [map_zero]).comp 0 R.contDiff.contDiffAt
  let φ := base D ∘ ψ
  have hφ : φ 0 = b := by simp only [φ,Function.comp_apply,hψ,base_zero]
  have hφ' : ContMDiffAt 𝓘(ℂ, Fin D.δ → ℂ) 𝓘(ℂ, BaseModel g n) ω φ 0 :=
    (show ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (base D) (ψ 0) by
      rw [hψ]; exact base_hol D).comp 0 hψ'.contMDiffAt
  refine ⟨φ,hφ,hφ',?_⟩
  have ht := hφ'.continuousAt.tendsto
  rw [hφ] at ht
  have hT : H.target ∈ 𝓝 (R 0) := by rw [map_zero]; exact H.open_target.mem_nhds hy
  filter_upwards [R.continuous.continuousAt hT,ht.eventually (strata D)] with t h ht
  have he : centred D (ψ t) = t := by
    rw [← hl,show H (ψ t) = R t from H.right_inv h,hR]
  have hτ : ∀ j, D.τ j (φ t) = t j := congrFun he
  refine ⟨hτ,?_⟩
  let E : {j : Fin D.δ // t j = 0} ≃ {j : Fin D.δ // D.τ j (φ t) = 0} :=
    Equiv.subtypeEquivRight (fun j => by rw [hτ])
  obtain ⟨e,he'⟩ := ht
  exact ⟨E.trans e,fun j => he' (E j)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
