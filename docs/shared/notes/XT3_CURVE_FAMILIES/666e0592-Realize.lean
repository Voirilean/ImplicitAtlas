import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Immersion

/-! Build the analytic normalization from a geometric identification and an immersion.
The vertical rank argument follows Node.KSFamily.Gluing.Assembly.Family ll. 994–1038. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Immerse

open ImplicitAtlas.Full.AN
variable {g n : ℕ} {B T : Type} [TopologicalSpace B] [ChartedSpace (BaseModel g n) B]
  [TopologicalSpace T] [ChartedSpace (TotalModel g n) T]
  (P : NodalCurveFamily B T n)
  (hp : ContMDiff 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,BaseModel g n) ω P.proj)
  (b : B) (C : NodalCurve) (r : C.C ≃ₜ ↥(P.fibre b))

def surface : NormalizingSurface where
  carrier := C.N
  nonempty := by
    obtain ⟨x⟩ := C.connected.toNonempty
    obtain ⟨u,_⟩ := C.ν_surjective x
    exact ⟨u⟩
  smooth := isManifold_real ℂ C.N

def into (z : C.N) := (r (C.ν z)).val

variable (h : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g n) ω (into P b C r))
  (hi : inj (TotalModel g n) (into P b C r))
  (hr : ∀ x, (r x).val ∈ P.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) ↔ x ∉ C.nodes)

include hp h in
theorem vertical (z : C.N) (v : ℂ) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g n) (into P b C r) z v ∈
      P.vertical 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) (into P b C r z) := by
  refine LinearMap.mem_ker.mpr ?_
  have hm := (contMDiff_real h z).mdifferentiableAt (by simp)
  have e := mfderiv_comp z ((contMDiff_real hp _).mdifferentiableAt (by simp)) hm
  have hc : P.proj ∘ into P b C r = fun _ => b := funext fun q => (r (C.ν q)).property
  rw [hc,mfderiv_const] at e
  exact (DFunLike.congr_fun e v).symm

include hp h hi in
theorem spans (z : C.N) (hz : into P b C r z ∈ P.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n))
    (u : TotalModel g n)
    (hu : (show TangentSpace 𝓘(ℝ,TotalModel g n) (into P b C r z) from u) ∈
      P.vertical 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) (into P b C r z)) :
    ∃ w : ℂ, (show TotalModel g n from
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g n) (into P b C r) z w) = u := by
  let D : TotalModel g n →L[ℝ] BaseModel g n :=
    mfderiv 𝓘(ℝ,TotalModel g n) 𝓘(ℝ,BaseModel g n) P.proj (into P b C r z)
  let E : ℂ →L[ℝ] TotalModel g n := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g n) (into P b C r) z
  have hle : LinearMap.range E.toLinearMap ≤ LinearMap.ker D.toLinearMap := by
    rintro _ ⟨w,rfl⟩
    exact vertical P hp b C r h z w
  have h1 : Module.finrank ℝ (LinearMap.range E.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj (f := E.toLinearMap) (hi z)]
    exact Complex.finrank_real_complex
  have h2 : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 2 := by
    have ht := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (show Function.Surjective D.toLinearMap from hz), finrank_top] at ht
    have e1 : Module.finrank ℝ (TotalModel g n) = 2 * (3 * g + n - 3 + 1) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (TotalModel g n),Complex.finrank_real_complex,
        Module.finrank_fin_fun]
    have e2 : Module.finrank ℝ (BaseModel g n) = 2 * (3 * g + n - 3) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (BaseModel g n),Complex.finrank_real_complex,
        Module.finrank_fin_fun]
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (h1.trans h2.symm)
  have hmem : u ∈ LinearMap.range E.toLinearMap := by rw [heq]; exact hu
  exact hmem

def norm : FibreNormalization P 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) b where
  surface := surface C
  ν z := r (C.ν z)
  continuous := r.continuous.comp C.isQuotientMap.continuous
  onto := r.surjective.comp C.ν_surjective
  unique_lift z w hz e := by
    by_contra hne
    exact (hr _).mp hz ⟨z,w,hne,rfl,(r.injective e).symm⟩
  two_lifts p hns := by
    obtain ⟨x,rfl⟩ := r.surjective p
    have hx : x ∈ C.nodes := Classical.byContradiction (fun hn => hns ((hr x).mpr hn))
    obtain ⟨z,w,hne,hz,hw⟩ := hx
    refine ⟨z,w,hne,fun q => ?_⟩
    constructor
    · intro hq
      have e : C.ν q = x := r.injective hq
      exact (C.fibre_le_two q z w (e.trans hz.symm) (e.trans hw.symm)).imp_right
        (fun hu => hu.resolve_right hne)
    rintro (rfl|rfl)
    · exact congrArg r hz
    exact congrArg r hw
  smooth := contMDiff_real h
  vertical := vertical P hp b C r h
  immersion := hi
  spans := spans P hp b C r h hi

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Immerse
