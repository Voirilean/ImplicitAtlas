import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BlowManifold

/-! Transport submersivity through local coordinates and test the two models.
Compare RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E D K L M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace D N]

theorem local_rank {f : M → N} {a : PartialHomeomorph M K} {b : PartialHomeomorph N L}
    {g : K → L} {p : M} (hp : p ∈ a.source) (hq : f p ∈ b.source)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,D) f p)
    (ha : a.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,K)) (hb : b.MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,L))
    (hg : DifferentiableAt ℝ g (a p)) (he : b ∘ f =ᶠ[𝓝 p] g ∘ a) :
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) ↔
      Function.Surjective (fderiv ℝ g (a p)) := by
  have h := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,L))
  rw [mfderiv_comp p (hb.mdifferentiableAt hq) hf,
    mfderiv_comp p hg.mdifferentiableAt (ha.mdifferentiableAt hp),mfderiv_eq_fderiv] at h
  have h₁ := ha.mfderiv_bijective hp
  have h₂ := hb.mfderiv_bijective hq
  constructor
  · intro hs y
    obtain ⟨u,hu⟩ := h₂.2 y
    obtain ⟨v,hv⟩ := hs u
    exact ⟨_, (DFunLike.congr_fun h.symm v).trans
      ((congrArg (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,L) b (f p)) hv).trans hu)⟩
  intro hs y
  obtain ⟨u,hu⟩ := hs (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,L) b (f p) y)
  obtain ⟨v,hv⟩ := h₁.2 u
  exact ⟨v,h₂.1 ((DFunLike.congr_fun h v).trans
    ((congrArg (fderiv ℝ g (a p)) hv).trans hu))⟩

variable (E)
def planeMap : Plane E →L[ℝ] ℂ × E :=
  ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ E (ℂ × ℂ))).prod
    (ContinuousLinearMap.fst ℝ E (ℂ × ℂ))

theorem plane_surj (x : Plane E) : Function.Surjective (fderiv ℝ (planeMap E) x) := by
  rw [(planeMap E).hasFDerivAt.fderiv]
  exact fun w => ⟨(w.2,w.1,0),rfl⟩

def nodeMap (t : Plane E) := (t.2.1 * t.2.2,t.1)

theorem node_diff (x : Plane E) : DifferentiableAt ℝ (nodeMap E) x := by
  unfold nodeMap
  fun_prop

theorem node_not_surj (b : E) : ¬ Function.Surjective (fderiv ℝ (nodeMap E) (b,0,0)) := by
  let p : Plane E →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ E (ℂ × ℂ))
  let q : Plane E →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ E (ℂ × ℂ))
  let r := ContinuousLinearMap.fst ℝ E (ℂ × ℂ)
  have h : HasFDerivAt (nodeMap E) (((p (b,0,0)) • q + (q (b,0,0)) • p).prod r) (b,0,0) :=
    (p.hasFDerivAt.mul q.hasFDerivAt).prod r.hasFDerivAt
  intro hs
  obtain ⟨v,hv⟩ := hs (1,0)
  rw [h.fderiv] at hv
  have he : (0:ℂ) * v.2.2 + 0 * v.2.1 = 1 := congrArg Prod.fst hv
  simp at he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
