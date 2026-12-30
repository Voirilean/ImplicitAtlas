import Mathlib

/-! Inverting the moving coordinate of a branch in a source family.
The holomorphic inverse depends on the entire base parameter. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X Y : ℂ × E → ℂ} {z : ℂ}

theorem invertible (hx : AnalyticAt ℂ X (z,0))
    (hd : deriv (fun w => X (w,0)) z ≠ 0) :
    ∃ L : (ℂ × E) ≃L[ℂ] (ℂ × E),
      HasFDerivAt (fun p : ℂ × E => (X p,p.2)) L.toContinuousLinearMap (z,0) := by
  let D := fderiv ℂ X (z,0)
  let A := D.prod (ContinuousLinearMap.snd ℂ ℂ E)
  have de : D (1,0) ≠ 0 := by
    have hy : HasDerivAt (fun w : ℂ => (w,(0 : E))) (1,0) z :=
      (hasDerivAt_id' z).prod (hasDerivAt_const _ _)
    have h := (hx.differentiableAt.hasFDerivAt.comp_hasDerivAt z hy).deriv
    exact h ▸ hd
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ he
    change (D (a,b),b) = ((0 : ℂ),(0 : E)) at he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    rw [show (a,(0 : E)) = a • ((1 : ℂ),(0 : E)) by simp,map_smul,smul_eq_mul] at he
    rw [(mul_eq_zero.mp he).resolve_right de]
    rfl
  let L := LinearEquiv.ofBijective A.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨L.toContinuousLinearEquiv,hx.differentiableAt.hasFDerivAt.prod hasFDerivAt_snd⟩

theorem moving_inverse (hx : AnalyticAt ℂ X (z,0)) (hy : AnalyticAt ℂ Y (z,0))
    (hd : deriv (fun w => X (w,0)) z ≠ 0) :
    ∃ f : ℂ × E → ℂ × ℂ, AnalyticAt ℂ f (z,0) ∧ ∀ᶠ w in 𝓝 z,
      (f (w,0)).1 = w ∧ (∀ᶠ v in 𝓝 (0 : E), X ((f (w,v)).1,v) = X (w,0)) ∧
      ∀ v, (f (w,v)).2 = Y ((f (w,v)).1,v) := by
  let F := fun p : ℂ × E => (X p,p.2)
  obtain ⟨L,hL⟩ := invertible hx hd
  have h : ContDiffAt ℂ ω F (z,0) := (hx.prod analyticAt_snd).contDiffAt
  let H := h.toPartialHomeomorph F hL le_top
  have hs : (z,(0 : E)) ∈ H.source := h.mem_toPartialHomeomorph_source hL le_top
  let G := fun p : ℂ × E => (X (p.1,0),p.2)
  have hg : AnalyticAt ℂ G (z,0) :=
    (hx.comp (f := fun p : ℂ × E => (p.1,0)) (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd
  have hi : ContDiffAt ℂ ω H.symm (G (z,0)) := h.to_localInverse hL le_top
  let u := fun p : ℂ × E => (H.symm (G p)).1
  have hu : AnalyticAt ℂ u (z,0) := analyticAt_fst.comp (hi.analyticAt.comp hg)
  have hu0 : u (z,0) = z := congrArg Prod.fst (H.left_inv hs)
  have hY : AnalyticAt ℂ Y (u (z,0),0) := by rwa [hu0]
  refine ⟨fun p => (u p,Y (u p,p.2)),hu.prod
    (hY.comp (f := fun p : ℂ × E => (u p,p.2)) (hu.prod analyticAt_snd)),?_⟩
  have hh : ∀ᶠ w in 𝓝 z, (w,(0 : E)) ∈ H.source :=
    (continuousAt_id.prod continuousAt_const) (H.open_source.mem_nhds hs)
  filter_upwards [hh] with w hw
  refine ⟨congrArg Prod.fst (H.left_inv hw),?_,fun _ => rfl⟩
  have hc : ContinuousAt (fun v => G (w,v)) (0 : E) :=
    continuousAt_const.prod continuousAt_id
  filter_upwards [hc (H.open_target.mem_nhds (H.map_source hw))] with v hv
  have e : F (H.symm (G (w,v))) = G (w,v) := H.right_inv hv
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  exact (congrArg (fun b => X (u (w,v),b)) e₂.symm).trans e₁

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
