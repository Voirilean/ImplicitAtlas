import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Sobolev

/-!
# Frames along a Floer cylinder and their coordinates

Pardon, arXiv:1309.2370v6, C.4 (pp. 172–174).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped ENNReal Topology ContDiff Manifold Matrix

section Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mulVecCLM (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

theorem mulVecCLM_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) : mulVecCLM M v = M *ᵥ v := rfl

theorem contDiffOn_mulVecCLM {U : Set PlaneCoord} {M : PlaneCoord → Matrix ι ι ℝ} {r : ℕ}
    (hM : ContDiffOn ℝ r (fun y i j => M y i j) U) :
    ContDiffOn ℝ r (fun y => mulVecCLM (M y)) U := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  refine contDiffOn_pi.2 fun i => ?_
  have h : ContDiffOn ℝ r (fun y => ∑ j, M y i j * v j) U :=
    ContDiffOn.sum fun j _ => (contDiffOn_pi.1 (contDiffOn_pi.1 hM i) j).mul contDiffOn_const
  exact h

end Matrix

/-- A map with a differentiable left inverse along it has invertible derivative. -/
theorem bij_of_leftInverse {V : Set PlaneCoord} (hV : IsOpen V) {f g : PlaneCoord → PlaneCoord}
    {y : PlaneCoord} (hy : y ∈ V) (hg : DifferentiableAt ℝ g y)
    (hf : DifferentiableAt ℝ f (g y)) (hfg : ∀ y ∈ V, f (g y) = y) :
    Function.Bijective (fderiv ℝ g y) := by
  have h : fderiv ℝ (f ∘ g) y = ContinuousLinearMap.id ℝ PlaneCoord := by
    have e : (f ∘ g) =ᶠ[𝓝 y] id := by
      filter_upwards [hV.mem_nhds hy] with w hw
      exact hfg w hw
    rw [e.fderiv_eq, fderiv_id]
  rw [fderiv.comp y hf hg] at h
  have hinj : Function.Injective (fderiv ℝ g y) := by
    intro a b hab
    have ha := DFunLike.congr_fun h a
    have hb := DFunLike.congr_fun h b
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ g y : PlaneCoord →ₗ[ℝ] PlaneCoord))).1 hinj⟩

namespace LocalLift

variable {lift : PlaneCoord → PlaneCoord} {U : Set PlaneCoord} (L : LocalLift lift U)

theorem diffAt_f {z : PlaneCoord} (hz : z ∈ L.V) : DifferentiableAt ℝ L.f z :=
  ((L.smooth_f 1).contDiffAt (L.isOpen_V.mem_nhds hz)).differentiableAt le_rfl

theorem diffAt_g {y : PlaneCoord} (hy : y ∈ L.f '' L.V) : DifferentiableAt ℝ L.g y :=
  ((L.smooth_g 1).contDiffAt (L.isOpen_image.mem_nhds hy)).differentiableAt le_rfl

theorem bij_f {z : PlaneCoord} (hz : z ∈ L.V) : Function.Bijective (fderiv ℝ L.f z) := by
  refine bij_of_leftInverse (f := L.g) L.isOpen_V hz (L.diffAt_f hz) ?_
    (fun w hw => L.left_inv hw)
  exact L.diffAt_g ⟨z, hz, rfl⟩

theorem bij_g {y : PlaneCoord} (hy : y ∈ L.f '' L.V) : Function.Bijective (fderiv ℝ L.g y) :=
  bij_of_leftInverse (f := L.f) L.isOpen_image hy (L.diffAt_g hy)
    (L.diffAt_f (L.g_mem hy)) (fun w hw => L.f_g hw)

theorem contDiffOn_top_f : ContDiffOn ℝ ∞ L.f L.V :=
  contDiffOn_infty.2 L.smooth_f

theorem contDiffOn_top_g : ContDiffOn ℝ ∞ L.g (L.f '' L.V) :=
  contDiffOn_infty.2 L.smooth_g

end LocalLift

section Coordinates

variable {X : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates of a frame in a patch. -/
def coordCLM (Q : FloerPatch X) (y : PlaneCoord) (G : (ι → ℝ) ≃L[ℝ] X.target.E) :
    (ι → ℝ) →L[ℝ] (Fin Q.dim → ℝ) :=
  (Q.frame : X.target.E →L[ℝ] (Fin Q.dim → ℝ)).comp
    (ContinuousLinearMap.comp
      (show X.target.E →L[ℝ] X.target.E from
        mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I Q.base) (X.liftMap y))
      (G : (ι → ℝ) →L[ℝ] X.target.E))

theorem expr_eq_coord (Q : FloerPatch X) (f : FloerAlong X) (y : PlaneCoord)
    (G : (ι → ℝ) ≃L[ℝ] X.target.E) (c : ι → ℝ) (h : f y = G c) :
    Q.expr f y = coordCLM Q y G c := by
  unfold FloerPatch.expr
  rw [h]
  rfl

theorem coordCLM_congr (Q : FloerPatch X) {y y' : PlaneCoord} (h : X.liftMap y = X.liftMap y')
    (G : (ι → ℝ) ≃L[ℝ] X.target.E) : coordCLM Q y G = coordCLM Q y' G := by
  unfold coordCLM
  rw [h]

theorem chart_mfderiv_injective (x : X.target.M) {y : X.target.M}
    (hy : y ∈ (extChartAt X.target.I x).source) :
    Function.Injective (show X.target.E →L[ℝ] X.target.E from
      mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I x) y) := by
  haveI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have h1 : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I x) y :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hy)
  have h2 : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I x).symm
      (extChartAt X.target.I x y) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds ((extChartAt X.target.I x).map_source hy))
      ).mdifferentiableAt (by simp)
  have hc := mfderiv_comp y h2 h1
  have hid : mfderiv X.target.I X.target.I
      ((extChartAt X.target.I x).symm ∘ extChartAt X.target.I x) y =
        ContinuousLinearMap.id ℝ (TangentSpace X.target.I y) := by
    have e : ((extChartAt X.target.I x).symm ∘ extChartAt X.target.I x) =ᶠ[𝓝 y] id := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with w hw
      exact (extChartAt X.target.I x).left_inv hw
    rw [e.mfderiv_eq, mfderiv_id]
  rw [hid] at hc
  intro a b hab
  have ha := DFunLike.congr_fun hc a
  have hb := DFunLike.congr_fun hc b
  have := congrArg (mfderiv 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I x).symm
    (extChartAt X.target.I x y)) hab
  exact ha.trans (this.trans hb.symm)

theorem coordCLM_injective (Q : FloerPatch X) {y : PlaneCoord}
    (hy : X.liftMap y ∈ (extChartAt X.target.I Q.base).source)
    (G : (ι → ℝ) ≃L[ℝ] X.target.E) : Function.Injective (coordCLM Q y G) := by
  intro a b hab
  have h1 := Q.frame.injective hab
  exact G.injective (chart_mfderiv_injective Q.base hy h1)

/-- The coordinates of a smooth frame are smooth with a smooth left inverse. -/
theorem coord_inverse (Q : FloerPatch X) (G : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E))
    (pt : PlaneCoord → PlaneCoord) {dom : Set PlaneCoord} (hdom : IsOpen dom)
    (hpt : ContinuousOn (fun z => X.liftMap (pt z)) dom) (hG : IsSmoothFrameAlong X dom pt G) :
    ∃ U : Set PlaneCoord, IsOpen U ∧
      (∀ z, z ∈ U ↔ z ∈ dom ∧ X.liftMap (pt z) ∈ (extChartAt X.target.I Q.base).source) ∧
      (∀ r : ℕ, ContDiffOn ℝ r (fun z => coordCLM Q (pt z) (G z)) U) ∧
      ∃ B : PlaneCoord → ((Fin Q.dim → ℝ) →L[ℝ] (ι → ℝ)), (∀ r : ℕ, ContDiffOn ℝ r B U) ∧
        ∀ z ∈ U, ∀ v, B z (coordCLM Q (pt z) (G z) v) = v := by
  set U : Set PlaneCoord := {z | z ∈ dom ∧ X.liftMap (pt z) ∈
    (extChartAt X.target.I Q.base).source} with hU
  have hUo : IsOpen U := hpt.isOpen_inter_preimage hdom (isOpen_extChartAt_source Q.base)
  have hC : ∀ r : ℕ, ContDiffOn ℝ r (fun z => coordCLM Q (pt z) (G z)) U := by
    intro r
    refine contDiffOn_clm_apply.2 fun v => ?_
    exact (hG Q v).of_le (by exact_mod_cast le_top)
  refine ⟨U, hUo, fun z => Iff.rfl, hC, ?_⟩
  set e : (Fin Q.dim → ℝ) ≃L[ℝ] (ι → ℝ) := ((G 0).trans Q.frame).symm with he
  set K : PlaneCoord → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := fun z =>
    (e : (Fin Q.dim → ℝ) →L[ℝ] (ι → ℝ)).comp (coordCLM Q (pt z) (G z)) with hK
  have hunit : ∀ z ∈ U, IsUnit (K z) := by
    intro z hz
    have hinj : Function.Injective (K z) := fun a b hab =>
      coordCLM_injective Q hz.2 (G z) (e.injective hab)
    let f := LinearEquiv.ofInjectiveEndo (K z : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) hinj
    have ee : K z = (f.toContinuousLinearEquiv : (ι → ℝ) →L[ℝ] (ι → ℝ)) :=
      ContinuousLinearMap.ext fun _ => rfl
    exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ (ι → ℝ)).symm f.toContinuousLinearEquiv,
      ee.symm ▸ ContinuousLinearMap.ext fun _ => rfl⟩
  refine ⟨fun z => (Ring.inverse (K z)).comp (e : (Fin Q.dim → ℝ) →L[ℝ] (ι → ℝ)),
    fun r => ?_, fun z hz v => ?_⟩
  · have hKs : ContDiffOn ℝ r K U := contDiffOn_const.clm_comp (hC r)
    refine ContDiffOn.clm_comp (fun z hz => ?_) contDiffOn_const
    obtain ⟨u, hu⟩ := hunit z hz
    have h := contDiffAt_ring_inverse ℝ (n := r) u
    rw [hu] at h
    exact h.comp_contDiffWithinAt z (hKs z hz)
  · have h := DFunLike.congr_fun (Ring.inverse_mul_cancel (K z) (hunit z hz)) v
    exact h

theorem continuousOn_liftMap_lift {lift : PlaneCoord → PlaneCoord}
    {dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord)} {U : Set PlaneCoord}
    (hs : IsSmoothLiftModPeriod U lift dlift) :
    ContinuousOn (fun z => X.liftMap (lift z)) U := by
  intro z hz
  obtain ⟨V, f, ⟨hV, hzV, hsm, hmod⟩, -, -⟩ := hs z hz
  have e : (fun w => X.liftMap (lift w)) =ᶠ[𝓝 z] fun w => X.liftMap (f w) := by
    filter_upwards [hV.mem_nhds hzV] with w hw
    obtain ⟨m, hm⟩ := hmod w hw
    rw [hm]
    exact liftMap_shift X m (f w)
  have h : ContinuousAt (fun w => X.liftMap (f w)) z :=
    (continuous_liftMap X).continuousAt.comp (hsm.continuousOn.continuousAt (hV.mem_nhds hzV))
  exact (h.congr e.symm).continuousWithinAt

end Coordinates

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end
