import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative

/-!
# Levi-Civita coefficients for the Floer cylinder target

Pardon, arXiv:1309.2370, C.13.2 (p. 193). In the chart based at `a` the metric
`ω(·, J_s ·)` is a smooth family of symmetric positive definite forms on the model space.
The Koszul formula gives the coefficients; uniqueness follows from the usual cyclic identity,
and the Christoffel transformation law follows from uniqueness.
-/

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Filter Set ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

variable (F : FloerCylinderInput)

local instance instManifold : IsManifold F.target.I ∞ F.target.M := F.target.σ.manifold
local instance instFinite : FiniteDimensional ℝ F.target.E := F.target.σ.finite
local instance instBoundaryless : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩

/-- The symplectic form read in the chart based at `a`. -/
def chartForm (a : F.target.M) (y : F.target.E) : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  letI d : F.target.E →ₗ[ℝ] TangentSpace F.target.I ((F.localChart a).symm y) :=
    (mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
      (F.localChart a).target y).toLinearMap
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        (F.target.E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F.target.E →L[ℝ] ℝ)).toLinearMap ∘ₗ
      (F.target.σ.omega ((F.localChart a).symm y)).compl₁₂ d d)

theorem chartForm_apply (a : F.target.M) (y v w : F.target.E) :
    chartForm F a y v w = chartTwoForm F.target.I F.target.M F.target.σ.omega a y v w := rfl

theorem contDiffOn_chartForm (a : F.target.M) :
    ContDiffOn ℝ ∞ (chartForm F a) (F.localChart a).target :=
  contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => F.target.σ.smooth a v w

/-- The metric `ω(·, J_s ·)` in the chart based at `a`, as a bilinear map. -/
def gAt (s : ℝ) (a : F.target.M) (y : F.target.E) : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (F.complexAt s a y)).comp (chartForm F a y)

theorem gAt_apply (s : ℝ) (a : F.target.M) (y v w : F.target.E) :
    gAt F s a y v w = chartForm F a y v (F.complexAt s a y w) := rfl

theorem contMDiffAt_symm (a : F.target.M) {y : F.target.E} (hy : y ∈ (F.localChart a).target) :
    ContMDiffAt 𝓘(ℝ, F.target.E) F.target.I ∞ (F.localChart a).symm y :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hy)

theorem mem_chart_source (a : F.target.M) {y : F.target.E} (hy : y ∈ (F.localChart a).target) :
    (F.localChart a).symm y ∈ (chartAt F.target.B a).source := by
  have h := (F.localChart a).map_target hy
  rwa [extChartAt_source] at h

theorem fromCoords_toCoords (a : F.target.M) {x : F.target.M}
    (hx : x ∈ (chartAt F.target.B a).source) (u : F.target.E) :
    mfderiv 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm (F.localChart a x)
      (mfderiv F.target.I 𝓘(ℝ, F.target.E) (F.localChart a) x u) = u := by
  have hxs : x ∈ (F.localChart a).source := by rwa [extChartAt_source]
  have hy : F.localChart a x ∈ (F.localChart a).target := (F.localChart a).map_source hxs
  have hid : (F.localChart a).symm ∘ (F.localChart a) =ᶠ[𝓝 x] id := by
    filter_upwards [(chartAt F.target.B a).open_source.mem_nhds hx] with z hz
    exact (F.localChart a).left_inv (by rwa [extChartAt_source])
  have hψ : MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
      (F.localChart a x) :=
    (contMDiffAt_symm F a hy).mdifferentiableAt (by exact_mod_cast le_top)
  have hφ : MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart a) x :=
    (contMDiffAt_extChartAt' (I := F.target.I) (n := ∞) hx).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hc := mfderiv_comp x hψ hφ
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc u).symm

theorem toCoords_fromCoords (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (v : F.target.E) :
    mfderiv F.target.I 𝓘(ℝ, F.target.E) (F.localChart a) ((F.localChart a).symm y)
      (mfderiv 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm y v) = v := by
  have hid : (F.localChart a) ∘ (F.localChart a).symm =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hy] with z hz
    exact (F.localChart a).right_inv hz
  have hψ : MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm y :=
    (contMDiffAt_symm F a hy).mdifferentiableAt (by exact_mod_cast le_top)
  have hφ : MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart a)
      ((F.localChart a).symm y) :=
    (contMDiffAt_extChartAt' (I := F.target.I) (n := ∞)
      (mem_chart_source F a hy)).mdifferentiableAt (by exact_mod_cast le_top)
  have hc := mfderiv_comp y hφ hψ
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

theorem metricAt_eq (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (v w : F.target.E) :
    F.metricAt s a y v w = gAt F s a y v w := by
  have h1 := fromCoords_toCoords F a (mem_chart_source F a hy)
    ((F.path.J s).endo ((F.localChart a).symm y) (F.fromCoords a y w))
  rw [(F.localChart a).right_inv hy] at h1
  change _ = F.target.σ.omega ((F.localChart a).symm y)
    (mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
      (F.localChart a).target y v)
    (mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
      (F.localChart a).target y (F.complexAt s a y w))
  rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target a) hy]
  exact congrArg (F.target.σ.omega ((F.localChart a).symm y) (F.fromCoords a y v)) h1.symm

theorem gAt_symm (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (v w : F.target.E) :
    gAt F s a y v w = gAt F s a y w v := by
  rw [← metricAt_eq F s a hy, ← metricAt_eq F s a hy]
  exact F.floerMetric_symm s _ _ _

theorem gAt_pos (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) {v : F.target.E} (hv : v ≠ 0) :
    0 < gAt F s a y v v := by
  rw [← metricAt_eq F s a hy]
  refine F.floerMetric_pos s _ _ fun h => hv ?_
  have h' := toCoords_fromCoords F a hy v
  exact h'.symm.trans ((congrArg _ h).trans (map_zero _))

/-- Symmetric metric connections for a positive definite form agree. -/
theorem connection_unique (g : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ)
    (hsym : ∀ v w, g v w = g w v) (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (Γ Γ' : F.target.E → F.target.E → F.target.E)
    (hΓ : ∀ u v, Γ u v = Γ v u) (hΓ' : ∀ u v, Γ' u v = Γ' v u)
    (h : ∀ u v w, g (Γ u v) w + g v (Γ u w) = g (Γ' u v) w + g v (Γ' u w))
    (u v : F.target.E) : Γ u v = Γ' u v := by
  have hT : ∀ u v w, g (Γ u v - Γ' u v) w = -g (Γ u w - Γ' u w) v := by
    intro u v w
    have h' := h u v w
    rw [hsym v (Γ u w), hsym v (Γ' u w)] at h'
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    linarith
  have hS : ∀ u v w, g (Γ u v - Γ' u v) w = g (Γ v u - Γ' v u) w := by
    intro u v w
    rw [hΓ u v, hΓ' u v]
  have h0 : ∀ w, g (Γ u v - Γ' u v) w = 0 := by
    intro w
    have e : g (Γ u v - Γ' u v) w = -g (Γ u v - Γ' u v) w :=
      calc g (Γ u v - Γ' u v) w = -g (Γ u w - Γ' u w) v := hT u v w
        _ = -g (Γ w u - Γ' w u) v := by rw [hS u w v]
        _ = g (Γ w v - Γ' w v) u := by rw [hT w u v, neg_neg]
        _ = g (Γ v w - Γ' v w) u := hS w v u
        _ = -g (Γ v u - Γ' v u) w := hT v w u
        _ = -g (Γ u v - Γ' u v) w := by rw [hS v u w]
    linarith
  by_contra hne
  have h1 := hpos _ (sub_ne_zero.2 hne)
  rw [h0] at h1
  exact lt_irrefl _ h1

/-- The Koszul combination of a derivative of the metric. -/
def koszul (D : F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) :
    F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        (F.target.E →ₗ[ℝ] F.target.E →L[ℝ] ℝ) ≃ₗ[ℝ]
          (F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun u v => (1 / 2 : ℝ) • (D u v + (D v).flip u - (D.flip u).flip v))
        (fun u₁ u₂ v => by
          ext w
          simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
          ring)
        (fun c u v => by
          ext w
          simp only [map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
          ring)
        (fun u v₁ v₂ => by
          ext w
          simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
          ring)
        (fun c u v => by
          ext w
          simp only [map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
          ring))

theorem koszul_apply (D : F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ)
    (u v w : F.target.E) :
    koszul F D u v w = (1 / 2 : ℝ) * (D u v w + D v w u - D w u v) := rfl

/-- The derivative of the chart metric. -/
def dg (s : ℝ) (a : F.target.M) (y : F.target.E) :
    F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  fderiv ℝ (gAt F s a) y

/-- The Levi-Civita coefficients. -/
def lcCoeff : F.Symbols := fun s a y =>
  (ContinuousLinearMap.compL ℝ F.target.E (F.target.E →L[ℝ] ℝ) F.target.E
    (ContinuousLinearMap.inverse (gAt F s a y))).comp (koszul F (dg F s a y))

theorem lcCoeff_apply (s : ℝ) (a : F.target.M) (y u v : F.target.E) :
    lcCoeff F s a y u v =
      ContinuousLinearMap.inverse (gAt F s a y) (koszul F (dg F s a y) u v) := rfl

theorem exists_equiv (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) :
    ∃ e : F.target.E ≃L[ℝ] (F.target.E →L[ℝ] ℝ),
      (e : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) = gAt F s a y := by
  have hinj : Function.Injective (gAt F s a y).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have h := gAt_pos F s a hy hne
    have h0 : gAt F s a y v = 0 := hv
    rw [h0] at h
    exact lt_irrefl _ h
  have hdim : Module.finrank ℝ F.target.E = Module.finrank ℝ (F.target.E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := F.target.E)).symm.trans
      (LinearMap.toContinuousLinearMap :
        (F.target.E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F.target.E →L[ℝ] ℝ)).finrank_eq
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext v w
  rfl

theorem gAt_lcCoeff (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (u v : F.target.E) :
    gAt F s a y (lcCoeff F s a y u v) = koszul F (dg F s a y) u v := by
  obtain ⟨e, he⟩ := exists_equiv F s a hy
  rw [lcCoeff_apply, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

theorem isOpen_domain (a : F.target.M) :
    IsOpen (univ ×ˢ (F.localChart a).target : Set (ℝ × F.target.E)) :=
  isOpen_univ.prod (isOpen_extChartAt_target a)

theorem contDiffOn_complexAt_apply (a : F.target.M) (w : F.target.E) :
    ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => F.complexAt p.1 a p.2 w)
      (univ ×ˢ (F.localChart a).target) := by
  have hsymm : ContMDiff (𝓘(ℝ, F.target.E).prod 𝓘(ℝ, F.target.E)) 𝓘(ℝ, F.target.E).tangent ∞
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F.target.E)).symm :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F.target.E)) 𝓘(ℝ, F.target.E × F.target.E) ∞
      (fun p : ℝ × F.target.E => (p.2, w)) :=
    contMDiff_snd.prod_mk_space contMDiff_const
  rw [modelWithCornersSelf_prod] at hpair
  have hinc := hsymm.comp hpair
  have hψ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
    (contMDiffOn_extChartAt_symm (I := F.target.I) (n := ∞) a)
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    (isOpen_extChartAt_target a).uniqueMDiffOn
  have h1 := hψ.comp (s := univ ×ˢ (F.localChart a).target) hinc.contMDiffOn
    (fun p hp => hp.2)
  have h2 := F.path.smoothJ.comp_contMDiffOn (contMDiffOn_fst.prod_mk h1)
  have hφ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
    (contMDiffOn_extChartAt (I := F.target.I) (n := ∞) (x := a))
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    (chartAt F.target.B a).open_source.uniqueMDiffOn
  have h3 := hφ.comp h2 (fun p hp => mem_chart_source F a hp.2)
  have h4 := (contMDiff_snd_tangentBundle_modelSpace F.target.E 𝓘(ℝ, F.target.E)
    (n := ⊤)).comp_contMDiffOn h3
  have h5 : ContMDiffOn 𝓘(ℝ, ℝ × F.target.E) 𝓘(ℝ, F.target.E) ∞
      (fun p : ℝ × F.target.E => F.complexAt p.1 a p.2 w)
      (univ ×ˢ (F.localChart a).target) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    refine h4.congr fun p hp => ?_
    change _ = mfderivWithin F.target.I 𝓘(ℝ, F.target.E) (F.localChart a)
      (chartAt F.target.B a).source ((F.localChart a).symm p.2)
        ((F.path.J p.1).endo ((F.localChart a).symm p.2)
          (mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
            (F.localChart a).target p.2 w))
    rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target a) hp.2,
      mfderivWithin_of_isOpen (chartAt F.target.B a).open_source (mem_chart_source F a hp.2)]
    rfl
  exact h5.contDiffOn

theorem contDiffOn_gAt (a : F.target.M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => gAt F p.1 a p.2)
      (univ ×ˢ (F.localChart a).target) :=
  contDiffOn_clm_apply.2 fun _ => contDiffOn_clm_apply.2 fun w =>
    ((((contDiffOn_chartForm F a).comp contDiff_snd.contDiffOn fun _ hp => hp.2).clm_apply
      contDiffOn_const).clm_apply (contDiffOn_complexAt_apply F a w))

theorem hasFDerivAt_gAt (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) :
    HasFDerivAt (gAt F s a)
      ((fderiv ℝ (fun p : ℝ × F.target.E => gAt F p.1 a p.2) (s, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ F.target.E)) y := by
  have h : DifferentiableAt ℝ (fun p : ℝ × F.target.E => gAt F p.1 a p.2) (s, y) :=
    ((contDiffOn_gAt F a).contDiffAt
      ((isOpen_domain F a).mem_nhds ⟨mem_univ _, hy⟩)).differentiableAt
        (by exact_mod_cast le_top)
  exact h.hasFDerivAt.comp y (hasFDerivAt_prod_mk_right (𝕜 := ℝ) s y)

theorem contDiffOn_dg (a : F.target.M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => dg F p.1 a p.2)
      (univ ×ˢ (F.localChart a).target) := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : ℝ × F.target.E => gAt F p.1 a p.2))
      (univ ×ˢ (F.localChart a).target) :=
    (contDiffOn_gAt F a).fderiv_of_isOpen (isOpen_domain F a)
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
  refine (h.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ F.target.E))).congr
    fun p hp => ?_
  exact (hasFDerivAt_gAt F p.1 a hp.2).fderiv

theorem smooth_lcCoeff : F.SmoothSymbols (lcCoeff F) := by
  intro a
  haveI : CompleteSpace F.target.E := FiniteDimensional.complete ℝ _
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
  change ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E =>
    ContinuousLinearMap.inverse (gAt F p.1 a p.2) (koszul F (dg F p.1 a p.2) u v))
    (univ ×ˢ (F.localChart a).target)
  refine ContDiffOn.clm_apply ?_ ?_
  · intro p hp
    obtain ⟨e, he⟩ := exists_equiv F p.1 a hp.2
    have hinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse :
        (F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) → (F.target.E →L[ℝ] ℝ) →L[ℝ] F.target.E)
        (gAt F p.1 a p.2) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact (hinv.comp p ((contDiffOn_gAt F a).contDiffAt
      ((isOpen_domain F a).mem_nhds hp))).contDiffWithinAt
  · refine contDiffOn_clm_apply.2 fun w => ?_
    have h (x y z : F.target.E) : ContDiffOn ℝ ∞
        (fun p : ℝ × F.target.E => dg F p.1 a p.2 x y z)
        (univ ×ˢ (F.localChart a).target) :=
      (((contDiffOn_dg F a).clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const
    change ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => (1 / 2 : ℝ) *
      (dg F p.1 a p.2 u v w + dg F p.1 a p.2 v w u - dg F p.1 a p.2 w u v))
      (univ ×ˢ (F.localChart a).target)
    exact contDiffOn_const.mul (((h u v w).add (h v w u)).sub (h w u v))

theorem fderiv_gAt_apply (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (x u v : F.target.E) :
    fderiv ℝ (fun z => gAt F s a z u v) y x = dg F s a y x u v := by
  have hd : HasFDerivAt (gAt F s a) (dg F s a y) y := by
    unfold dg
    exact (hasFDerivAt_gAt F s a hy).differentiableAt.hasFDerivAt
  rw [((hd.clm_apply (hasFDerivAt_const u y)).clm_apply (hasFDerivAt_const v y)).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

theorem dg_symm (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (x u v : F.target.E) :
    dg F s a y x u v = dg F s a y x v u := by
  rw [← fderiv_gAt_apply F s a hy, ← fderiv_gAt_apply F s a hy]
  refine congrArg (fun L : F.target.E →L[ℝ] ℝ => L x) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hy] with z hz
  exact gAt_symm F s a hz u v

theorem compat_lcCoeff (s : ℝ) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (u v w : F.target.E) :
    dg F s a y u v w =
      gAt F s a y (lcCoeff F s a y u v) w + gAt F s a y v (lcCoeff F s a y u w) := by
  rw [gAt_symm F s a hy v (lcCoeff F s a y u w), gAt_lcCoeff F s a hy, gAt_lcCoeff F s a hy,
    koszul_apply, koszul_apply, dg_symm F s a hy u w v, dg_symm F s a hy v w u,
    dg_symm F s a hy w u v]
  ring

theorem symmetric_lcCoeff (s : ℝ) (a : F.target.M) (y : F.target.E)
    (hy : y ∈ (F.localChart a).target) (v w : F.target.E) :
    lcCoeff F s a y v w = lcCoeff F s a y w v := by
  rw [lcCoeff_apply, lcCoeff_apply]
  congr 1
  ext x
  rw [koszul_apply, koszul_apply, dg_symm F s a hy v w x, dg_symm F s a hy w x v,
    dg_symm F s a hy x v w]
  ring

theorem metric_lcCoeff (s : ℝ) (a : F.target.M) (y : F.target.E)
    (hy : y ∈ (F.localChart a).target) (u v w : F.target.E) :
    fderiv ℝ (fun z => F.metricAt s a z v w) y u =
      F.metricAt s a y (lcCoeff F s a y u v) w + F.metricAt s a y v (lcCoeff F s a y u w) := by
  have he : (fun z => F.metricAt s a z v w) =ᶠ[𝓝 y] fun z => gAt F s a z v w := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hy] with z hz
    exact metricAt_eq F s a hz v w
  rw [he.fderiv_eq, fderiv_gAt_apply F s a hy, metricAt_eq F s a hy, metricAt_eq F s a hy]
  exact compat_lcCoeff F s a hy u v w

theorem changes_lcCoeff : F.ChangesCoordinates (lcCoeff F) := by
  intro s a b y hy hb f A v w
  have hb' : (F.localChart a).symm y ∈ (chartAt F.target.B b).source := by
    rwa [extChartAt_source] at hb
  set V : Set F.target.E := (F.localChart a).target ∩
    (F.localChart a).symm ⁻¹' (chartAt F.target.B b).source with hV
  have hVo : IsOpen V := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) (chartAt F.target.B b).open_source
  have hyV : y ∈ V := ⟨hy, hb'⟩
  have hfV : ContDiffOn ℝ ∞ f V := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_extChartAt (I := F.target.I) (n := ∞) (x := b)).comp
      ((contMDiffOn_extChartAt_symm a).mono inter_subset_left) fun z hz => hz.2
  have hfT : ∀ z ∈ V, f z ∈ (F.localChart b).target := fun z hz =>
    (F.localChart b).map_source (by rw [extChartAt_source]; exact hz.2)
  have hfrom : ∀ z ∈ V, ∀ u : F.target.E,
      F.fromCoords b (f z) (fderiv ℝ f z u) = F.fromCoords a z u := by
    intro z hz u
    have hchain : fderiv ℝ f z u = mfderiv F.target.I 𝓘(ℝ, F.target.E) (F.localChart b)
        ((F.localChart a).symm z) (F.fromCoords a z u) := by
      have hψ : MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm z :=
        (contMDiffAt_symm F a hz.1).mdifferentiableAt (by exact_mod_cast le_top)
      have hφ : MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart b)
          ((F.localChart a).symm z) :=
        (contMDiffAt_extChartAt' (I := F.target.I) (n := ∞) hz.2).mdifferentiableAt
          (by exact_mod_cast le_top)
      have hc := mfderiv_comp z hφ hψ
      rw [mfderiv_eq_fderiv] at hc
      exact DFunLike.congr_fun hc u
    rw [hchain]
    exact fromCoords_toCoords F b hz.2 (F.fromCoords a z u)
  have hmetric : ∀ z ∈ V, ∀ p q : F.target.E,
      gAt F s a z p q = gAt F s b (f z) (fderiv ℝ f z p) (fderiv ℝ f z q) := by
    intro z hz p q
    rw [← metricAt_eq F s a hz.1, ← metricAt_eq F s b (hfT z hz)]
    have hx : (F.localChart b).symm (f z) = (F.localChart a).symm z :=
      (F.localChart b).left_inv (by rw [extChartAt_source]; exact hz.2)
    have key : ∀ (x x' : F.target.M) (p p' q q' : F.target.E), x = x' → p = p' → q = q' →
        F.floerMetric s x p q = F.floerMetric s x' p' q' := by
      intro x x' p p' q q' h1 h2 h3
      subst h1 h2 h3
      rfl
    exact key _ _ _ _ _ _ hx.symm (hfrom z hz p).symm (hfrom z hz q).symm
  have hfy : ContDiffAt ℝ ∞ f y := hfV.contDiffAt (hVo.mem_nhds hyV)
  have hf1 : HasFDerivAt f (fderiv ℝ f y) y :=
    (hfy.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) y := hfy.fderiv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
  have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    (hdf.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
  have hH : IsSymmSndFDerivAt ℝ f y := hfy.isSymmSndFDerivAt
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hfyT := hfT y hyV
  have hgb : HasFDerivAt (gAt F s b) (dg F s b (f y)) (f y) := by
    unfold dg
    exact (hasFDerivAt_gAt F s b hfyT).differentiableAt.hasFDerivAt
  have hgf : HasFDerivAt (fun z => gAt F s b (f z))
      ((dg F s b (f y)).comp (fderiv ℝ f y)) y := hgb.comp y hf1
  have hp : ∀ p : F.target.E, HasFDerivAt (fun z => fderiv ℝ f z p)
      ((fderiv ℝ (fderiv ℝ f) y).flip p) y := by
    intro p
    have h := hf2.clm_apply (hasFDerivAt_const p y)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  have hD : ∀ u p q : F.target.E, dg F s a y u p q =
      dg F s b (f y) (fderiv ℝ f y u) (fderiv ℝ f y p) (fderiv ℝ f y q) +
      gAt F s b (f y) (fderiv ℝ (fderiv ℝ f) y u p) (fderiv ℝ f y q) +
      gAt F s b (f y) (fderiv ℝ f y p) (fderiv ℝ (fderiv ℝ f) y u q) := by
    intro u p q
    rw [← fderiv_gAt_apply F s a hy]
    have he : (fun z => gAt F s a z p q) =ᶠ[𝓝 y]
        fun z => gAt F s b (f z) (fderiv ℝ f z p) (fderiv ℝ f z q) := by
      filter_upwards [hVo.mem_nhds hyV] with z hz
      exact hmetric z hz p q
    rw [he.fderiv_eq, ((hgf.clm_apply (hp p)).clm_apply (hp q)).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    ring
  have hinj : Function.Injective (fderiv ℝ f y).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 := hfrom y hyV u
    have h0 : fderiv ℝ f y u = 0 := hu
    rw [h0] at h1
    have h2 : F.fromCoords a y u = 0 := h1.symm.trans (map_zero _)
    have h3 := toCoords_fromCoords F a hy u
    exact h3.symm.trans ((congrArg _ h2).trans (map_zero _))
  let e := LinearEquiv.ofInjectiveEndo (fderiv ℝ f y).toLinearMap hinj
  have hAe : ∀ z, fderiv ℝ f y (e.symm z) = z := fun z => e.apply_symm_apply z
  have huniq : ∀ u p : F.target.E, lcCoeff F s a y u p =
      e.symm (fderiv ℝ (fderiv ℝ f) y u p +
        lcCoeff F s b (f y) (fderiv ℝ f y u) (fderiv ℝ f y p)) := by
    intro u p
    refine connection_unique F (gAt F s a y) (gAt_symm F s a hy)
      (fun _ hv => gAt_pos F s a hy hv) (fun u p => lcCoeff F s a y u p)
      (fun u p => e.symm (fderiv ℝ (fderiv ℝ f) y u p +
        lcCoeff F s b (f y) (fderiv ℝ f y u) (fderiv ℝ f y p)))
      (symmetric_lcCoeff F s a y hy) (fun u p => ?_) (fun u p q => ?_) u p
    · dsimp only
      rw [hH u p, symmetric_lcCoeff F s b (f y) hfyT]
    · dsimp only
      rw [← compat_lcCoeff F s a hy, hD, hmetric y hyV (e.symm _) q,
        hmetric y hyV p (e.symm _), hAe, hAe, compat_lcCoeff F s b hfyT]
      simp only [map_add, ContinuousLinearMap.add_apply]
      ring
  show fderiv ℝ f y (lcCoeff F s a y v w) = _
  rw [huniq v w]
  exact hAe _

/-- Existence of the Levi-Civita coefficients and their uniqueness on the chart domains. -/
theorem leviCivita_exists_unique :
    ∀ F : FloerCylinderInput,
      Nonempty (FloerConnectionData F) ∧
        (∀ (C C' : FloerConnectionData F) (s : ℝ) (a : F.target.M) (y : F.target.E),
          y ∈ (F.localChart a).target → C.lc s a y = C'.lc s a y) := by
  intro F
  refine ⟨⟨{ lc := lcCoeff F, smooth := smooth_lcCoeff F, changes := changes_lcCoeff F,
             symmetric := symmetric_lcCoeff F, metric := metric_lcCoeff F }⟩, ?_⟩
  intro C C' s a y hy
  ext u v
  refine connection_unique F (gAt F s a y) (gAt_symm F s a hy)
    (fun _ hv => gAt_pos F s a hy hv) (fun u v => C.lc s a y u v) (fun u v => C'.lc s a y u v)
    (C.symmetric s a y hy) (C'.symmetric s a y hy) (fun u p q => ?_) u v
  simp only [← metricAt_eq F s a hy]
  rw [← C.metric s a y hy, ← C'.metric s a y hy]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
