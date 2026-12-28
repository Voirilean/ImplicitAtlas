import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

/-!
# Continuity of the Floer metric in chart and tube coordinates

Isolated in a minimal-import module so typeclass synthesis on `F.target.E` stays fast and clean.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open Filter Topology Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt gAt_apply chartForm_apply metricAt_eq fromCoords_toCoords)
open scoped Manifold ContDiff

/-- In a `FloerTube`, `d(exp_t)_{log_t(x)} ∘ d(log_t)_x = id` for `x ∈ A.image t`. -/
theorem mfderiv_exp_comp_log {T : FloerTarget} {p : FloerEnd T} (A : FloerTube p)
    (t : FloerTime) {x : T.M} (hx : x ∈ A.image t) (v : TangentSpace T.I x) :
    letI := T.σ.manifold
    mfderiv 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp t) (A.log t x)
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x v) = v := by
  letI := T.σ.manifold
  have hlift : ∃ r : ℝ, (r : FloerTime) = t := QuotientAddGroup.mk_surjective t
  obtain ⟨r, rfl⟩ := hlift
  have hopenIm : IsOpen (A.image (r : FloerTime)) :=
    A.openImage.preimage (continuous_const.prod_mk continuous_id)
  have hopenDom : IsOpen (A.dom (r : FloerTime)) :=
    A.openDom.preimage (continuous_const.prod_mk continuous_id)
  have hdom : A.log (r : FloerTime) x ∈ A.dom (r : FloerTime) := (A.exp_log _ x hx).1
  have hlog_mdiff : MDifferentiableAt T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (r : FloerTime)) x := by
    have h1 : ContMDiffOn T.I 𝓘(ℝ, Fin A.n → ℝ) ∞ (A.log (r : FloerTime)) (A.image (r : FloerTime)) :=
      A.smoothLog.comp (contMDiffOn_const.prod_mk contMDiffOn_id) (fun _ hz => hz)
    exact (h1.contMDiffAt (hopenIm.mem_nhds hx)).mdifferentiableAt (by exact_mod_cast le_top)
  have hexp_mdiff : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) T.I (A.exp (r : FloerTime))
      (A.log (r : FloerTime) x) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin A.n → ℝ) T.I ∞ (A.exp (r : FloerTime)) (A.dom (r : FloerTime)) :=
      A.smoothExp.comp (contMDiffOn_const.prod_mk contMDiffOn_id) (fun _ hz => hz)
    exact (h1.contMDiffAt (hopenDom.mem_nhds hdom)).mdifferentiableAt (by exact_mod_cast le_top)
  have hid : A.exp (r : FloerTime) ∘ A.log (r : FloerTime) =ᶠ[𝓝 x] id := by
    filter_upwards [hopenIm.mem_nhds hx] with z hz
    exact (A.exp_log _ z hz).2
  have hc := mfderiv_comp x hexp_mdiff hlog_mdiff
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- Scalar matrix entry `(i, j)` of the `floerMetric` pulled back by `d(A.exp t)_v` at `s₀`. -/
def tubeMetricEntry (F : FloerCylinderInput) {o : FloerEnd F.target} (A : FloerTube o)
    (s₀ : ℝ) (i j : Fin A.n) (z : ℝ × (Fin A.n → ℝ)) : ℝ :=
  F.floerMetric s₀ (A.exp (z.1 : FloerTime) z.2)
    (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 (Pi.single i 1))
    (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 (Pi.single j 1))

/-- Expansion of the pulled-back `floerMetric` in standard basis coordinates of `Fin A.n → ℝ`. -/
theorem floerMetric_tube_expand (F : FloerCylinderInput) {o : FloerEnd F.target}
    (A : FloerTube o) (s₀ : ℝ) (z : ℝ × (Fin A.n → ℝ)) (a b : Fin A.n → ℝ) :
    F.floerMetric s₀ (A.exp (z.1 : FloerTime) z.2)
      (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 a)
      (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 b) =
    ∑ i : Fin A.n, ∑ j : Fin A.n, tubeMetricEntry F A s₀ i j z * a i * b j := by
  have ha : a = ∑ i : Fin A.n, a i • (Pi.single i (1 : ℝ) : Fin A.n → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ j : Fin A.n, b j • (Pi.single j (1 : ℝ) : Fin A.n → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha, hb]
  simp only [FloerCylinderInput.floerMetric, map_sum, _root_.map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold tubeMetricEntry FloerCylinderInput.floerMetric
  ring

private theorem gAt_basis_expand (F : FloerCylinderInput) (a : F.target.M)
    {n : ℕ} (b : Basis (Fin n) ℝ F.target.E) (s : ℝ) (y v w : F.target.E) :
    gAt F s a y v w =
      ∑ β : Fin n, ∑ γ : Fin n, ∑ α : Fin n,
        b.repr w β * b.repr (F.complexAt s a y (b β)) γ * b.repr v α *
          chartTwoForm F.target.I F.target.M F.target.σ.omega a y (b α) (b γ) := by
  have hdec : ∀ u : F.target.E, u = ∑ α : Fin n, b.repr u α • b α := fun u => (b.sum_repr u).symm
  rw [gAt_apply]
  have hw_exp : F.complexAt s a y w =
      ∑ β : Fin n, b.repr w β • ∑ γ : Fin n, b.repr (F.complexAt s a y (b β)) γ • b γ := by
    conv_lhs => rw [hdec w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [_root_.map_smul, ← hdec (F.complexAt s a y (b β))]
  conv_lhs => rw [hdec v, hw_exp]
  simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun α _ => ?_
  rw [chartForm_apply]
  ring

private theorem continuousOn_complexAt_apply (F : FloerCylinderInput) (a : F.target.M)
    (w : F.target.E) :
    ContinuousOn (fun p : ℝ × F.target.E => F.complexAt p.1 a p.2 w)
      (univ ×ˢ (F.localChart a).target) := by
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  letI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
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
  have h1 := hψ.comp (s := univ ×ˢ (F.localChart a).target) hinc.contMDiffOn (fun _ hp => hp.2)
  have h2 := F.path.smoothJ.comp_contMDiffOn (contMDiffOn_fst.prod_mk h1)
  have hφ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
    (contMDiffOn_extChartAt (I := F.target.I) (n := ∞) (x := a))
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    (chartAt F.target.B a).open_source.uniqueMDiffOn
  have h3 := hφ.comp h2 (fun _ hp => by
    have h := (F.localChart a).map_target hp.2
    rwa [extChartAt_source] at h)
  have h4 := (contMDiff_snd_tangentBundle_modelSpace F.target.E 𝓘(ℝ, F.target.E)
    (n := ⊤)).comp_contMDiffOn h3
  refine h4.continuousOn.congr fun p hp => ?_
  have hsrc : (F.localChart a).symm p.2 ∈ (chartAt F.target.B a).source := by
    have h := (F.localChart a).map_target hp.2
    rwa [extChartAt_source] at h
  change _ = mfderivWithin F.target.I 𝓘(ℝ, F.target.E) (F.localChart a)
    (chartAt F.target.B a).source ((F.localChart a).symm p.2)
      ((F.path.J p.1).endo ((F.localChart a).symm p.2)
        (mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
          (F.localChart a).target p.2 w))
  rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target a) hp.2,
    mfderivWithin_of_isOpen (chartAt F.target.B a).open_source hsrc]
  rfl

private theorem continuous_basis_repr (F : FloerCylinderInput) {n : ℕ}
    (b : Basis (Fin n) ℝ F.target.E) (α : Fin n) :
    Continuous (fun u : F.target.E => b.repr u α) := by
  letI := F.target.σ.finite
  haveI : T2Space F.target.E := inferInstance
  exact LinearMap.continuous_of_finiteDimensional (b.coord α)

private theorem continuousOn_chartTwoForm_comp (F : FloerCylinderInput) (a : F.target.M)
    {n : ℕ} (b : Basis (Fin n) ℝ F.target.E)
    {X : Type*} [TopologicalSpace X] {U : Set X}
    {y : X → F.target.E} (hy : ContinuousOn y U)
    (hy_mem : ∀ x ∈ U, y x ∈ (F.localChart a).target) (α γ : Fin n) :
    ContinuousOn
      (fun x => chartTwoForm F.target.I F.target.M F.target.σ.omega a (y x) (b α) (b γ)) U :=
  (F.target.σ.smooth a (b α) (b γ)).continuousOn.comp hy hy_mem

private theorem continuousOn_triple_finset_sum {X : Type*} [TopologicalSpace X] {U : Set X} {n : ℕ}
    (f : Fin n → Fin n → Fin n → X → ℝ)
    (hf : ∀ β γ α, ContinuousOn (f β γ α) U) :
    ContinuousOn (fun x => ∑ β : Fin n, ∑ γ : Fin n, ∑ α : Fin n, f β γ α x) U :=
  continuousOn_finset_sum Finset.univ fun β _ =>
    continuousOn_finset_sum Finset.univ fun γ _ =>
      continuousOn_finset_sum Finset.univ fun α _ => hf β γ α

private theorem continuousOn_gAt_scalar_basis (F : FloerCylinderInput) (a : F.target.M)
    {n : ℕ} (b : Basis (Fin n) ℝ F.target.E)
    {X : Type*} [TopologicalSpace X] {U : Set X}
    {s : X → ℝ} {y v w : X → F.target.E}
    (hs : ContinuousOn s U) (hy : ContinuousOn y U)
    (hv : ContinuousOn v U) (hw : ContinuousOn w U)
    (hy_mem : ∀ x ∈ U, y x ∈ (F.localChart a).target) :
    ContinuousOn (fun x => gAt F (s x) a (y x) (v x) (w x)) U := by
  have hpair : ContinuousOn (fun x => (s x, y x)) U := hs.prod hy
  have hJ : ∀ β : Fin n, ContinuousOn (fun x => F.complexAt (s x) a (y x) (b β)) U := fun β => by
    have hcomp := (continuousOn_complexAt_apply F a (b β)).comp hpair
      (fun x hx => ⟨mem_univ _, hy_mem x hx⟩)
    exact hcomp
  have hfun : (fun x => gAt F (s x) a (y x) (v x) (w x)) =
      fun x => ∑ β : Fin n, ∑ γ : Fin n, ∑ α : Fin n,
        b.repr (w x) β * b.repr (F.complexAt (s x) a (y x) (b β)) γ * b.repr (v x) α *
          chartTwoForm F.target.I F.target.M F.target.σ.omega a (y x) (b α) (b γ) :=
    funext fun x => gAt_basis_expand F a b (s x) (y x) (v x) (w x)
  rw [hfun]
  exact continuousOn_triple_finset_sum _ fun β γ α =>
    (((((continuous_basis_repr F b β).comp_continuousOn hw).mul
      ((continuous_basis_repr F b γ).comp_continuousOn (hJ β))).mul
      ((continuous_basis_repr F b α).comp_continuousOn hv)).mul
      (continuousOn_chartTwoForm_comp F a b hy hy_mem α γ))

/-- Continuity of the scalar evaluation `(s, y, v, w) ↦ gAt F s a y v w`. -/
theorem continuousOn_gAt_scalar (F : FloerCylinderInput) (a : F.target.M)
    {X : Type*} [TopologicalSpace X] {U : Set X}
    {s : X → ℝ} {y v w : X → F.target.E}
    (hs : ContinuousOn s U) (hy : ContinuousOn y U)
    (hv : ContinuousOn v U) (hw : ContinuousOn w U)
    (hy_mem : ∀ x ∈ U, y x ∈ (F.localChart a).target) :
    ContinuousOn (fun x => gAt F (s x) a (y x) (v x) (w x)) U := by
  letI := F.target.σ.finite
  exact continuousOn_gAt_scalar_basis F a (Module.finBasis ℝ F.target.E) hs hy hv hw hy_mem

/-- Each scalar matrix entry `tubeMetricEntry F A s₀ i j` is continuous on the tube domain. -/
theorem continuousOn_tubeMetricEntry (F : FloerCylinderInput) {o : FloerEnd F.target}
    (A : FloerTube o) (s₀ : ℝ) (i j : Fin A.n) :
    ContinuousOn (tubeMetricEntry F A s₀ i j)
      {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  letI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  intro z₀ hz₀
  let x₀ : F.target.M := A.exp (z₀.1 : FloerTime) z₀.2
  let U : Set (ℝ × (Fin A.n → ℝ)) :=
    {z | z.2 ∈ A.dom (z.1 : FloerTime) ∧ A.exp (z.1 : FloerTime) z.2 ∈ (extChartAt F.target.I x₀).source}
  have hU_open : IsOpen U :=
    A.smoothExp.continuousOn.isOpen_inter_preimage A.openDom (isOpen_extChartAt_source x₀)
  have hz₀U : z₀ ∈ U := ⟨hz₀, mem_extChartAt_source x₀⟩
  let φ : ℝ × (Fin A.n → ℝ) → F.target.E :=
    fun z => extChartAt F.target.I x₀ (A.exp (z.1 : FloerTime) z.2)
  have hφ_cd : ContDiffOn ℝ ∞ φ U := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) F.target.I ∞
        (fun z : ℝ × (Fin A.n → ℝ) => A.exp (z.1 : FloerTime) z.2) U :=
      A.smoothExp.mono fun _ hz => hz.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, F.target.E) ∞ φ U :=
      (contMDiffOn_extChartAt (I := F.target.I) (x := x₀)).comp h1
        (fun _ hz => by simpa [extChartAt_source] using hz.2)
    have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
    simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3
  let dφv : (Fin A.n → ℝ) → ℝ × (Fin A.n → ℝ) → F.target.E :=
    fun v z => fderiv ℝ φ z (0, v)
  have hdφv_cd : ∀ v : Fin A.n → ℝ, ContDiffOn ℝ ∞ (dφv v) U := fun v =>
    (hφ_cd.fderiv_of_isOpen (m := ∞) hU_open
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).clm_apply contDiffOn_const
  let g_loc : ℝ × (Fin A.n → ℝ) → ℝ := fun z =>
    gAt F s₀ x₀ (φ z) (dφv (Pi.single i 1) z) (dφv (Pi.single j 1) z)
  have hg_cont : ContinuousOn g_loc U :=
    continuousOn_gAt_scalar F x₀ continuousOn_const hφ_cd.continuousOn
      (hdφv_cd (Pi.single i 1)).continuousOn (hdφv_cd (Pi.single j 1)).continuousOn
      fun z hz => (extChartAt F.target.I x₀).map_source hz.2
  have heq : ∀ z ∈ U, tubeMetricEntry F A s₀ i j z = g_loc z := by
    intro z hz
    have htar : φ z ∈ (F.localChart x₀).target := (extChartAt F.target.I x₀).map_source hz.2
    have hleft : (F.localChart x₀).symm (φ z) = A.exp (z.1 : FloerTime) z.2 :=
      (extChartAt F.target.I x₀).left_inv hz.2
    have hdφ_eq : ∀ v : Fin A.n → ℝ,
        dφv v z = mfderiv F.target.I 𝓘(ℝ, F.target.E) (F.localChart x₀) (A.exp (z.1 : FloerTime) z.2)
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 v) := by
      intro v
      have hdiff_φ : DifferentiableAt ℝ φ z :=
        (hφ_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)
      have hcomp_v : HasFDerivAt (fun w : Fin A.n → ℝ => φ (z.1, w))
          ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ))) z.2 :=
        HasFDerivAt.comp (g := φ) (f := fun w : Fin A.n → ℝ => (z.1, w)) z.2
          hdiff_φ.hasFDerivAt (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)
      have hfd : fderiv ℝ (fun w : Fin A.n → ℝ => φ (z.1, w)) z.2 v = dφv v z := by
        rw [hcomp_v.fderiv]; rfl
      have hopenDom : IsOpen (A.dom (z.1 : FloerTime)) :=
        A.openDom.preimage (continuous_const.prod_mk continuous_id)
      have hexp_md : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 := by
        have h1 : ContMDiffOn 𝓘(ℝ, Fin A.n → ℝ) F.target.I ∞ (A.exp (z.1 : FloerTime))
            (A.dom (z.1 : FloerTime)) :=
          A.smoothExp.comp (contMDiffOn_const.prod_mk contMDiffOn_id) (fun _ h => h)
        exact (h1.contMDiffAt (hopenDom.mem_nhds hz.1)).mdifferentiableAt (by exact_mod_cast le_top)
      have hch_md : MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart x₀)
          (A.exp (z.1 : FloerTime) z.2) :=
        (contMDiffAt_extChartAt' (I := F.target.I) (n := ∞)
          (by simpa [extChartAt_source] using hz.2)).mdifferentiableAt (by exact_mod_cast le_top)
      have hmc := mfderiv_comp z.2 hch_md hexp_md
      rw [mfderiv_eq_fderiv] at hmc
      exact hfd.symm.trans (DFunLike.congr_fun hmc v)
    have hfrom : ∀ v : Fin A.n → ℝ,
        F.fromCoords x₀ (φ z) (dφv v z) =
          mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (z.1 : FloerTime)) z.2 v := by
      intro v
      rw [hdφ_eq v]
      exact fromCoords_toCoords F x₀ (by simpa [extChartAt_source] using hz.2) _
    unfold tubeMetricEntry
    dsimp only [g_loc]
    rw [← metricAt_eq F s₀ x₀ htar, FloerCylinderInput.metricAt, hfrom, hfrom]
    rw [hleft]
  refine ((hg_cont.continuousAt (hU_open.mem_nhds hz₀U)).congr ?_).continuousWithinAt
  filter_upwards [hU_open.mem_nhds hz₀U] with z hz
  exact (heq z hz).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
