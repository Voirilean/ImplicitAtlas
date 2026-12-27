import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Identity
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic

/-!
Pardon, arXiv:1309.2370v6, C.4 and B.4: the two multiplication estimates used for the
compactness of the difference of the linearised operators.  On a patch the coefficient is a
fixed `W^{k-1,2}` function; on a window of an end it is small because it vanishes when the
tube coordinates of the map vanish.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (box isOpen_box box_relCompact enorm_le_jet jet_le_enorm jetPow_eq)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (sob_deriv sob_mono sob_restrict)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (complexAt_const corrected_const fieldAt_const)
open scoped ContDiff Topology Manifold ENNReal

/-! ### Elementary norm facts -/

theorem enorm_mono {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevENorm V m 2 f ≤ chartSobolevENorm U m 2 f := by
  obtain ⟨F, hF⟩ := hf
  have hV' : HasChartWeakJet V m 2 f F := fun ab hab =>
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      hV hU hVU _ _ _ (hF ab hab).1, (hF ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
  have h1 := enorm_le_jet hV'
  have h2 := jet_le_enorm hU (fun ab hab => (hF ab hab).1)
  have h3 : chartJetNormPow V m 2 F ≤ chartJetNormPow U m 2 F := by
    rw [jetPow_eq, jetPow_eq]
    exact Finset.sum_le_sum fun _ _ => lintegral_mono_set hVU
  refine h1.trans ((ENNReal.rpow_le_rpow (h3.trans h2) (by norm_num)).trans (le_of_eq ?_))
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem enorm_fin {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) : chartSobolevENorm U m 2 f ≠ ⊤ :=
  (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant
    U hU m 2 two_exp f f EventuallyEq.rfl hf).2.1

theorem sob_ae {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) (h : f =ᵐ[volume.restrict U] g) : IsChartSobolev U m 2 g :=
  (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U hU m 2 two_exp f g h hf).1

theorem sob_const_mul' {U : Set PlaneCoord} {m : ℕ} (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) : IsChartSobolev U m 2 (fun y => c * f y) := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨_, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.smulJet U m 2 c f F hF⟩

theorem enorm_const_mul' {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (c : ℝ)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevENorm U m 2 (fun y => c * f y) =
      ENNReal.ofReal |c| * chartSobolevENorm U m 2 f := by
  have e : ∀ g : PlaneCoord → ℝ, IsChartSobolev U m 2 g →
      chartSobolevENorm U m 2 g = ENNReal.ofReal (chartSobolevNorm U m 2 g) := fun g hg =>
    (ENNReal.ofReal_toReal (enorm_fin hU hg)).symm
  rw [e _ (sob_const_mul' c hf), e _ hf,
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul U hU m 2
      two_exp c f hf, ENNReal.ofReal_mul (abs_nonneg c)]

theorem sob_of_smooth {U O : Set PlaneCoord} (hU : IsOpen U) (hO : IsOpen O)
    (hUO : IsChartRelCompact U O) {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) :
    IsChartSobolev U m 2 f :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.isChartSobolev_of_smoothOn
    hU hO hUO.1 subset_closure hUO.2 (fun _ => hf.of_le (by exact_mod_cast le_top)) m

/-! ### The coefficient as a linear map -/

section Xi

variable {x : FloerOperatorDatum} (τ : FloerPullbackTransport x.raw)
  (C : FloerConnectionData x.raw) (a b : x.raw.target.M)

local instance : FiniteDimensional ℝ x.raw.target.E := x.raw.target.σ.finite

def xiLin (d : Fin 2) (w : Jet x) : x.raw.target.E →ₗ[ℝ] x.raw.target.E where
  toFun := xiVal τ C a b d w
  map_add' u v := by
    simp only [xiVal, qt, qs, zt, za, map_add, map_sub, ContinuousLinearMap.add_apply]
    split_ifs <;> module
  map_smul' r v := by
    simp only [xiVal, qt, qs, zt, za, _root_.map_smul, map_sub, ContinuousLinearMap.smul_apply,
      RingHom.id_apply]
    split_ifs <;> module

def xiL (d : Fin 2) (w : Jet x) : x.raw.target.E →L[ℝ] x.raw.target.E :=
  LinearMap.toContinuousLinearMap (xiLin τ C a b d w)

theorem xiL_apply (d : Fin 2) (w : Jet x) (v : x.raw.target.E) :
    xiL τ C a b d w v = xiVal τ C a b d w v := rfl

theorem contDiffOn_xiL (d : Fin 2) : ContDiffOn ℝ ∞ (xiL τ C a b d) (pDom τ a b) :=
  contDiffOn_clm_apply.2 fun v => contDiffOn_xiVal τ C a b d v

/-- Where the path and the transport are independent of the axial parameter, so is `Ξ`. -/
theorem xiVal_shift (d : Fin 2) (s s0 t : ℝ) (ys : Fin 6 → x.raw.target.E)
    (v : x.raw.target.E) (I : Set ℝ) (hI : IsOpen I) (hs : s ∈ I) (hs0 : s0 ∈ I)
    (hJ : ∀ s' ∈ I, x.raw.path.J s' = x.raw.path.J s0)
    (hH : ∀ s' ∈ I, x.raw.path.H s' = x.raw.path.H s0)
    (hτ : ∀ s' ∈ I, τ.map s' = τ.map s0) (hy : (s, ys 0, ys 3) ∈ mDom τ a b) :
    xiVal τ C a b d (s, t, ys) v = xiVal τ C a b d (s0, t, ys) v := by
  have hm : ∀ s' ∈ I, ∀ p : x.raw.target.E × x.raw.target.E, mC τ a b (s', p) =
      mC τ a b (s0, p) := by
    intro s' hs' p
    unfold mC
    rw [hτ s' hs']
  have hfd : ∀ s' ∈ I, fderiv ℝ (mC τ a b) (s', ys 0, ys 3) =
      (fderiv ℝ (fun p => mC τ a b (s0, p)) (ys 0, ys 3)).comp
        (ContinuousLinearMap.snd ℝ ℝ (x.raw.target.E × x.raw.target.E)) := by
    intro s' hs'
    have h1 : mC τ a b =ᶠ[𝓝 (s', ys 0, ys 3)] fun z => mC τ a b (s0, z.2) := by
      have : ∀ᶠ z in 𝓝 ((s', ys 0, ys 3) : ℝ × x.raw.target.E × x.raw.target.E), z.1 ∈ I :=
        continuous_fst.continuousAt.preimage_mem_nhds (hI.mem_nhds hs')
      filter_upwards [this] with z hz
      exact hm z.1 hz z.2
    have hdiff : DifferentiableAt ℝ (fun p => mC τ a b (s0, p)) (ys 0, ys 3) := by
      have h0 : DifferentiableAt ℝ (mC τ a b) (s0, ys 0, ys 3) :=
        ((contDiffOn_mC τ a b).contDiffAt
          ((isOpen_mDom τ a b).mem_nhds (show (s0, ys 0, ys 3) ∈ mDom τ a b from hy)
            )).differentiableAt (by exact_mod_cast le_top)
      exact h0.comp _ ((differentiableAt_const s0).prod differentiableAt_id)
    rw [h1.fderiv_eq]
    exact (hdiff.hasFDerivAt.comp ((s', ys 0, ys 3) : ℝ × x.raw.target.E × x.raw.target.E)
      (ContinuousLinearMap.snd ℝ ℝ (x.raw.target.E × x.raw.target.E)).hasFDerivAt).fderiv
  have hd : fderiv ℝ (mC τ a b) (s, ys 0, ys 3) = fderiv ℝ (mC τ a b) (s0, ys 0, ys 3) := by
    rw [hfd s hs, hfd s0 hs0]
  have h1 : C.corrected s a (ys 0) = C.corrected s0 a (ys 0) :=
    corrected_const C (hJ s hs) a hy.1
  have h2 : C.corrected s b (ys 3) = C.corrected s0 b (ys 3) :=
    corrected_const C (hJ s hs) b hy.2.1
  have h3 := fieldAt_const (hH s hs) a t
  have h4 := fieldAt_const (hH s hs) b t
  have h5 := complexAt_const (hJ s hs) a
  have h6 := complexAt_const (hJ s hs) b
  have h7 := hm s hs (ys 0, ys 3)
  have e1 : yv ((s, t, ys) : Jet x) = (s, ys 0, ys 3) := rfl
  have e2 : yv ((s0, t, ys) : Jet x) = (s0, ys 0, ys 3) := rfl
  simp only [xiVal, qt, qs, zt, za, e1, e2, h1, h2, h3, h4, h5, h6, h7, hd]

end Xi

/-! ### The estimate on a patch -/

theorem patch_bound {x : FloerOperatorDatum} (τ : FloerPullbackTransport x.raw)
    (C : FloerConnectionData x.raw) (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true))
    (hdom : ∀ y, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (a b : x.raw.target.M) {n : ℕ} (e : x.raw.target.E ≃L[ℝ] (Fin n → ℝ)) (d : Fin 2)
    {O U1 V1 : Set PlaneCoord} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOa : closure O ⊆ x.raw.liftMap ⁻¹' (x.raw.localChart a).source)
    (hOb : closure O ⊆ U.outward true ⁻¹' (x.raw.localChart b).source)
    (hU1 : IsOpen U1) (hU1O : IsChartRelCompact U1 O) (hV1 : IsOpen V1)
    (hVU : IsChartRelCompact V1 U1) :
    ∃ Cst : ℝ≥0∞, Cst ≠ ⊤ ∧ ∀ v : PlaneCoord → x.raw.target.E,
      (∀ i, IsChartSobolev U1 (x.raw.k - 1) 2 (fun y => e (v y) i)) →
      (∀ j, IsChartSobolev V1 (x.raw.k - 1) 2
        (fun y => e (xiVal τ C a b d (pack U a b y) (v y)) j)) ∧
      ∑ j, chartSobolevENorm V1 (x.raw.k - 1) 2
          (fun y => e (xiVal τ C a b d (pack U a b y) (v y)) j) ≤
        Cst * ∑ i, chartSobolevENorm U1 (x.raw.k - 1) 2 (fun y => e (v y) i) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  have hU1sub : U1 ⊆ O := subset_closure.trans hU1O.2
  have hOa' : O ⊆ x.raw.liftMap ⁻¹' (x.raw.localChart a).source := subset_closure.trans hOa
  have hOb' : O ⊆ U.outward true ⁻¹' (x.raw.localChart b).source := subset_closure.trans hOb
  have hua : ContDiffOn ℝ 2 (ua a) O := contDiffOn_ua a hO hOc hOa
  have hub : ContDiffOn ℝ ∞ (ub U b) O := contDiffOn_ub U hsm b hOb'
  set ι := Unit ⊕ (Fin 6 × Fin n) with hι
  set σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with hσ
  set G : (Fin (Fintype.card ι) → ℝ) →L[ℝ] ℝ × (Fin 6 → x.raw.target.E) :=
    (ContinuousLinearMap.proj (σ (Sum.inl ()))).prod (ContinuousLinearMap.pi fun m =>
      (e.symm : (Fin n → ℝ) →L[ℝ] x.raw.target.E).comp
        (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (σ (Sum.inr (m, j))))) with hG
  set c : ℝ → (Fin 6 → x.raw.target.E) → Fin (Fintype.card ι) → ℝ := fun s vs i =>
    Sum.elim (fun _ => s) (fun p => e (vs p.1) p.2) (σ.symm i) with hc
  have hGc : ∀ s vs, G (c s vs) = (s, vs) := by
    intro s vs
    refine Prod.ext ?_ (funext fun m => ?_)
    · show c s vs (σ (Sum.inl ())) = s
      simp only [hc, Equiv.symm_apply_apply, Sum.elim_inl]
    · show e.symm (fun j => c s vs (σ (Sum.inr (m, j)))) = vs m
      have : (fun j => c s vs (σ (Sum.inr (m, j)))) = e (vs m) := funext fun j => by
        simp only [hc, Equiv.symm_apply_apply, Sum.elim_inr]
      rw [this, e.symm_apply_apply]
  set wm : ℝ × (Fin (Fintype.card ι) → ℝ) → Jet x :=
    fun p => ((G p.2).1, p.1, (G p.2).2) with hwm
  have hwms : ContDiff ℝ ∞ wm :=
    ((contDiff_fst.comp (G.contDiff.comp contDiff_snd)).prod
      (contDiff_fst.prod (contDiff_snd.comp (G.contDiff.comp contDiff_snd))))
  set W : Set (ℝ × (Fin (Fintype.card ι) → ℝ)) := wm ⁻¹' pDom τ a b with hW
  have hWo : IsOpen W := (isOpen_pDom τ a b).preimage hwms.continuous
  set Φ : ℝ × (Fin (Fintype.card ι) → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun p =>
    (e : x.raw.target.E →L[ℝ] (Fin n → ℝ)).comp
      ((xiL τ C a b d (wm p)).comp (e.symm : (Fin n → ℝ) →L[ℝ] x.raw.target.E)) with hΦdef
  have hΦ : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContDiffOn ℝ ∞ (fun p => xiL τ C a b d (wm p)) W :=
      (contDiffOn_xiL τ C a b d).comp hwms.contDiffOn fun p hp => hp
    exact contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)
  set vec : PlaneCoord → Fin 6 → x.raw.target.E := fun y => (pack U a b y).2.2 with hvec
  set f : PlaneCoord → Fin (Fintype.card ι) → ℝ := fun y => c (y 1) (vec y) with hf
  have hwf : ∀ y, wm (y 0, f y) = pack U a b y := by
    intro y
    have h := hGc (y 1) (vec y)
    show ((G (c (y 1) (vec y))).1, y 0, (G (c (y 1) (vec y))).2) = pack U a b y
    rw [h]
    rfl
  have hfd : ∀ (g : PlaneCoord → x.raw.target.E), ContDiffOn ℝ 2 g O → ∀ q : PlaneCoord,
      ContinuousOn (fun y => fderiv ℝ g y q) O := by
    intro g hg q
    exact (hg.continuousOn_fderiv_of_isOpen hO (by norm_num)).clm_apply continuousOn_const
  have hvc : ∀ m : Fin 6, ContinuousOn (fun y => vec y m) O := by
    intro m
    have hub2 : ContDiffOn ℝ 2 (ub U b) O :=
      hub.of_le (show (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.2 le_top)
    fin_cases m
    · exact hua.continuousOn
    · exact hfd _ hua (planeDir 0)
    · exact hfd _ hua (planeDir 1)
    · exact hub.continuousOn
    · exact hfd _ hub2 (planeDir 0)
    · exact hfd _ hub2 (planeDir 1)
  have hfc : ContinuousOn f O := by
    refine continuousOn_pi.2 fun i => ?_
    show ContinuousOn (fun y => Sum.elim (fun _ => y 1) (fun p => e (vec y p.1) p.2)
      (σ.symm i)) O
    rcases σ.symm i with u | ⟨m, j⟩
    · exact (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
    · exact (continuous_apply j).comp_continuousOn (e.continuous.comp_continuousOn (hvc m))
  have hy0 : Continuous (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  set K : Set (ℝ × (Fin (Fintype.card ι) → ℝ)) := (fun y => (y 0, f y)) '' closure U1 with hK
  have hKc : IsCompact K := hU1O.1.image_of_continuousOn
    (hy0.continuousOn.prod (hfc.mono hU1O.2))
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have hyO := hU1O.2 hy
    show wm (y 0, f y) ∈ pDom τ a b
    rw [hwf]
    have h2 : x.raw.liftMap y ∈ (x.raw.localChart a).source := hOa' hyO
    have h3 : U.outward true y ∈ (x.raw.localChart b).source := hOb' hyO
    refine ⟨(x.raw.localChart a).map_source h2, (x.raw.localChart b).map_source h3, ?_⟩
    change ((x.raw.localChart a).symm ((x.raw.localChart a) (x.raw.liftMap y)),
      (x.raw.localChart b).symm ((x.raw.localChart b) (U.outward true y))) ∈ τ.dom
    rw [(x.raw.localChart a).left_inv h2, (x.raw.localChart b).left_inv h3]
    exact hdom y
  -- the coefficient arguments lie in `W^{k-1,2}`
  have hOU : ∀ j : Fin n, IsChartSobolev U1 x.raw.k 2 (fun y => e (ua a y) j) := by
    intro j
    have hin : x.raw.map.inPatch a U1 := fun y hy => hOa (subset_closure (hU1O.2 hy))
    have h : IsChartSobolevVec U1 x.raw.k 2 (fun y => e (ua a y)) :=
      x.weighted.1 a U1 hU1 hU1O.1 hin n e
    exact h j
  have hdua : ∀ (q : Fin 2) (j : Fin n), IsChartSobolev U1 (x.raw.k - 1) 2
      (fun y => e (fderiv ℝ (ua a) y (planeDir q)) j) := by
    intro q j
    have h := hOU j
    rw [show x.raw.k = (x.raw.k - 1) + 1 by omega] at h
    obtain ⟨g, hg, hgs⟩ := sob_deriv hU1 q h
    set L : x.raw.target.E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (e : x.raw.target.E →L[ℝ] (Fin n → ℝ)) with hL
    have hc1 : ContDiffOn ℝ 1 (fun y => L (ua a y)) U1 :=
      L.contDiff.comp_contDiffOn ((hua.mono hU1sub).of_le (by norm_num))
    have hcl := extClassical_weak (v := planeDir q) hU1 hc1
    have hae : g =ᵐ[volume.restrict U1] fun y => fderiv ℝ (fun z => L (ua a z)) y (planeDir q) :=
      chartWeakDeriv.ae_unique hU1 hg hcl
    refine sob_ae hU1 hgs (hae.trans ?_)
    filter_upwards [ae_restrict_mem hU1.measurableSet] with y hy
    have hd : DifferentiableAt ℝ (ua a) y :=
      (hua.contDiffAt (hO.mem_nhds (hU1sub hy))).differentiableAt (by norm_num)
    show fderiv ℝ (L ∘ ua a) y (planeDir q) = L (fderiv ℝ (ua a) y (planeDir q))
    rw [(L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl
  have hubs : ∀ j : Fin n, ContDiffOn ℝ ∞ (fun y => e (ub U b y) j) O := fun j =>
    ((ContinuousLinearMap.proj j).comp
      (e : x.raw.target.E →L[ℝ] (Fin n → ℝ))).contDiff.comp_contDiffOn hub
  have hdubs : ∀ (q : Fin 2) (j : Fin n),
      ContDiffOn ℝ ∞ (fun y => e (fderiv ℝ (ub U b) y (planeDir q)) j) O := fun q j =>
    ((ContinuousLinearMap.proj j).comp
      (e : x.raw.target.E →L[ℝ] (Fin n → ℝ))).contDiff.comp_contDiffOn
      ((hub.fderiv_of_isOpen hO (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const)
  have hfs : ∀ i, IsChartSobolev U1 (x.raw.k - 1) 2 (fun y => f y i) := by
    intro i
    show IsChartSobolev U1 (x.raw.k - 1) 2 (fun y => Sum.elim (fun _ => y 1)
      (fun p => e (vec y p.1) p.2) (σ.symm i))
    rcases σ.symm i with u | ⟨m, j⟩
    · exact sob_of_smooth hU1 hO hU1O
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn _
    · show IsChartSobolev U1 (x.raw.k - 1) 2 (fun y => e (vec y m) j)
      fin_cases m
      · exact sob_mono (by omega) (hOU j)
      · exact hdua 0 j
      · exact hdua 1 j
      · exact sob_of_smooth hU1 hO hU1O (hubs j) _
      · exact sob_of_smooth hU1 hO hU1O (hdubs 0 j) _
      · exact sob_of_smooth hU1 hO hU1O (hdubs 1 j) _
  set R : ℝ≥0∞ := ∑ i, chartSobolevENorm U1 (x.raw.k - 1) 2 (fun y => f y i) with hR
  have hRt : R ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => (enorm_fin hU1 (hfs i)).lt_top).ne
  obtain ⟨Cst, hCst, h⟩ := Model.Multiplier.linearMultiplier (Fintype.card ι) n n
    (x.raw.k - 1) (by omega) U1 V1 hU1 hV1 hVU W K hWo hKc hKW Φ hΦ R hRt
  refine ⟨Cst, hCst, fun v hv => ?_⟩
  have hK1 : ∀ y ∈ U1, (y 0, f y) ∈ K := fun y hy => ⟨y, subset_closure hy, rfl⟩
  have h' := h f (fun y => e (v y)) (hfc.mono hU1sub) hK1 le_rfl hv
  have heq : ∀ y, Φ (y 0, f y) (e (v y)) = e (xiVal τ C a b d (pack U a b y) (v y)) := by
    intro y
    show e (xiVal τ C a b d (wm (y 0, f y)) (e.symm (e (v y)))) = _
    rw [e.symm_apply_apply, hwf]
  simp only [heq] at h'
  exact h'

/-! ### The estimate on a window -/

/-- The window of the data. -/
def winU : Set PlaneCoord := box (-1) 2 0 3

/-- The window of the value. -/
def winV : Set PlaneCoord := box (-(1 / 2)) (3 / 2) (1 / 2) (5 / 2)

theorem isOpen_winU : IsOpen winU := isOpen_box _ _ _ _

theorem isOpen_winV : IsOpen winV := isOpen_box _ _ _ _

/-- A coefficient which vanishes at zero argument multiplies with a norm proportional to the
size of the argument. -/
theorem window_bound {N n m : ℕ} (hm : 4 ≤ m)
    (Ψ : ℝ × (Fin N → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (W : Set (ℝ × (Fin N → ℝ))) (hW : IsOpen W) (ρ : ℝ) (hρ : 0 < ρ)
    (hWρ : ∀ t h, ‖h‖ ≤ ρ → (t, h) ∈ W) (hΨ : ContDiffOn ℝ ∞ Ψ W) (h0 : ∀ t, Ψ (t, 0) = 0) :
    ∃ Cst : ℝ≥0∞, Cst ≠ ⊤ ∧ ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ (h : PlaneCoord → Fin N → ℝ) (χ : PlaneCoord → Fin n → ℝ) (lam : ℝ), 0 < lam →
      lam ≤ lam0 → ContinuousOn h winU → (∀ i, IsChartSobolev winU m 2 (fun y => h y i)) →
      (∑ i, chartSobolevENorm winU m 2 (fun y => h y i)) ≤ ENNReal.ofReal lam →
      (∀ i, IsChartSobolev winU m 2 (fun y => χ y i)) →
      (∀ j, IsChartSobolev winV m 2 (fun y => Ψ (y 0, h y) (χ y) j)) ∧
      ∑ j, chartSobolevENorm winV m 2 (fun y => Ψ (y 0, h y) (χ y) j) ≤
        Cst * ENNReal.ofReal lam * ∑ i, chartSobolevENorm winU m 2 (fun y => χ y i) := by
  set B1 : Set PlaneCoord := box (-(7 / 8)) (15 / 8) (1 / 8) (23 / 8) with hB1
  set B2 : Set PlaneCoord := box (-(3 / 4)) (7 / 4) (1 / 4) (11 / 4) with hB2
  set B3 : Set PlaneCoord := box (-(5 / 8)) (13 / 8) (3 / 8) (21 / 8) with hB3
  have hB1o : IsOpen B1 := isOpen_box _ _ _ _
  have hB2o : IsOpen B2 := isOpen_box _ _ _ _
  have hB3o : IsOpen B3 := isOpen_box _ _ _ _
  have r1 : IsChartRelCompact B1 winU :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 : IsChartRelCompact B2 B1 :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r3 : IsChartRelCompact B3 B2 :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r4 : IsChartRelCompact winV B3 :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 : B1 ⊆ winU := subset_closure.trans r1.2
  have s2 : B2 ⊆ B1 := subset_closure.trans r2.2
  have s3 : B3 ⊆ B2 := subset_closure.trans r3.2
  have hUo : IsOpen winU := isOpen_winU
  obtain ⟨Ce, hCe, hemb⟩ := Topo.embed (k := m) hUo hB1o r1 hm
  obtain ⟨Ce2, hCe2, hemb2⟩ := Topo.embed (k := m) hB2o hB3o r3 hm
  set K : Set (ℝ × (Fin N → ℝ)) := Icc (-1 : ℝ) 2 ×ˢ closedBall 0 ρ with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKW : K ⊆ W := fun p hp => hWρ p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)
  set Φ1 : ℝ × (Fin N → ℝ) → Fin (n * n) → ℝ := fun p q =>
    Ψ p (Pi.single (finProdFinEquiv.symm q).2 1) (finProdFinEquiv.symm q).1 with hΦ1
  have hΦ1s : ContDiffOn ℝ ∞ Φ1 W := by
    refine contDiffOn_pi.2 fun q => ?_
    exact (contDiff_apply ℝ ℝ _).comp_contDiffOn (hΨ.clm_apply contDiffOn_const)
  obtain ⟨C1, hC1, hcomp⟩ := Tube.Comp.sobolevComposition N (n * n) m hm B1 B2 hB1o hB2o r2
    W K hW hKc hKW Φ1 hΦ1s (ENNReal.ofReal (ρ / Ce)) ENNReal.ofReal_ne_top
  set E1 : Fin n × Fin n → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun q =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) q.2).smulRight
      (Pi.single q.1 1 : Fin n → ℝ) with hE1
  set L : (Fin (n * n) → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    ∑ q : Fin n × Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n * n) => ℝ)
      (finProdFinEquiv q)).smulRight (E1 q) with hL
  have hLapp : ∀ (F : Fin (n * n) → ℝ) (v : Fin n → ℝ) (i : Fin n),
      L F v i = ∑ j, F (finProdFinEquiv (i, j)) * v j := by
    intro F v i
    have e : L F v = ∑ q : Fin n × Fin n,
        F (finProdFinEquiv q) • (v q.2 • (Pi.single q.1 1 : Fin n → ℝ)) := by
      simp only [hL, hE1, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.smul_apply]
    rw [e, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro l _ hl
      simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hl), smul_eq_mul, mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hLΨ : ∀ p (v : Fin n → ℝ), L (Φ1 p) v = Ψ p v := by
    intro p v
    funext i
    rw [hLapp]
    have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_rhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hΦ1, Equiv.symm_apply_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  set M' : ℝ := Ce2 * (C1.toReal + 1) with hM'
  set K' : Set (ℝ × (Fin (n * n) → ℝ)) := Icc (-1 : ℝ) 2 ×ˢ closedBall 0 M' with hK'
  have hK'c : IsCompact K' := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C2, hC2, hmul⟩ := Model.Multiplier.linearMultiplier (n * n) n n m hm B3 winV hB3o
    isOpen_winV r4 univ K' isOpen_univ hK'c (subset_univ _) (fun p => L p.2)
    (L.contDiff.comp contDiff_snd).contDiffOn C1 hC1
  refine ⟨C2, hC2, ρ / Ce, div_pos hρ hCe, fun h χ lam hlam hlam0 hhc hhs hhn hχ => ?_⟩
  have h01 : ∀ y ∈ B1, y 0 ∈ Icc (-1 : ℝ) 2 := fun y hy => by
    have h := hy.1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsup : ∀ y ∈ B1, ‖h y‖ ≤ ρ := by
    intro y hy
    rw [pi_norm_le_iff_of_nonneg hρ.le]
    intro i
    have h1 : chartSobolevENorm winU m 2 (fun y => h y i) ≤ ENNReal.ofReal lam :=
      (Finset.single_le_sum (f := fun i => chartSobolevENorm winU m 2 (fun y => h y i))
        (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hhn
    have h2 := hemb (fun y => h y i) ((continuous_apply i).comp_continuousOn hhc) lam hlam.le
      h1 y hy
    rw [Real.norm_eq_abs]
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_left hlam0 hCe.le
    rwa [mul_div_cancel₀ _ hCe.ne'] at this
  have hfK : ∀ y ∈ B1, (y 0, h y) ∈ K := fun y hy =>
    ⟨h01 y hy, mem_closedBall_zero_iff.2 (hsup y hy)⟩
  have hn1 : ∑ i, chartSobolevENorm B1 m 2 (fun y => h y i) ≤ ENNReal.ofReal lam :=
    (Finset.sum_le_sum fun i _ => enorm_mono hUo hB1o s1 (hhs i)).trans hhn
  obtain ⟨hΦmem, -, hsmall⟩ := hcomp h (hhc.mono s1) hfK
    (hn1.trans (ENNReal.ofReal_le_ofReal hlam0))
  have hΦn := hsmall (fun y _ => by
      funext q
      simp only [hΦ1, h0, ContinuousLinearMap.zero_apply, Pi.zero_apply])
    (fun y hy s hs => by
      refine ⟨h01 y hy, mem_closedBall_zero_iff.2 ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hsup y hy))
  have hΦn' : ∑ q, chartSobolevENorm B2 m 2 (fun y => Φ1 (y 0, h y) q) ≤
      C1 * ENNReal.ofReal lam := hΦn.trans (mul_le_mul_left' hn1 _)
  set F : PlaneCoord → Fin (n * n) → ℝ := fun y q => lam⁻¹ * Φ1 (y 0, h y) q with hF
  have hFs : ∀ q, IsChartSobolev B2 m 2 (fun y => F y q) := fun q =>
    sob_const_mul' _ (hΦmem q)
  have hFn : ∑ q, chartSobolevENorm B2 m 2 (fun y => F y q) ≤ C1 := by
    have e : ∀ q, chartSobolevENorm B2 m 2 (fun y => F y q) =
        ENNReal.ofReal lam⁻¹ * chartSobolevENorm B2 m 2 (fun y => Φ1 (y 0, h y) q) := by
      intro q
      show chartSobolevENorm B2 m 2 (fun y => lam⁻¹ * Φ1 (y 0, h y) q) = _
      rw [enorm_const_mul' hB2o _ (hΦmem q), abs_of_pos (inv_pos.2 hlam)]
    rw [Finset.sum_congr rfl fun q _ => e q, ← Finset.mul_sum]
    refine (mul_le_mul_left' hΦn' _).trans (le_of_eq ?_)
    rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le), inv_mul_cancel₀ hlam.ne',
      ENNReal.ofReal_one, mul_one]
  have hFc : ContinuousOn F B2 := by
    have hy0 : Continuous (fun y : PlaneCoord => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have h1 : ContinuousOn (fun y => Φ1 (y 0, h y)) B1 :=
      hΦ1s.continuousOn.comp (hy0.continuousOn.prod (hhc.mono s1))
        (fun y hy => hKW (hfK y hy))
    refine continuousOn_pi.2 fun q => continuousOn_const.mul ?_
    exact ((continuous_apply q).comp_continuousOn h1).mono s2
  have hFK : ∀ y ∈ B3, (y 0, F y) ∈ K' := by
    intro y hy
    refine ⟨h01 y (s2 (s3 hy)), mem_closedBall_zero_iff.2 ?_⟩
    have hM0 : 0 ≤ M' := mul_nonneg hCe2.le (by positivity)
    rw [pi_norm_le_iff_of_nonneg hM0]
    intro q
    have h1 : chartSobolevENorm B2 m 2 (fun y => F y q) ≤ ENNReal.ofReal (C1.toReal + 1) := by
      refine ((Finset.single_le_sum (f := fun q => chartSobolevENorm B2 m 2 (fun y => F y q))
        (fun _ _ => zero_le _) (Finset.mem_univ q)).trans hFn).trans ?_
      conv_lhs => rw [← ENNReal.ofReal_toReal hC1]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [Real.norm_eq_abs]
    exact hemb2 (fun y => F y q) ((continuous_apply q).comp_continuousOn hFc) (C1.toReal + 1)
      (by positivity) h1 y hy
  have hχ3 : ∀ i, IsChartSobolev B3 m 2 (fun y => χ y i) := fun i =>
    sob_restrict hB3o hUo (s3.trans (s2.trans s1)) (hχ i)
  obtain ⟨hmem, hbound⟩ := hmul F χ (hFc.mono s3) hFK
    ((Finset.sum_le_sum fun q _ => enorm_mono hB2o hB3o s3 (hFs q)).trans hFn) hχ3
  have heq : ∀ (y : PlaneCoord) (j : Fin n),
      Ψ (y 0, h y) (χ y) j = lam * L (F y) (χ y) j := by
    intro y j
    have e : F y = lam⁻¹ • Φ1 (y 0, h y) := rfl
    rw [e, _root_.map_smul, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hLΨ,
      ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  have efun : ∀ j : Fin n, (fun y => Ψ (y 0, h y) (χ y) j) =
      fun y => lam * L (F y) (χ y) j := fun j => funext fun y => heq y j
  refine ⟨fun j => ?_, ?_⟩
  · rw [efun j]
    exact sob_const_mul' lam (hmem j)
  · have e : ∀ j, chartSobolevENorm winV m 2 (fun y => Ψ (y 0, h y) (χ y) j) =
        ENNReal.ofReal lam * chartSobolevENorm winV m 2 (fun y => L (F y) (χ y) j) := by
      intro j
      rw [efun j, enorm_const_mul' isOpen_winV lam (hmem j), abs_of_pos hlam]
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, mul_comm C2, mul_assoc]
    refine mul_le_mul_left' (hbound.trans (mul_le_mul_left' ?_ _)) _
    exact Finset.sum_le_sum fun i _ => enorm_mono hUo hB3o (s3.trans (s2.trans s1)) (hχ i)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
