import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Component
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.OrdinaryComparisonRegression

/-!
# The Banach spaces of EL04 are the Floer models

For an admissible smooth presentation of the Floer cylinder by the chart model of EL04, the
realizations of the weighted spaces of EL04 are identified with the Floer models by the unique
topological linear isomorphism preserving the corresponding representatives
(Pardon, arXiv:1309.2370v6, B.4, C.4).

The correspondence of representatives is total in both directions (`Component`, `Target`), and
a sequence of representatives whose norms decay geometrically in one description converges to
zero almost everywhere in the other one; the closed graph theorem gives the bound.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter Finset ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal Topology ContDiff Manifold Matrix

/-! ### Comparison of a realization with a complete space of representatives -/

/-- A space `V` and a realization `W` of the subspace `S` are identified by the unique
isomorphism preserving a total additive correspondence of representatives whose graph is
closed. -/
theorem compare_iso {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Carrier (PlaneCoord → F)) {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {rel : W → (PlaneCoord → F) → Prop}
    (r : IsClassRealization W rel (S.sub : Set (PlaneCoord → F)) S.nrm)
    (Rel : V → (PlaneCoord → F) → Prop)
    (hdom : ∀ x, ∃ t, Rel x t) (hmem : ∀ x t, Rel x t → t ∈ S.sub)
    (hsurj : ∀ t ∈ S.sub, ∃ x, Rel x t)
    (hadd : ∀ x y s t, Rel x s → Rel y t → Rel (x + y) (s + t))
    (hsmul : ∀ (c : ℝ) x t, Rel x t → Rel (c • x) (c • t))
    (hinj : ∀ x t, Rel x t → (∀ᵐ y : PlaneCoord, t y = 0) → x = 0)
    (hlim : ∀ (u : ℕ → V) (t : ℕ → PlaneCoord → F), (∀ n, ‖u n‖ ≤ (1 / 2 : ℝ) ^ n) →
      (∀ n, Rel (u n) (t n)) → ∀ᵐ y : PlaneCoord, Tendsto (fun n => t n y) atTop (𝓝 0))
    (Slim : ∀ t : ℕ → PlaneCoord → F, (∀ n, t n ∈ S.sub) →
      (∀ n, S.nrm (t n) ≤ (1 / 2 : ℝ) ^ n) →
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => t n y) atTop (𝓝 0))
    (Szero : ∀ t ∈ S.sub, (∀ᵐ y : PlaneCoord, t y = 0) → S.nrm t = 0) :
    ∃! e : V ≃L[ℝ] W, ∀ x t, Rel x t → rel (e x) t := by
  haveI := Carrier.completeSpace r
  have rel_sub : ∀ {u v : W} {s t}, rel u s → rel v t → rel (u - v) (s - t) := by
    intro u v s t hu hv
    have h := r.rel_add _ _ _ _ hu (r.rel_smul (-1) v t hv)
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have Rsub : ∀ {x y : V} {s t}, Rel x s → Rel y t → Rel (x - y) (s - t) := by
    intro x y s t hs ht
    have h := hadd _ _ _ _ hs (hsmul (-1) y t ht)
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have hae : ∀ t ∈ S.sub, S.nrm t = 0 → ∀ᵐ y : PlaneCoord, t y = 0 := by
    intro t ht h0
    have h := Slim (fun _ => t) (fun _ => ht) fun n => by rw [h0]; positivity
    filter_upwards [h] with y hy
    exact tendsto_nhds_unique tendsto_const_nhds hy
  choose T hT using hdom
  have hv : ∀ x, ∃ v, rel v (T x) := fun x => r.surj _ (hmem _ _ (hT x))
  choose φ hφ using hv
  have key : ∀ x t, Rel x t → rel (φ x) t := by
    intro x t h
    have h0 : Rel 0 (t - T x) := by
      have := Rsub h (hT x)
      rwa [sub_self] at this
    have hz : ∀ᵐ y : PlaneCoord, (t - T x) y = 0 := by
      have := hlim (fun _ => 0) (fun _ => t - T x)
        (fun n => by rw [norm_zero]; positivity) (fun _ => h0)
      filter_upwards [this] with y hy
      exact tendsto_nhds_unique tendsto_const_nhds hy
    have hn := Szero _ (hmem _ _ h0) hz
    obtain ⟨v, hv⟩ := r.surj t (hmem _ _ h)
    have h1 := rel_sub hv (hφ x)
    have h2 : ‖v - φ x‖ = 0 := by rw [r.norm_rep _ _ h1, hn]
    rw [norm_eq_zero, sub_eq_zero] at h2
    rwa [← h2]
  let L : V →ₗ[ℝ] W :=
    { toFun := φ
      map_add' := fun x y => r.unique _ _ (T x + T y) (key _ _ (hadd _ _ _ _ (hT x) (hT y)))
        (r.rel_add _ _ _ _ (hφ x) (hφ y))
      map_smul' := fun c x => r.unique _ _ (c • T x) (key _ _ (hsmul c _ _ (hT x)))
        (r.rel_smul c _ _ (hφ x)) }
  have hinjL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := hφ x
    change φ x = 0 at hx
    rw [hx] at h
    have hn : S.nrm (T x) = 0 := by rw [← r.norm_rep _ _ h, norm_zero]
    exact hinj x (T x) (hT x) (hae _ (hmem _ _ (hT x)) hn)
  have hsurjL : Function.Surjective L := by
    intro v
    obtain ⟨t, ht⟩ := r.exists_rep v
    obtain ⟨x, hx⟩ := hsurj t (r.rep_mem _ _ ht)
    exact ⟨x, r.unique _ _ t (key x t hx) ht⟩
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u x v hu hv => ?_
    have ha : Tendsto (fun n => u n - x) atTop (𝓝 0) := by
      simpa using hu.sub_const x
    set z : W := v - L x with hz
    have hLa : Tendsto (fun n => L (u n - x)) atTop (𝓝 z) := by
      simp only [_root_.map_sub]
      exact hv.sub_const (L x)
    have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
        ‖u k - x‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - x) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 ha).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hLa).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      exact h1.and h2
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose t ht using fun n => (⟨T (u (ψ n) - x), hT _⟩ : ∃ t, Rel (u (ψ n) - x) t)
    obtain ⟨c, hc⟩ := r.exists_rep z
    have hcS := r.rep_mem _ _ hc
    have h1 := hlim (fun n => u (ψ n) - x) t (fun n => (hψ n).1) ht
    have h2 := Slim (fun n => t n - c) (fun n => S.sub.sub_mem (hmem _ _ (ht n)) hcS)
      fun n => by
        rw [← r.norm_rep _ _ (rel_sub (key _ _ (ht n)) hc)]
        exact (hψ n).2
    have hc0 : ∀ᵐ y : PlaneCoord, c y = 0 := by
      filter_upwards [h1, h2] with y ha hb
      have h := ha.sub hb
      simp only [Pi.sub_apply, sub_sub_cancel, sub_zero] at h
      exact tendsto_nhds_unique tendsto_const_nhds h
    have hn := Szero c hcS hc0
    have h0 : z = 0 := by rw [← norm_eq_zero, r.norm_rep _ _ hc, hn]
    exact sub_eq_zero.1 h0
  refine ⟨(LinearEquiv.ofBijective L ⟨hinjL, hsurjL⟩).toContinuousLinearEquivOfContinuous hcont,
    key, fun e' he' => ?_⟩
  refine ContinuousLinearEquiv.ext (funext fun x => ?_)
  exact r.unique _ _ (T x) (he' _ _ (hT x)) (hφ x)

/-! ### Geometric decay of norms forces almost everywhere convergence -/

theorem ae_tendsto_of_lintegral {μ : Measure PlaneCoord} (f : ℕ → PlaneCoord → ℝ)
    (hm : ∀ n, AEMeasurable (f n) μ)
    (h : ∀ n, ∫⁻ y, (‖f n y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) :
    ∀ᵐ y ∂μ, Tendsto (fun n => f n y) atTop (𝓝 0) := by
  have hmf : ∀ n, AEMeasurable (fun y => (‖f n y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) μ := fun n =>
    (hm n).nnnorm.coe_nnreal_ennreal.pow_const _
  have hs : ∫⁻ y, ∑' n, (‖f n y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hmf]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top' (AEMeasurable.ennreal_tsum hmf) hs
  filter_upwards [hfin] with y hy
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have h1 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h0
  have e : ((fun a : ℝ≥0∞ => a ^ (1 / 2 : ℝ)) ∘ fun n => (‖f n y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) =
      fun n => (‖f n y‖₊ : ℝ≥0∞) := by
    funext n
    show ((‖f n y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = _
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [e, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  rw [← ENNReal.coe_zero, ENNReal.tendsto_coe] at h1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := NNReal.tendsto_coe.2 h1
  simpa only [coe_nnnorm, NNReal.coe_zero] using h2

theorem sq_bound {P : ℝ≥0∞} (hP : P ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    (h : (P ^ (1 / 2 : ℝ)).toReal ≤ c) : P ≤ ENNReal.ofReal (c ^ 2) := by
  have h0 : P ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hP
  have h1 : P ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal c := (ENNReal.le_ofReal_iff_toReal_le h0 hc).2 h
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
  have e : (P ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = P := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [e, ENNReal.rpow_two, ← ENNReal.ofReal_pow hc] at h2
  exact h2

theorem chart_l2 {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) {c : ℝ} (hc : 0 ≤ c) (h : chartSobolevNorm U k 2 f ≤ c) :
    AEMeasurable f (volume.restrict U) ∧
      ∫⁻ y in U, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (c ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hword : ∀ G : ℕ × ℕ → PlaneCoord → ℝ, HasChartWeakJet U k 2 f G →
      f =ᵐ[volume.restrict U] G (0, 0) := fun G hG => (hG _ h00).1
  obtain ⟨G, hG⟩ := hf
  refine ⟨((hG _ h00).2.aestronglyMeasurable.aemeasurable).congr (hword G hG).symm, ?_⟩
  have hfin : chartSobolevNormPow U k 2 f ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iInf₂_le G hG)
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    have hL := (hG ab hab).2
    have := lintegral_rpow_nnnorm_lt_top_of_eLpNorm_lt_top (μ := volume.restrict U)
      (f := G ab) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hL.eLpNorm_lt_top
    exact this
  have hP : chartSobolevNormPow U k 2 f ≤ ENNReal.ofReal (c ^ 2) := by
    refine sq_bound hfin hc ?_
    have e : chartSobolevNorm U k 2 f =
        (chartSobolevNormPow U k 2 f ^ (1 / 2 : ℝ)).toReal := by
      unfold chartSobolevNorm chartSobolevENorm
      rw [h2]
    rwa [← e]
  refine le_trans (le_iInf₂ fun G' hG' => ?_) hP
  have e : ∫⁻ y in U, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
      ∫⁻ y in U, (‖G' (0, 0) y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
    rw [h2]
    refine lintegral_congr_ae ?_
    filter_upwards [hword G' hG'] with y hy
    rw [hy]
  rw [e]
  exact single_le_sum (f := fun ab => ∫⁻ y in U, (‖G' ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
    (fun _ _ => zero_le _) h00

theorem end_l2 {r : CylinderRegion} (hper : volume.restrict r.period ≤ volume.restrict r.strip)
    {k : ℕ} (hk : 1 ≤ k) {f : PlaneCoord → ℝ} (hf : IsEndSobolev r k f) {c : ℝ} (hc : 0 ≤ c)
    (h : endSobolevNorm r k f ≤ c) :
    AEMeasurable f (volume.restrict r.period) ∧
      ∫⁻ y in r.period, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (c ^ 2) := by
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp [chartMultiIndices]
    omega
  have hword : ∀ G : ℕ × ℕ → PlaneCoord → ℝ, HasEndWeakJet r k f G →
      f =ᵐ[volume.restrict r.period] G (0, 0) := fun G hG => ae_mono hper (hG _ h00).1
  obtain ⟨G, hG⟩ := hf.2
  have hmeas : AEMeasurable f (volume.restrict r.strip) := by
    obtain ⟨g, hfg, hg⟩ := (hG _ h10).1
    have hfg' : f =ᵐ[volume.restrict r.strip] g := hfg
    exact (hg.1.aestronglyMeasurable.aemeasurable).congr hfg'.symm
  refine ⟨hmeas.mono_measure hper, ?_⟩
  set P : ℝ≥0∞ := ⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
    endJetNormPow r k G with hPdef
  have hfin : P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iInf₂_le G hG)
    unfold endJetNormPow
    exact (ENNReal.sum_lt_top.2 fun ab hab => (hG ab hab).2).ne
  have hP : P ≤ ENNReal.ofReal (c ^ 2) := sq_bound hfin hc h
  refine le_trans (le_iInf₂ fun G' hG' => ?_) hP
  have e : ∫⁻ y in r.period, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
      ∫⁻ y in r.period, (‖G' (0, 0) y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hword G' hG'] with y hy
    rw [hy]
  rw [e]
  exact single_le_sum (f := fun ab => ∫⁻ y in r.period, (‖G' ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
    (fun _ _ => zero_le _) h00

theorem endSobolevNorm_zero_of_ae {r : CylinderRegion} {k : ℕ} {f : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict r.strip] 0) : endSobolevNorm r k f = 0 := by
  have hjet : HasEndWeakJet r k f (fun _ _ => 0) := by
    intro ab _
    refine ⟨chartWeakDerivWord_zero r.strip (chartDirectionWord ab) h, ?_⟩
    simp
  have hle : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
      endJetNormPow r k G) ≤ endJetNormPow r k (fun _ _ => 0) := iInf₂_le _ hjet
  have h0 : endJetNormPow r k (fun _ _ => 0) = 0 := by
    simp [endJetNormPow]
  rw [h0] at hle
  have htop : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
      endJetNormPow r k G) = 0 := le_antisymm hle (zero_le _)
  unfold endSobolevNorm
  rw [htop, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.zero_toReal]

/-! ### Correspondences between representatives -/

section Parts

variable {X : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : CylindricalEllipticData ι} {dict : FloerEL04Dictionary X D} {k : ℕ} {δb δm : ℝ}

theorem puncturedCore_sub (a : D.A) : D.puncturedCore a ⊆ D.puncturedTarget a :=
  fun _ hy => ⟨subset_closure.trans (D.S.relCompact_core a).2 hy.1, hy.2⟩

/-- Frame expressions whose norms decay geometrically come from sections tending to zero. -/
theorem graph_lim (hA : D.Admissible k δb δm) {m : ℕ} (hm : 1 ≤ m)
    (P : D.A → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E))
    (Fr : Bool → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E))
    (w : Bool → PlaneCoord → ℝ)
    (σ : ℕ → SectionFamily D.A ι) (ρ : ℕ → Bool → PlaneCoord → ι → ℝ)
    (ξ : ℕ → FloerAlong X) (hξp : ∀ n, IsPeriodicAE (ξ n))
    (hσ : ∀ n a i, IsChartSobolev (D.puncturedCore a) m 2 (fun z => σ n a z i))
    (hσn : ∀ n a i, chartSobolevNorm (D.puncturedCore a) m 2 (fun z => σ n a z i) ≤
      (1 / 2 : ℝ) ^ n)
    (hρ : ∀ n b i, IsEndSobolev (reg dict b) m (fun y => ρ n b y i))
    (hρn : ∀ n b i, endSobolevNorm (reg dict b) m (fun y => ρ n b y i) ≤ (1 / 2 : ℝ) ^ n)
    (hcore : ∀ n a, ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
      ξ n (dict.lift a z) = P a z (σ n a z))
    (hend : ∀ n b, ∀ᵐ y ∂(volume.restrict (reg dict b).strip),
      ξ n y = Fr b y (w b y • ρ n b y)) :
    ∀ᵐ y : PlaneCoord, Tendsto (fun n => ξ n y) atTop (𝓝 0) := by
  have hq : ∀ n : ℕ, ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hσt : ∀ a, ∀ i, ∀ᵐ z ∂(volume.restrict (D.puncturedCore a)),
      Tendsto (fun n => σ n a z i) atTop (𝓝 0) := by
    intro a i
    have h := fun n => chart_l2 (hσ n a i) (by positivity) (hσn n a i)
    exact ae_tendsto_of_lintegral _ (fun n => (h n).1) fun n => (h n).2.trans_eq (by rw [hq])
  have hρt : ∀ b i, ∀ᵐ y ∂(volume.restrict (reg dict b).strip),
      Tendsto (fun n => ρ n b y i) atTop (𝓝 0) := by
    intro b i
    have h := fun n => end_l2 (period_le_strip dict b) hm (hρ n b i) (by positivity) (hρn n b i)
    have hp : ∀ᵐ y ∂(volume.restrict (reg dict b).period),
        Tendsto (fun n => ρ n b y i) atTop (𝓝 0) :=
      ae_tendsto_of_lintegral _ (fun n => (h n).1) fun n => (h n).2.trans_eq (by rw [hq])
    have h1 := ae_shiftAll (ae_imp_of_ae_restrict hp)
    have h2 : ∀ᵐ y ∂(volume.restrict (reg dict b).strip), ∀ n, ρ n b (fund y) i = ρ n b y i :=
      ae_all_iff.2 fun n => ae_fund_eq dict b (f := fun y => ρ n b y i) (hρ n b i).1
    filter_upwards [ae_restrict_of_ae h1, h2,
      ae_restrict_mem (isOpen_reg_strip dict b).measurableSet] with y hy1 hy2 hys
    have hf : fund y ∈ (reg dict b).period := by
      rw [period_eq]
      have h0 : fund y 0 = Int.fract (y 0) := by
        rw [fund, shift_apply_zero, Int.cast_neg, ← sub_eq_add_neg]
        rfl
      have hd : (reg dict b).distance (fund y) = (reg dict b).distance y := distance_shift _ _ _
      refine ⟨by rw [h0]; exact Int.fract_nonneg _, by rw [h0]; exact Int.fract_lt_one _, ?_⟩
      rw [hd]
      exact ((mem_strip_iff_distance dict b y).1 hys).le
    exact (hy1 _ hf).congr fun n => hy2 n
  have hstrip : ∀ b, ∀ᵐ y ∂(volume.restrict (reg dict b).strip),
      Tendsto (fun n => ξ n y) atTop (𝓝 0) := by
    intro b
    filter_upwards [ae_all_iff.2 (hρt b), ae_all_iff.2 fun n => hend n b] with y h1 h2
    have h3 : Tendsto (fun n => ρ n b y) atTop (𝓝 0) := tendsto_pi_nhds.2 h1
    have h4 := ((Fr b y).continuous.tendsto _).comp (h3.const_smul (w b y))
    rw [smul_zero, map_zero] at h4
    exact h4.congr fun n => (h2 n).symm
  have hcl : ∀ a, ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
      z ∈ D.puncturedCore a → Tendsto (fun n => ξ n (dict.lift a z)) atTop (𝓝 0) := by
    intro a
    have h1 := ae_imp_of_ae_restrict (ae_all_iff.2 (hσt a))
    filter_upwards [ae_restrict_of_ae h1, ae_all_iff.2 fun n => hcore n a] with z hz h2 hzc
    have h3 : Tendsto (fun n => σ n a z) atTop (𝓝 0) := tendsto_pi_nhds.2 (hz hzc)
    have h4 := ((P a z).continuous.tendsto _).comp h3
    rw [map_zero] at h4
    exact h4.congr fun n => (h2 n).symm
  have himg := ae_all_iff.2 fun a => ae_lift_image (hA.isOpen_puncturedTarget a)
    (dict.smooth_lift a) (dict.lift_diffeo a) (hcl a)
  have hstr := ae_all_iff.2 fun b => ae_shiftAll (ae_imp_of_ae_restrict (hstrip b))
  have hper := ae_all_iff.2 fun n => ae_periodic_shift (hξp n)
  filter_upwards [himg, hstr, hper] with y h1 h2 h3
  obtain ⟨j, hj⟩ := dict.cover y
  have hshift : y + (j : ℝ) • planeDir 0 = shift j y := rfl
  have key : Tendsto (fun n => ξ n (shift j y)) atTop (𝓝 0) := by
    rcases hj with ⟨a, z, hz, hzl⟩ | ⟨b, hb⟩
    · rw [hshift] at hzl
      have hy : y = shift (-j) (dict.lift a z) := by rw [hzl, shift_neg_shift]
      have h := h1 a z (puncturedCore_sub a hz) (-j) hy hz
      rwa [hzl] at h
    · rw [hshift] at hb
      exact h2 b j hb
  exact key.congr fun n => h3 n j

/-- Frame expressions of a section vanishing almost everywhere have zero norms. -/
theorem zero_parts (hA : D.Admissible k δb δm) {m : ℕ}
    (P : D.A → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E))
    (Fr : Bool → PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E))
    (w : Bool → PlaneCoord → ℝ) (hw : ∀ b y, w b y ≠ 0)
    (σ : SectionFamily D.A ι) (ρ : Bool → PlaneCoord → ι → ℝ)
    (ξ : FloerAlong X) (hξ : ∀ᵐ y : PlaneCoord, ξ y = 0)
    (hcore : ∀ a, ∀ᵐ z ∂(volume.restrict (D.puncturedTarget a)),
      σ a z = (P a z).symm (ξ (dict.lift a z)))
    (hend : ∀ b, ∀ᵐ y ∂(volume.restrict (reg dict b).strip),
      w b y • ρ b y = (Fr b y).symm (ξ y)) :
    (∀ a i, chartSobolevNorm (D.puncturedCore a) m 2 (fun z => σ a z i) = 0) ∧
      ∀ b i, endSobolevNorm (reg dict b) m (fun y => ρ b y i) = 0 := by
  refine ⟨fun a i => ?_, fun b i => ?_⟩
  · refine chartSobolevNorm_eq_zero_of_ae_zero _ _ _ (by norm_num) (by norm_num) ?_
    refine ae_restrict_of_ae_restrict_of_subset (puncturedCore_sub a) ?_
    have h0 := ae_comp_lift (hA.isOpen_puncturedTarget a) (dict.smooth_lift a)
      (dict.lift_diffeo a) hξ
    filter_upwards [h0, hcore a] with z h1 h2
    have h3 : ξ (dict.lift a z) = 0 := by
      have := h1 0
      rwa [shift_zero_int] at this
    show σ a z i = 0
    rw [h2, h3, map_zero]
    rfl
  · refine endSobolevNorm_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hξ, hend b] with y h1 h2
    rw [h1, map_zero] at h2
    have h3 := (smul_eq_zero.1 h2).resolve_left (hw b y)
    show ρ b y i = 0
    rw [h3]
    rfl

end Parts

/-! ### The two identifications -/

section Bridge

variable {x : FloerOperatorDatum} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : CylindricalEllipticData ι} {dict : FloerEL04Dictionary x.raw D} {δb : ℝ}

theorem main_end (b : D.E) (dict : FloerEL04Dictionary x.raw D) :
    (D.endData b).spectral.isMain := by
  obtain ⟨c, rfl⟩ := dict.endIdx.surjective b
  exact dict.main_ends c

theorem weight_end (dict : FloerEL04Dictionary x.raw D) (δb δ : ℝ) (e : D.E) :
    D.endWeight δb δ e = δ := by
  have h := main_end e dict
  unfold CylindricalEllipticData.endWeight
  revert h
  cases (D.endData e).spectral with
  | bubble _ _ => exact fun h => h.elim
  | main _ => exact fun _ => rfl

theorem src_parts {k : ℕ} (s : SrcTuple D) :
    (∀ a i, chartSobolevNorm (D.puncturedCore a) k 2 (fun z => s.1 a z i) ≤ srcNorm D k s) ∧
      ∀ e i, endSobolevNorm (D.endData e).region k (fun y => s.2.2 e y i) ≤ srcNorm D k s := by
  have h1 : ∀ a, 0 ≤ chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a) := fun a =>
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h2 : ∀ e, 0 ≤ endSobolevNormVec (D.endData e).region k (s.2.2 e) := fun e =>
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h3 : ∀ e, 0 ≤ (∑ i, |s.2.1 e i|) := fun e => sum_nonneg fun _ _ => abs_nonneg _
  have hA : 0 ≤ D.puncturedSobolevNorm k 2 s.1 := sum_nonneg fun a _ => h1 a
  have hB : 0 ≤ ∑ e, ((∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e)) :=
    sum_nonneg fun e _ => add_nonneg (h3 e) (h2 e)
  refine ⟨fun a i => ?_, fun e i => ?_⟩
  · have ha : chartSobolevNorm (D.puncturedCore a) k 2 (fun z => s.1 a z i) ≤
        chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a) :=
      single_le_sum (f := fun i => chartSobolevNorm (D.puncturedCore a) k 2 (fun z => s.1 a z i))
        (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i)
    have hb : chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a) ≤
        D.puncturedSobolevNorm k 2 s.1 :=
      single_le_sum (f := fun a => chartSobolevNormVec (D.puncturedCore a) k 2 (s.1 a))
        (fun a _ => h1 a) (mem_univ a)
    exact (ha.trans hb).trans (le_add_of_nonneg_right hB)
  · have ha : endSobolevNorm (D.endData e).region k (fun y => s.2.2 e y i) ≤
        endSobolevNormVec (D.endData e).region k (s.2.2 e) :=
      single_le_sum (f := fun i => endSobolevNorm (D.endData e).region k (fun y => s.2.2 e y i))
        (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i)
    have hb : (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) ≤
        ∑ e, ((∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e)) :=
      single_le_sum (f := fun e => (∑ i, |s.2.1 e i|) +
        endSobolevNormVec (D.endData e).region k (s.2.2 e))
        (fun e _ => add_nonneg (h3 e) (h2 e)) (mem_univ e)
    exact (ha.trans ((le_add_of_nonneg_left (h3 e)).trans hb)).trans (le_add_of_nonneg_left hA)

theorem tgt_parts {k : ℕ} {δm : ℝ} (η : TgtTuple D) :
    (∀ a i, chartSobolevNorm (D.puncturedCore a) (k - 1) 2 (fun z => η.1 a z i) ≤
        tgtNorm D k δb δm η) ∧
      ∀ e i, endSobolevNorm (D.endData e).region (k - 1)
        (fun y => tgtWeighted D δb δm η e y i) ≤ tgtNorm D k δb δm η := by
  have h1 : ∀ a, 0 ≤ chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 (η.1 a) := fun a =>
    sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h2 : ∀ e, 0 ≤ endSobolevNormVec (D.endData e).region (k - 1)
      (tgtWeighted D δb δm η e) := fun e => sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hA : 0 ≤ D.puncturedSobolevNorm (k - 1) 2 η.1 := sum_nonneg fun a _ => h1 a
  have hB : 0 ≤ ∑ e, endSobolevNormVec (D.endData e).region (k - 1)
      (tgtWeighted D δb δm η e) := sum_nonneg fun e _ => h2 e
  refine ⟨fun a i => ?_, fun e i => ?_⟩
  · have ha : chartSobolevNorm (D.puncturedCore a) (k - 1) 2 (fun z => η.1 a z i) ≤
        chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 (η.1 a) :=
      single_le_sum
        (f := fun i => chartSobolevNorm (D.puncturedCore a) (k - 1) 2 (fun z => η.1 a z i))
        (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i)
    have hb : chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 (η.1 a) ≤
        D.puncturedSobolevNorm (k - 1) 2 η.1 :=
      single_le_sum (f := fun a => chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 (η.1 a))
        (fun a _ => h1 a) (mem_univ a)
    exact (ha.trans hb).trans (le_add_of_nonneg_right hB)
  · have ha : endSobolevNorm (D.endData e).region (k - 1)
        (fun y => tgtWeighted D δb δm η e y i) ≤
        endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) :=
      single_le_sum (f := fun i => endSobolevNorm (D.endData e).region (k - 1)
        (fun y => tgtWeighted D δb δm η e y i))
        (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i)
    have hb : endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) ≤
        ∑ e, endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm η e) :=
      single_le_sum (f := fun e => endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D δb δm η e)) (fun e _ => h2 e) (mem_univ e)
    exact (ha.trans hb).trans (le_add_of_nonneg_left hA)

/-- The norm choice with the tubes of the presentation. -/
theorem exists_choice (dict : FloerEL04Dictionary x.raw D) :
    ∃ c : FloerNormChoice x.raw, c.tube = dict.tube ∧ (∀ b, sig dict b + 1 ≤ c.cut) ∧
      (∀ s, c.cut ≤ s → x.raw.path.J s = x.raw.path.plus) ∧
      (∀ s, s ≤ -c.cut → x.raw.path.J s = x.raw.path.minus) := by
  obtain ⟨N, hN0, hN1, hJp, hJm⟩ := exists_cut dict
  obtain ⟨m, patch, hcov⟩ := exists_cover x.raw N
  exact ⟨⟨N, hN0, dict.tube, fun b => inTube_cut dict (fun b => by linarith [hN1 b]) b, m,
    patch, hcov⟩, rfl, hN1, hJp, hJm⟩

theorem source_bridge (hA : D.Admissible x.raw.k δb x.raw.δ) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (relS : V → SrcTuple D → Prop)
    (hr : IsClassRealization V relS (srcSections D x.raw.k δb x.raw.δ) (srcNorm D x.raw.k))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (dict : FloerEL04Dictionary x.raw D)
    (ms : FloerSourceModel x W) :
    ∃! e : V ≃L[ℝ] W, ∀ w s ξ, relS w s → dict.SrcCorr δb x.raw.δ ξ s →
      ξ ∈ ms.choice.sourceCarrier → ms.rel (e w) ξ := by
  set δ : ℝ := x.raw.δ with hδ
  have h4 := four_le_order x
  have hk1 : 1 ≤ x.raw.k := le_trans (by norm_num) h4
  set S := sourceSpace ms.choice with hS
  have r' : IsClassRealization W ms.rel (S.sub : Set (FloerAlong x.raw)) S.nrm :=
    ms.isRealization
  set fr : BridgeFrames dict :=
    { T := D.src
      smoothT := hA.smoothSrc
      P := dict.srcFrame
      smoothP := dict.smooth_srcFrame
      Fr := fun b => (dict.endSrc b).frame
      smoothFr := dict.smooth_endSrcFrame
      periodicFr := fun b => (dict.endSrc b).periodic_frame
      M := fun b => (endD dict b).srcFrame
      M_eq := fun _ => Or.inl rfl
      collar := fun b y hy v => dict.collar_src b y hy v
      compat := fun w => dict.src_compat (fun _ => w) (Eventually.of_forall fun _ => rfl) }
    with hfr
  obtain ⟨c, hct, hN1, hJp, hJm⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hE : ∀ s ∈ srcSections D x.raw.k δb δ, ∀ e y, srcEndExpr D δb δ s e y =
      Real.exp (-(δ * (D.endData e).region.distance y)) • s.2.2 e y := by
    intro s hs e y
    unfold srcEndExpr
    rw [hs.2.1 e (main_end e dict), weight_end dict, zero_add, neg_mul]
  set Rel : V → FloerAlong x.raw → Prop := fun v ξ =>
    (∃ s, relS v s ∧ dict.SrcCorr δb δ ξ s) ∧ ξ ∈ S.sub with hRel
  have main : ∃! e : V ≃L[ℝ] W, ∀ v ξ, Rel v ξ → ms.rel (e v) ξ := by
    refine compare_iso S r' Rel ?_ (fun _ _ h => h.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v
      obtain ⟨s, hv⟩ := hr.exists_rep v
      have hs := hr.rep_mem _ _ hv
      have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
          s.1 (endD dict b).chartIdx ((endD dict b).change y) =
            (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) •
              s.2.2 (dict.endIdx b) y) := by
        intro b
        filter_upwards [hs.2.2.2 (dict.endIdx b)] with y hy
        rw [hE s hs] at hy
        exact hy
      obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA hk1 (δ := δ) (N := c.cut)
        hN dict.endSrc (fun _ _ => rfl) s.1 hs.1.1 hs.1.2
        (fun b => s.2.2 (dict.endIdx b)) (fun b i => hs.2.2.1 (dict.endIdx b) i) hcol
      have hmemc : ξ ∈ alongSet x c x.raw.k := by
        refine ⟨Eventually.of_forall fun y => hξp y, hξl, fun b => ?_⟩
        rw [hct]
        exact hξt b
      refine ⟨ξ, ⟨s, hv, fun a => ?_, fun b => ?_⟩,
        alongSet_change c ms.choice _ h4 le_rfl hmemc⟩
      · filter_upwards [hcore a] with z hz
        show s.1 a z = (dict.srcFrame a z).symm (ξ (dict.lift a z))
        rw [hz]
        exact ((dict.srcFrame a z).symm_apply_apply _).symm
      · filter_upwards [hend b] with y hy
        rw [hE s hs]
        show _ = ((dict.endSrc b).frame y).symm (ξ y)
        rw [hy]
        exact (((dict.endSrc b).frame y).symm_apply_apply _).symm
    · intro ξ hξ
      have hξc : ξ ∈ alongSet x c x.raw.k := alongSet_change ms.choice c _ h4 le_rfl hξ
      set t : FloerAlong x.raw := fun y => ξ (fund y) with ht
      have hper : ∀ᵐ y : PlaneCoord, t y = ξ y := by
        filter_upwards [ae_periodic_shift hξc.1] with y hy
        exact hy _
      have htp : Function.Periodic t (planeDir 0) := fun y => by
        show ξ (fund (y + planeDir 0)) = ξ (fund y)
        rw [fund_add_period]
      have htm := (alongSet_congr hξc hper).1
      have htt : ∀ b, IsFloerTail x.raw.k δ c.cut (x.raw.tubeExpr b (dict.tube b) t) := by
        intro b
        have h := htm.2.2 b
        rwa [hct] at h
      obtain ⟨hcomp, hsob, hrho, hcoll⟩ := tuple_of_section fr hA (δ := δ) (N := c.cut) hN
        dict.endSrc (fun _ _ => rfl) t htp htm.2.1 htt
      set s : SrcTuple D := (coreCoeff fr t, 0, fun e y =>
        Real.exp (δ * (D.endData e).region.distance y) •
          endCoeff fr t (dict.endIdx.symm e) y) with hsdef
      have hse : ∀ b y, s.2.2 (dict.endIdx b) y =
          Real.exp (δ * (reg dict b).distance y) • endCoeff fr t b y := by
        intro b y
        show Real.exp (δ * (D.endData (dict.endIdx b)).region.distance y) •
          endCoeff fr t (dict.endIdx.symm (dict.endIdx b)) y = _
        rw [Equiv.symm_apply_apply]
        rfl
      have hsE : ∀ b y, srcEndExpr D δb δ s (dict.endIdx b) y = endCoeff fr t b y := by
        intro b y
        unfold srcEndExpr
        have h0 : s.2.1 (dict.endIdx b) = 0 := rfl
        rw [h0, zero_add, weight_end dict, hse, smul_smul, neg_mul, Real.exp_neg]
        rw [show (reg dict b).distance y = (D.endData (dict.endIdx b)).region.distance y from rfl,
          inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul]
      have hs : s ∈ srcSections D x.raw.k δb δ := by
        refine ⟨⟨hcomp, fun a i => hsob a i⟩, fun _ _ => rfl, fun e i => ?_, fun e => ?_⟩
        · obtain ⟨b, rfl⟩ := dict.endIdx.surjective e
          have e1 : (fun y => s.2.2 (dict.endIdx b) y i) =
              fun y => Real.exp (δ * (reg dict b).distance y) * endCoeff fr t b y i := by
            funext y
            rw [hse]
            rfl
          rw [e1]
          exact hrho b i
        · obtain ⟨b, rfl⟩ := dict.endIdx.surjective e
          refine (ae_restrict_iff' ?_).2 (Eventually.of_forall fun y hy => ?_)
          · exact (endD dict b).isOpen_collar.measurableSet
          · show coreCoeff fr t (endD dict b).chartIdx ((endD dict b).change y) =
              ((endD dict b).srcFrame y).mulVec (srcEndExpr D δb δ s (dict.endIdx b) y)
            rw [hsE]
            exact hcoll b y hy
      obtain ⟨v, hv⟩ := hr.surj s hs
      refine ⟨v, ⟨s, hv, fun a => ?_, fun b => ?_⟩, hξ⟩
      · have h0 := ae_comp_lift (hA.isOpen_puncturedTarget a) (dict.smooth_lift a)
          (dict.lift_diffeo a) hper
        filter_upwards [h0] with z hz
        have h1 := hz 0
        rw [shift_zero_int] at h1
        show (dict.srcFrame a z).symm (t (dict.lift a z)) =
          (dict.srcFrame a z).symm (ξ (dict.lift a z))
        rw [h1]
      · filter_upwards [ae_restrict_of_ae hper] with y hy
        rw [hsE]
        show ((dict.endSrc b).frame y).symm (t y) = ((dict.endSrc b).frame y).symm (ξ y)
        rw [hy]
    · rintro u v ξ ζ ⟨⟨s, hs, h1, h2⟩, hξ⟩ ⟨⟨s', hs', h1', h2'⟩, hζ⟩
      refine ⟨⟨s + s', hr.rel_add _ _ _ _ hs hs', fun a => ?_, fun b => ?_⟩, S.sub.add_mem hξ hζ⟩
      · filter_upwards [h1 a, h1' a] with z hz hz'
        show s.1 a z + s'.1 a z =
          (dict.srcFrame a z).symm (ξ (dict.lift a z) + ζ (dict.lift a z))
        rw [hz, hz', map_add]
      · filter_upwards [h2 b, h2' b] with y hy hy'
        have e1 : srcEndExpr D δb δ (s + s') (dict.endIdx b) y =
            srcEndExpr D δb δ s (dict.endIdx b) y + srcEndExpr D δb δ s' (dict.endIdx b) y := by
          show (s.2.1 _ + s'.2.1 _) + Real.exp _ • (s.2.2 _ y + s'.2.2 _ y) =
            (s.2.1 _ + Real.exp _ • s.2.2 _ y) + (s'.2.1 _ + Real.exp _ • s'.2.2 _ y)
          rw [smul_add]
          abel
        rw [e1, hy, hy']
        show _ = ((dict.endSrc b).frame y).symm (ξ y + ζ y)
        rw [map_add]
        rfl
    · rintro r v ξ ⟨⟨s, hs, h1, h2⟩, hξ⟩
      refine ⟨⟨r • s, hr.rel_smul r _ _ hs, fun a => ?_, fun b => ?_⟩, S.sub.smul_mem r hξ⟩
      · filter_upwards [h1 a] with z hz
        show r • s.1 a z = (dict.srcFrame a z).symm (r • ξ (dict.lift a z))
        rw [hz, _root_.map_smul]
      · filter_upwards [h2 b] with y hy
        have e1 : srcEndExpr D δb δ (r • s) (dict.endIdx b) y =
            r • srcEndExpr D δb δ s (dict.endIdx b) y := by
          show r • s.2.1 _ + Real.exp _ • (r • s.2.2 _ y) =
            r • (s.2.1 _ + Real.exp _ • s.2.2 _ y)
          rw [smul_add, smul_comm (Real.exp _) r]
        rw [e1, hy]
        show _ = ((dict.endSrc b).frame y).symm (r • ξ y)
        rw [_root_.map_smul]
        rfl
    · rintro v ξ ⟨⟨s, hv, h1, h2⟩, -⟩ hξ
      have hs := hr.rep_mem _ _ hv
      obtain ⟨hz1, hz2⟩ := zero_parts (dict := dict) hA (m := x.raw.k) dict.srcFrame
        (fun b => (dict.endSrc b).frame)
        (fun b y => Real.exp (-(δ * (reg dict b).distance y))) (fun _ _ => Real.exp_ne_zero _)
        s.1 (fun b => s.2.2 (dict.endIdx b)) ξ hξ h1 fun b => by
          filter_upwards [h2 b] with y hy
          rw [hE s hs] at hy
          exact hy
      have h0 : srcNorm D x.raw.k s = 0 := by
        have ha : D.puncturedSobolevNorm x.raw.k 2 s.1 = 0 :=
          sum_eq_zero fun a _ => sum_eq_zero fun i _ => hz1 a i
        have hb : ∑ e, ((∑ i, |s.2.1 e i|) +
            endSobolevNormVec (D.endData e).region x.raw.k (s.2.2 e)) = 0 := by
          refine sum_eq_zero fun e _ => ?_
          have hc : (∑ i, |s.2.1 e i|) = 0 :=
            sum_eq_zero fun i _ => by
              rw [hs.2.1 e (main_end e dict)]
              simp
          have hd : endSobolevNormVec (D.endData e).region x.raw.k (s.2.2 e) = 0 := by
            obtain ⟨b, rfl⟩ := dict.endIdx.surjective e
            exact sum_eq_zero fun i _ => hz2 b i
          rw [hc, hd, add_zero]
        unfold srcNorm
        rw [ha, hb, add_zero]
      rw [← norm_eq_zero, hr.norm_rep _ _ hv, h0]
    · intro u t hu hrel
      choose s hs h1 h2 using fun n => (hrel n).1
      have hsm := fun n => hr.rep_mem _ _ (hs n)
      have hsn : ∀ n, srcNorm D x.raw.k (s n) ≤ (1 / 2 : ℝ) ^ n := fun n => by
        rw [← hr.norm_rep _ _ (hs n)]
        exact hu n
      refine graph_lim (dict := dict) hA hk1 dict.srcFrame (fun b => (dict.endSrc b).frame)
        (fun b y => Real.exp (-(δ * (reg dict b).distance y))) (fun n => (s n).1)
        (fun n b => (s n).2.2 (dict.endIdx b)) t (fun n => (hrel n).2.1)
        (fun n a i => (hsm n).1.2 a i)
        (fun n a i => ((src_parts (s n)).1 a i).trans (hsn n))
        (fun n b i => (hsm n).2.2.1 (dict.endIdx b) i)
        (fun n b i => ((src_parts (s n)).2 (dict.endIdx b) i).trans (hsn n))
        (fun n a => ?_) fun n b => ?_
      · filter_upwards [h1 n a] with z hz
        rw [hz]
        exact ((dict.srcFrame a z).apply_symm_apply _).symm
      · filter_upwards [h2 n b] with y hy
        rw [hE (s n) (hsm n)] at hy
        change Real.exp (-(δ * (reg dict b).distance y)) • (s n).2.2 (dict.endIdx b) y =
          ((dict.endSrc b).frame y).symm (t n y) at hy
        rw [hy]
        exact (((dict.endSrc b).frame y).apply_symm_apply _).symm
    · intro t ht hn
      exact (Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2 t ht hn
    · intro t _ ht
      exact alongNorm_eq_zero ht
  obtain ⟨e, he, huniq⟩ := main
  refine ⟨e, fun w s ξ hw hc hξ => he w ξ ⟨⟨s, hw, hc⟩, hξ⟩, fun e' he' => ?_⟩
  refine huniq e' fun v ξ h => ?_
  obtain ⟨⟨s, hv, hc⟩, hξ⟩ := h
  exact he' v s ξ hv hc hξ

/-! ### The anti-linear form of a section -/

/-- The anti-linear form whose value on `∂₀` is `ξ`. -/
def antiForm (x : FloerOperatorDatum) (ξ : FloerAlong x.raw) : FloerForms x.raw :=
  fun y => (EuclideanSpace.proj (0 : Fin 2)).smulRight (ξ y) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (jField x.raw ξ y)

theorem antiForm_apply (ξ : FloerAlong x.raw) (y v : PlaneCoord) :
    antiForm x ξ y v = v 0 • ξ y + v 1 • jField x.raw ξ y := rfl

theorem antiForm_zero (ξ : FloerAlong x.raw) (y : PlaneCoord) :
    antiForm x ξ y (planeDir 0) = ξ y := by
  have h0 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have h1 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  rw [antiForm_apply, h0, h1, one_smul, zero_smul, add_zero]

theorem antiForm_one (ξ : FloerAlong x.raw) (y : PlaneCoord) :
    antiForm x ξ y (planeDir 1) = jField x.raw ξ y := by
  have h0 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have h1 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  rw [antiForm_apply, h0, h1, one_smul, zero_smul, zero_add]

theorem antiForm_antilinear (ξ : FloerAlong x.raw) : AntiLinearForm x.raw (antiForm x ξ) := by
  refine Eventually.of_forall fun y v => ?_
  have h0 : (planeRot v) 0 = v 1 := by simp [planeRot, planeDir]
  have h1 : (planeRot v) 1 = -(v 0) := by simp [planeRot, planeDir]
  rw [antiForm_apply, antiForm_apply, h0, h1]
  set L : x.raw.target.E →L[ℝ] x.raw.target.E :=
    (x.raw.path.J (y 1)).endo (x.raw.liftMap y) with hL
  have hJ : ∀ z : x.raw.target.E, L (L z) = -z := fun z =>
    (x.raw.path.J (y 1)).sq (x.raw.liftMap y) z
  show v 1 • ξ y + -(v 0) • L (ξ y) = -(L (v 0 • ξ y + v 1 • L (ξ y)))
  rw [_root_.map_add, _root_.map_smul, _root_.map_smul, hJ, neg_smul, smul_neg]
  abel

theorem antiForm_periodic {ξ : FloerAlong x.raw} (h : Function.Periodic ξ (planeDir 0)) :
    Function.Periodic (antiForm x ξ) (planeDir 0) := by
  intro y
  have hj := jField_periodic x.raw h y
  show (EuclideanSpace.proj (0 : Fin 2)).smulRight (ξ (y + planeDir 0)) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (jField x.raw ξ (y + planeDir 0)) =
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (ξ y) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (jField x.raw ξ y)
  rw [h y, hj]

theorem snd_of_antilinear {η : FloerForms x.raw} (h : AntiLinearForm x.raw η) :
    ∀ᵐ y : PlaneCoord, η y (planeDir 1) =
      (x.raw.path.J (y 1)).endo (x.raw.liftMap y) (η y (planeDir 0)) := by
  filter_upwards [h] with y hy
  have e : planeRot (planeDir 0) = -(planeDir 1) := by
    have h0 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
    have h1 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
    rw [planeRot, h0, h1, zero_smul, one_smul, zero_sub]
  have h1 := hy (planeDir 0)
  rw [e, _root_.map_neg, neg_inj] at h1
  exact h1

theorem target_bridge (hA : D.Admissible x.raw.k δb x.raw.δ) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (relT : V → TgtTuple D → Prop)
    (hr : IsClassRealization V relT (tgtSections D x.raw.k δb x.raw.δ)
      (tgtNorm D x.raw.k δb x.raw.δ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (dict : FloerEL04Dictionary x.raw D)
    (mt : FloerTargetModel x W) :
    ∃! e : V ≃L[ℝ] W, ∀ w η ζ, relT w η → dict.TgtCorr ζ η →
      ζ ∈ mt.choice.targetCarrier → mt.rel (e w) ζ := by
  set δ : ℝ := x.raw.δ with hδ
  have h4 := four_le_pred_order x
  have hmk : x.raw.k - 1 ≤ x.raw.k := Nat.sub_le _ _
  have hk1 : 1 ≤ x.raw.k - 1 := le_trans (by norm_num) h4
  set S := targetSpace mt.choice with hS
  have r' : IsClassRealization W mt.rel (S.sub : Set (FloerForms x.raw)) S.nrm :=
    mt.isRealization
  set fr : BridgeFrames dict :=
    { T := D.tgt
      smoothT := hA.smoothTgt
      P := dict.tgtFrame
      smoothP := dict.smooth_tgtFrame
      Fr := fun b => (dict.endTgt b).frame
      smoothFr := dict.smooth_endTgtFrame
      periodicFr := fun b => (dict.endTgt b).periodic_frame
      M := fun b => (endD dict b).tgtFrame
      M_eq := fun _ => Or.inr rfl
      collar := fun b y hy v => dict.collar_tgt b y hy v
      compat := fun w => by
        have hp : Function.Periodic (fun _ : PlaneCoord => w) (planeDir 0) := fun _ => rfl
        have h := dict.tgt_compat (antiForm x fun _ => w)
          (Eventually.of_forall fun y => antiForm_periodic hp y) (antiForm_antilinear _)
        have e : (fun a y => (dict.tgtFrame a y).symm
              (antiForm x (fun _ => w) (dict.lift a y) (planeDir 0))) =
            fun a y => (dict.tgtFrame a y).symm w := by
          funext a y
          rw [antiForm_zero]
        rwa [e] at h }
    with hfr
  obtain ⟨c, hct, hN1, hJp, hJm⟩ := exists_choice dict
  have hN : ∀ b, sig dict b ≤ c.cut := fun b => by linarith [hN1 b]
  have hwt : ∀ (η : TgtTuple D) e y, tgtWeighted D δb δ η e y =
      Real.exp (δ * (D.endData e).region.distance y) • η.2 e y := by
    intro η e y
    unfold tgtWeighted
    rw [weight_end dict]
  have hcancel : ∀ (t : ℝ) (v : ι → ℝ), Real.exp (-t) • Real.exp t • v = v := by
    intro t v
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  set Rel : V → FloerForms x.raw → Prop := fun v ζ =>
    (∃ η, relT v η ∧ dict.TgtCorr ζ η) ∧ ζ ∈ S.sub with hRel
  have main : ∃! e : V ≃L[ℝ] W, ∀ v ζ, Rel v ζ → mt.rel (e v) ζ := by
    refine compare_iso S r' Rel ?_ (fun _ _ h => h.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v
      obtain ⟨η, hv⟩ := hr.exists_rep v
      have hη := hr.rep_mem _ _ hv
      have hcol : ∀ b, ∀ᵐ y ∂(volume.restrict (endD dict b).collar),
          η.1 (endD dict b).chartIdx ((endD dict b).change y) =
            (fr.M b y).mulVec (Real.exp (-(δ * (reg dict b).distance y)) •
              tgtWeighted D δb δ η (dict.endIdx b) y) := by
        intro b
        filter_upwards [hη.2.2 (dict.endIdx b)] with y hy
        rw [hwt]
        refine hy.trans (congrArg _ ?_)
        exact (hcancel _ _).symm
      obtain ⟨ξ, hξp, hξl, hξt, hcore, hend⟩ := section_of_tuple fr hA (m := x.raw.k - 1) hk1
        (δ := δ) (N := c.cut) hN dict.endTgt (fun _ _ => rfl) η.1 hη.1.1 hη.1.2
        (fun b => tgtWeighted D δb δ η (dict.endIdx b))
        (fun b i => hη.2.1 (dict.endIdx b) i) hcol
      have hin : ∀ (b : Bool) (y : PlaneCoord), c.cut - 1 / 2 ≤ y 1 →
          x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime) := by
        intro b y hy
        have hs : reflectAt b y ∈ (reg dict b).strip := by
          rw [mem_strip, reflect_reflect]
          linarith [hN1 b]
        have h := dict.inTube b _ hs
        rw [liftMap_reflect, reflectAt_apply_zero] at h
        rw [hct]
        exact h
      have htl : ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ c.cut
          (x.raw.tubeExpr b (c.tube b) ξ) := by
        intro b
        rw [hct]
        exact hξt b
      have h0 : ξ ∈ alongSet x c (x.raw.k - 1) :=
        ⟨Eventually.of_forall fun y => hξp y, hξl, htl⟩
      have h1 : jField x.raw ξ ∈ alongSet x c (x.raw.k - 1) :=
        ⟨Eventually.of_forall fun y => jField_periodic x.raw hξp y,
          jField_local x h4 hmk ξ hξl,
          fun b => jField_tail x c h4 hmk hJp hJm hin ξ hξp hξl b (htl b)⟩
      have hζc : antiForm x ξ ∈ c.targetCarrier := by
        refine mem_targetCarrier_iff.2 ⟨Eventually.of_forall fun y => antiForm_periodic hξp y,
          antiForm_antilinear ξ, fun d => ?_⟩
        show component x d (antiForm x ξ) ∈ alongSet x c (x.raw.k - 1)
        fin_cases d
        · have e : component x 0 (antiForm x ξ) = ξ := funext fun y => antiForm_zero ξ y
          show component x 0 (antiForm x ξ) ∈ _
          rw [e]
          exact h0
        · have e : component x 1 (antiForm x ξ) = jField x.raw ξ :=
            funext fun y => antiForm_one ξ y
          show component x 1 (antiForm x ξ) ∈ _
          rw [e]
          exact h1
      have hζS : antiForm x ξ ∈ S.sub := by
        rw [hS, targetSpace_sub mt.choice c]
        exact hζc
      refine ⟨antiForm x ξ, ⟨η, hv, fun a => ?_, fun b => ?_⟩, hζS⟩
      · filter_upwards [hcore a] with z hz
        rw [antiForm_zero, hz]
        exact ((dict.tgtFrame a z).symm_apply_apply _).symm
      · filter_upwards [hend b] with y hy
        rw [antiForm_zero, hy]
        refine Eq.trans ?_ (((dict.endTgt b).frame y).symm_apply_apply _).symm
        show _ = Real.exp (-(δ * (reg dict b).distance y)) • tgtWeighted D δb δ η (dict.endIdx b) y
        rw [hwt]
        exact (hcancel _ _).symm
    · intro ζ hζ
      have hζc : ζ ∈ c.targetCarrier := by
        have h := hζ
        rw [hS, targetSpace_sub mt.choice c] at h
        exact h
      obtain ⟨hper, hanti, hcomp⟩ := mem_targetCarrier_iff.1 hζc
      have hξm : component x 0 ζ ∈ alongSet x c (x.raw.k - 1) := hcomp 0
      set ξ := component x 0 ζ with hξdef
      set t : FloerAlong x.raw := fun y => ξ (fund y) with ht
      have htae : ∀ᵐ y : PlaneCoord, t y = ξ y := by
        filter_upwards [ae_periodic_shift hξm.1] with y hy
        exact hy _
      have htp : Function.Periodic t (planeDir 0) := fun y => by
        show ξ (fund (y + planeDir 0)) = ξ (fund y)
        rw [fund_add_period]
      have htm := (alongSet_congr hξm htae).1
      have htt : ∀ b, IsFloerTail (x.raw.k - 1) δ c.cut (x.raw.tubeExpr b (dict.tube b) t) := by
        intro b
        have h := htm.2.2 b
        rwa [hct] at h
      obtain ⟨hcomp', hsob, hrho, hcoll⟩ := tuple_of_section fr hA (m := x.raw.k - 1) (δ := δ)
        (N := c.cut) hN dict.endTgt (fun _ _ => rfl) t htp htm.2.1 htt
      set η : TgtTuple D := (coreCoeff fr t, fun e y => endCoeff fr t (dict.endIdx.symm e) y)
        with hηdef
      have hηe : ∀ b y, η.2 (dict.endIdx b) y = endCoeff fr t b y := by
        intro b y
        show endCoeff fr t (dict.endIdx.symm (dict.endIdx b)) y = _
        rw [Equiv.symm_apply_apply]
      have hη : η ∈ tgtSections D x.raw.k δb δ := by
        refine ⟨⟨hcomp', fun a i => hsob a i⟩, fun e i => ?_, fun e => ?_⟩
        · obtain ⟨b, rfl⟩ := dict.endIdx.surjective e
          have e1 : (fun y => tgtWeighted D δb δ η (dict.endIdx b) y i) =
              fun y => Real.exp (δ * (reg dict b).distance y) * endCoeff fr t b y i := by
            funext y
            rw [hwt, hηe]
            rfl
          rw [e1]
          exact hrho b i
        · obtain ⟨b, rfl⟩ := dict.endIdx.surjective e
          refine (ae_restrict_iff' ?_).2 (Eventually.of_forall fun y hy => ?_)
          · exact (endD dict b).isOpen_collar.measurableSet
          · show coreCoeff fr t (endD dict b).chartIdx ((endD dict b).change y) =
              ((endD dict b).tgtFrame y).mulVec (η.2 (dict.endIdx b) y)
            rw [hηe]
            exact hcoll b y hy
      obtain ⟨v, hv⟩ := hr.surj η hη
      refine ⟨v, ⟨η, hv, fun a => ?_, fun b => ?_⟩, hζ⟩
      · have h0 := ae_comp_lift (hA.isOpen_puncturedTarget a) (dict.smooth_lift a)
          (dict.lift_diffeo a) htae
        filter_upwards [h0] with z hz
        have h1 := hz 0
        rw [shift_zero_int] at h1
        show (dict.tgtFrame a z).symm (t (dict.lift a z)) =
          (dict.tgtFrame a z).symm (ξ (dict.lift a z))
        rw [h1]
      · filter_upwards [ae_restrict_of_ae htae] with y hy
        rw [hηe]
        show ((dict.endTgt b).frame y).symm (t y) = ((dict.endTgt b).frame y).symm (ξ y)
        rw [hy]
    · rintro u v ζ θ ⟨⟨η, hs, h1, h2⟩, hζ⟩ ⟨⟨η', hs', h1', h2'⟩, hθ⟩
      refine ⟨⟨η + η', hr.rel_add _ _ _ _ hs hs', fun a => ?_, fun b => ?_⟩, S.sub.add_mem hζ hθ⟩
      · filter_upwards [h1 a, h1' a] with z hz hz'
        show η.1 a z + η'.1 a z = (dict.tgtFrame a z).symm
          (ζ (dict.lift a z) (planeDir 0) + θ (dict.lift a z) (planeDir 0))
        rw [hz, hz', _root_.map_add]
      · filter_upwards [h2 b, h2' b] with y hy hy'
        show η.2 (dict.endIdx b) y + η'.2 (dict.endIdx b) y =
          ((dict.endTgt b).frame y).symm (ζ y (planeDir 0) + θ y (planeDir 0))
        rw [hy, hy', _root_.map_add]
        rfl
    · rintro r v ζ ⟨⟨η, hs, h1, h2⟩, hζ⟩
      refine ⟨⟨r • η, hr.rel_smul r _ _ hs, fun a => ?_, fun b => ?_⟩, S.sub.smul_mem r hζ⟩
      · filter_upwards [h1 a] with z hz
        show r • η.1 a z = (dict.tgtFrame a z).symm (r • ζ (dict.lift a z) (planeDir 0))
        rw [hz, _root_.map_smul]
      · filter_upwards [h2 b] with y hy
        show r • η.2 (dict.endIdx b) y =
          ((dict.endTgt b).frame y).symm (r • ζ y (planeDir 0))
        rw [hy, _root_.map_smul]
        rfl
    · rintro v ζ ⟨⟨η, hv, h1, h2⟩, -⟩ hζ
      have hη := hr.rep_mem _ _ hv
      have hζ0 : ∀ᵐ y : PlaneCoord, (fun y => ζ y (planeDir 0)) y = 0 := by
        filter_upwards [hζ] with y hy
        show ζ y (planeDir 0) = 0
        rw [hy]
        rfl
      obtain ⟨hz1, hz2⟩ := zero_parts (dict := dict) hA (m := x.raw.k - 1) dict.tgtFrame
        (fun b => (dict.endTgt b).frame)
        (fun b y => Real.exp (-(δ * (reg dict b).distance y))) (fun _ _ => Real.exp_ne_zero _)
        η.1 (fun b => tgtWeighted D δb δ η (dict.endIdx b)) (fun y => ζ y (planeDir 0)) hζ0 h1
        fun b => by
          filter_upwards [h2 b] with y hy
          rw [hwt]
          exact (hcancel _ _).trans hy
      have h0 : tgtNorm D x.raw.k δb δ η = 0 := by
        have ha : D.puncturedSobolevNorm (x.raw.k - 1) 2 η.1 = 0 :=
          sum_eq_zero fun a _ => sum_eq_zero fun i _ => hz1 a i
        have hb : ∑ e, endSobolevNormVec (D.endData e).region (x.raw.k - 1)
            (tgtWeighted D δb δ η e) = 0 := by
          refine sum_eq_zero fun e _ => ?_
          obtain ⟨b, rfl⟩ := dict.endIdx.surjective e
          exact sum_eq_zero fun i _ => hz2 b i
        unfold tgtNorm
        rw [ha, hb, add_zero]
      rw [← norm_eq_zero, hr.norm_rep _ _ hv, h0]
    · intro u t hu hrel
      choose η hs h1 h2 using fun n => (hrel n).1
      have hsm := fun n => hr.rep_mem _ _ (hs n)
      have hsn : ∀ n, tgtNorm D x.raw.k δb δ (η n) ≤ (1 / 2 : ℝ) ^ n := fun n => by
        rw [← hr.norm_rep _ _ (hs n)]
        exact hu n
      have hmem : ∀ n, t n ∈ mt.choice.targetCarrier := fun n => (hrel n).2
      have h0 : ∀ᵐ y : PlaneCoord,
          Tendsto (fun n => t n y (planeDir 0)) atTop (𝓝 0) := by
        refine graph_lim (dict := dict) hA hk1 dict.tgtFrame (fun b => (dict.endTgt b).frame)
          (fun b y => Real.exp (-(δ * (reg dict b).distance y))) (fun n => (η n).1)
          (fun n b => tgtWeighted D δb δ (η n) (dict.endIdx b))
          (fun n y => t n y (planeDir 0))
          (fun n => ((mem_targetCarrier_iff.1 (hmem n)).2.2 0).1)
          (fun n a i => (hsm n).1.2 a i)
          (fun n a i => ((tgt_parts (δb := δb) (δm := δ) (η n)).1 a i).trans (hsn n))
          (fun n b i => (hsm n).2.1 (dict.endIdx b) i)
          (fun n b i => ((tgt_parts (δb := δb) (δm := δ) (η n)).2 (dict.endIdx b) i).trans (hsn n))
          (fun n a => ?_) fun n b => ?_
        · filter_upwards [h1 n a] with z hz
          rw [hz]
          exact ((dict.tgtFrame a z).apply_symm_apply _).symm
        · filter_upwards [h2 n b] with y hy
          rw [hwt]
          refine Eq.symm (Eq.trans (congrArg _ (hcancel _ _)) ?_)
          change (η n).2 (dict.endIdx b) y = ((dict.endTgt b).frame y).symm (t n y (planeDir 0))
            at hy
          rw [hy]
          exact ((dict.endTgt b).frame y).apply_symm_apply _
      have hsnd := ae_all_iff.2 fun n =>
        snd_of_antilinear (mem_targetCarrier_iff.1 (hmem n)).2.1
      filter_upwards [h0, hsnd] with y ha hb
      have h1' : Tendsto (fun n => t n y (planeDir 1)) atTop (𝓝 0) := by
        have h := (((x.raw.path.J (y 1)).endo (x.raw.liftMap y)).continuous.tendsto _).comp ha
        rw [ContinuousLinearMap.map_zero] at h
        exact h.congr fun n => (hb n).symm
      refine squeeze_zero_norm (fun n => norm_le_components (t n y)) ?_
      have h := (ha.norm).add (h1'.norm)
      rw [norm_zero, add_zero] at h
      simpa only [Fin.sum_univ_two] using h
    · intro t ht hn
      have h : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
          Tendsto (fun n => t n y (planeDir d)) atTop (𝓝 0) := fun d =>
        (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
          (fun n => component x d (t n))
          (fun n => (mem_targetCarrier_iff.1 (ht n)).2.2 d)
          fun n => (targetNorm_component mt.choice (t n) d).trans (hn n)
      filter_upwards [h 0, h 1] with y ha hb
      refine squeeze_zero_norm (fun n => norm_le_components (t n y)) ?_
      have h := (ha.norm).add (hb.norm)
      rw [norm_zero, add_zero] at h
      simpa only [Fin.sum_univ_two] using h
    · intro t _ ht
      show mt.choice.targetNorm t = 0
      unfold FloerNormChoice.targetNorm
      refine sum_eq_zero fun d _ => alongNorm_eq_zero ?_
      filter_upwards [ht] with y hy
      show t y (planeDir d) = 0
      rw [hy]
      rfl
  obtain ⟨e, he, huniq⟩ := main
  refine ⟨e, fun w η ζ hw hc hζ => he w ζ ⟨⟨η, hw, hc⟩, hζ⟩, fun e' he' => ?_⟩
  refine huniq e' fun v ζ h => ?_
  obtain ⟨⟨η, hv, hc⟩, hζ⟩ := h
  exact he' v η ζ hv hc hζ

end Bridge

/-! ### The statement -/

section Statement

attribute [local instance] CylindricalFredholmRealization.normedS
  CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.normedT
  CylindricalFredholmRealization.spaceT

/-- The weighted spaces of EL04 are identified with the Floer models. -/
theorem proved : FloerEL04Bridge := by
  intro x ι _ _ D dict δb hA r Ws Wt _ _ _ _ ms mt
  haveI := r.completeS
  haveI := r.completeT
  exact ⟨source_bridge hA r.relS r.isRealizationS dict ms,
    target_bridge hA r.relT r.isRealizationT dict mt⟩

end Statement

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end
