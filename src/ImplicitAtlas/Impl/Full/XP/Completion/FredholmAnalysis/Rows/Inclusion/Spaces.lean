import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Coeff
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Specs.Full.EL.SectionBanach

/-!
# The ordinary rows as complete seminormed spaces of representatives

The ordinary model has the punctured core `W^{k,2}`, on every bubble end the disc `W^{k,2}`
(continuous representatives in the source) and on every main end the weighted cylinder.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (ae_restrict_of_locally)
open scoped Topology Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Uniform bounds on the disc -/

theorem chartSobolevNorm_nonneg' (U : Set PlaneCoord) (k : ℕ) (f : PlaneCoord → ℝ) :
    0 ≤ chartSobolevNorm U k 2 f := ENNReal.toReal_nonneg

/-- A uniform bound for continuous `W^{k,2}` functions on the disc. -/
theorem disc_sup_bound (hpb : PullbackNormBound) {k : ℕ} (hk : IsStandingOrder k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PlaneCoord → ℝ, ContinuousOn f bubbleDisc →
      IsChartSobolev bubbleDisc k 2 f → ∀ z ∈ bubbleDisc,
        |f z| ≤ C * chartSobolevNorm bubbleDisc k 2 f := by
  obtain ⟨C, hC, h⟩ := hpb.2 k hk (1 / 2) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, fun f hc hs z hz => ?_⟩
  obtain ⟨-, hn, hp⟩ := (h .positive 0).1 f hc hs
  have hN := chartSobolevNorm_nonneg' bubbleDisc k f
  have h0 : |f 0| ≤ C * chartSobolevNorm bubbleDisc k 2 f :=
    le_trans (le_add_of_nonneg_right (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNorm_nonneg
      _ _ _)) hn
  have h1 : |f z - f 0| ≤ C * chartSobolevNorm bubbleDisc k 2 f := by
    refine (hp z hz).trans (mul_le_of_le_one_right (mul_nonneg hC.le hN) ?_)
    exact (mem_ball_zero_iff.1 hz).le
  have h2 : |f z| ≤ |f z - f 0| + |f 0| := by
    have := abs_add (f z - f 0) (f 0)
    rwa [sub_add_cancel] at this
  linarith

theorem sobolev_congr {U : Set PlaneCoord} {k : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) (hf : IsChartSobolev U k 2 f) : IsChartSobolev U k 2 g := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, (hasChartWeakJet_congr h G).mp hG⟩

/-! ### The source on one end -/

/-- The condition on the source representative of one end. -/
def PreS (m : Option ℝ) (dir : EndDirection) (N : ℝ) (k : ℕ) (f : PlaneCoord → ι → ℝ) : Prop :=
  match m with
  | none => IsChartSobolevVec bubbleDisc k 2 f ∧ ContinuousOn f bubbleDisc
  | some _ => IsEndSobolevVec (dir.region N) k f

def nrmS (m : Option ℝ) (dir : EndDirection) (N : ℝ) (k : ℕ) (f : PlaneCoord → ι → ℝ) : ℝ :=
  match m with
  | none => chartSobolevNormVec bubbleDisc k 2 f
  | some _ => endSobolevNormVec (dir.region N) k f

/-- The source expression in the strip frame. -/
def srcExprOf (m : Option ℝ) (dir : EndDirection) (N : ℝ) (f : PlaneCoord → ι → ℝ)
    (y : PlaneCoord) : ι → ℝ :=
  match m with
  | none => f (bubbleParam dir N y)
  | some δ => Real.exp (-δ * (dir.region N).distance y) • f y

variable {m : Option ℝ} {dir : EndDirection} {N : ℝ} {k : ℕ}

theorem srcExprOf_add (f g : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    srcExprOf m dir N (f + g) y = srcExprOf m dir N f y + srcExprOf m dir N g y := by
  cases m
  · rfl
  · exact smul_add _ _ _

theorem srcExprOf_smul (c : ℝ) (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    srcExprOf m dir N (c • f) y = c • srcExprOf m dir N f y := by
  cases m
  · rfl
  · exact smul_comm (Real.exp _) c (f y)

theorem preS_zero : PreS m dir N k (0 : PlaneCoord → ι → ℝ) := by
  cases m
  · exact ⟨sobolevVec_zero, continuousOn_const⟩
  · exact endVec_zero

theorem preS_add (hk : 1 ≤ k) {f g : PlaneCoord → ι → ℝ} (hf : PreS m dir N k f)
    (hg : PreS m dir N k g) : PreS m dir N k (f + g) := by
  cases m
  · exact ⟨sobolevVec_add isOpen_bubbleDisc hf.1 hg.1, hf.2.add hg.2⟩
  · exact endVec_add hk hf hg

theorem preS_smul (hk : 1 ≤ k) (c : ℝ) {f : PlaneCoord → ι → ℝ} (hf : PreS m dir N k f) :
    PreS m dir N k (c • f) := by
  cases m
  · exact ⟨sobolevVec_smul c hf.1, hf.2.const_smul c⟩
  · exact endVec_smul hk c hf

theorem nrmS_nonneg (f : PlaneCoord → ι → ℝ) : 0 ≤ nrmS m dir N k f := by
  cases m
  · exact sobolevNormVec_nonneg _ _ _
  · exact endNormVec_nonneg _ _ _

theorem nrmS_zero (hk : 1 ≤ k) : nrmS m dir N k (0 : PlaneCoord → ι → ℝ) = 0 := by
  cases m
  · exact sobolevNormVec_zero isOpen_bubbleDisc
  · exact endNormVec_zero hk

theorem nrmS_add (hk : 1 ≤ k) {f g : PlaneCoord → ι → ℝ} (hf : PreS m dir N k f)
    (hg : PreS m dir N k g) : nrmS m dir N k (f + g) ≤ nrmS m dir N k f + nrmS m dir N k g := by
  cases m
  · exact sobolevNormVec_add isOpen_bubbleDisc hf.1 hg.1
  · exact endNormVec_add hk hf hg

theorem nrmS_smul (hk : 1 ≤ k) (c : ℝ) {f : PlaneCoord → ι → ℝ} (hf : PreS m dir N k f) :
    nrmS m dir N k (c • f) = |c| * nrmS m dir N k f := by
  cases m
  · exact sobolevNormVec_smul isOpen_bubbleDisc c hf.1
  · exact endNormVec_smul hk c hf

theorem preS_complete (hpb : PullbackNormBound) (hk : IsStandingOrder k)
    (f : ℕ → PlaneCoord → ι → ℝ) (hf : ∀ n, PreS m dir N k (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ p q, M ≤ p → M ≤ q → nrmS m dir N k (f p - f q) < ε) :
    ∃ g : PlaneCoord → ι → ℝ, PreS m dir N k g ∧
      Tendsto (fun n => nrmS m dir N k (f n - g)) atTop (𝓝 0) ∧
      ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
        ∀ᵐ y ∂volume.restrict (stripOf dir N),
          Tendsto (fun j => srcExprOf m dir N (f (ns (ms j))) y) atTop
            (𝓝 (srcExprOf m dir N g y)) := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  cases m with
  | some δ =>
    obtain ⟨g, hg, hlim, hae⟩ := endVec_complete (dir := dir) (N := N) hk1 f hf hc
    refine ⟨g, hg, hlim, fun ns hns => ?_⟩
    obtain ⟨ms, hms, h⟩ := hae ns hns
    refine ⟨ms, hms, ?_⟩
    filter_upwards [h] with y hy
    exact hy.const_smul _
  | none =>
    have hU : IsOpen bubbleDisc := isOpen_bubbleDisc
    obtain ⟨g, hg, hlim⟩ := sobolevVec_complete hU f (fun n => (hf n).1) hc
    obtain ⟨C, hC, hsup⟩ := disc_sup_bound hpb hk
    have huc : ∀ i, UniformCauchySeqOn (fun n z => f n z i) atTop bubbleDisc := by
      intro i
      refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
      obtain ⟨M, hM⟩ := hc (ε / (C + 1)) (by positivity)
      refine ⟨M, fun p hp q hq z hz => ?_⟩
      have hcont : ContinuousOn (fun x => f p x i - f q x i) bubbleDisc :=
        ((continuous_apply i).comp_continuousOn (hf p).2).sub
          ((continuous_apply i).comp_continuousOn (hf q).2)
      have hsob : IsChartSobolev bubbleDisc k 2 (fun x => f p x i - f q x i) :=
        sobolev_sub hU ((hf p).1 i) ((hf q).1 i)
      have h1 := hsup _ hcont hsob z hz
      have h2 : chartSobolevNorm bubbleDisc k 2 (fun x => f p x i - f q x i) ≤
          chartSobolevNormVec bubbleDisc k 2 (f p - f q) :=
        sobolevNorm_le_vec (f p - f q) i
      rw [Real.dist_eq]
      calc |f p z i - f q z i|
          ≤ C * chartSobolevNorm bubbleDisc k 2 (fun x => f p x i - f q x i) := h1
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (h2.trans (hM p q hp hq).le) hC
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    set h : PlaneCoord → ι → ℝ := fun z i => limUnder atTop (fun n => f n z i) with hh
    have hpt : ∀ i, ∀ z ∈ bubbleDisc, Tendsto (fun n => f n z i) atTop (𝓝 (h z i)) := by
      intro i z hz
      exact ((huc i).cauchySeq hz).tendsto_limUnder
    have hcont : ContinuousOn h bubbleDisc := by
      refine continuousOn_pi.2 fun i => ?_
      exact ((huc i).tendstoUniformlyOn_of_tendsto (hpt i)).continuousOn
        (Eventually.of_forall fun n => (continuous_apply i).comp_continuousOn (hf n).2)
    have hae : ∀ i, (fun z => g z i) =ᵐ[volume.restrict bubbleDisc] fun z => h z i := by
      intro i
      obtain ⟨ms, hms, hm⟩ := chart_exists_ae_subseq hU (f := fun n z => f n z i)
        (g := fun z => g z i) (fun n => (hf n).1 i) (hg i) (hlim i)
      filter_upwards [hm, ae_restrict_mem hU.measurableSet] with z hz hzU
      exact tendsto_nhds_unique hz ((hpt i z hzU).comp hms.tendsto_atTop)
    refine ⟨h, ⟨fun i => sobolev_congr (hae i) (hg i), hcont⟩, ?_, fun ns hns => ?_⟩
    · have e : ∀ n, nrmS none dir N k (f n - h) =
          ∑ i, chartSobolevNorm bubbleDisc k 2 (fun x => f n x i - g x i) := by
        intro n
        refine Finset.sum_congr rfl fun i _ => ?_
        refine chartSobolevNorm_congr_ae ?_
        filter_upwards [hae i] with z hz
        show f n z i - h z i = f n z i - g z i
        rw [hz]
      have h' := tendsto_finset_sum (Finset.univ : Finset ι) fun i _ => hlim i
      rw [Finset.sum_const_zero] at h'
      exact h'.congr fun n => (e n).symm
    · refine ⟨id, strictMono_id, ?_⟩
      filter_upwards [ae_restrict_mem (isOpen_stripOf dir N).measurableSet] with y hy
      have hm := (bubbleParam_ne_zero dir N hy).1
      exact tendsto_pi_nhds.2 fun i => (hpt i _ hm).comp hns.tendsto_atTop

/-! ### The target on one end -/

def PreT (m : Option ℝ) (dir : EndDirection) (N : ℝ) (k : ℕ) (f : PlaneCoord → ι → ℝ) : Prop :=
  match m with
  | none => IsChartSobolevVec bubbleDisc k 2 f
  | some δ => IsEndSobolevVec (dir.region N) k
      (fun y => Real.exp (δ * (dir.region N).distance y) • f y)

def nrmT (m : Option ℝ) (dir : EndDirection) (N : ℝ) (k : ℕ) (f : PlaneCoord → ι → ℝ) : ℝ :=
  match m with
  | none => chartSobolevNormVec bubbleDisc k 2 f
  | some δ => endSobolevNormVec (dir.region N) k
      (fun y => Real.exp (δ * (dir.region N).distance y) • f y)

/-- The target expression in the strip frame. -/
def tgtExprOf (sp : EndSpectralData ι) (dir : EndDirection) (N : ℝ) (f : PlaneCoord → ι → ℝ)
    (y : PlaneCoord) : ι → ℝ :=
  match sp with
  | .bubble J _ => bubbleTargetPull dir N J f y
  | .main _ => f y

theorem weight_add (δ : ℝ) (f g : PlaneCoord → ι → ℝ) :
    (fun y => Real.exp (δ * (dir.region N).distance y) • (f + g) y) =
      (fun y => Real.exp (δ * (dir.region N).distance y) • f y) +
        (fun y => Real.exp (δ * (dir.region N).distance y) • g y) := by
  funext y
  exact smul_add _ _ _

theorem weight_smul (δ c : ℝ) (f : PlaneCoord → ι → ℝ) :
    (fun y => Real.exp (δ * (dir.region N).distance y) • (c • f) y) =
      c • (fun y => Real.exp (δ * (dir.region N).distance y) • f y) := by
  funext y
  exact smul_comm (Real.exp _) c (f y)

theorem weight_zero (δ : ℝ) :
    (fun y => Real.exp (δ * (dir.region N).distance y) • (0 : PlaneCoord → ι → ℝ) y) = 0 := by
  funext y
  exact smul_zero _

theorem weight_sub (δ : ℝ) (f g : PlaneCoord → ι → ℝ) :
    (fun y => Real.exp (δ * (dir.region N).distance y) • (f - g) y) =
      (fun y => Real.exp (δ * (dir.region N).distance y) • f y) -
        (fun y => Real.exp (δ * (dir.region N).distance y) • g y) := by
  funext y
  exact smul_sub _ _ _

theorem preT_zero : PreT m dir N k (0 : PlaneCoord → ι → ℝ) := by
  cases m with
  | none => exact sobolevVec_zero
  | some δ =>
    show IsEndSobolevVec _ _ _
    rw [weight_zero]
    exact endVec_zero

theorem preT_add (hk : 1 ≤ k) {f g : PlaneCoord → ι → ℝ} (hf : PreT m dir N k f)
    (hg : PreT m dir N k g) : PreT m dir N k (f + g) := by
  cases m with
  | none => exact sobolevVec_add isOpen_bubbleDisc hf hg
  | some δ =>
    show IsEndSobolevVec _ _ _
    rw [weight_add]
    exact endVec_add hk hf hg

theorem preT_smul (hk : 1 ≤ k) (c : ℝ) {f : PlaneCoord → ι → ℝ} (hf : PreT m dir N k f) :
    PreT m dir N k (c • f) := by
  cases m with
  | none => exact sobolevVec_smul c hf
  | some δ =>
    show IsEndSobolevVec _ _ _
    rw [weight_smul]
    exact endVec_smul hk c hf

theorem nrmT_nonneg (f : PlaneCoord → ι → ℝ) : 0 ≤ nrmT m dir N k f := by
  cases m
  · exact sobolevNormVec_nonneg _ _ _
  · exact endNormVec_nonneg _ _ _

theorem nrmT_zero (hk : 1 ≤ k) : nrmT m dir N k (0 : PlaneCoord → ι → ℝ) = 0 := by
  cases m with
  | none => exact sobolevNormVec_zero isOpen_bubbleDisc
  | some δ =>
    show endSobolevNormVec _ _ _ = 0
    rw [weight_zero]
    exact endNormVec_zero hk

theorem nrmT_add (hk : 1 ≤ k) {f g : PlaneCoord → ι → ℝ} (hf : PreT m dir N k f)
    (hg : PreT m dir N k g) : nrmT m dir N k (f + g) ≤ nrmT m dir N k f + nrmT m dir N k g := by
  cases m with
  | none => exact sobolevNormVec_add isOpen_bubbleDisc hf hg
  | some δ =>
    show endSobolevNormVec _ _ _ ≤ _
    rw [weight_add]
    exact endNormVec_add hk hf hg

theorem nrmT_smul (hk : 1 ≤ k) (c : ℝ) {f : PlaneCoord → ι → ℝ} (hf : PreT m dir N k f) :
    nrmT m dir N k (c • f) = |c| * nrmT m dir N k f := by
  cases m with
  | none => exact sobolevNormVec_smul isOpen_bubbleDisc c hf
  | some δ =>
    show endSobolevNormVec _ _ _ = _
    rw [weight_smul]
    exact endNormVec_smul hk c hf

/-- Completeness of one end of the target, with convergence of the strip expression. The model
`m` and the spectral data `sp` must agree on the type of the end. -/
theorem preT_complete (sp : EndSpectralData ι)
    (hsp : match sp with | .bubble _ _ => m = none | .main _ => ∃ δ, m = some δ)
    (hk : 1 ≤ k) (f : ℕ → PlaneCoord → ι → ℝ) (hf : ∀ n, PreT m dir N k (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ p q, M ≤ p → M ≤ q → nrmT m dir N k (f p - f q) < ε) :
    ∃ g : PlaneCoord → ι → ℝ, PreT m dir N k g ∧
      Tendsto (fun n => nrmT m dir N k (f n - g)) atTop (𝓝 0) ∧
      ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
        ∀ᵐ y ∂volume.restrict (stripOf dir N),
          Tendsto (fun j => tgtExprOf sp dir N (f (ns (ms j))) y) atTop
            (𝓝 (tgtExprOf sp dir N g y)) := by
  cases sp with
  | bubble J A =>
    subst hsp
    have hU : IsOpen bubbleDisc := isOpen_bubbleDisc
    obtain ⟨g, hg, hlim⟩ := sobolevVec_complete hU f hf hc
    refine ⟨g, hg, ?_, fun ns hns => ?_⟩
    · have h' := tendsto_finset_sum (Finset.univ : Finset ι) fun i _ => hlim i
      rw [Finset.sum_const_zero] at h'
      exact h'
    · obtain ⟨ms, hms, hae⟩ := exists_common_subseq (J := ι)
        (fun i ms => ∀ᵐ z ∂volume.restrict bubbleDisc,
          Tendsto (fun j => f (ns (ms j)) z i) atTop (𝓝 (g z i)))
        (fun i ms hms => by
          obtain ⟨ms', hms', h⟩ := chart_exists_ae_subseq hU
            (f := fun j z => f (ns (ms j)) z i) (g := fun z => g z i) (fun j => hf _ i) (hg i)
            ((hlim i).comp (hns.comp hms).tendsto_atTop)
          exact ⟨ms', hms', h⟩)
        (fun i ms ms' hms' h => h.mono fun z hz => hz.comp hms'.tendsto_atTop)
      refine ⟨ms, hms, ?_⟩
      have h1 := ae_pull dir N (ae_all_iff.2 hae)
      filter_upwards [h1] with y hy
      have h2 : Tendsto (fun j => f (ns (ms j)) (bubbleParam dir N y)) atTop
          (𝓝 (g (bubbleParam dir N y))) := tendsto_pi_nhds.2 hy
      show Tendsto (fun j => bubbleTargetPull dir N J (f (ns (ms j))) y) atTop
        (𝓝 (bubbleTargetPull dir N J g y))
      simp only [bubbleTargetPull_eq]
      exact ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto _).comp h2
  | main mo =>
    obtain ⟨δ, rfl⟩ := hsp
    set w : (PlaneCoord → ι → ℝ) → PlaneCoord → ι → ℝ := fun f y =>
      Real.exp (δ * (dir.region N).distance y) • f y with hw
    obtain ⟨g, hg, hlim, hae⟩ := endVec_complete (dir := dir) (N := N) hk
      (fun n => w (f n)) hf (fun ε hε => by
        obtain ⟨M, hM⟩ := hc ε hε
        refine ⟨M, fun p q hp hq => ?_⟩
        have := hM p q hp hq
        change endSobolevNormVec _ _ _ < ε at this
        rwa [weight_sub] at this)
    set z : PlaneCoord → ι → ℝ := fun y =>
      Real.exp (-(δ * (dir.region N).distance y)) • g y with hz
    have hzw : (fun y => Real.exp (δ * (dir.region N).distance y) • z y) = g := by
      funext y
      rw [hz]
      simp only
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    refine ⟨z, ?_, ?_, fun ns hns => ?_⟩
    · show IsEndSobolevVec _ _ _
      rw [hzw]
      exact hg
    · refine hlim.congr fun n => ?_
      show _ = endSobolevNormVec _ _ _
      rw [weight_sub, hzw]
    · obtain ⟨ms, hms, h⟩ := hae ns hns
      refine ⟨ms, hms, ?_⟩
      filter_upwards [h] with y hy
      have e : ∀ f' : PlaneCoord → ι → ℝ,
          Real.exp (-(δ * (dir.region N).distance y)) • w f' y = f' y := by
        intro f'
        rw [hw]
        simp only
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      have h' := hy.const_smul (Real.exp (-(δ * (dir.region N).distance y)))
      exact h'.congr fun j => e _

/-! ### The global spaces -/

variable (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)

/-- The model of an end agrees with its spectral type. -/
theorem model_spec (e : D.E) :
    match (D.endData e).spectral with
    | .bubble _ _ => ordinaryEndModel D δb δm e = none
    | .main _ => ∃ δ, ordinaryEndModel D δb δm e = some δ := by
  unfold ordinaryEndModel comparisonWeights
  cases (D.endData e).spectral with
  | bubble J A => rfl
  | main m => exact ⟨δm, rfl⟩

theorem ordSrcSections_iff (u : OrdinaryTuple D) :
    u ∈ ordinarySrcSections D k δb δm ↔
      D.IsPuncturedSobolevSection D.src k 2 u.1 ∧
      (∀ e, PreS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k
        (u.2 e)) ∧
      ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
        u.1 (D.endData e).chartIdx ((D.endData e).change y) =
          ((D.endData e).srcFrame y).mulVec (srcExprOf (ordinaryEndModel D δb δm e)
            (D.endData e).direction (D.endData e).start (u.2 e) y) := by
  unfold ordinarySrcSections
  rw [Set.mem_setOf_eq]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun e => ?_
    unfold PreS
    cases ordinaryEndModel D δb δm e <;> exact Iff.rfl
  · refine forall_congr' fun e => ?_
    have h : ∀ y, ordinarySrcExpr D δb δm u e y = srcExprOf (ordinaryEndModel D δb δm e)
        (D.endData e).direction (D.endData e).start (u.2 e) y := by
      intro y
      unfold ordinarySrcExpr srcExprOf
      cases ordinaryEndModel D δb δm e <;> rfl
    simp only [h]

theorem ordSrcNorm_eq (u : OrdinaryTuple D) :
    ordinarySrcNorm D k δb δm u = D.puncturedSobolevNorm k 2 u.1 +
      ∑ e, nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k
        (u.2 e) := rfl

theorem incTgtRep_snd (η : OrdinaryTuple D) (e : D.E) (y : PlaneCoord) :
    (incTgtRep D η).2 e y = tgtExprOf (D.endData e).spectral (D.endData e).direction
      (D.endData e).start (η.2 e) y := by
  unfold incTgtRep tgtExprOf
  simp only
  cases (D.endData e).spectral <;> rfl

theorem ordTgtSections_iff (η : OrdinaryTuple D) :
    η ∈ ordinaryTgtSections D k δb δm ↔
      D.IsPuncturedSobolevSection D.tgt (k - 1) 2 η.1 ∧
      (∀ e, PreT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1)
        (η.2 e)) ∧
      ∀ e, ∀ᵐ y ∂(volume.restrict (D.endData e).collar),
        η.1 (D.endData e).chartIdx ((D.endData e).change y) =
          ((D.endData e).tgtFrame y).mulVec (tgtExprOf (D.endData e).spectral
            (D.endData e).direction (D.endData e).start (η.2 e) y) := by
  unfold ordinaryTgtSections
  rw [Set.mem_setOf_eq]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun e => ?_
    unfold PreT
    cases ordinaryEndModel D δb δm e <;> exact Iff.rfl
  · refine forall_congr' fun e => ?_
    simp only [incTgtRep_snd]

theorem ordTgtNorm_eq (η : OrdinaryTuple D) :
    ordinaryTgtNorm D k δb δm η = D.puncturedSobolevNorm (k - 1) 2 η.1 +
      ∑ e, nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1)
        (η.2 e) := rfl

theorem tgtExprOf_add (sp : EndSpectralData ι) (f g : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    tgtExprOf sp dir N (f + g) y = tgtExprOf sp dir N f y + tgtExprOf sp dir N g y := by
  cases sp with
  | bubble J A =>
    show bubbleTargetPull dir N J (f + g) y = _
    simp only [tgtExprOf, bubbleTargetPull_eq, Pi.add_apply, Matrix.mulVec_add]
  | main mo => rfl

theorem tgtExprOf_smul (sp : EndSpectralData ι) (c : ℝ) (f : PlaneCoord → ι → ℝ)
    (y : PlaneCoord) : tgtExprOf sp dir N (c • f) y = c • tgtExprOf sp dir N f y := by
  cases sp with
  | bubble J A =>
    show bubbleTargetPull dir N J (c • f) y = _
    simp only [tgtExprOf, bubbleTargetPull_eq, Pi.smul_apply, Matrix.mulVec_smul]
  | main mo => rfl

variable {D k δb δm}

/-- The ordinary source as a complete seminormed space of representatives. -/
def ordSrcData (hD : D.Admissible k δb δm) (hpb : PullbackNormBound) :
    SemiData (OrdinaryTuple D) where
  carrier := ordinarySrcSections D k δb δm
  nrm := ordinarySrcNorm D k δb δm
  zero_mem := by
    rw [ordSrcSections_iff]
    refine ⟨core_mem_zero D.src k, fun e => preS_zero, fun e => Eventually.of_forall fun y => ?_⟩
    have h : srcExprOf (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
        ((0 : OrdinaryTuple D).2 e) y = 0 := by
      cases ordinaryEndModel D δb δm e
      · rfl
      · exact smul_zero _
    rw [h, Matrix.mulVec_zero]
    rfl
  add_mem s t hs ht := by
    have hk := order_one_le hD
    rw [ordSrcSections_iff] at hs ht ⊢
    refine ⟨core_mem_add hD D.src k hs.1 ht.1, fun e => preS_add hk (hs.2.1 e) (ht.2.1 e),
      fun e => ?_⟩
    filter_upwards [hs.2.2 e, ht.2.2 e] with y h1 h2
    show s.1 _ _ + t.1 _ _ = _ *ᵥ srcExprOf _ _ _ (s.2 e + t.2 e) y
    rw [h1, h2, srcExprOf_add, Matrix.mulVec_add]
  smul_mem c s hs := by
    have hk := order_one_le hD
    rw [ordSrcSections_iff] at hs ⊢
    refine ⟨core_mem_smul D.src k c hs.1, fun e => preS_smul hk c (hs.2.1 e), fun e => ?_⟩
    filter_upwards [hs.2.2 e] with y h1
    show c • s.1 _ _ = _ *ᵥ srcExprOf _ _ _ (c • s.2 e) y
    rw [h1, srcExprOf_smul, Matrix.mulVec_smul]
  nrm_zero := by
    have hk := order_one_le hD
    rw [ordSrcNorm_eq, show (0 : OrdinaryTuple D).1 = 0 from rfl, core_norm_zero hD, zero_add]
    exact Finset.sum_eq_zero fun e _ => nrmS_zero hk
  nrm_add s t hs ht := by
    have hk := order_one_le hD
    rw [ordSrcSections_iff] at hs ht
    have h1 := core_norm_add hD D.src k hs.1 ht.1
    have h2 : (∑ e, nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k
          ((s + t).2 e)) ≤
        ∑ e, (nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k
            (s.2 e) +
          nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k
            (t.2 e)) :=
      Finset.sum_le_sum fun e _ => nrmS_add hk (hs.2.1 e) (ht.2.1 e)
    rw [Finset.sum_add_distrib] at h2
    rw [ordSrcNorm_eq, ordSrcNorm_eq, ordSrcNorm_eq, show (s + t).1 = s.1 + t.1 from rfl]
    linarith
  nrm_smul c s hs := by
    have hk := order_one_le hD
    rw [ordSrcSections_iff] at hs
    simp only [ordSrcNorm_eq]
    rw [show (c • s).1 = c • s.1 from rfl, core_norm_smul hD D.src k c hs.1, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => nrmS_smul hk c (hs.2.1 e)
  complete u hu hc := by
    have hk := order_one_le hD
    have hu' : ∀ n, _ := fun n => (ordSrcSections_iff D k δb δm (u n)).1 (hu n)
    have hterm : ∀ (s : OrdinaryTuple D) (e : D.E),
        nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k (s.2 e) ≤
          ordinarySrcNorm D k δb δm s := by
      intro s e
      rw [ordSrcNorm_eq]
      refine le_trans ?_ (le_add_of_nonneg_left (core_norm_nonneg _ _))
      exact Finset.single_le_sum (f := fun e => nrmS (ordinaryEndModel D δb δm e)
        (D.endData e).direction (D.endData e).start k (s.2 e))
        (fun _ _ => nrmS_nonneg _) (Finset.mem_univ e)
    obtain ⟨w, hw, hwlim, ns, hns, hwae⟩ := core_complete hD D.src hk (fun n => (u n).1)
      (fun n => (hu' n).1) (fun ε hε => by
        obtain ⟨M, hM⟩ := hc ε hε
        refine ⟨M, fun p q hp hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
        rw [ordSrcNorm_eq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => nrmS_nonneg _))
    have hend : ∀ e : D.E, ∃ g : PlaneCoord → ι → ℝ,
        PreS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k g ∧
        Tendsto (fun n => nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction
          (D.endData e).start k ((u n).2 e - g)) atTop (𝓝 0) ∧
        ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
          ∀ᵐ y ∂volume.restrict (stripOf (D.endData e).direction (D.endData e).start),
            Tendsto (fun j => srcExprOf (ordinaryEndModel D δb δm e) (D.endData e).direction
              (D.endData e).start ((u (ns (ms j))).2 e) y) atTop
              (𝓝 (srcExprOf (ordinaryEndModel D δb δm e) (D.endData e).direction
                (D.endData e).start g y)) := by
      intro e
      refine preS_complete hpb hD.order (fun n => (u n).2 e) (fun n => (hu' n).2.1 e)
        fun ε hε => ?_
      obtain ⟨M, hM⟩ := hc ε hε
      exact ⟨M, fun p q hp hq => lt_of_le_of_lt (hterm (u p - u q) e) (hM p q hp hq)⟩
    choose g hg hglim hgae using hend
    refine ⟨(w, g), ?_, ?_⟩
    · rw [ordSrcSections_iff]
      refine ⟨hw, hg, fun e => ?_⟩
      obtain ⟨ms, hms, hae⟩ := hgae e ns hns
      have hcol : (D.endData e).collar ⊆ stripOf (D.endData e).direction (D.endData e).start :=
        (D.endData e).collar_sub
      filter_upwards [ae_all_iff.2 fun n => (hu' n).2.2 e,
        ae_restrict_of_ae_restrict_of_subset hcol hae,
        ae_pullback_collar hD e (hwae (D.endData e).chartIdx)] with y h1 h2 h3
      have hR : Tendsto (fun j => (D.endData e).srcFrame y *ᵥ
          srcExprOf (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
            ((u (ns (ms j))).2 e) y) atTop (𝓝 ((D.endData e).srcFrame y *ᵥ
          srcExprOf (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
            (g e) y)) :=
        ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto _).comp h2
      exact tendsto_nhds_unique (h3.comp hms.tendsto_atTop) (hR.congr fun j => (h1 _).symm)
    · have h' := hwlim.add (tendsto_finset_sum (Finset.univ : Finset D.E) fun e _ => hglim e)
      rw [Finset.sum_const_zero, add_zero] at h'
      refine h'.congr fun n => ?_
      rw [ordSrcNorm_eq]
      rfl

/-- The ordinary target as a complete seminormed space of representatives. -/
def ordTgtData (hD : D.Admissible k δb δm) : SemiData (OrdinaryTuple D) where
  carrier := ordinaryTgtSections D k δb δm
  nrm := ordinaryTgtNorm D k δb δm
  zero_mem := by
    rw [ordTgtSections_iff]
    refine ⟨core_mem_zero D.tgt (k - 1), fun e => preT_zero,
      fun e => Eventually.of_forall fun y => ?_⟩
    have h : tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start
        ((0 : OrdinaryTuple D).2 e) y = 0 := by
      have := tgtExprOf_smul (dir := (D.endData e).direction) (N := (D.endData e).start)
        (D.endData e).spectral 0 (0 : PlaneCoord → ι → ℝ) y
      simpa using this
    rw [h, Matrix.mulVec_zero]
    rfl
  add_mem s t hs ht := by
    have hk := order_pred_one_le hD
    rw [ordTgtSections_iff] at hs ht ⊢
    refine ⟨core_mem_add hD D.tgt (k - 1) hs.1 ht.1, fun e => preT_add hk (hs.2.1 e) (ht.2.1 e),
      fun e => ?_⟩
    filter_upwards [hs.2.2 e, ht.2.2 e] with y h1 h2
    show s.1 _ _ + t.1 _ _ = _ *ᵥ tgtExprOf _ _ _ (s.2 e + t.2 e) y
    rw [h1, h2, tgtExprOf_add, Matrix.mulVec_add]
  smul_mem c s hs := by
    have hk := order_pred_one_le hD
    rw [ordTgtSections_iff] at hs ⊢
    refine ⟨core_mem_smul D.tgt (k - 1) c hs.1, fun e => preT_smul hk c (hs.2.1 e), fun e => ?_⟩
    filter_upwards [hs.2.2 e] with y h1
    show c • s.1 _ _ = _ *ᵥ tgtExprOf _ _ _ (c • s.2 e) y
    rw [h1, tgtExprOf_smul, Matrix.mulVec_smul]
  nrm_zero := by
    have hk := order_pred_one_le hD
    rw [ordTgtNorm_eq, show (0 : OrdinaryTuple D).1 = 0 from rfl, core_norm_zero hD, zero_add]
    exact Finset.sum_eq_zero fun e _ => nrmT_zero hk
  nrm_add s t hs ht := by
    have hk := order_pred_one_le hD
    rw [ordTgtSections_iff] at hs ht
    have h1 := core_norm_add hD D.tgt (k - 1) hs.1 ht.1
    have h2 : (∑ e, nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
          (k - 1) ((s + t).2 e)) ≤
        ∑ e, (nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
            (k - 1) (s.2 e) +
          nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
            (k - 1) (t.2 e)) :=
      Finset.sum_le_sum fun e _ => nrmT_add hk (hs.2.1 e) (ht.2.1 e)
    rw [Finset.sum_add_distrib] at h2
    rw [ordTgtNorm_eq, ordTgtNorm_eq, ordTgtNorm_eq, show (s + t).1 = s.1 + t.1 from rfl]
    linarith
  nrm_smul c s hs := by
    have hk := order_pred_one_le hD
    rw [ordTgtSections_iff] at hs
    simp only [ordTgtNorm_eq]
    rw [show (c • s).1 = c • s.1 from rfl, core_norm_smul hD D.tgt (k - 1) c hs.1, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => nrmT_smul hk c (hs.2.1 e)
  complete u hu hc := by
    have hk := order_pred_one_le hD
    have hu' : ∀ n, _ := fun n => (ordTgtSections_iff D k δb δm (u n)).1 (hu n)
    have hterm : ∀ (s : OrdinaryTuple D) (e : D.E),
        nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1)
          (s.2 e) ≤ ordinaryTgtNorm D k δb δm s := by
      intro s e
      rw [ordTgtNorm_eq]
      refine le_trans ?_ (le_add_of_nonneg_left (core_norm_nonneg _ _))
      exact Finset.single_le_sum (f := fun e => nrmT (ordinaryEndModel D δb δm e)
        (D.endData e).direction (D.endData e).start (k - 1) (s.2 e))
        (fun _ _ => nrmT_nonneg _) (Finset.mem_univ e)
    obtain ⟨w, hw, hwlim, ns, hns, hwae⟩ := core_complete hD D.tgt hk (fun n => (u n).1)
      (fun n => (hu' n).1) (fun ε hε => by
        obtain ⟨M, hM⟩ := hc ε hε
        refine ⟨M, fun p q hp hq => lt_of_le_of_lt ?_ (hM p q hp hq)⟩
        rw [ordTgtNorm_eq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => nrmT_nonneg _))
    have hend : ∀ e : D.E, ∃ g : PlaneCoord → ι → ℝ,
        PreT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1) g ∧
        Tendsto (fun n => nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction
          (D.endData e).start (k - 1) ((u n).2 e - g)) atTop (𝓝 0) ∧
        ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
          ∀ᵐ y ∂volume.restrict (stripOf (D.endData e).direction (D.endData e).start),
            Tendsto (fun j => tgtExprOf (D.endData e).spectral (D.endData e).direction
              (D.endData e).start ((u (ns (ms j))).2 e) y) atTop
              (𝓝 (tgtExprOf (D.endData e).spectral (D.endData e).direction
                (D.endData e).start g y)) := by
      intro e
      refine preT_complete (D.endData e).spectral (model_spec D δb δm e) hk (fun n => (u n).2 e)
        (fun n => (hu' n).2.1 e) fun ε hε => ?_
      obtain ⟨M, hM⟩ := hc ε hε
      exact ⟨M, fun p q hp hq => lt_of_le_of_lt (hterm (u p - u q) e) (hM p q hp hq)⟩
    choose g hg hglim hgae using hend
    refine ⟨(w, g), ?_, ?_⟩
    · rw [ordTgtSections_iff]
      refine ⟨hw, hg, fun e => ?_⟩
      obtain ⟨ms, hms, hae⟩ := hgae e ns hns
      have hcol : (D.endData e).collar ⊆ stripOf (D.endData e).direction (D.endData e).start :=
        (D.endData e).collar_sub
      filter_upwards [ae_all_iff.2 fun n => (hu' n).2.2 e,
        ae_restrict_of_ae_restrict_of_subset hcol hae,
        ae_pullback_collar hD e (hwae (D.endData e).chartIdx)] with y h1 h2 h3
      have hR : Tendsto (fun j => (D.endData e).tgtFrame y *ᵥ
          tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start
            ((u (ns (ms j))).2 e) y) atTop (𝓝 ((D.endData e).tgtFrame y *ᵥ
          tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start
            (g e) y)) :=
        ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto _).comp h2
      exact tendsto_nhds_unique (h3.comp hms.tendsto_atTop) (hR.congr fun j => (h1 _).symm)
    · have h' := hwlim.add (tendsto_finset_sum (Finset.univ : Finset D.E) fun e _ => hglim e)
      rw [Finset.sum_const_zero, add_zero] at h'
      refine h'.congr fun n => ?_
      rw [ordTgtNorm_eq]
      rfl

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
