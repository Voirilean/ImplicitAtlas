import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.Connection
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.Abstract
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Estimates
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Proof

/-!
# Compactness of the zero-order difference `D - D₀`

Shows that for `D` acting as `B.localOperator` and `D₀` acting as `(splitBundle B hHol hSF).localOperator`,
the difference `D - D₀` acts a.e. on every chart core as multiplication by `- splitZ`, and is
therefore a compact operator `W →L[ℝ] Y` by Rellich compactness (`exists_cauchy_subseq`) and the
smooth multiplier bound (`chartVec_mul_le`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (chartCalculus HasSmoothChartInverse)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary (compact_of_seq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue
  (LocalSource exists_cauchy_subseq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted (chartVec_mul_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity (chart_inverse)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (SmoothOnAll)
open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal Topology ContDiff

section CompactDiff

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Γ.N A ι)

omit [DecidableEq ι] in
private theorem locallyIntegrableOn_proj {U : Set PlaneCoord} {u : PlaneCoord → ι → ℝ}
    (hu : LocallyIntegrableOn u U volume) (j : ι) :
    LocallyIntegrableOn (fun x => u x j) U volume := fun x hx => by
  obtain ⟨s, hs, hint⟩ := hu x hx
  exact ⟨s, hs, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).integrable_comp hint⟩

private theorem integrableOn_mul_adjointTest {U : Set PlaneCoord} (hU : IsOpen U)
    {L : ChartFirstOrder ι} (hL : L.SmoothEllipticOn U) {u : PlaneCoord → ι → ℝ}
    (hu : LocallyIntegrableOn u U volume) {ψ : PlaneCoord → ℝ} (hψ : IsChartTestFunction U ψ)
    (b j : ι) :
    IntegrableOn (fun x => u x j * L.adjointTest b ψ x j) U volume := by
  have hK : IsCompact (tsupport ψ) := hψ.2.1
  have hKU : tsupport ψ ⊆ U := hψ.2.2
  have hu_j : LocallyIntegrableOn (fun x => u x j) U volume := locallyIntegrableOn_proj hu j
  have hfun : (fun x => L.adjointTest b ψ x j) =
      fun x => L.B x b j * ψ x - ∑ d : Fin 2, fderiv ℝ (fun y => L.A y d b j * ψ y) x (planeDir d) := by
    ext x
    simp [ChartFirstOrder.adjointTest, ChartFirstOrder.formalAdjoint]
  have hcont : ContinuousOn (fun x => L.adjointTest b ψ x j) U := by
    rw [hfun]
    have hB : ContinuousOn (fun x => L.B x b j * ψ x) U :=
      (hL.2.1 b j 0).continuousOn.mul (hψ.1 0).continuous.continuousOn
    have hA : ContinuousOn (fun x => ∑ d : Fin 2, fderiv ℝ (fun y => L.A y d b j * ψ y) x (planeDir d)) U := by
      refine continuousOn_finset_sum _ fun d _ => ?_
      have hcd : ContDiffOn ℝ 1 (fun y => L.A y d b j * ψ y) U :=
        (hL.1 d b j 1).mul (hψ.1 1).contDiffOn
      exact (hcd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    exact hB.sub hA
  have h2 : IntegrableOn (fun x => u x j * L.adjointTest b ψ x j) (tsupport ψ) volume :=
    (hu_j.integrableOn_compact_subset hKU hK).mul_continuousOn (hcont.mono hKU) hK
  refine h2.of_forall_diff_eq_zero hU.measurableSet fun x hx => ?_
  have hψ0 : ψ =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hx.2) fun y hy =>
      image_eq_zero_of_nmem_tsupport hy
  have hψx : ψ x = 0 := hψ0.self_of_nhds
  have hfd : ∀ d : Fin 2, fderiv ℝ (fun y => L.A y d b j * ψ y) x = 0 := fun d => by
    have hev : (fun y => L.A y d b j * ψ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      hψ0.mono fun y hy => by simp [hy]
    rw [hev.fderiv_eq]; simp
  simp [ChartFirstOrder.adjointTest, ChartFirstOrder.formalAdjoint, hψx, hfd]

/-- On every chart core, `RY.sec ((D - D₀) ξ) a` agrees almost everywhere with
`x ↦ (- splitZ a x) *ᵥ RW.sec ξ a x`. -/
theorem sec_sub_ae_eq (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    {k : ℕ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    {D D₀ : W →L[ℝ] Y} (hD : ActsAsOperator B k RW RY D)
    (hD₀ : ActsAsOperator (splitBundle B hHol hSF) k RW RY D₀) (ξ : W) (a : A) :
    RY.sec ((D - D₀) ξ) a =ᵐ[volume.restrict (B.S.core a)]
      fun x => (- splitZ B d τ hSF a x).mulVec (RW.sec ξ a x) := by
  set U := B.S.core a
  have hU : IsOpen U := B.S.isOpen_core a
  have hsub : U ⊆ (B.S.chart a).target := subset_closure.trans (B.S.relCompact_core a).2
  set u := RW.sec ξ a
  set η := RY.sec (D ξ) a
  set η₀ := RY.sec (D₀ ξ) a
  have hcomp : ∀ b : ι, (fun x => η x b - η₀ x b + (splitZ B d τ hSF a x).mulVec (u x) b) =ᵐ[volume.restrict U] 0 := by
    intro b
    have hZcont : ∀ j, ContinuousOn (fun x => splitZ B d τ hSF a x b j) U := fun j =>
      ((contDiffOn_pi.mp (contDiffOn_pi.mp (splitZ_smooth B hHol hSF 0 a) b) j).mono hsub).continuousOn
    have hu_loc : ∀ j, LocallyIntegrableOn (fun x => u x j) U volume := fun j =>
      locallyIntegrableOn_proj (hD ξ a).1 j
    have hη_loc : LocallyIntegrableOn (fun x => η x b) U volume :=
      locallyIntegrableOn_proj (hD ξ a).2.1 b
    have hη₀_loc : LocallyIntegrableOn (fun x => η₀ x b) U volume :=
      locallyIntegrableOn_proj (hD₀ ξ a).2.1 b
    have hZu_loc : LocallyIntegrableOn (fun x => (splitZ B d τ hSF a x).mulVec (u x) b) U volume := by
      have hterm : ∀ j, LocallyIntegrableOn (fun x => splitZ B d τ hSF a x b j * u x j) U volume := by
        intro j x hx
        obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
        refine ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), ?_⟩
        have h1 := ((hu_loc j).integrableOn_compact_subset hball (isCompact_closedBall x r)).mul_continuousOn
          ((hZcont j).mono hball) (isCompact_closedBall x r)
        exact h1.congr_fun (fun y _ => mul_comm _ _) measurableSet_closedBall
      have hsum : LocallyIntegrableOn (fun x => ∑ j : ι, splitZ B d τ hSF a x b j * u x j) U volume := by
        intro x hx
        have hterm' : ∀ j : ι, ∃ s ∈ 𝓝[U] x, IntegrableOn (fun y => splitZ B d τ hSF a y b j * u y j) s volume :=
          fun j => hterm j x hx
        choose s hs hi using hterm'
        refine ⟨⋂ j, s j, Filter.iInter_mem.mpr hs, ?_⟩
        exact integrable_finset_sum _ fun j _ => (hi j).mono_set (iInter_subset s j)
      simpa [Matrix.mulVec, dotProduct] using hsum
    have hloc : LocallyIntegrableOn (fun x => η x b - η₀ x b + (splitZ B d τ hSF a x).mulVec (u x) b) U volume :=
      (hη_loc.sub hη₀_loc).add hZu_loc
    have key : ∀ ψ : PlaneCoord → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ U →
        ∫ x, ψ x • (η x b - η₀ x b + (splitZ B d τ hSF a x).mulVec (u x) b) ∂volume = 0 := by
      intro ψ hψ hc hs
      have htest : IsChartTestFunction U ψ := ⟨contDiff_infty.mp hψ, hc, hs⟩
      have e1 : (B.localOperator a).defect U u η b ψ = 0 := (hD ξ a).2.2 b ψ htest
      have e2 : ((splitBundle B hHol hSF).localOperator a).defect U u η₀ b ψ = 0 := (hD₀ ξ a).2.2 b ψ htest
      have iη : IntegrableOn (fun x => η x b * ψ x) U volume := htest.integrableOn_mul hU hη_loc
      have iη₀ : IntegrableOn (fun x => η₀ x b * ψ x) U volume := htest.integrableOn_mul hU hη₀_loc
      have iL1 : IntegrableOn (fun x => ∑ j, u x j * (B.localOperator a).adjointTest b ψ x j) U volume :=
        integrable_finset_sum _ fun j _ =>
          integrableOn_mul_adjointTest hU (B.localOperator_smoothElliptic a) (hD ξ a).1 htest b j
      have iL2 : IntegrableOn (fun x => ∑ j, u x j * ((splitBundle B hHol hSF).localOperator a).adjointTest b ψ x j) U volume :=
        integrable_finset_sum _ fun j _ =>
          integrableOn_mul_adjointTest hU ((splitBundle B hHol hSF).localOperator_smoothElliptic a)
            (hD ξ a).1 htest b j
      have hdiff_adj : ∀ x ∈ U,
          (∑ j, u x j * ((splitBundle B hHol hSF).localOperator a).adjointTest b ψ x j) -
          (∑ j, u x j * (B.localOperator a).adjointTest b ψ x j) =
          (splitZ B d τ hSF a x).mulVec (u x) b * ψ x := by
        intro x hx
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j, u x j * ((splitBundle B hHol hSF).localOperator a).adjointTest b ψ x j -
            u x j * (B.localOperator a).adjointTest b ψ x j =
            splitZ B d τ hSF a x b j * u x j * ψ x := fun j => by
          have hB := congrFun (congrFun (splitBundle_localOperator_B B hHol hSF a (hsub hx)) b) j
          simp only [Matrix.add_apply] at hB
          have hAeq : ((splitBundle B hHol hSF).localOperator a).A = (B.localOperator a).A := rfl
          simp only [ChartFirstOrder.adjointTest, ChartFirstOrder.formalAdjoint, hAeq,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hB]
          ring
        simp_rw [hterm, ← Finset.sum_mul, Matrix.mulVec, dotProduct]
      have hz : ∀ x ∉ U, ψ x • (η x b - η₀ x b + (splitZ B d τ hSF a x).mulVec (u x) b) = 0 := by
        intro x hx
        have : ψ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx (hs hh)
        simp [this]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      have hsub_int : ∫ x in U, (splitZ B d τ hSF a x).mulVec (u x) b * ψ x =
          (∫ x in U, ∑ j, u x j * ((splitBundle B hHol hSF).localOperator a).adjointTest b ψ x j) -
          (∫ x in U, ∑ j, u x j * (B.localOperator a).adjointTest b ψ x j) := by
        rw [← integral_sub iL2 iL1]
        exact setIntegral_congr_fun hU.measurableSet fun x hx => (hdiff_adj x hx).symm
      have hZu_int : IntegrableOn (fun x => (splitZ B d τ hSF a x).mulVec (u x) b * ψ x) U volume :=
        htest.integrableOn_mul hU hZu_loc
      have iηsub : IntegrableOn (fun x => η x b * ψ x - η₀ x b * ψ x) U volume := iη.sub iη₀
      have hcongr : ∀ x ∈ U, ψ x • (η x b - η₀ x b + (splitZ B d τ hSF a x).mulVec (u x) b) =
          (η x b * ψ x - η₀ x b * ψ x) + (splitZ B d τ hSF a x).mulVec (u x) b * ψ x := by
        intro x _; simp only [smul_eq_mul]; ring
      rw [setIntegral_congr_fun hU.measurableSet hcongr, integral_add iηsub hZu_int,
        integral_sub iη iη₀, hsub_int]
      simp only [ChartFirstOrder.defect, nodeDefectPairing] at e1 e2
      linarith
    exact (ae_restrict_iff' hU.measurableSet).mpr
      (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key)
  have hall : ∀ᵐ x ∂volume.restrict U, ∀ b : ι,
      η x b - η₀ x b + (splitZ B d τ hSF a x).mulVec (u x) b = 0 :=
    ae_all_iff.mpr hcomp
  filter_upwards [hall] with x hx
  have hsec : RY.sec ((D - D₀) ξ) a x = η x - η₀ x := by
    show RY.sec (D ξ - D₀ ξ) a x = _
    rw [map_sub]; rfl
  rw [hsec]
  ext b
  simp only [Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply]
  linarith [hx b]

/-- Every bounded sequence in `W` satisfies `LocalSource` on every chart core. -/
private theorem localSource_core {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (RW : SobolevRealization B.S B.T k 2 W) (ξ : ℕ → W) (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (a : A) (z : PlaneCoord) (hz : z ∈ closure (B.S.core a)) :
    LocalSource k (B.S.core a) (fun n => RW.sec (ξ n) a) z := by
  have hz_t : z ∈ (B.S.chart a).target := (B.S.relCompact_core a).2 hz
  set x : Γ.N := (B.S.chart a).symm z
  obtain ⟨b, hxb_s, hxb_c⟩ := B.S.core_cover x
  obtain ⟨_, c₂, _, hc₂pos, hnorm⟩ := RW.norm_equiv
  let Ω : Set PlaneCoord := B.S.overlap a b ∩ (B.S.change a b) ⁻¹' (B.S.core b)
  have hΩ_ov : Ω ⊆ B.S.overlap a b := inter_subset_left
  have hch_cont : ContinuousOn (B.S.change a b) (B.S.overlap a b) :=
    (B.smoothAtlas 0 a b).continuousOn
  have hΩ_open : IsOpen Ω := hch_cont.isOpen_inter_preimage (B.hasOpenOverlaps a b) (B.S.isOpen_core b)
  have hz_ov : z ∈ B.S.overlap a b := ⟨hz_t, hxb_s⟩
  have hz_Ω : z ∈ Ω := ⟨hz_ov, hxb_c⟩
  refine ⟨B.S.core b, fun n => RW.sec (ξ n) b, c₂, Ω, B.S.change a b,
    fun y => B.T.trans b a ((B.S.chart a).symm y),
    B.S.isOpen_core b, fun n => (RW.mem (ξ n)).2 b, fun n => ?_,
    hΩ_open, hz_Ω, fun r => (B.smoothAtlas r a b).mono hΩ_ov,
    chart_inverse B.S B.hasOpenOverlaps B.smoothAtlas a b hΩ_open hΩ_ov,
    fun y hy => hy.2, fun r => ?_, fun n => ?_⟩
  · have hle : chartSobolevNormVec (B.S.core b) k 2 (RW.sec (ξ n) b) ≤
        sobolevNorm B.S k 2 (RW.sec (ξ n)) :=
      Finset.single_le_sum (f := fun c => chartSobolevNormVec (B.S.core c) k 2 (RW.sec (ξ n) c))
        (fun c _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
    have h1 := (hnorm (ξ n)).2
    have h2 : c₂ * ‖ξ n‖ ≤ c₂ := by nlinarith [hξ n]
    linarith
  · have hTba : ContDiffOn ℝ r (fun w i j => B.T.trans b a ((B.S.chart b).symm w) i j) (B.S.overlap b a) :=
      B.smoothT r b a
    have hby : ∀ {y}, y ∈ Ω → (B.S.chart a).symm y ∈ (B.S.chart b).source := fun hy => hy.1.2
    have hmap : MapsTo (B.S.change a b) Ω (B.S.overlap b a) := fun y hy =>
      ⟨(B.S.chart b).map_source (hby hy), by
        show (B.S.chart b).symm ((B.S.chart b) ((B.S.chart a).symm y)) ∈ (B.S.chart a).source
        rw [(B.S.chart b).left_inv (hby hy)]; exact (B.S.chart a).map_target hy.1.1⟩
    have hcomp := hTba.comp ((B.smoothAtlas r a b).mono hΩ_ov) hmap
    refine hcomp.congr fun y hy => ?_
    ext i j
    simp only [Function.comp_apply, ChartSystem.change, (B.S.chart b).left_inv (hby hy)]
  · have hcompat := (RW.mem (ξ n)).1 a b
    have hsub : Ω ∩ B.S.core a ⊆ B.S.overlap a b := inter_subset_left.trans hΩ_ov
    have hcompat' := ae_restrict_of_ae_restrict_of_subset hsub hcompat
    filter_upwards [hcompat', ae_restrict_mem (hΩ_open.inter (B.S.isOpen_core a)).measurableSet] with y hy hyΩ
    have hxa : (B.S.chart a).symm y ∈ (B.S.chart a).source := (B.S.chart a).map_target hyΩ.1.1.1
    have hxb : (B.S.chart a).symm y ∈ (B.S.chart b).source := hyΩ.1.1.2
    have hinv : B.T.trans b a ((B.S.chart a).symm y) * B.T.trans a b ((B.S.chart a).symm y) = 1 := by
      rw [B.T.trans_comp a b a _ hxa hxb hxa, B.T.trans_self a _ hxa]
    have := congrArg (B.T.trans b a ((B.S.chart a).symm y)).mulVec hy
    simpa [Matrix.mulVec_mulVec, hinv] using this.symm

/-- `D - D₀` is a compact operator `W →L[ℝ] Y`. -/
theorem isCompactOperator_sub (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    {k : ℕ} (hk : IsStandingOrder k)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    {D D₀ : W →L[ℝ] Y} (hD : ActsAsOperator B k RW RY D)
    (hD₀ : ActsAsOperator (splitBundle B hHol hSF) k RW RY D₀) :
    IsCompactOperator (D - D₀) := by
  have hk1 : 1 ≤ k := by unfold IsStandingOrder at hk; omega
  have hkm1 : 1 ≤ k - 1 := by unfold IsStandingOrder at hk; omega
  have hexp : IsSobolevExponent (2 : ℝ≥0∞) := by
    unfold IsSobolevExponent; constructor <;> norm_num
  have hKmul : ∀ a : A, ∃ K : ℝ, 0 ≤ K ∧ ∀ f : PlaneCoord → ι → ℝ,
      IsChartSobolevVec (B.S.core a) (k - 1) 2 f →
      chartSobolevNormVec (B.S.core a) (k - 1) 2 (fun x => (- splitZ B d τ hSF a x).mulVec (f x)) ≤
        K * chartSobolevNormVec (B.S.core a) (k - 1) 2 f := by
    intro a
    have hsub : closure (B.S.core a) ⊆ (B.S.chart a).target := (B.S.relCompact_core a).2
    have hZneg : ∀ (m : ℕ) (i j : ι),
        ContDiffOn ℝ m (fun y => (- splitZ B d τ hSF a y) i j) (B.S.chart a).target := fun m i j =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp (splitZ_smooth B hHol hSF m a) i) j).neg
    refine chartVec_mul_le (B.S.isOpen_core a) hkm1
      (fun i j m => (hZneg m i j).mono (subset_closure.trans hsub)) fun i j => ?_
    have hbdd_m : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B.S.core a,
        ‖iteratedFDeriv ℝ m (fun y => (- splitZ B d τ hSF a y) i j) x‖ ≤ C := by
      intro m
      have hcont : ContinuousOn (iteratedFDeriv ℝ m (fun y => (- splitZ B d τ hSF a y) i j))
          (B.S.chart a).target := fun x hx =>
        (((hZneg m i j).contDiffAt ((B.S.isOpen_target a).mem_nhds hx)).iteratedFDeriv_right
          (m := 0) (i := m) (by simp)).continuousAt.continuousWithinAt
      obtain ⟨C, hC⟩ := ((B.S.relCompact_core a).1.image_of_continuousOn
        (hcont.norm.mono hsub)).isBounded.subset_closedBall 0
      refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
      have hmem := hC ⟨x, subset_closure hx, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hmem
      exact hmem.trans (le_max_left _ _)
    choose Cm hCm0 hCm using hbdd_m
    refine ⟨∑ m ∈ Finset.range k, Cm m, Finset.sum_nonneg fun m _ => hCm0 m, fun m hm x hx => ?_⟩
    exact (hCm m x hx).trans (Finset.single_le_sum (fun m' _ => hCm0 m')
      (Finset.mem_range.mpr (by omega)))
  choose K hK0 hK using hKmul
  obtain ⟨c₁, _, hc₁pos, _, hRYnorm⟩ := RY.norm_equiv
  refine compact_of_seq (D - D₀) fun ξ hξ => ?_
  obtain ⟨φ, hφ_mono, hφ⟩ := exists_cauchy_subseq hk1 B.S.core B.S.isOpen_core
    (fun a => (B.S.relCompact_core a).1) (fun a n => RW.sec (ξ n) a)
    (fun a z hz => localSource_core B RW ξ hξ a z hz)
  refine ⟨φ, hφ_mono, Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  let Mtot : ℝ := (∑ a : A, K a) + 1
  have hMpos : 0 < Mtot := by
    have : 0 ≤ ∑ a : A, K a := Finset.sum_nonneg fun a _ => hK0 a
    dsimp only [Mtot]; linarith
  have hδpos : 0 < c₁ * ε / Mtot := by positivity
  have hN_each : ∀ a : A, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      chartSobolevNormVec (B.S.core a) (k - 1) 2 (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) <
        c₁ * ε / Mtot := fun a => hφ a (c₁ * ε / Mtot) hδpos
  choose Na hNa using hN_each
  refine ⟨Finset.univ.sup Na, fun i hi j hj => ?_⟩
  have hdist : dist ((D - D₀) (ξ (φ i))) ((D - D₀) (ξ (φ j))) =
      ‖(D - D₀) (ξ (φ i) - ξ (φ j))‖ := by
    rw [dist_eq_norm, ← map_sub]
  rw [hdist]
  have h1 := (hRYnorm ((D - D₀) (ξ (φ i) - ξ (φ j)))).1
  have h2 : sobolevNorm B.S (k - 1) 2 (RY.sec ((D - D₀) (ξ (φ i) - ξ (φ j)))) ≤
      ∑ a : A, K a * chartSobolevNormVec (B.S.core a) (k - 1) 2
        (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hae := sec_sub_ae_eq B hHol hSF RW RY hD hD₀ (ξ (φ i) - ξ (φ j)) a
    have hsec_eq : RW.sec (ξ (φ i) - ξ (φ j)) a = RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a := by
      rw [map_sub]; rfl
    have hnorm_eq : chartSobolevNormVec (B.S.core a) (k - 1) 2
        (RY.sec ((D - D₀) (ξ (φ i) - ξ (φ j))) a) =
        chartSobolevNormVec (B.S.core a) (k - 1) 2
          (fun x => (- splitZ B d τ hSF a x).mulVec ((RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) x)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hae_b : (fun x => RY.sec ((D - D₀) (ξ (φ i) - ξ (φ j))) a x b) =ᵐ[volume.restrict (B.S.core a)]
          fun x => ((- splitZ B d τ hSF a x).mulVec ((RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) x)) b := by
        filter_upwards [hae] with x hx
        rw [hx, hsec_eq]
      exact (chartCalculus.1 (B.S.core a) (B.S.isOpen_core a) (k - 1) 2 hexp _ _ hae_b
        ((RY.mem ((D - D₀) (ξ (φ i) - ξ (φ j)))).2 a b)).2.2
    rw [hnorm_eq]
    have hsob : IsChartSobolevVec (B.S.core a) (k - 1) 2 (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a) := by
      rw [← hsec_eq]
      intro b
      obtain ⟨G, hG⟩ := (RW.mem (ξ (φ i) - ξ (φ j))).2 a b
      refine ⟨G, fun ab hab => hG ab ?_⟩
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      omega
    exact hK a _ hsob
  have h3 : (∑ a : A, K a * chartSobolevNormVec (B.S.core a) (k - 1) 2
      (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a)) < c₁ * ε := by
    have hle : (∑ a : A, K a * chartSobolevNormVec (B.S.core a) (k - 1) 2
        (RW.sec (ξ (φ i)) a - RW.sec (ξ (φ j)) a)) ≤ (∑ a : A, K a) * (c₁ * ε / Mtot) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      have hia : Na a ≤ i := le_trans (Finset.le_sup (f := Na) (Finset.mem_univ a)) hi
      have hja : Na a ≤ j := le_trans (Finset.le_sup (f := Na) (Finset.mem_univ a)) hj
      exact mul_le_mul_of_nonneg_left (hNa a i j hia hja).le (hK0 a)
    have hlt : (∑ a : A, K a) * (c₁ * ε / Mtot) < Mtot * (c₁ * ε / Mtot) :=
      mul_lt_mul_of_pos_right (by dsimp only [Mtot]; linarith) hδpos
    have heq : Mtot * (c₁ * ε / Mtot) = c₁ * ε := mul_div_cancel₀ _ (ne_of_gt hMpos)
    linarith
  have h4 : c₁ * ‖(D - D₀) (ξ (φ i) - ξ (φ j))‖ < c₁ * ε := lt_of_le_of_lt (h1.trans h2) h3
  exact lt_of_mul_lt_mul_left h4 hc₁pos.le

end CompactDiff

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence
end
