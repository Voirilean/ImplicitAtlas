import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneMollify
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.AnnihilatorGlobal
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PairingLocal

/-!
# Surjectivity of the global pairing onto annihilators of `range D`

Proves `pairing_surjective_annihilator`: for every continuous linear functional `Λ : Y →L[ℝ] ℝ`
vanishing on `range D`, the global dual differential `annihilatorDual` satisfies
`pairing hHol C RY (annihilatorDual ...) = Λ`.

The proof decomposes any `η : Y` via the smooth partition of unity `C.χ_ext`, mollifies each
localized chart component in `W^{k-1,2}(ball (C.c j) (4 * C.r j))`, pushes the smooth
approximants to `Y` via `pushY`, applies `pairing_pushY` + `localDensity_annihilatorDual` +
`annihilator_pushY_eq_integral`, and passes to the limit as `ε → 0⁺` via `glue_bound` and
`RY.norm_equiv`.
-/

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology Manifold ContDiff BigOperators Classical ENNReal Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

local instance (priority := high) instT2PlaneCoordSurj : T2Space PlaneCoord := planeCoord_t2

section SobolevHelpers

private lemma isSobolevExponent_two' : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, by simp⟩

private lemma chartWeakDerivWord_mono' {U V : Set PlaneCoord} (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ),
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hVU le_rfl) h
  | v :: w, f, g, ⟨h, hw, hd⟩ =>
      ⟨h, chartWeakDerivWord_mono' hVU w f h hw,
        ⟨hd.1.mono_set hVU, hd.2.1.mono_set hVU, fun φ hφ => by
          have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
          have hts : ∀ x ∉ V, fderiv ℝ φ x v = 0 ∧ φ x = 0 := fun x hx =>
            ⟨by
              have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
                not_mem_tsupport_iff_eventuallyEq.1 fun h' => hx (hφ.2.2 h')
              rw [h0.fderiv_eq, fderiv_const_apply]; rfl,
             image_eq_zero_of_nmem_tsupport fun h' => hx (hφ.2.2 h')⟩
          have e1 : ∫ x in V, h x * fderiv ℝ φ x v = ∫ x in U, h x * fderiv ℝ φ x v := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                  rw [(hts x hx).1, mul_zero]),
                setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                  rw [(hts x fun hv => hx (hVU hv)).1, mul_zero])]
          have e2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                  rw [(hts x hx).2, mul_zero]),
                setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                  rw [(hts x fun hv => hx (hVU hv)).2, mul_zero])]
          rw [e1, e2]
          exact hd.2.2 φ hφU⟩⟩

private lemma isChartSobolev_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) : IsChartSobolev V m 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => ⟨chartWeakDerivWord_mono' hVU _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩

private lemma chartSobolevNorm_eq_jet {W : Set PlaneCoord} (hW : IsOpen W) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet W m 2 f G) :
    chartSobolevNorm W m 2 f = (chartJetNormPow W m 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae W hW m 2 f G hG]

private lemma chartSobolevNorm_sum_le {α : Type*} (s : Finset α) {W : Set PlaneCoord}
    (hW : IsOpen W) {m : ℕ} (f : α → PlaneCoord → ℝ)
    (hf : ∀ j ∈ s, IsChartSobolev W m 2 (f j)) :
    IsChartSobolev W m 2 (fun x => ∑ j ∈ s, f j x) ∧
      chartSobolevNorm W m 2 (fun x => ∑ j ∈ s, f j x) ≤
        ∑ j ∈ s, chartSobolevNorm W m 2 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : HasChartWeakJet W m 2 (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := zeroJet W m 2
    refine ⟨⟨_, hz⟩, ?_⟩
    rw [chartSobolevNorm_eq_jet hW hz]
    refine (jetNormBounds W hW m 2 isSobolevExponent_two' (fun _ _ => (0 : ℝ))
      (fun _ _ => Memℒp.zero)).2.trans ?_
    refine Finset.sum_nonpos fun ab _ => ?_
    have e : (fun _ : PlaneCoord => (0 : ℝ)) = 0 := rfl
    rw [e]; simp
  | insert ha ih =>
    rename_i a s
    obtain ⟨h1, h2⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have h0 := hf a (Finset.mem_insert_self _ _)
    obtain ⟨G0, hG0⟩ := h0
    obtain ⟨G1, hG1⟩ := h1
    have hadd := addJet W hW m 2 isSobolevExponent_two' _ _ _ _ hG0 hG1
    simp only [Finset.sum_insert ha]
    refine ⟨⟨_, hadd⟩, ?_⟩
    rw [chartSobolevNorm_eq_jet hW hadd, chartSobolevNorm_eq_jet hW hG0]
    refine (jetNormAdd W hW m 2 isSobolevExponent_two' G0 G1
      (fun ab hab => (hG0 ab hab).2) (fun ab hab => (hG1 ab hab).2)).trans ?_
    rw [← chartSobolevNorm_eq_jet hW hG1]
    exact add_le_add le_rfl h2

private lemma chartSobolevNormVec_sum_le {α ι : Type*} [Fintype ι] (s : Finset α)
    {W : Set PlaneCoord} (hW : IsOpen W) {m : ℕ} (f : α → PlaneCoord → ι → ℝ)
    (hf : ∀ j ∈ s, IsChartSobolevVec W m 2 (f j)) :
    chartSobolevNormVec W m 2 (fun x => ∑ j ∈ s, f j x) ≤
      ∑ j ∈ s, chartSobolevNormVec W m 2 (f j) := by
  unfold chartSobolevNormVec
  calc ∑ i : ι, chartSobolevNorm W m 2 (fun x => (∑ j ∈ s, f j x) i)
      = ∑ i : ι, chartSobolevNorm W m 2 (fun x => ∑ j ∈ s, f j x i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; funext x; exact Finset.sum_apply i s (fun j => f j x)
    _ ≤ ∑ i : ι, ∑ j ∈ s, chartSobolevNorm W m 2 (fun x => f j x i) :=
        Finset.sum_le_sum fun i _ => (chartSobolevNorm_sum_le s hW (fun j x => f j x i)
          (fun j hj => hf j hj i)).2
    _ = ∑ j ∈ s, ∑ i : ι, chartSobolevNorm W m 2 (fun x => f j x i) := Finset.sum_comm

private lemma isChartSobolev_sub {W : Set PlaneCoord} (hW : IsOpen W) {m : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev W m 2 f) (hg : IsChartSobolev W m 2 g) :
    IsChartSobolev W m 2 (fun x => f x - g x) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  have hneg : HasChartWeakJet W m 2 (fun x => (-1 : ℝ) * g x) (fun ab x => (-1 : ℝ) * G ab x) :=
    smulJet W m 2 (-1) g G hG
  have hadd := addJet W hW m 2 isSobolevExponent_two' _ _ _ _ hF hneg
  have heq : (fun x => f x - g x) = (fun x => f x + (-1 : ℝ) * g x) := by
    funext x; ring
  rw [heq]
  exact ⟨fun ab x => F ab x + (-1 : ℝ) * G ab x, hadd⟩

private lemma locallyIntegrableOn_of_isChartSobolev_ball {c : PlaneCoord} {r : ℝ} {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev (ball c r) m 2 f) :
    LocallyIntegrableOn f (ball c r) volume := by
  have hfin : volume (ball c r) < ⊤ := by
    rw [EuclideanSpace.volume_ball]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  haveI : IsFiniteMeasure (volume.restrict (ball c r)) := ⟨by
    rwa [Measure.restrict_apply_univ]⟩
  have hint : IntegrableOn f (ball c r) volume :=
    (memℒp_of_isChartSobolev hf).integrable one_le_two
  exact fun _ _ => ⟨ball c r, self_mem_nhdsWithin, hint⟩

end SobolevHelpers

section AnnihilatorSurj

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}
  {k : ℕ} {W Y : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Every continuous annihilator `Λ : Y →L[ℝ] ℝ` of `range D` is represented by `annihilatorDual`
under the global pairing `pairing hHol C RY`. -/
theorem pairing_surjective_annihilator (hHol : HolomorphicCharts Γ B)
    (hSplit : SplitFrames Γ B d τ)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k) (C : SplitBallCover B d τ)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0) :
    pairing hHol C RY (annihilatorDual hHol hSplit hKill hk RW RY D hD Λ hΛ) = Λ := by
  let g := annihilatorDual hHol hSplit hKill hk RW RY D hD Λ hΛ
  ext η
  let U : C.t → Set PlaneCoord := fun j => ball (C.c j) (4 * C.r j)
  let K : C.t → Set PlaneCoord := fun j => closedBall (C.c j) (2 * C.r j)
  let u : C.t → PlaneCoord → ι → ℝ := fun j x => C.χ_ext j x • RY.sec η (C.a j) x
  have hKU : ∀ j, K j ⊆ U j := fun j => closedBall_subset_ball (by linarith [C.hr j])
  have hUP : ∀ j, U j ⊆ (C.P j).coordOpen := fun j => ball_subset_closedBall.trans (C.hsub j)
  have hUc : ∀ j, U j ⊆ B.S.core (C.a j) := fun j => (hUP j).trans (C.P j).coordOpen_sub_core
  have hrel : ∀ j, IsChartRelCompact (U j) (B.S.core (C.a j)) := fun j =>
    ⟨(isCompact_closedBall (C.c j) (4 * C.r j)).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_ball),
      (closure_minimal ball_subset_closedBall isClosed_ball).trans (C.hsubCore j)⟩
  have hu_sob : ∀ j, IsChartSobolevVec (U j) (k - 1) 2 (u j) := by
    intro j
    let M : PlaneCoord → Matrix ι ι ℝ := fun x => C.χ_ext j x • (1 : Matrix ι ι ℝ)
    have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun x i l => M x i l) (B.S.core (C.a j)) := by
      intro r
      rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro l
      have hcd : ContDiff ℝ r (C.χ_ext j) :=
        (C.χ_ext_contDiff j).of_le (WithTop.coe_le_coe.mpr le_top)
      have heq : (fun x => M x i l) = fun x => C.χ_ext j x * (1 : Matrix ι ι ℝ) i l := by
        funext x; simp [M, Matrix.smul_apply, smul_eq_mul]
      rw [heq]
      exact (hcd.mul contDiff_const).contDiffOn
    obtain ⟨_, _, hmul⟩ := matrixMultiplier ι (B.S.core (C.a j)) (B.S.isOpen_core (C.a j)) M hM
      (k - 1) 2 isSobolevExponent_two' (U j) isOpen_ball (hrel j)
    have hsecU : IsChartSobolevVec (U j) (k - 1) 2 (RY.sec η (C.a j)) := fun i =>
      isChartSobolev_restrict (hUc j) ((RY.mem η).2 (C.a j) i)
    have hres := (hmul (RY.sec η (C.a j)) hsecU).1
    have heq : (fun x => (M x).mulVec (RY.sec η (C.a j) x)) = u j := by
      funext x; ext i; simp [M, u, Matrix.mulVec, dotProduct, Matrix.one_apply]
    rwa [heq] at hres
  have hu_supp : ∀ j, ∀ x ∉ K j, u j x = 0 := fun j x hx => by
    simp [u, C.χ_ext_supp j hx]
  have hmoll : ∀ (j : C.t) (i : ι),
      ∃ (K' : Set PlaneCoord) (ε₀ : ℝ), IsCompact K' ∧ K' ⊆ U j ∧ 0 < ε₀ ∧
        (∀ ε ∈ Set.Ioo 0 ε₀, ∀ x ∉ K', mollify (U j) ε (fun y => u j y i) x = 0) ∧
        Tendsto (fun ε => chartSobolevNorm (U j) (k - 1) 2
          (fun x => mollify (U j) ε (fun y => u j y i) x - u j x i)) (𝓝[>] 0) (𝓝 0) :=
    fun j i => mollify_tendsto_sobolevNorm isOpen_ball (isCompact_closedBall _ _) (hKU j)
      isSobolevExponent_two' (hu_sob j i) (fun x _ hx => by rw [hu_supp j x hx]; rfl)
  choose K' ε₀ hK'_comp hK'_sub hε₀_pos hK'_supp hK'_tend using hmoll
  let Ktot : C.t → Set PlaneCoord := fun j => K j ∪ ⋃ i : ι, K' j i
  have hKtot_comp : ∀ j, IsCompact (Ktot j) := fun j =>
    (isCompact_closedBall _ _).union (isCompact_iUnion fun i => hK'_comp j i)
  have hKtot_sub : ∀ j, Ktot j ⊆ U j := fun j =>
    union_subset (hKU j) (iUnion_subset fun i => hK'_sub j i)
  have hε_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ (j : C.t) (i : ι), δ ≤ ε₀ j i := by
    by_cases hne : (Finset.univ : Finset (C.t × ι)).Nonempty
    · refine ⟨Finset.univ.inf' hne (fun p => ε₀ p.1 p.2), ?_, fun j i =>
        Finset.inf'_le (fun p : C.t × ι => ε₀ p.1 p.2) (Finset.mem_univ (j, i))⟩
      rw [Finset.lt_inf'_iff]
      intro p _; exact hε₀_pos p.1 p.2
    · refine ⟨1, zero_lt_one, fun j i => False.elim (hne ⟨(j, i), Finset.mem_univ _⟩)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hε_ex
  let uε : ℝ → C.t → PlaneCoord → ι → ℝ := fun ε j x i =>
    mollify (U j) ε (fun y => u j y i) x
  have hu_locInt : ∀ j i, LocallyIntegrableOn (fun y => u j y i) (U j) volume := fun j i =>
    locallyIntegrableOn_of_isChartSobolev_ball (hu_sob j i)
  have huε_cd : ∀ ε, 0 < ε → ∀ j, ContDiff ℝ ∞ (uε ε j) := fun ε hε j => by
    rw [contDiff_infty]
    intro m
    rw [contDiff_pi]
    intro i
    exact mollify_contDiff (U j) isOpen_ball ε hε (fun y => u j y i) (hu_locInt j i) m
  have huε_supp : ∀ ε ∈ Set.Ioo 0 δ, ∀ j, ∀ x ∉ Ktot j, uε ε j x = 0 := fun ε hε j x hx => by
    ext i
    have hxi : x ∉ K' j i := fun hm => hx (Or.inr (mem_iUnion.2 ⟨i, hm⟩))
    exact hK'_supp j i ε ⟨hε.1, lt_of_lt_of_le hε.2 (hδ_le j i)⟩ x hxi
  let yε : ℝ → Y := fun ε =>
    if hε : ε ∈ Set.Ioo 0 δ then
      ∑ j : C.t, pushY B RY (C.a j) (hKtot_comp j) isOpen_ball (hKtot_sub j) (hUc j)
        ((huε_cd ε hε.1 j).of_le (WithTop.coe_le_coe.mpr le_top)) (huε_supp ε hε j)
    else 0
  have heq_ev : ∀ ε ∈ Set.Ioo 0 δ, pairing hHol C RY g (yε ε) = Λ (yε ε) := by
    intro ε hε
    simp only [yε, dif_pos hε, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp1 := pairing_pushY hHol C RY g (C.P j) (hKtot_comp j) isOpen_ball (hKtot_sub j) (hUP j)
      ((huε_cd ε hε.1 j).of_le (WithTop.coe_le_coe.mpr le_top)) (huε_supp ε hε j)
    have hp2 := annihilator_pushY_eq_integral hHol hKill hk RW RY D hD Λ hΛ (C.P j)
      (hKtot_comp j) isOpen_ball (hKtot_sub j) (hUP j) (huε_cd ε hε.1 j) (huε_supp ε hε j)
    refine hp1.trans ((?_ : _ = _).trans hp2.symm)
    refine setIntegral_congr_fun ((C.P j).isOpen_coordOpen hHol).measurableSet fun x hx => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localDensity_annihilatorDual hHol hSplit hKill hk RW RY D hD Λ hΛ (C.P j) hx]
  have hsum_glue : ∀ b : A,
      (fun y => ∑ j : C.t, glue B B.F (C.a j) (u j) b y) =ᵐ[volume.restrict (B.S.core b)]
        RY.sec η b := by
    intro b
    have hcompat : ∀ᵐ y ∂volume.restrict (B.S.core b), ∀ j : C.t,
        y ∈ B.S.overlap b (C.a j) →
          RY.sec η (C.a j) (B.S.change b (C.a j) y) =
            (B.F.trans b (C.a j) ((B.S.chart b).symm y)) *ᵥ RY.sec η b y := by
      rw [ae_all_iff]
      intro j
      have h1 := (RY.mem η).1 b (C.a j)
      have h2 : ∀ᵐ y ∂volume, y ∈ B.S.overlap b (C.a j) →
          RY.sec η (C.a j) (B.S.change b (C.a j) y) =
            (B.F.trans b (C.a j) ((B.S.chart b).symm y)) *ᵥ RY.sec η b y :=
        (ae_restrict_iff' (B.hasOpenOverlaps b (C.a j)).measurableSet).1 h1
      exact ae_restrict_of_ae h2
    filter_upwards [ae_restrict_mem (B.S.isOpen_core b).measurableSet, hcompat] with y hy hcy
    have hterm : ∀ j : C.t, glue B B.F (C.a j) (u j) b y =
        (if y ∈ B.S.overlap b (C.a j) then C.χ_ext j (B.S.change b (C.a j) y) else 0) •
          RY.sec η b y := by
      intro j
      unfold glue
      split_ifs with ho
      · have hsrc_b : (B.S.chart b).symm y ∈ (B.S.chart b).source :=
          (B.S.chart b).map_target ho.1
        have hsrc_j : (B.S.chart b).symm y ∈ (B.S.chart (C.a j)).source := ho.2
        simp only [u, Matrix.mulVec_smul, hcy j ho, Matrix.mulVec_mulVec]
        rw [B.F.trans_comp b (C.a j) b ((B.S.chart b).symm y) hsrc_b hsrc_j hsrc_b,
          B.F.trans_self b _ hsrc_b, Matrix.one_mulVec]
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_smul, C.χ_sum_one b hy, one_smul]
  obtain ⟨c1, _, hc1, _, hYn⟩ := RY.norm_equiv
  choose Cb hCb_pos hCb using fun (j : C.t) (b : A) =>
    glue_bound B B.F (smooth_target B) (C.a j) b (hKtot_comp j) isOpen_ball (hKtot_sub j)
      (hUc j) (k - 1)
  have htend_y : Tendsto yε (𝓝[>] 0) (𝓝 η) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ ε in 𝓝[>] 0,
        ‖yε ε - η‖ ≤ (1 / c1) * ∑ b : A, ∑ j : C.t,
          Cb j b * chartSobolevNormVec (U j) (k - 1) 2 (fun x => uε ε j x - u j x) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      have hsec_diff : ∀ b : A,
          RY.sec (yε ε - η) b =ᵐ[volume.restrict (B.S.core b)]
            fun y => ∑ j : C.t, glue B B.F (C.a j) (fun x => uε ε j x - u j x) b y := by
        intro b
        have hall : ∀ᵐ y ∂volume.restrict (B.S.core b), ∀ j : C.t,
            RY.sec (pushY B RY (C.a j) (hKtot_comp j) isOpen_ball (hKtot_sub j) (hUc j)
              ((huε_cd ε hε.1 j).of_le (WithTop.coe_le_coe.mpr le_top)) (huε_supp ε hε j)) b y =
              glue B B.F (C.a j) (uε ε j) b y :=
          ae_all_iff.2 fun j => pushY_sec B RY (C.a j) (hKtot_comp j) isOpen_ball (hKtot_sub j)
            (hUc j) ((huε_cd ε hε.1 j).of_le (WithTop.coe_le_coe.mpr le_top)) (huε_supp ε hε j) b
        filter_upwards [hall, hsum_glue b] with y hy1 hy2
        rw [map_sub]
        show (RY.sec (yε ε) b - RY.sec η b) y = _
        simp only [yε, dif_pos hε, map_sum, Pi.sub_apply, Finset.sum_apply, hy1]
        rw [← hy2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (fun x => uε ε j x - u j x) = fun x => uε ε j x + (-1 : ℝ) • u j x := by
          funext x; simp [sub_eq_add_neg]
        rw [hsub, glue_add, glue_smul]; simp [sub_eq_add_neg]
      have hdiff_sob : ∀ j : C.t, IsChartSobolevVec (U j) (k - 1) 2 (fun x => uε ε j x - u j x) :=
        fun j i => isChartSobolev_sub isOpen_ball
          ((isChartSobolev_and_norm_le_of_contDiff (hKtot_comp j) isOpen_ball (hKtot_sub j) (k - 1)
            ((contDiff_pi.mp ((huε_cd ε hε.1 j).of_le (WithTop.coe_le_coe.mpr le_top))) i)
            (fun z hz => by rw [huε_supp ε hε j z hz]; rfl)).1)
          (hu_sob j i)
      have hdiff_supp : ∀ j : C.t, ∀ z ∉ Ktot j, uε ε j z - u j z = 0 := fun j z hz => by
        rw [huε_supp ε hε j z hz, hu_supp j z (fun hm => hz (Or.inl hm)), sub_self]
      have h1 : c1 * ‖yε ε - η‖ ≤
          ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec (yε ε - η) b) :=
        (hYn (yε ε - η)).1
      have h2 : ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec (yε ε - η) b) =
          ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2
            (fun y => ∑ j : C.t, glue B B.F (C.a j) (fun x => uε ε j x - u j x) b y) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
        exact chartSobolevNorm_congr_ae (by
          filter_upwards [hsec_diff b] with y hy
          exact congrFun hy i)
      have h3 : ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2
            (fun y => ∑ j : C.t, glue B B.F (C.a j) (fun x => uε ε j x - u j x) b y) ≤
          ∑ b : A, ∑ j : C.t,
            Cb j b * chartSobolevNormVec (U j) (k - 1) 2 (fun x => uε ε j x - u j x) := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine (chartSobolevNormVec_sum_le Finset.univ (B.S.isOpen_core b)
          (fun j => glue B B.F (C.a j) (fun x => uε ε j x - u j x) b)
          (fun j _ => (hCb j b _ (hdiff_supp j) (hdiff_sob j)).1)).trans ?_
        exact Finset.sum_le_sum fun j _ => (hCb j b _ (hdiff_supp j) (hdiff_sob j)).2
      have h4 : c1 * ‖yε ε - η‖ ≤
          ∑ b : A, ∑ j : C.t,
            Cb j b * chartSobolevNormVec (U j) (k - 1) 2 (fun x => uε ε j x - u j x) :=
        h1.trans (h2.le.trans h3)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc1]
      linarith
    have hzero : Tendsto (fun ε => (1 / c1) * ∑ b : A, ∑ j : C.t,
        Cb j b * chartSobolevNormVec (U j) (k - 1) 2 (fun x => uε ε j x - u j x))
        (𝓝[>] 0) (𝓝 0) := by
      have hsum0 : Tendsto (fun ε => ∑ b : A, ∑ j : C.t,
          Cb j b * chartSobolevNormVec (U j) (k - 1) 2 (fun x => uε ε j x - u j x))
          (𝓝[>] 0) (𝓝 (∑ _b : A, ∑ _j : C.t, (0 : ℝ))) := by
        refine tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun j _ => ?_
        have hj0 : Tendsto (fun ε => chartSobolevNormVec (U j) (k - 1) 2
            (fun x => uε ε j x - u j x)) (𝓝[>] 0) (𝓝 (∑ _i : ι, (0 : ℝ))) :=
          tendsto_finset_sum _ fun i _ => hK'_tend j i
        simpa only [Finset.sum_const_zero, mul_zero] using
          (tendsto_const_nhds (x := Cb j b)).mul hj0
      simpa only [Finset.sum_const_zero, mul_zero] using
        (tendsto_const_nhds (x := 1 / c1)).mul hsum0
    exact squeeze_zero_norm' (by
      filter_upwards [hbound] with ε hε
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hε) hzero
  have h1 : Tendsto (fun ε => pairing hHol C RY g (yε ε)) (𝓝[>] 0) (𝓝 (pairing hHol C RY g η)) :=
    (pairing hHol C RY g).continuous.continuousAt.tendsto.comp htend_y
  have h2 : Tendsto (fun ε => Λ (yε ε)) (𝓝[>] 0) (𝓝 (Λ η)) :=
    Λ.continuous.continuousAt.tendsto.comp htend_y
  have h12 : Tendsto (fun ε => pairing hHol C RY g (yε ε)) (𝓝[>] 0) (𝓝 (Λ η)) :=
    h2.congr' (by filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε; exact (heq_ev ε hε).symm)
  by_contra hne
  have hε : 0 < |pairing hHol C RY g η - Λ η| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hm1 := (Metric.tendsto_nhds.mp h1) _ hε
  have hm2 := (Metric.tendsto_nhds.mp h12) _ hε
  rcases (hm1.and hm2).exists with ⟨t, ht1, ht2⟩
  rw [Real.dist_eq] at ht1 ht2
  have htri : |pairing hHol C RY g η - Λ η| ≤
      |pairing hHol C RY g (yε t) - pairing hHol C RY g η| + |pairing hHol C RY g (yε t) - Λ η| := by
    calc |pairing hHol C RY g η - Λ η|
        = |(pairing hHol C RY g (yε t) - Λ η) -
            (pairing hHol C RY g (yε t) - pairing hHol C RY g η)| := by congr 1; ring
      _ ≤ |pairing hHol C RY g (yε t) - Λ η| +
            |pairing hHol C RY g (yε t) - pairing hHol C RY g η| := abs_sub _ _
      _ = _ := add_comm _ _
  linarith

end AnnihilatorSurj

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
