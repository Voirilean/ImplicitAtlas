import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.ChainRule
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.WeylDbar
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SectionPush
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DualSmooth
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SplitDbar

/-!
# Complex-linear local distribution `annihilatorDist` from a functional `Λ : Y →L[ℝ] ℝ`

Given `Λ : Y →L[ℝ] ℝ` and a `SplitPatch` `P`, constructs the `ℂ`-linear distribution
`annihilatorDist hHol RY Λ P j : DistributionOn P.coordOpen` of order `k - 1`.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology ContDiff BigOperators Classical ENNReal Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section AnnihilatorDist

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}
  {k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `pushY` depends only on the function `v`, not on the choice of supporting sets or proofs. -/
lemma pushY_congr (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (a : A)
    {K₁ V₁ K₂ V₂ : Set PlaneCoord}
    (hK₁ : IsCompact K₁) (hV₁ : IsOpen V₁) (hKV₁ : K₁ ⊆ V₁) (hVc₁ : V₁ ⊆ B.S.core a)
    (hK₂ : IsCompact K₂) (hV₂ : IsOpen V₂) (hKV₂ : K₂ ⊆ V₂) (hVc₂ : V₂ ⊆ B.S.core a)
    {v₁ v₂ : PlaneCoord → ι → ℝ}
    (hv₁ : ContDiff ℝ (k - 1) v₁) (hs₁ : ∀ z ∉ K₁, v₁ z = 0)
    (hv₂ : ContDiff ℝ (k - 1) v₂) (hs₂ : ∀ z ∉ K₂, v₂ z = 0)
    (heq : v₁ = v₂) :
    pushY B RY a hK₁ hV₁ hKV₁ hVc₁ hv₁ hs₁ = pushY B RY a hK₂ hV₂ hKV₂ hVc₂ hv₂ hs₂ := by
  subst heq
  refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
  filter_upwards [pushY_sec B RY a hK₁ hV₁ hKV₁ hVc₁ hv₁ hs₁ b,
    pushY_sec B RY a hK₂ hV₂ hKV₂ hVc₂ hv₂ hs₂ b] with x h1 h2
  rw [map_sub]; show RY.sec _ b x - RY.sec _ b x = 0; rw [h1, h2, sub_self]

/-- The local `ℝ^ι`-valued section associated to a scalar complex test function `φ` in slot `j`. -/
def frameVec (P : SplitPatch B d τ) (j : Fin n) (φ : PlaneCoord → ℂ) : PlaneCoord → ι → ℝ :=
  fun x => if x ∈ P.coordOpen then P.coordFrame x (Pi.single j (φ x)) else 0

lemma frameVec_supp (P : SplitPatch B d τ) (j : Fin n) {φ : PlaneCoord → ℂ} {K : Set PlaneCoord}
    (hK : tsupport φ ⊆ K) : ∀ z ∉ K, frameVec P j φ z = 0 := by
  intro z hz
  have h0 : φ z = 0 := image_eq_zero_of_nmem_tsupport fun h => hz (hK h)
  simp [frameVec, h0]

lemma frameVec_decomp (P : SplitPatch B d τ) (j : Fin n) (φ : PlaneCoord → ℂ)
    {x : PlaneCoord} (hx : x ∈ P.coordOpen) :
    frameVec P j φ x =
      (φ x).re • P.coordFrame x (Pi.single j 1) +
        (φ x).im • P.coordFrame x (Pi.single j Complex.I) := by
  have h1 : Pi.single j (φ x) =
      (φ x).re • (Pi.single j (1 : ℂ) : Fin n → ℂ) +
        (φ x).im • (Pi.single j Complex.I : Fin n → ℂ) := by
    ext l
    by_cases hl : l = j
    · subst hl
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
      exact (Complex.re_add_im (φ x)).symm
    · simp [Pi.single_eq_of_ne hl]
  simp only [frameVec, if_pos hx, h1, map_add, _root_.map_smul]

lemma frameVec_contDiff (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ) (j : Fin n)
    {φ : PlaneCoord → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφΩ : tsupport φ ⊆ P.coordOpen) :
    ContDiff ℝ ∞ (frameVec P j φ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ P.coordOpen
  · have hnhds := (P.isOpen_coordOpen hHol).mem_nhds hx
    have hre : ContDiffAt ℝ ∞ (fun y => (φ y).re) x :=
      Complex.reCLM.contDiff.contDiffAt.comp x hφ.contDiffAt
    have him : ContDiffAt ℝ ∞ (fun y => (φ y).im) x :=
      Complex.imCLM.contDiff.contDiffAt.comp x hφ.contDiffAt
    have he1 := (P.coordFrame_contDiffOn hHol (Pi.single j 1)).contDiffAt hnhds
    have heI := (P.coordFrame_contDiffOn hHol (Pi.single j Complex.I)).contDiffAt hnhds
    refine ((hre.smul he1).add (him.smul heI)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    exact frameVec_decomp P j φ hy
  · have hx0 : x ∉ tsupport φ := fun hm => hx (hφΩ hm)
    refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx0] with y hy
    exact frameVec_supp P j subset_rfl y hy

/-- Real part of the local distribution induced by `Λ` on `P.coordOpen` in slot `j`. -/
def annihilatorReal (hHol : HolomorphicCharts Γ B)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (Λ : Y →L[ℝ] ℝ)
    (P : SplitPatch B d τ) (j : Fin n) (φ : PlaneCoord → ℂ) : ℝ :=
  if h : ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ P.coordOpen then
    Λ (pushY B RY P.chartIdx h.2.1 (P.isOpen_coordOpen hHol) h.2.2 P.coordOpen_sub_core
      ((frameVec_contDiff hHol P j h.1 h.2.2).of_le (WithTop.coe_le_coe.mpr le_top))
      (frameVec_supp P j subset_rfl))
  else 0

lemma annihilatorReal_eq (hHol : HolomorphicCharts Γ B)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (Λ : Y →L[ℝ] ℝ)
    (P : SplitPatch B d τ) (j : Fin n) {φ : PlaneCoord → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ P.coordOpen)
    {K : Set PlaneCoord} (hK : IsCompact K) (hKΩ : K ⊆ P.coordOpen) (hφK : tsupport φ ⊆ K) :
    annihilatorReal hHol RY Λ P j φ =
      Λ (pushY B RY P.chartIdx hK (P.isOpen_coordOpen hHol) hKΩ P.coordOpen_sub_core
        ((frameVec_contDiff hHol P j hφ hφΩ).of_le (WithTop.coe_le_coe.mpr le_top))
        (frameVec_supp P j hφK)) := by
  rw [annihilatorReal, dif_pos ⟨hφ, hφs, hφΩ⟩]
  exact congrArg Λ (pushY_congr RY P.chartIdx _ _ _ _ _ _ _ _ _ _ _ _ rfl)

lemma annihilatorReal_add (hHol : HolomorphicCharts Γ B)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (Λ : Y →L[ℝ] ℝ)
    (P : SplitPatch B d τ) (j : Fin n) {φ ψ : PlaneCoord → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) (hΩφ : tsupport φ ⊆ P.coordOpen)
    (hψ : ContDiff ℝ ∞ ψ) (hsψ : HasCompactSupport ψ) (hΩψ : tsupport ψ ⊆ P.coordOpen) :
    annihilatorReal hHol RY Λ P j (fun x => φ x + ψ x) =
      annihilatorReal hHol RY Λ P j φ + annihilatorReal hHol RY Λ P j ψ := by
  let K := tsupport φ ∪ tsupport ψ
  have hK : IsCompact K := hsφ.union hsψ
  have hKΩ : K ⊆ P.coordOpen := union_subset hΩφ hΩψ
  have hsum_K : tsupport (fun x => φ x + ψ x) ⊆ K := tsupport_add
  rw [annihilatorReal_eq hHol RY Λ P j (hφ.add hψ) (hsφ.add hsψ) (hsum_K.trans hKΩ) hK hKΩ hsum_K,
    annihilatorReal_eq hHol RY Λ P j hφ hsφ hΩφ hK hKΩ subset_union_left,
    annihilatorReal_eq hHol RY Λ P j hψ hsψ hΩψ hK hKΩ subset_union_right, ← map_add]
  congr 1; rw [← pushY_add]
  refine pushY_congr RY P.chartIdx _ _ _ _ _ _ _ _ _ _ _ _ ?_
  funext x; simp only [frameVec, Pi.add_apply]; split_ifs with hx
  · rw [← map_add]; congr 1; ext l; by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  · simp

lemma annihilatorReal_smul_real (hHol : HolomorphicCharts Γ B)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (Λ : Y →L[ℝ] ℝ)
    (P : SplitPatch B d τ) (j : Fin n) (r : ℝ) {φ : PlaneCoord → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsφ : HasCompactSupport φ) (hΩφ : tsupport φ ⊆ P.coordOpen) :
    annihilatorReal hHol RY Λ P j (fun x => (r : ℂ) * φ x) =
      r * annihilatorReal hHol RY Λ P j φ := by
  have hK : tsupport (fun x => (r : ℂ) * φ x) ⊆ tsupport φ := tsupport_mul_subset_right
  rw [annihilatorReal_eq hHol RY Λ P j (contDiff_const.mul hφ) hsφ.mul_left (hK.trans hΩφ)
      hsφ hΩφ hK,
    annihilatorReal_eq hHol RY Λ P j hφ hsφ hΩφ hsφ hΩφ subset_rfl,
    ← smul_eq_mul, ← _root_.map_smul]
  congr 1; rw [← pushY_smul]
  refine pushY_congr RY P.chartIdx _ _ _ _ _ _ _ _ _ _ _ _ ?_
  funext x; simp only [frameVec]; split_ifs with hx
  · rw [← _root_.map_smul]; congr 1; ext l; by_cases hl : l = j
    · subst hl; simp [Complex.real_smul]
    · simp [hl]
  · simp

private lemma norm_iteratedFDeriv_clm_comp_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : PlaneCoord → E} (hf : ContDiff ℝ ∞ f)
    (r : ℕ) (x : PlaneCoord) :
    ‖iteratedFDeriv ℝ r (fun y => L (f y)) x‖ ≤ ‖iteratedFDeriv ℝ r f x‖ := by
  have h : iteratedFDeriv ℝ r (L ∘ f) x = L.compContinuousMultilinearMap (iteratedFDeriv ℝ r f x) :=
    L.iteratedFDeriv_comp_left (n := r) (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl
  change ‖iteratedFDeriv ℝ r (L ∘ f) x‖ ≤ _
  rw [h]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _))

private lemma bddAbove_iteratedFDeriv {φ : PlaneCoord → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (r : ℕ) :
    BddAbove (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ r φ x‖) := by
  have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ r φ x‖) :=
    ((hφ.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv le_rfl).norm
  obtain ⟨B, hB⟩ := hφs.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ tsupport φ
  · have h := hB x hx; rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  · have h0 : φ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := not_mem_tsupport_iff_eventuallyEq.1 hx
    have hd0 : iteratedFDeriv ℝ r φ x = 0 := by
      rw [(eventuallyEq_iteratedFDeriv h0 r).self_of_nhds, iteratedFDeriv_zero_fun]; rfl
    simp [hd0, le_max_right]

private lemma annihilatorReal_bound (hHol : HolomorphicCharts Γ B)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (Λ : Y →L[ℝ] ℝ)
    (P : SplitPatch B d τ) (j : Fin n)
    {K : Set PlaneCoord} (hK : IsCompact K) (hKΩ : K ⊆ P.coordOpen) :
    ∃ C ≥ 0, ∀ φ : PlaneCoord → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      |annihilatorReal hHol RY Λ P j φ| ≤ C * ∑ m ∈ Finset.range (k - 1 + 1),
        sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ m φ x‖) := by
  obtain ⟨Cp, hCp, hpush⟩ :=
    norm_pushY_le B RY P.chartIdx hK (P.isOpen_coordOpen hHol) hKΩ P.coordOpen_sub_core
  have hFrameBd : ∃ M ≥ 0, ∀ (i : ι) (r : ℕ), r ≤ k - 1 → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun y => P.coordFrame y (Pi.single j 1) i) x‖ ≤ M ∧
      ‖iteratedFDeriv ℝ r (fun y => P.coordFrame y (Pi.single j Complex.I) i) x‖ ≤ M := by
    have hpt : ∀ (v : Fin n → ℂ) (i : ι) (r : ℕ), ∃ M ≥ 0, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ r (fun y => P.coordFrame y v i) x‖ ≤ M := by
      intro v i r
      have hcd : ContDiffOn ℝ ∞ (fun y => P.coordFrame y v i) P.coordOpen :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn
          (P.coordFrame_contDiffOn hHol v)
      have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ r (fun y => P.coordFrame y v i) x‖) K :=
        ((((hcd.of_le (WithTop.coe_le_coe.mpr le_top)).continuousOn_iteratedFDerivWithin le_rfl
          (P.isOpen_coordOpen hHol).uniqueDiffOn).mono hKΩ).congr fun x hx =>
            (iteratedFDerivWithin_of_isOpen r (P.isOpen_coordOpen hHol) (hKΩ hx)).symm).norm
      obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hcont
      refine ⟨max C0 0, le_max_right _ _, fun x hx => ?_⟩
      have h := hC0 x hx; rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    choose M1 hM1_nn hM1 using fun (i : ι) (r : Fin (k - 1 + 1)) => hpt (Pi.single j 1) i r.1
    choose MI hMI_nn hMI using fun (i : ι) (r : Fin (k - 1 + 1)) => hpt (Pi.single j Complex.I) i r.1
    refine ⟨∑ i : ι, ∑ r : Fin (k - 1 + 1), (M1 i r + MI i r),
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => add_nonneg (hM1_nn i r) (hMI_nn i r),
      fun i r hr x hx => ?_⟩
    have hle : M1 i ⟨r, Nat.lt_succ_of_le hr⟩ + MI i ⟨r, Nat.lt_succ_of_le hr⟩ ≤
        ∑ i' : ι, ∑ r' : Fin (k - 1 + 1), (M1 i' r' + MI i' r') :=
      (Finset.single_le_sum (fun r' _ => add_nonneg (hM1_nn i r') (hMI_nn i r'))
        (Finset.mem_univ _)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun r' _ =>
          add_nonneg (hM1_nn i' r') (hMI_nn i' r')) (Finset.mem_univ i))
    exact ⟨(hM1 i ⟨r, Nat.lt_succ_of_le hr⟩ x hx).trans ((le_add_of_nonneg_right (hMI_nn _ _)).trans hle),
      (hMI i ⟨r, Nat.lt_succ_of_le hr⟩ x hx).trans ((le_add_of_nonneg_left (hM1_nn _ _)).trans hle)⟩
  obtain ⟨M, hM, hMBd⟩ := hFrameBd
  let C : ℝ := ‖Λ‖ * Cp * (Fintype.card ι : ℝ) * (((k - 1 + 1 : ℕ) : ℝ) * (2 * (4 ^ (k - 1) : ℝ) * M))
  refine ⟨C, by positivity, fun φ hφ hφs hφK => ?_⟩
  have hφΩ : tsupport φ ⊆ P.coordOpen := hφK.trans hKΩ
  rw [annihilatorReal_eq hHol RY Λ P j hφ hφs hφΩ hK hKΩ hφK]
  let S : ℝ := ∑ m ∈ Finset.range (k - 1 + 1),
    sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ m φ x‖)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ =>
    Real.sSup_nonneg (Set.forall_mem_range.2 fun _ => norm_nonneg _)
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simp only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
      have hsq : |z.re| ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
      nlinarith [abs_nonneg z.re, norm_nonneg z]
  have him_norm : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simp only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul]
      have hsq : |z.im| ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
      nlinarith [abs_nonneg z.im, norm_nonneg z]
  have hterm_le : ∀ (i : ι) (m : ℕ), m ∈ Finset.range (k - 1 + 1) →
      sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ m (fun y => frameVec P j φ y i) x‖) ≤
        2 * (4 ^ (k - 1) : ℝ) * M * S := by
    intro i m hm
    have hmk : m ≤ k - 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨x, rfl⟩; dsimp only
    by_cases hx : x ∈ K
    · have hnhds := (P.isOpen_coordOpen hHol).mem_nhds (hKΩ hx)
      have hev : (fun y => frameVec P j φ y i) =ᶠ[𝓝 x]
          fun y => (φ y).re * P.coordFrame y (Pi.single j 1) i +
            (φ y).im * P.coordFrame y (Pi.single j Complex.I) i := by
        filter_upwards [hnhds] with y hy; simp [frameVec_decomp P j φ hy]
      rw [(eventuallyEq_iteratedFDeriv hev m).self_of_nhds]
      have hre_cd : ContDiffAt ℝ ∞ (fun y => (φ y).re) x :=
        Complex.reCLM.contDiff.contDiffAt.comp x hφ.contDiffAt
      have him_cd : ContDiffAt ℝ ∞ (fun y => (φ y).im) x :=
        Complex.imCLM.contDiff.contDiffAt.comp x hφ.contDiffAt
      have he1_cd : ContDiffAt ℝ ∞ (fun y => P.coordFrame y (Pi.single j 1) i) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn
          (P.coordFrame_contDiffOn hHol _)).contDiffAt hnhds
      have heI_cd : ContDiffAt ℝ ∞ (fun y => P.coordFrame y (Pi.single j Complex.I) i) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn
          (P.coordFrame_contDiffOn hHol _)).contDiffAt hnhds
      have hopen := P.isOpen_coordOpen hHol
      have hu : UniqueDiffOn ℝ P.coordOpen := hopen.uniqueDiffOn
      have hre_on : ContDiffOn ℝ m (fun y => (φ y).re * P.coordFrame y (Pi.single j 1) i) P.coordOpen :=
        ((Complex.reCLM.contDiff.comp hφ).contDiffOn.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn
            (P.coordFrame_contDiffOn hHol _))).of_le (WithTop.coe_le_coe.mpr le_top)
      have him_on : ContDiffOn ℝ m (fun y => (φ y).im * P.coordFrame y (Pi.single j Complex.I) i) P.coordOpen :=
        ((Complex.imCLM.contDiff.comp hφ).contDiffOn.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn
            (P.coordFrame_contDiffOn hHol _))).of_le (WithTop.coe_le_coe.mpr le_top)
      have h1_eq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
        (f := fun y => (φ y).re * P.coordFrame y (Pi.single j 1) i) (n := m) hopen (hKΩ hx)
      have h2_eq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
        (f := fun y => (φ y).im * P.coordFrame y (Pi.single j Complex.I) i) (n := m) hopen (hKΩ hx)
      have h12_eq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
        (f := (fun y => (φ y).re * P.coordFrame y (Pi.single j 1) i) +
          (fun y => (φ y).im * P.coordFrame y (Pi.single j Complex.I) i)) (n := m) hopen (hKΩ hx)
      have hsum_eq := iteratedFDerivWithin_add_apply hre_on him_on hu (hKΩ hx)
      have hadd_eq : iteratedFDeriv ℝ m (fun y => (φ y).re * P.coordFrame y (Pi.single j 1) i +
          (φ y).im * P.coordFrame y (Pi.single j Complex.I) i) x =
          iteratedFDeriv ℝ m (fun y => (φ y).re * P.coordFrame y (Pi.single j 1) i) x +
          iteratedFDeriv ℝ m (fun y => (φ y).im * P.coordFrame y (Pi.single j Complex.I) i) x := by
        change iteratedFDeriv ℝ m ((fun y => (φ y).re * P.coordFrame y (Pi.single j 1) i) +
          (fun y => (φ y).im * P.coordFrame y (Pi.single j Complex.I) i)) x = _
        rw [← h12_eq, hsum_eq, h1_eq, h2_eq]
      rw [hadd_eq]
      have hre_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun y => (φ y).re) x‖ ≤ S := fun r hr =>
        (norm_iteratedFDeriv_clm_comp_le Complex.reCLM hre_norm hφ r x).trans
          ((le_csSup (bddAbove_iteratedFDeriv hφ hφs r) ⟨x, rfl⟩).trans
            (Finset.single_le_sum (fun m' _ => Real.sSup_nonneg (Set.forall_mem_range.2 fun _ => norm_nonneg _))
              (Finset.mem_range.2 (Nat.lt_succ_of_le (hr.trans hmk)))))
      have him_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun y => (φ y).im) x‖ ≤ S := fun r hr =>
        (norm_iteratedFDeriv_clm_comp_le Complex.imCLM him_norm hφ r x).trans
          ((le_csSup (bddAbove_iteratedFDeriv hφ hφs r) ⟨x, rfl⟩).trans
            (Finset.single_le_sum (fun m' _ => Real.sSup_nonneg (Set.forall_mem_range.2 fun _ => norm_nonneg _))
              (Finset.mem_range.2 (Nat.lt_succ_of_le (hr.trans hmk)))))
      have h1 := norm_iteratedFDeriv_mul_at_le m hS_nn hM
        (hre_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        (he1_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        hre_bd (fun r hr => (hMBd i r (hr.trans hmk) x hx).1)
      have h2 := norm_iteratedFDeriv_mul_at_le m hS_nn hM
        (him_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        (heI_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        him_bd (fun r hr => (hMBd i r (hr.trans hmk) x hx).2)
      have h4le : (4 ^ m : ℝ) ≤ 4 ^ (k - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hmk
      calc ‖iteratedFDeriv ℝ m _ x + iteratedFDeriv ℝ m _ x‖
          ≤ ‖iteratedFDeriv ℝ m _ x‖ + ‖iteratedFDeriv ℝ m _ x‖ := norm_add_le _ _
        _ ≤ (4 ^ m : ℝ) * S * M + (4 ^ m : ℝ) * S * M := add_le_add h1 h2
        _ ≤ (4 ^ (k - 1) : ℝ) * S * M + (4 ^ (k - 1) : ℝ) * S * M := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4le hS_nn) hM; linarith
        _ = 2 * (4 ^ (k - 1) : ℝ) * M * S := by ring
    · have hx0 : x ∉ tsupport φ := fun hm => hx (hφK hm)
      have hev : (fun y => frameVec P j φ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx0] with y hy
        simp [frameVec_supp P j subset_rfl y hy]
      rw [(eventuallyEq_iteratedFDeriv hev m).self_of_nhds, iteratedFDeriv_zero_fun]
      simp only [Pi.zero_apply, norm_zero]; positivity
  refine ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hpush (frameVec P j φ) ((frameVec_contDiff hHol P j hφ hφΩ).of_le (WithTop.coe_le_coe.mpr le_top))
      (frameVec_supp P j hφK)) (norm_nonneg _))).trans ?_
  have hsum_le : ∑ i : ι, ∑ m ∈ Finset.range (k - 1 + 1),
      sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ m (fun y => frameVec P j φ y i) x‖) ≤
      (Fintype.card ι : ℝ) * (((k - 1 + 1 : ℕ) : ℝ) * (2 * (4 ^ (k - 1) : ℝ) * M * S)) := by
    calc ∑ i : ι, ∑ m ∈ Finset.range (k - 1 + 1), _
        ≤ ∑ _i : ι, ∑ _m ∈ Finset.range (k - 1 + 1), (2 * (4 ^ (k - 1) : ℝ) * M * S) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m hm => hterm_le i m hm
      _ = (Fintype.card ι : ℝ) * (((k - 1 + 1 : ℕ) : ℝ) * (2 * (4 ^ (k - 1) : ℝ) * M * S)) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖Λ‖ * (Cp * ∑ i : ι, ∑ m ∈ Finset.range (k - 1 + 1), _)
      ≤ ‖Λ‖ * (Cp * ((Fintype.card ι : ℝ) * (((k - 1 + 1 : ℕ) : ℝ) * (2 * (4 ^ (k - 1) : ℝ) * M * S)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hCp) (norm_nonneg _)
    _ = C * S := by dsimp only [C]; ring

/-- Complex-linear distribution of order `k - 1` on `P.coordOpen` induced by `Λ` in slot `j`. -/
def annihilatorDist (hHol : HolomorphicCharts Γ B)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (Λ : Y →L[ℝ] ℝ)
    (P : SplitPatch B d τ) (j : Fin n) : DistributionOn P.coordOpen where
  toFun φ :=
    (annihilatorReal hHol RY Λ P j φ : ℂ) -
      Complex.I * (annihilatorReal hHol RY Λ P j (fun x => Complex.I * φ x) : ℂ)
  map_add φ ψ hφ hsφ hΩφ hψ hsψ hΩψ := by
    dsimp only
    have hI : (fun x => Complex.I * (φ x + ψ x)) = fun x => Complex.I * φ x + Complex.I * ψ x :=
      funext fun x => mul_add _ _ _
    rw [annihilatorReal_add hHol RY Λ P j hφ hsφ hΩφ hψ hsψ hΩψ, hI,
      annihilatorReal_add hHol RY Λ P j (contDiff_const.mul hφ) hsφ.mul_left
        (tsupport_mul_subset_right.trans hΩφ) (contDiff_const.mul hψ) hsψ.mul_left
        (tsupport_mul_subset_right.trans hΩψ)]
    push_cast; ring
  map_smul c φ hφ hsφ hΩφ := by
    dsimp only
    have hIφ_cd : ContDiff ℝ ∞ (fun x => Complex.I * φ x) := contDiff_const.mul hφ
    have hIφ_cs : HasCompactSupport (fun x => Complex.I * φ x) := hsφ.mul_left
    have hIφ_Ω : tsupport (fun x => Complex.I * φ x) ⊆ P.coordOpen :=
      tsupport_mul_subset_right.trans hΩφ
    have h1 : (fun x => c * φ x) =
        fun x => (c.re : ℂ) * φ x + (c.im : ℂ) * (Complex.I * φ x) := by
      funext x
      calc c * φ x = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * φ x := by rw [Complex.re_add_im]
        _ = (c.re : ℂ) * φ x + (c.im : ℂ) * (Complex.I * φ x) := by ring
    have h2 : (fun x => Complex.I * (c * φ x)) =
        fun x => ((-c.im : ℝ) : ℂ) * φ x + (c.re : ℂ) * (Complex.I * φ x) := by
      funext x
      calc Complex.I * (c * φ x) = Complex.I * (((c.re : ℂ) + (c.im : ℂ) * Complex.I) * φ x) := by
            rw [Complex.re_add_im]
        _ = (c.im : ℂ) * (Complex.I * Complex.I) * φ x + (c.re : ℂ) * (Complex.I * φ x) := by ring
        _ = ((-c.im : ℝ) : ℂ) * φ x + (c.re : ℂ) * (Complex.I * φ x) := by
            rw [Complex.I_mul_I]; push_cast; ring
    rw [h1, h2,
      annihilatorReal_add hHol RY Λ P j (contDiff_const.mul hφ) hsφ.mul_left
        (tsupport_mul_subset_right.trans hΩφ) (contDiff_const.mul hIφ_cd) hIφ_cs.mul_left
        (tsupport_mul_subset_right.trans hIφ_Ω),
      annihilatorReal_add hHol RY Λ P j (contDiff_const.mul hφ) hsφ.mul_left
        (tsupport_mul_subset_right.trans hΩφ) (contDiff_const.mul hIφ_cd) hIφ_cs.mul_left
        (tsupport_mul_subset_right.trans hIφ_Ω),
      annihilatorReal_smul_real hHol RY Λ P j c.re hφ hsφ hΩφ,
      annihilatorReal_smul_real hHol RY Λ P j c.im hIφ_cd hIφ_cs hIφ_Ω,
      annihilatorReal_smul_real hHol RY Λ P j (-c.im) hφ hsφ hΩφ,
      annihilatorReal_smul_real hHol RY Λ P j c.re hIφ_cd hIφ_cs hIφ_Ω]
    push_cast
    set a : ℂ := (annihilatorReal hHol RY Λ P j φ : ℂ)
    set b : ℂ := (annihilatorReal hHol RY Λ P j (fun x => Complex.I * φ x) : ℂ)
    calc ((c.re : ℂ) * a + (c.im : ℂ) * b) - Complex.I * (-(c.im : ℂ) * a + (c.re : ℂ) * b)
        = (c.re : ℂ) * a + (c.im : ℂ) * (-(Complex.I * Complex.I)) * b -
            Complex.I * (-(c.im : ℂ) * a + (c.re : ℂ) * b) := by rw [Complex.I_mul_I]; ring
      _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * (a - Complex.I * b) := by ring
      _ = c * (a - Complex.I * b) := by rw [Complex.re_add_im]
  order := k - 1
  bound K hK hKΩ := by
    obtain ⟨C, hC, hbd⟩ := annihilatorReal_bound hHol RY Λ P j hK hKΩ
    let mulI : ℂ →L[ℝ] ℂ :=
      { toFun := fun z => Complex.I * z
        map_add' := fun z w => mul_add _ _ _
        map_smul' := fun r z => by simp [Complex.real_smul]; ring
        cont := continuous_const.mul continuous_id }
    have hmulI : ‖mulI‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [mulI]
    refine ⟨2 * C, by positivity, fun φ hφ hφs hφK => ?_⟩
    have h1 := hbd φ hφ hφs hφK
    have h2 := hbd (fun x => Complex.I * φ x) (contDiff_const.mul hφ) hφs.mul_left
      (tsupport_mul_subset_right.trans hφK)
    have hsum_le : ∑ m ∈ Finset.range (k - 1 + 1),
        sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ m (fun y => Complex.I * φ y) x‖) ≤
        ∑ m ∈ Finset.range (k - 1 + 1),
        sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ m φ x‖) := by
      refine Finset.sum_le_sum fun m _ =>
        Real.sSup_le ?_ (Real.sSup_nonneg (Set.forall_mem_range.2 fun _ => norm_nonneg _))
      rintro _ ⟨x, rfl⟩
      exact (norm_iteratedFDeriv_clm_comp_le mulI hmulI hφ m x).trans
        (le_csSup (bddAbove_iteratedFDeriv hφ hφs m) ⟨x, rfl⟩)
    calc ‖(annihilatorReal hHol RY Λ P j φ : ℂ) -
            Complex.I * (annihilatorReal hHol RY Λ P j (fun x => Complex.I * φ x) : ℂ)‖
        ≤ ‖(annihilatorReal hHol RY Λ P j φ : ℂ)‖ +
            ‖Complex.I * (annihilatorReal hHol RY Λ P j (fun x => Complex.I * φ x) : ℂ)‖ :=
          norm_sub_le _ _
      _ = |annihilatorReal hHol RY Λ P j φ| +
            |annihilatorReal hHol RY Λ P j (fun x => Complex.I * φ x)| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C * _ + C * _ := add_le_add h1 h2
      _ ≤ C * _ + C * _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hC)
      _ = 2 * C * _ := by ring

end AnnihilatorDist

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
