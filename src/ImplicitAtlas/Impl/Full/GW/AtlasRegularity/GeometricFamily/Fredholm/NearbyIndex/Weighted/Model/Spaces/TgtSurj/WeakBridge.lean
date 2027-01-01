import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm

/-!
# Weak Derivative Bridge and Zero-Norm Lemmas

Connects `IsChartSobolevVec U k 2 f` to `HasCovJet U 0 k f G` with `L²` integrability of
`pieceJets 0 f G`, and proves that a.e. equality on every punctured core and cylindrical end
implies `tgtNorm D k δb δm (t - s) = 0`.
-/

noncomputable section

open scoped Manifold ContDiff BigOperators ENNReal Topology
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option maxHeartbeats 800000

/-! ### 1. Test function differentiation and Schwarz symmetry -/

private lemma isChartTestFunction_fderiv {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  refine ⟨fun m => ?_, hφ.2.1.fderiv_apply (𝕜 := ℝ) v,
    (tsupport_fderiv_apply_subset v).trans hφ.2.2⟩
  exact ((hφ.1 (m + 1)).fderiv_right (m := (m : WithTop ℕ∞))
    (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private lemma fderiv_comm_test {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v w : PlaneCoord) (x : PlaneCoord) :
    fderiv ℝ (fun y => fderiv ℝ φ y w) x v = fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
  have hcd2 : ContDiffAt ℝ 2 φ x := (hφ.1 2).contDiffAt
  have hsym := hcd2.isSymmSndFDerivAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.1 2).fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiable
      (by norm_num) |>.differentiableAt
  have h1 : fderiv ℝ (fun y => fderiv ℝ φ y w) x v = fderiv ℝ (fderiv ℝ φ) x v w := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdiff.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) hclm.fderiv
  have h2 : fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff.hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L w) hclm.fderiv
  rw [h1, h2]
  exact hsym.eq v w

/-! ### 2. `HasChartWeakJet` → full `HasCovJet` (commuting partial derivatives) -/

private lemma mem_chartMultiIndices_iff {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices k ↔ ab.1 + ab.2 ≤ k := by
  simp [chartMultiIndices]
  omega

private lemma weakDeriv_dir0_step {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) {a b : ℕ} (hab : a + 1 + b ≤ k) :
    chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := by
  have h1 := (hG (a, b) (mem_chartMultiIndices_iff.mpr (by omega))).1
  have h2 := (hG (a + 1, b) (mem_chartMultiIndices_iff.mpr hab)).1
  have hword : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
    simp [chartDirectionWord, List.replicate_succ]
  rw [chartWeakDerivMulti, hword, chartWeakDerivWord] at h2
  rcases h2 with ⟨mid, hmid, hd⟩
  have hae : mid =ᵐ[volume.restrict U] G (a, b) :=
    weakWordUnique_ae U hU (chartDirectionWord (a, b)) f f mid (G (a, b))
      EventuallyEq.rfl hmid h1
  exact chartWeakDeriv_congr hae EventuallyEq.rfl hd

private lemma weakDeriv_dir1_step {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) :
    ∀ a b : ℕ, a + (b + 1) ≤ k →
      chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
  intro a
  induction a with
  | zero =>
    intro b hb
    have h1 := (hG (0, b) (mem_chartMultiIndices_iff.mpr (by omega))).1
    have h2 := (hG (0, b + 1) (mem_chartMultiIndices_iff.mpr hb)).1
    have hword : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
      simp [chartDirectionWord, List.replicate_succ]
    rw [chartWeakDerivMulti, hword, chartWeakDerivWord] at h2
    rcases h2 with ⟨mid, hmid, hd⟩
    have hae : mid =ᵐ[volume.restrict U] G (0, b) :=
      weakWordUnique_ae U hU (chartDirectionWord (0, b)) f f mid (G (0, b))
        EventuallyEq.rfl hmid h1
    exact chartWeakDeriv_congr hae EventuallyEq.rfl hd
  | succ a ih =>
    intro b hab
    have hd0_lo : chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) :=
      weakDeriv_dir0_step hU hG (by omega)
    have hd0_hi : chartWeakDeriv U (planeDir 0) (G (a, b + 1)) (G (a + 1, b + 1)) :=
      weakDeriv_dir0_step hU hG (by omega)
    have hd1_lo : chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) :=
      ih b (by omega)
    refine ⟨hd0_lo.2.1, hd0_hi.2.1, fun φ hφ => ?_⟩
    have hφ0 := isChartTestFunction_fderiv hφ (planeDir 0)
    have hφ1 := isChartTestFunction_fderiv hφ (planeDir 1)
    have hstep1 := hd0_lo.2.2 _ hφ1
    have hstep2 := hd1_lo.2.2 _ hφ0
    have hstep3 := hd0_hi.2.2 _ hφ
    have hcomm : (∫ x in U, G (a, b) x * fderiv ℝ (fun y => fderiv ℝ φ y (planeDir 1)) x (planeDir 0)) =
        ∫ x in U, G (a, b) x * fderiv ℝ (fun y => fderiv ℝ φ y (planeDir 0)) x (planeDir 1) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [fderiv_comm_test hφ (planeDir 1) (planeDir 0) x]
    linarith

private lemma count0_add_count1 (w : List (Fin 2)) :
    w.count (0 : Fin 2) + w.count (1 : Fin 2) = w.length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    fin_cases d <;> simp [List.count_cons, ih] <;> omega

/-- Every `IsChartSobolevVec U k 2 f` function on an open set `U` admits a weak covariant jet
`HasCovJet U 0 k f G` whose unweighted `H^k` energy `∑ j ≤ k, (pieceJets 0 f G x j)^2` is
integrable on `U`. -/
theorem hasCovJet_of_isChartSobolevVec {ι : Type} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k 2 f) :
    ∃ G : List (Fin 2) → PlaneCoord → ι → ℝ,
      HasCovJet U 0 k f G ∧
      IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G x j) ^ 2) U volume := by
  classical
  choose H hH using hf
  let G : List (Fin 2) → PlaneCoord → ι → ℝ := fun w x m => H m (w.count 0, w.count 1) x
  have hcov : HasCovJet U 0 k f G := by
    intro w hw
    induction w with
    | nil =>
      change f =ᵐ[volume.restrict U] G []
      have h0 : ∀ m : ι, (fun x => f x m) =ᵐ[volume.restrict U] (fun x => G [] x m) := fun m => by
        have hm := (hH m (0, 0) (mem_chartMultiIndices_iff.mpr (by omega))).1
        simpa [G, chartWeakDerivMulti, chartDirectionWord, chartWeakDerivWord] using hm
      filter_upwards [ae_all_iff.mpr h0] with x hx
      funext m; exact hx m
    | cons d w' ih =>
      have hw'_len : w'.length ≤ k := by simp at hw; omega
      have hcnt := count0_add_count1 w'
      refine ⟨G w', ih hw'_len, G (d :: w'), fun m => ?_, EventuallyEq.of_eq (funext fun x => ?_)⟩
      · fin_cases d
        · have h0 : (0 :: w').count (0 : Fin 2) = w'.count 0 + 1 := by simp [List.count_cons]
          have h1 : (0 :: w').count (1 : Fin 2) = w'.count 1 := by simp [List.count_cons]
          simpa [G, h0, h1] using weakDeriv_dir0_step hU (hH m) (by simp at hw; omega)
        · have h0 : (1 :: w').count (0 : Fin 2) = w'.count 0 := by simp [List.count_cons]
          have h1 : (1 :: w').count (1 : Fin 2) = w'.count 1 + 1 := by simp [List.count_cons]
          simpa [G, h0, h1] using weakDeriv_dir1_step hU (hH m) (w'.count 0) (w'.count 1)
            (by simp at hw; omega)
      · simp
  have hmem_sq : ∀ (m : ι) (ab : ℕ × ℕ), ab.1 + ab.2 ≤ k →
      IntegrableOn (fun x => (H m ab x) ^ 2) U volume := fun m ab hab =>
    (hH m ab (mem_chartMultiIndices_iff.mpr hab)).2.integrable_sq
  have hf_sq : ∀ m : ι, IntegrableOn (fun x => (f x m) ^ 2) U volume := fun m => by
    have h0 := (hH m (0, 0) (mem_chartMultiIndices_iff.mpr (by omega))).1
    have hae : (fun x => f x m) =ᵐ[volume.restrict U] H m (0, 0) := by
      simpa [chartWeakDerivMulti, chartDirectionWord, chartWeakDerivWord] using h0
    refine (hmem_sq m (0, 0) (by omega)).congr_fun_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have hint : IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G x j) ^ 2)
      U volume := by
    refine integrable_finset_sum _ fun j hj => ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      have heq : (fun x => (pieceJets 0 f G x 0) ^ 2) = fun x => ∑ m : ι, (f x m) ^ 2 := by
        funext x
        rw [pieceJets_zero_sq, sub_zero, frameNormSq]
      rw [heq]
      exact integrable_finset_sum _ fun m _ => hf_sq m
    | succ j' =>
      have heq : (fun x => (pieceJets 0 f G x (j' + 1)) ^ 2) =
          fun x => ∑ u : Fin (j' + 1) → Fin 2, ∑ m : ι, (G (List.ofFn u) x m) ^ 2 := by
        funext x
        rw [pieceJets_succ_sq, covTensorNormSq]
        rfl
      rw [heq]
      refine integrable_finset_sum _ fun u _ => integrable_finset_sum _ fun m _ => ?_
      have hcnt : (List.ofFn u).count 0 + (List.ofFn u).count 1 ≤ k := by
        rw [count0_add_count1, List.length_ofFn]; exact hj_le
      exact hmem_sq m ((List.ofFn u).count 0, (List.ofFn u).count 1) hcnt
  exact ⟨G, hcov, hint⟩

/-! ### 3. Zero-norm lemmas from a.e. vanishing -/

private lemma hasChartWeakJet_zero {U : Set PlaneCoord} (hU : IsOpen U) (k : ℕ)
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] 0) :
    HasChartWeakJet U k 2 f (fun _ _ => 0) := by
  intro ab _
  have hword : ∀ w : List PlaneCoord, chartWeakDerivWord U w f (fun _ => 0) := by
    intro w
    induction w with
    | nil => exact hf
    | cons v w' ih =>
      refine ⟨fun _ => 0, ih, ?_⟩
      simpa using chartWeakDeriv_const hU v (0 : ℝ)
  exact ⟨hword (chartDirectionWord ab), Memℒp.zero⟩

theorem chartSobolevNorm_zero_of_ae_zero {U : Set PlaneCoord} (hU : IsOpen U) (k : ℕ)
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] 0) :
    chartSobolevNorm U k 2 f = 0 := by
  unfold chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  have h0 : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k 2 f G),
      chartJetNormPow U k 2 G) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine iInf₂_le_of_le (fun _ _ => 0) (hasChartWeakJet_zero hU k hf) ?_
    simp [chartJetNormPow]
  rw [h0]
  have hpos : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal := by norm_num
  rw [ENNReal.zero_rpow_of_pos hpos, ENNReal.zero_toReal]

theorem chartSobolevNormVec_zero_of_ae_zero {ι : Type} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) (k : ℕ) {f : PlaneCoord → ι → ℝ} (hf : f =ᵐ[volume.restrict U] 0) :
    chartSobolevNormVec U k 2 f = 0 := by
  unfold chartSobolevNormVec
  refine Finset.sum_eq_zero fun i _ => chartSobolevNorm_zero_of_ae_zero hU k ?_
  filter_upwards [hf] with x hx
  exact congrFun hx i

private lemma hasEndWeakJet_zero (r : CylinderRegion) (k : ℕ)
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict r.strip] 0) :
    HasEndWeakJet r k f (fun _ _ => 0) := by
  intro ab hab
  refine ⟨(hasChartWeakJet_zero r.isOpen_strip k hf ab hab).1, ?_⟩
  simp

theorem endSobolevNorm_zero_of_ae_zero (r : CylinderRegion) (k : ℕ)
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict r.strip] 0) :
    endSobolevNorm r k f = 0 := by
  unfold endSobolevNorm
  have h0 : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G),
      endJetNormPow r k G) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine iInf₂_le_of_le (fun _ _ => 0) (hasEndWeakJet_zero r k hf) ?_
    simp [endJetNormPow]
  rw [h0]
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  rw [ENNReal.zero_rpow_of_pos hpos, ENNReal.zero_toReal]

theorem endSobolevNormVec_zero_of_ae_zero {ι : Type} [Fintype ι] (r : CylinderRegion) (k : ℕ)
    {f : PlaneCoord → ι → ℝ} (hf : f =ᵐ[volume.restrict r.strip] 0) :
    endSobolevNormVec r k f = 0 := by
  unfold endSobolevNormVec
  refine Finset.sum_eq_zero fun i _ => endSobolevNorm_zero_of_ae_zero r k ?_
  filter_upwards [hf] with x hx
  exact congrFun hx i

/-- If `t` and `s` agree a.e. on every punctured core and every end strip, then
`tgtNorm D k δb δm (t - s) = 0`. -/
theorem tgtNorm_sub_eq_zero_of_ae_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hopen : ∀ a : D.A, IsOpen (D.puncturedCore a))
    {t s : TgtTuple D}
    (hcore : ∀ a : D.A, t.1 a =ᵐ[volume.restrict (D.puncturedCore a)] s.1 a)
    (hend : ∀ e : D.E, t.2 e =ᵐ[volume.restrict (D.endData e).region.strip] s.2 e) :
    tgtNorm D k δb δm (t - s) = 0 := by
  unfold tgtNorm CylindricalEllipticData.puncturedSobolevNorm
  have h1 : ∑ a : D.A, chartSobolevNormVec (D.puncturedCore a) (k - 1) 2 ((t - s).1 a) = 0 := by
    refine Finset.sum_eq_zero fun a _ => chartSobolevNormVec_zero_of_ae_zero (hopen a) (k - 1) ?_
    filter_upwards [hcore a] with y hy
    change t.1 a y - s.1 a y = 0
    rw [hy, sub_self]
  have h2 : ∑ e : D.E, endSobolevNormVec (D.endData e).region (k - 1)
      (tgtWeighted D δb δm (t - s) e) = 0 := by
    refine Finset.sum_eq_zero fun e _ => endSobolevNormVec_zero_of_ae_zero _ (k - 1) ?_
    filter_upwards [hend e] with y hy
    change Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • (t.2 e y - s.2 e y) = 0
    rw [hy, sub_self, smul_zero]
  rw [h1, h2, add_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
