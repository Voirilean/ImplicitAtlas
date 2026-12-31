import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner.FaaDiBruno

/-!
# Context, Regularized Argument Jets, and Uniform `L∞` / `L²` Bounds

Bundles the hypotheses of `InnerSuperposition` in `InnerCtx`, constructs the regularized
derivative jets `uJet`, `gArg`, `dgArg`, `h0Arg`, `dhArg`, `d2Arg`, verifies `JetArgReg`,
and proves uniform `L∞` and `L²(disk 1)` bounds (including the uniform `M` bound on `jetSumH`).
-/

noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ContDiff BigOperators ENNReal
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner

/-! ### 1. Classical iterated directional derivatives `iterDerivVec` -/

/-- Classical iterated directional derivative of `f : PlaneCoord → Vec n` along `w`. -/
def iterDerivVec {n : ℕ} : List (Fin 2) → (PlaneCoord → Vec n) → PlaneCoord → Vec n
  | [], f => f
  | d :: w, f => fun z => fderiv ℝ (iterDerivVec w f) z (planeDir d)

theorem norm_planeDir (d : Fin 2) : ‖planeDir d‖ = 1 := by
  simp [planeDir, EuclideanSpace.norm_single]

theorem contDiffOn_and_eq_iterDerivVec {n : ℕ} {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → Vec n} :
    ∀ {m : ℕ} (_hf : ContDiffOn ℝ m f U) (w : List (Fin 2)) (_hw : w.length ≤ m),
      ContDiffOn ℝ (m - w.length : ℕ) (iterDerivVec w f) U ∧
      ∀ z ∈ U, iterDerivVec w f z =
        iteratedFDeriv ℝ w.length f z (fun i : Fin w.length => planeDir (w.get i))
  | m, hf, [], _ => by
    refine ⟨by simpa using hf, fun z _ => ?_⟩
    simp [iterDerivVec, iteratedFDeriv_zero_apply]
  | m, hf, d :: w, hw => by
    have hw_lt : w.length + 1 ≤ m := by simpa [List.length_cons] using hw
    obtain ⟨hcd_w, heq_w⟩ := contDiffOn_and_eq_iterDerivVec hU hf w (by omega)
    have hcd_dw : ContDiffOn ℝ (m - (d :: w).length : ℕ) (iterDerivVec (d :: w) f) U := by
      have h1 : ((m - (d :: w).length : ℕ) : WithTop ℕ∞) + 1 ≤ (m - w.length : ℕ) := by
        simp only [List.length_cons]
        norm_cast; omega
      exact (hcd_w.fderiv_of_isOpen hU h1).clm_apply contDiffOn_const
    refine ⟨hcd_dw, fun z hz => ?_⟩
    change fderiv ℝ (iterDerivVec w f) z (planeDir d) = _
    have hev : iterDerivVec w f =ᶠ[𝓝 z]
        (fun y => iteratedFDeriv ℝ w.length f y (fun i : Fin w.length => planeDir (w.get i))) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact heq_w y hy
    rw [hev.fderiv_eq]
    have hAt : ContDiffAt ℝ (w.length + 1 : ℕ) f z :=
      (hf.contDiffAt (hU.mem_nhds hz)).of_le (by exact_mod_cast hw_lt)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) z :=
      (hAt.iteratedFDeriv_right (m := 1) (by rw [add_comm]; exact_mod_cast le_rfl)).differentiableAt le_rfl
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => PlaneCoord) (Vec n)
      (fun i : Fin w.length => planeDir (w.get i))
    have hcomp := (ev.hasFDerivAt (x := iteratedFDeriv ℝ w.length f z)).comp z hdiff.hasFDerivAt
    have hfd := congrArg (fun L => L (planeDir d)) hcomp.fderiv
    simp only [ContinuousLinearMap.comp_apply, ev, ContinuousMultilinearMap.apply_apply] at hfd
    change fderiv ℝ (⇑ev ∘ iteratedFDeriv ℝ w.length f) z (planeDir d) = _
    rw [hfd]
    have hcons : (fun i : Fin (w.length + 1) => planeDir ((d :: w).get i)) =
        Fin.cons (planeDir d) (fun i : Fin w.length => planeDir (w.get i)) := by
      funext i; cases i using Fin.cases <;> rfl
    change fderiv ℝ (iteratedFDeriv ℝ w.length f) z (planeDir d) (fun i => planeDir (w.get i)) =
      iteratedFDeriv ℝ (w.length + 1) f z (fun i : Fin (w.length + 1) => planeDir ((d :: w).get i))
    rw [hcons, iteratedFDeriv_succ_apply_left]
    rfl

theorem iterDerivVec_add {n : ℕ} {U : Set PlaneCoord} (hU : IsOpen U)
    {f g : PlaneCoord → Vec n} :
    ∀ {m : ℕ}, ContDiffOn ℝ m f U → ContDiffOn ℝ m g U →
      ∀ (w : List (Fin 2)), w.length ≤ m →
        ∀ z ∈ U, iterDerivVec w (f + g) z = iterDerivVec w f z + iterDerivVec w g z
  | _, _, _, [], _, z, _ => rfl
  | m, hf, hg, d :: w, hw, z, hz => by
    have hw_lt : w.length + 1 ≤ m := by simpa [List.length_cons] using hw
    have ih := iterDerivVec_add hU hf hg w (by omega)
    have hcd_f := (contDiffOn_and_eq_iterDerivVec hU hf w (by omega)).1
    have hcd_g := (contDiffOn_and_eq_iterDerivVec hU hg w (by omega)).1
    have hdf : DifferentiableAt ℝ (iterDerivVec w f) z :=
      (hcd_f.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hdg : DifferentiableAt ℝ (iterDerivVec w g) z :=
      (hcd_g.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hev : iterDerivVec w (f + g) =ᶠ[𝓝 z] (fun y => iterDerivVec w f y + iterDerivVec w g y) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact ih y hy
    change fderiv ℝ (iterDerivVec w (f + g)) z (planeDir d) = _
    rw [hev.fderiv_eq, (hdf.hasFDerivAt.add hdg.hasFDerivAt).fderiv]
    rfl

theorem iterDerivVec_smul {n : ℕ} {U : Set PlaneCoord} (hU : IsOpen U)
    (c : ℝ) {f : PlaneCoord → Vec n} :
    ∀ {m : ℕ}, ContDiffOn ℝ m f U →
      ∀ (w : List (Fin 2)), w.length ≤ m →
        ∀ z ∈ U, iterDerivVec w (c • f) z = c • iterDerivVec w f z
  | _, _, [], _, z, _ => rfl
  | m, hf, d :: w, hw, z, hz => by
    have hw_lt : w.length + 1 ≤ m := by simpa [List.length_cons] using hw
    have ih := iterDerivVec_smul hU c hf w (by omega)
    have hcd_f := (contDiffOn_and_eq_iterDerivVec hU hf w (by omega)).1
    have hdf : DifferentiableAt ℝ (iterDerivVec w f) z :=
      (hcd_f.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_cast; omega)
    have hev : iterDerivVec w (c • f) =ᶠ[𝓝 z] (fun y => c • iterDerivVec w f y) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact ih y hy
    change fderiv ℝ (iterDerivVec w (c • f)) z (planeDir d) = _
    rw [hev.fderiv_eq, (hdf.hasFDerivAt.const_smul c).fderiv]
    rfl

theorem chartWeakCovWord_iterDerivVec {n : ℕ} {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → Vec n} :
    ∀ {m : ℕ}, ContDiffOn ℝ m f U →
      ∀ (w : List (Fin 2)), w.length ≤ m →
        chartWeakCovWord U 0 w f (iterDerivVec w f)
  | _, _, [], _ => EventuallyEq.rfl
  | m, hf, d :: w, hw => by
    have hw_lt : w.length + 1 ≤ m := by simpa [List.length_cons] using hw
    refine ⟨iterDerivVec w f, chartWeakCovWord_iterDerivVec hU hf w (by omega), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro i
    have hcd_w := (contDiffOn_and_eq_iterDerivVec hU hf w (by omega)).1
    have hcd_w1 : ContDiffOn ℝ 1 (iterDerivVec w f) U :=
      hcd_w.of_le (by norm_cast; omega)
    have hcd_i : ContDiffOn ℝ 1 (fun z => iterDerivVec w f z i) U :=
      contDiffOn_pi.1 hcd_w1 i
    have hwk := chartWeakDeriv_of_contDiffOn hU hcd_i d
    refine chartWeakDeriv_congr EventuallyEq.rfl ?_ hwk
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp z
      ((hcd_w1.contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt).fderiv
    exact congrArg (fun L => L (planeDir d)) hproj

/-! ### 2. `InnerCtx` bundling the hypotheses of `InnerSuperposition` -/

/-- Bundled hypotheses of `InnerSuperposition` for a single component `A = A_i` and parameter `p`. -/
structure InnerCtx (P E X : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (q n k : ℕ) where
  hk : 6 ≤ k
  A : Args P E q n → Out n
  ρ : ℝ
  C : ℝ
  R : ℝ
  B : ℝ
  hρ : 0 < ρ
  hC : 0 < C
  hR : 0 < R
  hB : 0 < B
  hA_cd : ContDiffOn ℝ ∞ A (Hood (P := P) (E := E) q n ρ)
  hA_bd : ∀ a ∈ Hood (P := P) (E := E) q n ρ, ∀ l : ℕ, l ≤ k + 1 → ‖iteratedFDeriv ℝ l A a‖ ≤ C
  p : P
  hp : ‖p‖ < ρ
  e : X →L[ℝ] E
  he : ∀ x : X, ‖e x‖ ≤ B * ‖x‖
  t : Fin q → X → PlaneCoord
  ht : ∀ j : Fin q, ContDiffOn ℝ 2 (t j) (ball 0 R) ∧
    ∀ x ∈ ball (0 : X) R, t j x ∈ disk 1 ∧ ‖fderiv ℝ (t j) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 (t j) x‖ ≤ B
  u : X →ₗ[ℝ] (PlaneCoord → Vec n)
  hu_sq : ∀ x : X, ∃ a : ℝ, CompactSq k (u x) a ∧ a ≤ ‖x‖ ^ 2
  hu_cd : ∀ x : X, ∀ l : ℕ, l + 2 ≤ k → ContDiffOn ℝ l (u x) (disk 2)
  hu_bd : ∀ x z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ k → ‖iteratedFDeriv ℝ l (u x) z‖ ≤ B * ‖x‖

namespace InnerCtx

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q n k : ℕ}
  (ctx : InnerCtx P E X q n k)

/-- Working radius `r = min (min R 1) (ρ / (2 * B))`. -/
def rad : ℝ := min (min ctx.R 1) (ctx.ρ / (2 * ctx.B))

theorem rad_pos : 0 < ctx.rad := by
  have h1 : 0 < min ctx.R 1 := lt_min ctx.hR one_pos
  have h2 : 0 < ctx.ρ / (2 * ctx.B) := div_pos ctx.hρ (by linarith [ctx.hB])
  exact lt_min h1 h2

theorem rad_le_R : ctx.rad ≤ ctx.R :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem rad_le_one : ctx.rad ≤ 1 :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem rad_le_rho_div : ctx.rad ≤ ctx.ρ / (2 * ctx.B) :=
  min_le_right _ _

set_option linter.unusedSectionVars false in
include ctx in
/-- `disk 1` is open and has finite positive Lebesgue measure. -/
theorem disk_isOpen (r : ℝ) : IsOpen (disk r) := isOpen_ball

set_option linter.unusedSectionVars false in
include ctx in
theorem disk1_subset_disk2 : disk 1 ⊆ disk 2 :=
  ball_subset_ball (by norm_num)

set_option linter.unusedSectionVars false in
include ctx in
theorem closedBall1_subset_disk2 : closedBall (0 : PlaneCoord) 1 ⊆ disk 2 :=
  closedBall_subset_ball (by norm_num)

/-- Measure on `disk 1`. -/
abbrev μ1 : Measure PlaneCoord := volume.restrict (disk 1)

set_option linter.unusedSectionVars false in
include ctx in
theorem volume_disk1_lt_top : volume (disk 1) < (⊤ : ℝ≥0∞) :=
  measure_ball_lt_top

/-- Chosen weak jet `Ju x` of `u x` of order `k` on `disk 2`. -/
def Ju (x : X) : List (Fin 2) → PlaneCoord → Vec n :=
  (ctx.hu_sq x).choose_spec.1.2.choose

theorem Ju_hasCovJet (x : X) : HasCovJet (disk 2) 0 k (ctx.u x) (ctx.Ju x) :=
  (ctx.hu_sq x).choose_spec.1.2.choose_spec.1

theorem Ju_normSq (x : X) :
    HasWeightedNormSq (volume.restrict (disk 1)) k 0 (fun _ => 0) 0
      (pieceJets 0 (ctx.u x) (ctx.Ju x)) (ctx.hu_sq x).choose :=
  (ctx.hu_sq x).choose_spec.1.2.choose_spec.2

theorem Ju_normSq_le (x : X) : (ctx.hu_sq x).choose ≤ ‖x‖ ^ 2 :=
  (ctx.hu_sq x).choose_spec.2

theorem hu_cd_k2 (x : X) : ContDiffOn ℝ (k - 2 : ℕ) (ctx.u x) (disk 2) :=
  ctx.hu_cd x (k - 2) (by have := ctx.hk; omega)

/-- Hybrid jet of `u x`: classical `iterDerivVec` for `|w| ≤ k - 2`, weak `Ju x` for `|w| > k - 2`. -/
def uJet (x : X) (w : List (Fin 2)) (z : PlaneCoord) : Vec n :=
  if w.length ≤ k - 2 then iterDerivVec w (ctx.u x) z else ctx.Ju x w z

theorem uJet_ae_eq_Ju (x : X) {w : List (Fin 2)} (hw : w.length ≤ k) :
    ctx.uJet x w =ᵐ[volume.restrict (disk 2)] ctx.Ju x w := by
  by_cases hle : w.length ≤ k - 2
  · have h1 := chartWeakCovWord_iterDerivVec (ctx.disk_isOpen 2) (ctx.hu_cd_k2 x) w hle
    have h2 := ctx.Ju_hasCovJet x w hw
    have hu := wordUnique (ctx.disk_isOpen 2) w h1 h2
    filter_upwards [hu] with z hz
    simpa [uJet, hle] using hz
  · refine EventuallyEq.of_eq ?_
    funext z; simp [uJet, hle]

theorem uJet_ae_eq_Ju_disk1 (x : X) {w : List (Fin 2)} (hw : w.length ≤ k) :
    ctx.uJet x w =ᵐ[μ1] ctx.Ju x w :=
  (ctx.uJet_ae_eq_Ju x hw).filter_mono (ae_mono (Measure.restrict_mono ctx.disk1_subset_disk2 le_rfl))

theorem uJet_add_ae (x y : X) {w : List (Fin 2)} (hw : w.length ≤ k) :
    ctx.uJet (x + y) w =ᵐ[μ1] ctx.uJet x w + ctx.uJet y w := by
  have hsum : ctx.u (x + y) = ctx.u x + ctx.u y := map_add ctx.u x y
  have h1 := ctx.Ju_hasCovJet (x + y) w hw
  have h2 : chartWeakCovWord (disk 2) 0 w (ctx.u (x + y)) (ctx.Ju x w + ctx.Ju y w) := by
    rw [hsum]
    exact wordAdd (ctx.disk_isOpen 2) w (ctx.Ju_hasCovJet x w hw) (ctx.Ju_hasCovJet y w hw)
  have hu := (wordUnique (ctx.disk_isOpen 2) w h1 h2).filter_mono
    (ae_mono (Measure.restrict_mono ctx.disk1_subset_disk2 le_rfl))
  exact (ctx.uJet_ae_eq_Ju_disk1 (x + y) hw).trans
    (hu.trans ((ctx.uJet_ae_eq_Ju_disk1 x hw).symm.add (ctx.uJet_ae_eq_Ju_disk1 y hw).symm))

theorem uJet_smul_ae (c : ℝ) (x : X) {w : List (Fin 2)} (hw : w.length ≤ k) :
    ctx.uJet (c • x) w =ᵐ[μ1] c • ctx.uJet x w := by
  have hsm : ctx.u (c • x) = c • ctx.u x := map_smul ctx.u c x
  have h1 := ctx.Ju_hasCovJet (c • x) w hw
  have h2 : chartWeakCovWord (disk 2) 0 w (ctx.u (c • x)) (c • ctx.Ju x w) := by
    rw [hsm]
    exact wordScale c w (ctx.Ju_hasCovJet x w hw)
  have hu := (wordUnique (ctx.disk_isOpen 2) w h1 h2).filter_mono
    (ae_mono (Measure.restrict_mono ctx.disk1_subset_disk2 le_rfl))
  exact (ctx.uJet_ae_eq_Ju_disk1 (c • x) hw).trans
    (hu.trans ((ctx.uJet_ae_eq_Ju_disk1 x hw).symm.const_smul c))

theorem norm_uJet_le_Linf (x : X) {w : List (Fin 2)} (hw : w.length ≤ k - 2)
    {z : PlaneCoord} (hz : z ∈ disk 1) :
    ‖ctx.uJet x w z‖ ≤ ctx.B * ‖x‖ := by
  simp only [uJet, hw, ↓reduceIte]
  rw [(contDiffOn_and_eq_iterDerivVec (ctx.disk_isOpen 2) (ctx.hu_cd_k2 x) w hw).2 z
    (ctx.disk1_subset_disk2 hz)]
  calc ‖iteratedFDeriv ℝ w.length (ctx.u x) z (fun i => planeDir (w.get i))‖
      ≤ ‖iteratedFDeriv ℝ w.length (ctx.u x) z‖ * ∏ i : Fin w.length, ‖planeDir (w.get i)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ w.length (ctx.u x) z‖ := by simp [norm_planeDir]
    _ ≤ ctx.B * ‖x‖ := ctx.hu_bd x z hz w.length (by have := ctx.hk; omega)

/-- `uJet x w` is a.e. strongly measurable on `disk 1` and has `eLpNorm ≤ ‖x‖` in `L²(disk 1)`. -/
theorem uJet_aestronglyMeasurable (x : X) {w : List (Fin 2)} (hw : w.length ≤ k) :
    AEStronglyMeasurable (ctx.uJet x w) μ1 := by
  have hmeas_Ju : AEStronglyMeasurable (ctx.Ju x w) μ1 := by
    have heq : ctx.Ju x w = fun z => ∑ i : Fin n, Pi.single i (ctx.Ju x w z i) := by
      funext z; ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ => ?_
    have hi := (wordMeas (ctx.hu_sq x).choose_spec.1.1 (ctx.disk_isOpen 2) w
      (ctx.Ju_hasCovJet x w hw) i).mono_measure (Measure.restrict_mono ctx.disk1_subset_disk2 le_rfl)
    exact (continuous_single i).comp_aestronglyMeasurable hi
  exact hmeas_Ju.congr (ctx.uJet_ae_eq_Ju_disk1 x hw).symm

theorem uJet_eLpNorm_le (x : X) {w : List (Fin 2)} (hw : w.length ≤ k) :
    eLpNorm (ctx.uJet x w) 2 μ1 ≤ ENNReal.ofReal ‖x‖ := by
  have hwf := (ctx.Ju_normSq x).1
  have hval := (ctx.Ju_normSq x).2
  have hle_x := ctx.Ju_normSq_le x
  -- Compare `‖uJet x w z‖² ≤ weightedIntegrand k 0 0 (pieceJets 0 (u x) (Ju x)) z` a.e. on `disk 1`
  have hae_le : ∀ᵐ z ∂μ1, (‖ctx.uJet x w z‖ : ℝ) ^ 2 ≤
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 (ctx.u x) (ctx.Ju x) z j) ^ 2) *
        Real.exp (2 * 0 * 0) := by
    have h0 : ctx.u x =ᵐ[μ1] ctx.Ju x [] :=
      (ctx.Ju_hasCovJet x [] (Nat.zero_le _)).filter_mono
        (ae_mono (Measure.restrict_mono ctx.disk1_subset_disk2 le_rfl))
    filter_upwards [ctx.uJet_ae_eq_Ju_disk1 x hw, h0] with z hz hz0
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    rw [hz]
    have hnorm_sq : ‖ctx.Ju x w z‖ ^ 2 ≤ frameNormSq (ctx.Ju x w z) := by
      have hle : ‖ctx.Ju x w z‖ ≤ Real.sqrt (frameNormSq (ctx.Ju x w z)) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        calc ‖ctx.Ju x w z i‖ = Real.sqrt ((ctx.Ju x w z i) ^ 2) := by
              rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
          _ ≤ Real.sqrt (frameNormSq (ctx.Ju x w z)) :=
              Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin n => (ctx.Ju x w z j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      calc ‖ctx.Ju x w z‖ ^ 2 ≤ (Real.sqrt (frameNormSq (ctx.Ju x w z))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = frameNormSq (ctx.Ju x w z) :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hmem_range : w.length ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hw)
    have hterm_le : frameNormSq (ctx.Ju x w z) ≤ (pieceJets 0 (ctx.u x) (ctx.Ju x) z w.length) ^ 2 := by
      cases hw_eq : w.length with
      | zero =>
        have hw_nil : w = [] := List.eq_nil_of_length_eq_zero hw_eq
        subst hw_nil
        simp only [pieceJets, sub_zero, hz0]
        have hnn : 0 ≤ frameNormSq (ctx.Ju x [] z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.sq_sqrt hnn]
      | succ m =>
        simp only [pieceJets]
        have hnn : 0 ≤ covTensorNormSq (ctx.Ju x) (m + 1) z :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.sq_sqrt hnn]
        let a : Fin (m + 1) → Fin 2 := fun i => w.get (Fin.cast hw_eq.symm i)
        have ha : List.ofFn a = w := by
          refine List.ext_getElem (by simp [hw_eq]) fun i h1 h2 => ?_
          rw [List.getElem_ofFn]; rfl
        rw [← ha]
        exact Finset.single_le_sum (f := fun b : Fin (m + 1) → Fin 2 => frameNormSq (ctx.Ju x (List.ofFn b) z))
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    exact hnorm_sq.trans (hterm_le.trans
      (Finset.single_le_sum (f := fun j => (pieceJets 0 (ctx.u x) (ctx.Ju x) z j) ^ 2)
        (fun j _ => sq_nonneg _) hmem_range))
  have hint_sq : Integrable (fun z => ‖ctx.uJet x w z‖ ^ 2) μ1 := by
    refine Integrable.mono' hwf ((ctx.uJet_aestronglyMeasurable x hw).norm.pow 2) ?_
    filter_upwards [hae_le] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  have hint_le : ∫ z, ‖ctx.uJet x w z‖ ^ 2 ∂μ1 ≤ ‖x‖ ^ 2 := by
    calc ∫ z, ‖ctx.uJet x w z‖ ^ 2 ∂μ1
        ≤ ∫ z, (∑ j ∈ Finset.range (k + 1), (pieceJets 0 (ctx.u x) (ctx.Ju x) z j) ^ 2) *
            Real.exp (2 * 0 * 0) ∂μ1 := integral_mono_ae hint_sq hwf hae_le
      _ = (ctx.hu_sq x).choose := by simpa [weightedIntegral, weightedIntegrand, μ1] using hval.symm
      _ ≤ ‖x‖ ^ 2 := hle_x
  rw [← ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) (by norm_num)]
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num)]
  have hl_eq : ∫⁻ z, ‖ctx.uJet x w z‖ₑ ^ (2 : ℝ) ∂μ1 =
      ENNReal.ofReal (∫ z, ‖ctx.uJet x w z‖ ^ 2 ∂μ1) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_two, ofReal_norm_eq_enorm]
  rw [hl_eq]
  simpa [Real.rpow_two] using ENNReal.ofReal_le_ofReal hint_le

/-! ### 3. Argument curves `gArg`, `dgArg`, `h0Arg`, `dhArg`, `d2Arg` -/

/-- The argument map `z ↦ arg p e t u x z`. -/
def gArg (x : X) (z : PlaneCoord) : Args P E q n :=
  arg ctx.p ctx.e ctx.t ctx.u x z

/-- First-order directional derivative `z ↦ darg e t u x h z`. -/
def h0Arg (x h : X) (z : PlaneCoord) : Args P E q n :=
  darg ctx.e ctx.t ctx.u x h z

/-- Second-order `x`-derivative of `arg` (constant in `z`, supported only in the `Mark q` slot). -/
def d2Arg (x h₁ h₂ : X) : Args P E q n :=
  (0, 0, 0, fun j => iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂], 0, 0)

/-- `z`-derivative jet of `gArg x` along `w ≠ []`. -/
def dgArg (x : X) (w : List (Fin 2)) (z : PlaneCoord) : Args P E q n :=
  match w with
  | [d] => (0, planeDir d, 0, 0, ctx.uJet x [d] z, mkCLM (fun e => ctx.uJet x [d, e] z))
  | _ => injJet (ctx.uJet x w z) (mkCLM (fun e => ctx.uJet x (w ++ [e]) z))

/-- `z`-derivative jet of `h0Arg x h` along `w ≠ []` (independent of `x`). -/
def dhArg (h : X) (w : List (Fin 2)) (z : PlaneCoord) : Args P E q n :=
  injJet (ctx.uJet h w z) (mkCLM (fun e => ctx.uJet h (w ++ [e]) z))

private theorem norm_fderiv_le_norm_iteratedFDeriv_one {E₁ F₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] (f : E₁ → F₁) (z : E₁) :
    ‖fderiv ℝ f z‖ ≤ ‖iteratedFDeriv ℝ 1 f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h : fderiv ℝ f z v = iteratedFDeriv ℝ 1 f z ![v] := by
    simp [iteratedFDeriv_one_apply]
  rw [h]
  simpa using ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 1 f z) ![v]

theorem gArg_mem_hood {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {z : PlaneCoord} (hz : z ∈ closedBall (0 : PlaneCoord) 1) :
    ctx.gArg x z ∈ Hood (P := P) (E := E) q n ctx.ρ := by
  have hxr : ‖x‖ < ctx.rad := by simpa using hx
  have hxR : x ∈ ball (0 : X) ctx.R := by
    simp only [mem_ball_zero_iff]; exact lt_of_lt_of_le hxr ctx.rad_le_R
  have hBx : ctx.B * ‖x‖ < ctx.ρ := by
    have h1 : ctx.B * ‖x‖ < ctx.B * (ctx.ρ / (2 * ctx.B)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hxr ctx.rad_le_rho_div) ctx.hB
    have h2 : ctx.B * (ctx.ρ / (2 * ctx.B)) = ctx.ρ / 2 := by
      field_simp [ctx.hB.ne']; ring
    linarith [ctx.hρ]
  have hu_cont : ContinuousOn (ctx.u x) (disk 2) := (ctx.hu_cd_k2 x).continuousOn
  have hdu_cont : ContinuousOn (fderiv ℝ (ctx.u x)) (disk 2) :=
    (ctx.hu_cd_k2 x).continuousOn_fderiv_of_isOpen (ctx.disk_isOpen 2) (by have := ctx.hk; norm_cast; omega)
  have hcl : closedBall (0 : PlaneCoord) 1 = closure (disk 1) :=
    (closure_ball (0 : PlaneCoord) one_ne_zero).symm
  have hu_bd_cl : ‖ctx.u x z‖ ≤ ctx.B * ‖x‖ := by
    have hle : ∀ y ∈ disk 1, ‖ctx.u x y‖ ≤ ctx.B * ‖x‖ := fun y hy => by
      simpa [iteratedFDeriv_zero_apply] using ctx.hu_bd x y hy 0 (by have := ctx.hk; omega)
    have hmem : z ∈ closure (disk 1) := hcl ▸ hz
    haveI : (𝓝 z ⊓ 𝓟 (disk 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hca : ContinuousAt (fun y => ‖ctx.u x y‖) z :=
      (hu_cont.continuousAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).norm
    exact le_of_tendsto (hca.tendsto.mono_left inf_le_left)
      (eventually_inf_principal.2 (Eventually.of_forall hle))
  have hdu_bd_cl : ‖fderiv ℝ (ctx.u x) z‖ ≤ ctx.B * ‖x‖ := by
    have hle : ∀ y ∈ disk 1, ‖fderiv ℝ (ctx.u x) y‖ ≤ ctx.B * ‖x‖ := fun y hy =>
      (norm_fderiv_le_norm_iteratedFDeriv_one _ _).trans
        (ctx.hu_bd x y hy 1 (by have := ctx.hk; omega))
    have hmem : z ∈ closure (disk 1) := hcl ▸ hz
    haveI : (𝓝 z ⊓ 𝓟 (disk 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hca : ContinuousAt (fun y => ‖fderiv ℝ (ctx.u x) y‖) z :=
      (hdu_cont.continuousAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).norm
    exact le_of_tendsto (hca.tendsto.mono_left inf_le_left)
      (eventually_inf_principal.2 (Eventually.of_forall hle))
  refine ⟨ctx.hp, ?_, (ctx.he x).trans_lt hBx, fun j => ?_, hu_bd_cl.trans_lt hBx, hdu_bd_cl.trans_lt hBx⟩
  · simp only [gArg, arg, mem_ball_zero_iff]
    have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
    linarith [ctx.hρ]
  · simp only [gArg, arg, mem_ball_zero_iff]
    have ht1 : ‖ctx.t j x‖ < 1 := by simpa [disk, mem_ball_zero_iff] using (ctx.ht j).2 x hxR |>.1
    linarith [ctx.hρ]

theorem gArg_contDiffOn (x : X) : ContDiffOn ℝ 1 (ctx.gArg x) (disk 2) := by
  have hcd : ContDiffOn ℝ 2 (ctx.u x) (disk 2) := ctx.hu_cd x 2 (by have := ctx.hk; omega)
  have hu1 : ContDiffOn ℝ 1 (ctx.u x) (disk 2) := hcd.of_le (by norm_cast)
  have hdu1 : ContDiffOn ℝ 1 (fderiv ℝ (ctx.u x)) (disk 2) :=
    hcd.fderiv_of_isOpen (ctx.disk_isOpen 2) (by norm_cast)
  exact contDiffOn_const.prod (contDiffOn_id.prod (contDiffOn_const.prod
    (contDiffOn_const.prod (hu1.prod hdu1))))

theorem h0Arg_contDiffOn (x h : X) : ContDiffOn ℝ 1 (ctx.h0Arg x h) (disk 2) := by
  have hcd : ContDiffOn ℝ 2 (ctx.u h) (disk 2) := ctx.hu_cd h 2 (by have := ctx.hk; omega)
  have hu1 : ContDiffOn ℝ 1 (ctx.u h) (disk 2) := hcd.of_le (by norm_cast)
  have hdu1 : ContDiffOn ℝ 1 (fderiv ℝ (ctx.u h)) (disk 2) :=
    hcd.fderiv_of_isOpen (ctx.disk_isOpen 2) (by norm_cast)
  exact contDiffOn_const.prod (contDiffOn_const.prod (contDiffOn_const.prod
    (contDiffOn_const.prod (hu1.prod hdu1))))

theorem fderiv_gArg (x : X) (d : Fin 2) {z : PlaneCoord} (hz : z ∈ disk 2) :
    fderiv ℝ (ctx.gArg x) z (planeDir d) = ctx.dgArg x [d] z := by
  have hcd : ContDiffOn ℝ 2 (ctx.u x) (disk 2) := ctx.hu_cd x 2 (by have := ctx.hk; omega)
  have hdu : DifferentiableAt ℝ (ctx.u x) z :=
    ((hcd.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      ((ctx.disk_isOpen 2).mem_nhds hz)).differentiableAt le_rfl
  have hd2u : DifferentiableAt ℝ (fderiv ℝ (ctx.u x)) z :=
    ((hcd.fderiv_of_isOpen (ctx.disk_isOpen 2) (by norm_cast)).contDiffAt
      ((ctx.disk_isOpen 2).mem_nhds hz)).differentiableAt le_rfl
  have hfd := ((hasFDerivAt_const ctx.p z).prod
    ((hasFDerivAt_id z).prod ((hasFDerivAt_const (ctx.e x) z).prod
      ((hasFDerivAt_const (fun j => ctx.t j x) z).prod
        (hdu.hasFDerivAt.prod hd2u.hasFDerivAt))))).fderiv
  have happ := congrArg (fun L => L (planeDir d)) hfd
  have h1 : fderiv ℝ (ctx.u x) z (planeDir d) = ctx.uJet x [d] z := by
    have hk2 : ([d] : List (Fin 2)).length ≤ k - 2 := by have := ctx.hk; simp; omega
    simp only [uJet, hk2, ↓reduceIte, iterDerivVec]
  have h2 : fderiv ℝ (fderiv ℝ (ctx.u x)) z (planeDir d) = mkCLM (fun e => ctx.uJet x [d, e] z) := by
    rw [← mkCLM_eq_self (fderiv ℝ (fderiv ℝ (ctx.u x)) z (planeDir d))]
    congr 1; funext e
    have hk2 : ([d, e] : List (Fin 2)).length ≤ k - 2 := by have := ctx.hk; simp; omega
    simp only [uJet, hk2, ↓reduceIte, iterDerivVec]
    have hev := ((ContinuousLinearMap.apply ℝ (Vec n) (planeDir e)).hasFDerivAt.comp z
      hd2u.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (planeDir d)) hev).symm
  simpa [gArg, arg, dgArg, h1, h2] using happ

theorem fderiv_h0Arg (x h : X) (d : Fin 2) {z : PlaneCoord} (hz : z ∈ disk 2) :
    fderiv ℝ (ctx.h0Arg x h) z (planeDir d) = ctx.dhArg h [d] z := by
  have hcd : ContDiffOn ℝ 2 (ctx.u h) (disk 2) := ctx.hu_cd h 2 (by have := ctx.hk; omega)
  have hdu : DifferentiableAt ℝ (ctx.u h) z :=
    ((hcd.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      ((ctx.disk_isOpen 2).mem_nhds hz)).differentiableAt le_rfl
  have hd2u : DifferentiableAt ℝ (fderiv ℝ (ctx.u h)) z :=
    ((hcd.fderiv_of_isOpen (ctx.disk_isOpen 2) (by norm_cast)).contDiffAt
      ((ctx.disk_isOpen 2).mem_nhds hz)).differentiableAt le_rfl
  have hfd := ((hasFDerivAt_const (0 : P) z).prod
    ((hasFDerivAt_const (0 : PlaneCoord) z).prod ((hasFDerivAt_const (ctx.e h) z).prod
      ((hasFDerivAt_const (fun j => fderiv ℝ (ctx.t j) x h) z).prod
        (hdu.hasFDerivAt.prod hd2u.hasFDerivAt))))).fderiv
  have happ := congrArg (fun L => L (planeDir d)) hfd
  have h1 : fderiv ℝ (ctx.u h) z (planeDir d) = ctx.uJet h [d] z := by
    have hk2 : ([d] : List (Fin 2)).length ≤ k - 2 := by have := ctx.hk; simp; omega
    simp only [uJet, hk2, ↓reduceIte, iterDerivVec]
  have h2 : fderiv ℝ (fderiv ℝ (ctx.u h)) z (planeDir d) = mkCLM (fun e => ctx.uJet h [d, e] z) := by
    rw [← mkCLM_eq_self (fderiv ℝ (fderiv ℝ (ctx.u h)) z (planeDir d))]
    congr 1; funext e
    have hk2 : ([d, e] : List (Fin 2)).length ≤ k - 2 := by have := ctx.hk; simp; omega
    simp only [uJet, hk2, ↓reduceIte, iterDerivVec]
    have hev := ((ContinuousLinearMap.apply ℝ (Vec n) (planeDir e)).hasFDerivAt.comp z
      hd2u.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (planeDir d)) hev).symm
  simpa [h0Arg, darg, dhArg, injJet, h1, h2] using happ

private theorem contDiffOn_mkCLM {U : Set PlaneCoord} {f : PlaneCoord → Fin 2 → Vec n}
    (hf : ∀ e : Fin 2, ContDiffOn ℝ 1 (fun z => f z e) U) :
    ContDiffOn ℝ 1 (fun z => mkCLM (f z)) U := by
  have h : (fun z => mkCLM (f z)) =
      fun z => ∑ e : Fin 2, (EuclideanSpace.proj e).smulRight (f z e) := rfl
  rw [h]
  refine ContDiffOn.sum fun e _ => ?_
  let L : Vec n →L[ℝ] (PlaneCoord →L[ℝ] Vec n) :=
    ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj e)
  exact L.contDiff.contDiffOn.comp (hf e) (mapsTo_univ _ _)

private theorem fderiv_mkCLM {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → Fin 2 → Vec n}
    (hf : ∀ e : Fin 2, ContDiffOn ℝ 1 (fun z => f z e) U) (d : Fin 2) {z : PlaneCoord} (hz : z ∈ U) :
    fderiv ℝ (fun y => mkCLM (f y)) z (planeDir d) =
      mkCLM (fun e => fderiv ℝ (fun y => f y e) z (planeDir d)) := by
  have h1 : ∀ e : Fin 2, HasFDerivAt (fun y => (EuclideanSpace.proj e).smulRight (f y e))
      ((ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj e)).comp
        (fderiv ℝ (fun y => f y e) z)) z := fun e =>
    (ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj e)).hasFDerivAt.comp z
      (((hf e).contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun e _ => h1 e
  have hfd := congrArg (fun T => T (planeDir d)) hsum.fderiv
  simpa [mkCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply] using hfd

theorem uJet_chartWeakDeriv (x : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) (d : Fin 2) (i : Fin n) :
    chartWeakDeriv (disk 1) (planeDir d) (fun z => ctx.uJet x w z i) (fun z => ctx.uJet x (d :: w) z i) := by
  have hdw : (d :: w).length ≤ k := by simp only [List.length_cons]; have := ctx.hk; omega
  obtain ⟨h, hh, hderiv⟩ := ctx.Ju_hasCovJet x (d :: w) hdw
  have heq_h : h =ᵐ[volume.restrict (disk 2)] ctx.Ju x w :=
    wordUnique (ctx.disk_isOpen 2) w hh (ctx.Ju_hasCovJet x w (by have := ctx.hk; omega))
  have hwk2 : chartWeakDeriv (disk 2) (planeDir d) (fun z => ctx.Ju x w z i) (fun z => ctx.Ju x (d :: w) z i) :=
    chartWeakDeriv_congr (heq_h.fun_comp (fun v => v i)) EventuallyEq.rfl
      ((chartWeakCovDeriv_zero_iff d _ _).1 hderiv i)
  have hwk1 : chartWeakDeriv (disk 1) (planeDir d) (fun z => ctx.Ju x w z i) (fun z => ctx.Ju x (d :: w) z i) := by
    refine ⟨hwk2.1.mono_set ctx.disk1_subset_disk2, hwk2.2.1.mono_set ctx.disk1_subset_disk2,
      fun φ hφ => ?_⟩
    have hφ2 : IsChartTestFunction (disk 2) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans ctx.disk1_subset_disk2⟩
    have hsupp1 : ∀ z ∉ disk 1, φ z = 0 := fun z hz =>
      image_eq_zero_of_nmem_tsupport fun hmem => hz (hφ.2.2 hmem)
    have hsupp2 : ∀ z ∉ disk 1, fderiv ℝ φ z (planeDir d) = 0 := fun z hz =>
      image_eq_zero_of_nmem_tsupport (f := fun x => fderiv ℝ φ x (planeDir d)) fun hmem =>
        hz (hφ.2.2 (tsupport_fderiv_apply_subset _ hmem))
    have hI1 : ∫ z in disk 1, ctx.Ju x w z i * fderiv ℝ φ z (planeDir d) =
        ∫ z in disk 2, ctx.Ju x w z i * fderiv ℝ φ z (planeDir d) := by
      rw [← integral_indicator (ctx.disk_isOpen 1).measurableSet,
        ← integral_indicator (ctx.disk_isOpen 2).measurableSet]
      congr 1; funext z
      by_cases hz1 : z ∈ disk 1
      · simp [Set.indicator, hz1, ctx.disk1_subset_disk2 hz1]
      · simp [Set.indicator, hz1, hsupp2 z hz1]
    have hI2 : ∫ z in disk 1, ctx.Ju x (d :: w) z i * φ z =
        ∫ z in disk 2, ctx.Ju x (d :: w) z i * φ z := by
      rw [← integral_indicator (ctx.disk_isOpen 1).measurableSet,
        ← integral_indicator (ctx.disk_isOpen 2).measurableSet]
      congr 1; funext z
      by_cases hz1 : z ∈ disk 1
      · simp [Set.indicator, hz1, ctx.disk1_subset_disk2 hz1]
      · simp [Set.indicator, hz1, hsupp1 z hz1]
    rw [hI1, hI2]
    exact hwk2.2.2 φ hφ2
  exact chartWeakDeriv_congr ((ctx.uJet_ae_eq_Ju_disk1 x (by have := ctx.hk; omega)).symm.fun_comp (fun v => v i))
    ((ctx.uJet_ae_eq_Ju_disk1 x hdw).symm.fun_comp (fun v => v i)) hwk1

theorem jetArgReg_dhArg (h : X) : JetArgReg (disk 1) k (ctx.dhArg h) := by
  refine ⟨fun w _ hw => ?_, fun w hw1 hw2 d => ?_⟩
  · have hcd_w : ContDiffOn ℝ 1 (ctx.uJet h w) (disk 1) := by
      have hle : w.length ≤ k - 2 := by have := ctx.hk; omega
      have h1 := (contDiffOn_and_eq_iterDerivVec (ctx.disk_isOpen 2) (ctx.hu_cd_k2 h) w hle).1
      have h2 : ContDiffOn ℝ 1 (iterDerivVec w (ctx.u h)) (disk 1) :=
        (h1.of_le (by have := ctx.hk; norm_cast; omega)).mono ctx.disk1_subset_disk2
      exact h2.congr fun z _ => by simp only [uJet, hle, ↓reduceIte]
    have hcd_we : ∀ e : Fin 2, ContDiffOn ℝ 1 (ctx.uJet h (w ++ [e])) (disk 1) := fun e => by
      have hle : (w ++ [e]).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have h1 := (contDiffOn_and_eq_iterDerivVec (ctx.disk_isOpen 2) (ctx.hu_cd_k2 h) (w ++ [e]) hle).1
      have h2 : ContDiffOn ℝ 1 (iterDerivVec (w ++ [e]) (ctx.u h)) (disk 1) :=
        (h1.of_le (by have := ctx.hk; simp; omega)).mono ctx.disk1_subset_disk2
      exact h2.congr fun z _ => by simp only [uJet, hle, ↓reduceIte]
    refine ⟨contDiffOn_const.prod (contDiffOn_const.prod (contDiffOn_const.prod
      (contDiffOn_const.prod (hcd_w.prod (contDiffOn_mkCLM hcd_we))))), fun d z hz => ?_⟩
    have hdw_eq : fderiv ℝ (ctx.uJet h w) z (planeDir d) = ctx.uJet h (d :: w) z := by
      have hle1 : w.length ≤ k - 2 := by have := ctx.hk; omega
      have hle2 : (d :: w).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have hev : ctx.uJet h w =ᶠ[𝓝 z] iterDerivVec w (ctx.u h) :=
        Eventually.of_forall fun y => by simp only [uJet, hle1, ↓reduceIte]
      rw [hev.fderiv_eq]; simp only [uJet, hle2, ↓reduceIte, iterDerivVec]
    have hdwe_eq : ∀ e : Fin 2, fderiv ℝ (ctx.uJet h (w ++ [e])) z (planeDir d) =
        ctx.uJet h ((d :: w) ++ [e]) z := fun e => by
      have hle1 : (w ++ [e]).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have hle2 : ((d :: w) ++ [e]).length ≤ k - 2 := by have := ctx.hk; simp; omega
      have hev : ctx.uJet h (w ++ [e]) =ᶠ[𝓝 z] iterDerivVec (w ++ [e]) (ctx.u h) :=
        Eventually.of_forall fun y => by simp only [uJet, hle1, ↓reduceIte]
      rw [hev.fderiv_eq]; simp only [uJet, hle2, ↓reduceIte]; rw [List.cons_append]; rfl
    have h1 := ((hasFDerivAt_const (0 : P) z).prod
      ((hasFDerivAt_const (0 : PlaneCoord) z).prod ((hasFDerivAt_const (0 : E) z).prod
        ((hasFDerivAt_const (0 : Mark q) z).prod
          (((hcd_w.contDiffAt ((ctx.disk_isOpen 1).mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt.prod
            (((contDiffOn_mkCLM hcd_we).contDiffAt ((ctx.disk_isOpen 1).mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt))))).fderiv
    have happ := congrArg (fun L => L (planeDir d)) h1
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply] at happ
    rw [fderiv_mkCLM (ctx.disk_isOpen 1) hcd_we d hz] at happ
    simpa [dhArg, injJet, hdw_eq, hdwe_eq] using happ
  · refine ⟨ctx.uJet h w, ctx.uJet h (d :: w),
      fun z e => ctx.uJet h (w ++ [e]) z, fun z e => ctx.uJet h ((d :: w) ++ [e]) z,
      fun _ _ => rfl, fun _ _ => rfl,
      fun i => ctx.uJet_chartWeakDeriv h (by have := ctx.hk; omega) d i,
      fun e i => ctx.uJet_chartWeakDeriv h (by simp; have := ctx.hk; omega) d i⟩

theorem jetArgReg_dgArg (x : X) : JetArgReg (disk 1) k (ctx.dgArg x) := by
  have hdh := ctx.jetArgReg_dhArg x
  refine ⟨fun w hwne hw => ?_, fun w hw1 hw2 d => ?_⟩
  · cases w with
    | nil => exact absurd rfl hwne
    | cons d₁ w' =>
      cases w' with
      | nil =>
        have hconst : ctx.dgArg x [d₁] = fun z => (0, planeDir d₁, 0, 0, 0, 0) + ctx.dhArg x [d₁] z := by
          funext z; simp [dgArg, dhArg, injJet]
        rw [hconst]
        have ⟨hcd, hfd⟩ := hdh.c1 [d₁] (by simp) hw
        refine ⟨contDiffOn_const.add hcd, fun d z hz => ?_⟩
        have h1 := ((hasFDerivAt_const ((0, planeDir d₁, 0, 0, 0, 0) : Args P E q n) z).add
          ((hcd.contDiffAt ((ctx.disk_isOpen 1).mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt).fderiv
        have happ := congrArg (fun L => L (planeDir d)) h1
        simpa [dgArg, dhArg, hfd d z hz] using happ
      | cons d₂ w'' =>
        have heq1 : ctx.dgArg x (d₁ :: d₂ :: w'') = ctx.dhArg x (d₁ :: d₂ :: w'') := rfl
        have heq2 : ∀ d, ctx.dgArg x (d :: d₁ :: d₂ :: w'') = ctx.dhArg x (d :: d₁ :: d₂ :: w'') :=
          fun _ => rfl
        rw [heq1]
        simpa [heq2] using hdh.c1 (d₁ :: d₂ :: w'') (by simp) hw
  · have hlen2 : 2 ≤ w.length := by have := ctx.hk; omega
    have heq1 : ctx.dgArg x w = ctx.dhArg x w := by
      cases w with
      | nil => simp at hlen2
      | cons d₁ w' =>
        cases w' with
        | nil => simp at hlen2
        | cons d₂ w'' => rfl
    have heq2 : ctx.dgArg x (d :: w) = ctx.dhArg x (d :: w) := by
      cases w with
      | nil => simp at hlen2
      | cons d₁ w' => rfl
    rw [heq1, heq2]
    exact hdh.weak w hw1 hw2 d

/-! ### 4. Pointwise `L∞` and `L²(disk 1)` bounds on `dgArg`, `dhArg`, `h0Arg`, `d2Arg` -/

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem norm_injJet_le (v : Vec n) (L : Fin 2 → Vec n) :
    ‖injJet (P := P) (E := E) (q := q) v (mkCLM L)‖ ≤ ‖v‖ + ‖L 0‖ + ‖L 1‖ := by
  have hL : ‖mkCLM L‖ ≤ ‖L 0‖ + ‖L 1‖ := by
    simpa [Fin.sum_univ_two] using norm_mkCLM_le L
  have h1 : ‖injJet (P := P) (E := E) (q := q) v (mkCLM L)‖ = max ‖v‖ ‖mkCLM L‖ := by
    simp [injJet, Prod.norm_def, max_eq_right (norm_nonneg _), max_eq_right (le_max_of_le_left (norm_nonneg _))]
  rw [h1]
  exact max_le (by linarith [norm_nonneg (L 0), norm_nonneg (L 1)])
    (hL.trans (by linarith [norm_nonneg v]))

theorem norm_dhArg_le_Linf (h : X) {w : List (Fin 2)} (hw : w.length ≤ k - 3)
    {z : PlaneCoord} (hz : z ∈ disk 1) :
    ‖ctx.dhArg h w z‖ ≤ 3 * ctx.B * ‖h‖ := by
  have h0 := ctx.norm_uJet_le_Linf h (by have := ctx.hk; omega : w.length ≤ k - 2) hz
  have h1 := ctx.norm_uJet_le_Linf h (by simp; have := ctx.hk; omega : (w ++ [0]).length ≤ k - 2) hz
  have h2 := ctx.norm_uJet_le_Linf h (by simp; have := ctx.hk; omega : (w ++ [1]).length ≤ k - 2) hz
  calc ‖ctx.dhArg h w z‖
      ≤ ‖ctx.uJet h w z‖ + ‖ctx.uJet h (w ++ [0]) z‖ + ‖ctx.uJet h (w ++ [1]) z‖ :=
        norm_injJet_le _ _
    _ ≤ ctx.B * ‖h‖ + ctx.B * ‖h‖ + ctx.B * ‖h‖ := by linarith
    _ = 3 * ctx.B * ‖h‖ := by ring

theorem norm_dgArg_le_Linf {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {w : List (Fin 2)} (hw : w.length ≤ k - 3) {z : PlaneCoord} (hz : z ∈ disk 1) :
    ‖ctx.dgArg x w z‖ ≤ 1 + 3 * ctx.B := by
  have hx1 : ‖x‖ ≤ 1 := (lt_of_lt_of_le (by simpa using hx : ‖x‖ < ctx.rad) ctx.rad_le_one).le
  have hB3 : 3 * ctx.B * ‖x‖ ≤ 3 * ctx.B := by nlinarith [ctx.hB]
  cases w with
  | nil =>
    exact (ctx.norm_dhArg_le_Linf x hw hz).trans (by linarith)
  | cons d₁ w' =>
    cases w' with
    | nil =>
      have h0 := ctx.norm_uJet_le_Linf x (by have := ctx.hk; simp; omega : ([d₁] : List (Fin 2)).length ≤ k - 2) hz
      have h1 := ctx.norm_uJet_le_Linf x (by have := ctx.hk; simp; omega : ([d₁, 0] : List (Fin 2)).length ≤ k - 2) hz
      have h2 := ctx.norm_uJet_le_Linf x (by have := ctx.hk; simp; omega : ([d₁, 1] : List (Fin 2)).length ≤ k - 2) hz
      have hL : ‖mkCLM (fun e => ctx.uJet x [d₁, e] z)‖ ≤ ‖ctx.uJet x [d₁, 0] z‖ + ‖ctx.uJet x [d₁, 1] z‖ := by
        simpa [Fin.sum_univ_two] using norm_mkCLM_le (fun e => ctx.uJet x [d₁, e] z)
      simp only [dgArg, Prod.norm_def, norm_zero, norm_planeDir, max_le_iff]
      refine ⟨by linarith [ctx.hB], by linarith [ctx.hB], by linarith [ctx.hB],
        by linarith [ctx.hB], by linarith [ctx.hB], by linarith [ctx.hB]⟩
    | cons d₂ w'' =>
      exact (ctx.norm_dhArg_le_Linf x hw hz).trans (by linarith)

theorem norm_h0Arg_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h : X)
    {z : PlaneCoord} (hz : z ∈ disk 1) :
    ‖ctx.h0Arg x h z‖ ≤ ctx.B * ‖h‖ := by
  have hxR : x ∈ ball (0 : X) ctx.R := by
    simp only [mem_ball_zero_iff] at hx ⊢
    exact lt_of_lt_of_le hx ctx.rad_le_R
  have hnn : 0 ≤ ctx.B * ‖h‖ := mul_nonneg ctx.hB.le (norm_nonneg h)
  have h1 : ‖ctx.e h‖ ≤ ctx.B * ‖h‖ := ctx.he h
  have h2 : ‖fun j : Fin q => fderiv ℝ (ctx.t j) x h‖ ≤ ctx.B * ‖h‖ := by
    refine (pi_norm_le_iff_of_nonneg hnn).2 fun j => ?_
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((ctx.ht j).2 x hxR).2.1 (norm_nonneg h))
  have h3 : ‖ctx.u h z‖ ≤ ctx.B * ‖h‖ := by
    simpa [iteratedFDeriv_zero_apply] using ctx.hu_bd h z hz 0 (by have := ctx.hk; omega)
  have h4 : ‖fderiv ℝ (ctx.u h) z‖ ≤ ctx.B * ‖h‖ :=
    (norm_fderiv_le_norm_iteratedFDeriv_one _ _).trans (ctx.hu_bd h z hz 1 (by have := ctx.hk; omega))
  simp only [h0Arg, darg, Prod.norm_def, norm_zero, max_le_iff]
  exact ⟨hnn, hnn, h1, h2, h3, h4⟩

theorem norm_d2Arg_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h₁ h₂ : X) :
    ‖ctx.d2Arg x h₁ h₂‖ ≤ ctx.B * ‖h₁‖ * ‖h₂‖ := by
  have hxR : x ∈ ball (0 : X) ctx.R := by
    simp only [mem_ball_zero_iff] at hx ⊢
    exact lt_of_lt_of_le hx ctx.rad_le_R
  have hBnn := ctx.hB.le
  have hnn : 0 ≤ ctx.B * ‖h₁‖ * ‖h₂‖ := by positivity
  have hmark : ‖fun j : Fin q => iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂]‖ ≤ ctx.B * ‖h₁‖ * ‖h₂‖ := by
    refine (pi_norm_le_iff_of_nonneg hnn).2 fun j => ?_
    calc ‖iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂]‖
        ≤ ‖iteratedFDeriv ℝ 2 (ctx.t j) x‖ * ∏ i : Fin 2, ‖(![h₁, h₂] : Fin 2 → X) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 (ctx.t j) x‖ * (‖h₁‖ * ‖h₂‖) := by simp [Fin.prod_univ_two]
      _ ≤ ctx.B * (‖h₁‖ * ‖h₂‖) :=
          mul_le_mul_of_nonneg_right ((ctx.ht j).2 x hxR).2.2 (mul_nonneg (norm_nonneg h₁) (norm_nonneg h₂))
      _ = ctx.B * ‖h₁‖ * ‖h₂‖ := by ring
  simp only [d2Arg, Prod.norm_def, norm_zero, max_le_iff]
  exact ⟨hnn, hnn, hnn, hmark, hnn, hnn⟩

theorem dhArg_eLpNorm_le (h : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    eLpNorm (ctx.dhArg h w) 2 μ1 ≤ ENNReal.ofReal (3 * ‖h‖) := by
  have h0 := ctx.uJet_eLpNorm_le h (by have := ctx.hk; omega : w.length ≤ k)
  have h1 := ctx.uJet_eLpNorm_le h (by simp; have := ctx.hk; omega : (w ++ [0]).length ≤ k)
  have h2 := ctx.uJet_eLpNorm_le h (by simp; have := ctx.hk; omega : (w ++ [1]).length ≤ k)
  have hle : ∀ z, ‖ctx.dhArg h w z‖ ≤
      ‖ctx.uJet h w z‖ + ‖ctx.uJet h (w ++ [0]) z‖ + ‖ctx.uJet h (w ++ [1]) z‖ :=
    fun z => norm_injJet_le _ _
  have hm0 : AEStronglyMeasurable (fun z => ‖ctx.uJet h w z‖) μ1 :=
    (ctx.uJet_aestronglyMeasurable h (by have := ctx.hk; omega)).norm
  have hm1 : AEStronglyMeasurable (fun z => ‖ctx.uJet h (w ++ [0]) z‖) μ1 :=
    (ctx.uJet_aestronglyMeasurable h (by simp; have := ctx.hk; omega)).norm
  have hm2 : AEStronglyMeasurable (fun z => ‖ctx.uJet h (w ++ [1]) z‖) μ1 :=
    (ctx.uJet_aestronglyMeasurable h (by simp; have := ctx.hk; omega)).norm
  calc eLpNorm (ctx.dhArg h w) 2 μ1
      ≤ eLpNorm (fun z => ‖ctx.uJet h w z‖ + ‖ctx.uJet h (w ++ [0]) z‖ + ‖ctx.uJet h (w ++ [1]) z‖) 2 μ1 :=
        eLpNorm_mono_real hle
    _ ≤ eLpNorm (fun z => ‖ctx.uJet h w z‖ + ‖ctx.uJet h (w ++ [0]) z‖) 2 μ1 +
          eLpNorm (fun z => ‖ctx.uJet h (w ++ [1]) z‖) 2 μ1 :=
        eLpNorm_add_le (hm0.add hm1) hm2 (by norm_num)
    _ ≤ (eLpNorm (fun z => ‖ctx.uJet h w z‖) 2 μ1 +
          eLpNorm (fun z => ‖ctx.uJet h (w ++ [0]) z‖) 2 μ1) +
          eLpNorm (fun z => ‖ctx.uJet h (w ++ [1]) z‖) 2 μ1 := by
        gcongr; exact eLpNorm_add_le hm0 hm1 (by norm_num)
    _ = eLpNorm (ctx.uJet h w) 2 μ1 + eLpNorm (ctx.uJet h (w ++ [0])) 2 μ1 +
          eLpNorm (ctx.uJet h (w ++ [1])) 2 μ1 := by
        simp only [eLpNorm_norm]
    _ ≤ ENNReal.ofReal ‖h‖ + ENNReal.ofReal ‖h‖ + ENNReal.ofReal ‖h‖ := by gcongr
    _ = ENNReal.ofReal (3 * ‖h‖) := by
        rw [← ENNReal.ofReal_add (norm_nonneg h) (norm_nonneg h),
          ← ENNReal.ofReal_add (by positivity) (norm_nonneg h)]
        congr 1; ring

theorem dgArg_eLpNorm_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {w : List (Fin 2)} (hw1 : 2 ≤ w.length) (hw2 : w.length ≤ k - 1) :
    eLpNorm (ctx.dgArg x w) 2 μ1 ≤ ENNReal.ofReal 3 := by
  have heq : ctx.dgArg x w = ctx.dhArg x w := by
    cases w with
    | nil => simp at hw1
    | cons d₁ w' =>
      cases w' with
      | nil => simp at hw1
      | cons d₂ w'' => rfl
  rw [heq]
  have hx1 : ‖x‖ ≤ 1 := (lt_of_lt_of_le (by simpa using hx : ‖x‖ < ctx.rad) ctx.rad_le_one).le
  exact (ctx.dhArg_eLpNorm_le x hw2).trans (ENNReal.ofReal_le_ofReal (by linarith))

theorem dgArg_sub_ae (x h : X) {w : List (Fin 2)} (hwne : w ≠ []) (hw : w.length ≤ k - 1) :
    (fun z => ctx.dgArg (x + h) w z - ctx.dgArg x w z) =ᵐ[μ1] ctx.dhArg h w := by
  have hu0 := ctx.uJet_add_ae x h (by have := ctx.hk; omega : w.length ≤ k)
  have hu1 := ctx.uJet_add_ae x h (by simp; have := ctx.hk; omega : (w ++ [0]).length ≤ k)
  have hu2 := ctx.uJet_add_ae x h (by simp; have := ctx.hk; omega : (w ++ [1]).length ≤ k)
  filter_upwards [hu0, hu1, hu2] with z h0 h1 h2
  simp only [Pi.add_apply] at h0 h1 h2
  have hL : mkCLM (fun e => ctx.uJet (x + h) (w ++ [e]) z) - mkCLM (fun e => ctx.uJet x (w ++ [e]) z) =
      mkCLM (fun e => ctx.uJet h (w ++ [e]) z) := by
    apply ContinuousLinearMap.ext; intro y
    simp only [ContinuousLinearMap.sub_apply, mkCLM_apply, Fin.sum_univ_two, h1, h2, smul_add]
    abel
  have hv : ctx.uJet (x + h) w z - ctx.uJet x w z = ctx.uJet h w z := by
    rw [h0, add_sub_cancel_left]
  cases w with
  | nil => exact absurd rfl hwne
  | cons d₁ w' =>
    cases w' with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hL
      simp [dgArg, dhArg, injJet, Prod.ext_iff, hv, hL]
    | cons d₂ w'' =>
      simp only [List.cons_append] at hL
      simp [dgArg, dhArg, injJet, Prod.ext_iff, hv, hL]

theorem dhArg_add_ae (h₁ h₂ : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.dhArg (h₁ + h₂) w =ᵐ[μ1] fun z => ctx.dhArg h₁ w z + ctx.dhArg h₂ w z := by
  have hu0 := ctx.uJet_add_ae h₁ h₂ (by have := ctx.hk; omega : w.length ≤ k)
  have hu1 := ctx.uJet_add_ae h₁ h₂ (by simp; have := ctx.hk; omega : (w ++ [0]).length ≤ k)
  have hu2 := ctx.uJet_add_ae h₁ h₂ (by simp; have := ctx.hk; omega : (w ++ [1]).length ≤ k)
  filter_upwards [hu0, hu1, hu2] with z h0 h1 h2
  have hL : mkCLM (fun e => ctx.uJet (h₁ + h₂) (w ++ [e]) z) =
      mkCLM (fun e => ctx.uJet h₁ (w ++ [e]) z) + mkCLM (fun e => ctx.uJet h₂ (w ++ [e]) z) := by
    rw [← mkCLM_add]; congr 1; funext e; fin_cases e
    · exact h1
    · exact h2
  simp [dhArg, injJet, h0, hL]

theorem dhArg_smul_ae (c : ℝ) (h : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.dhArg (c • h) w =ᵐ[μ1] fun z => c • ctx.dhArg h w z := by
  have hu0 := ctx.uJet_smul_ae c h (by have := ctx.hk; omega : w.length ≤ k)
  have hu1 := ctx.uJet_smul_ae c h (by simp; have := ctx.hk; omega : (w ++ [0]).length ≤ k)
  have hu2 := ctx.uJet_smul_ae c h (by simp; have := ctx.hk; omega : (w ++ [1]).length ≤ k)
  filter_upwards [hu0, hu1, hu2] with z h0 h1 h2
  have hL : mkCLM (fun e => ctx.uJet (c • h) (w ++ [e]) z) =
      c • mkCLM (fun e => ctx.uJet h (w ++ [e]) z) := by
    rw [← mkCLM_smul]; congr 1; funext e; fin_cases e
    · exact h1
    · exact h2
  simp [dhArg, injJet, h0, hL]

/-! ### 5. Reusable `L²(disk 1)` product bound and uniform `M` bound on `jetSumH` -/

include ctx in
/-- `L²(disk 1)` bound for a multilinear evaluation `z ↦ L z (fun r => v r z)` where
`‖L z‖ ≤ K_L` on `disk 1` and at most one factor `v r₀` is `L²`-only (all others `L∞`-bounded). -/
theorem eLpNorm_cmm_apply_le {m : ℕ}
    {L : PlaneCoord → ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n)}
    {K_L : ℝ} (hKL : 0 ≤ K_L) (hL : ∀ z ∈ disk 1, ‖L z‖ ≤ K_L)
    {v : Fin m → PlaneCoord → Args P E q n} {K_v : Fin m → ℝ} (hKv : ∀ r, 0 ≤ K_v r)
    (hreg :
      (∀ r : Fin m, ∀ z ∈ disk 1, ‖v r z‖ ≤ K_v r) ∨
      ∃ r₀ : Fin m, (∀ r : Fin m, r ≠ r₀ → ∀ z ∈ disk 1, ‖v r z‖ ≤ K_v r) ∧
        eLpNorm (v r₀) 2 μ1 ≤ ENNReal.ofReal (K_v r₀)) :
    eLpNorm (fun z => L z (fun r => v r z)) 2 μ1 ≤
      ENNReal.ofReal (K_L * (∏ r : Fin m, K_v r) * max 1 (Real.sqrt (volume (disk 1)).toReal)) := by
  have hvol_nn : 0 ≤ (volume (disk 1)).toReal := ENNReal.toReal_nonneg
  have hvol_fin : volume (disk 1) ≠ ⊤ := ctx.volume_disk1_lt_top.ne
  have hsqrt_le : (volume (disk 1)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (max 1 (Real.sqrt (volume (disk 1)).toReal)) := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (volume (disk 1)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((volume (disk 1)).toReal ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hvol_nn (by norm_num), ENNReal.ofReal_toReal hvol_fin]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  rcases hreg with hall | ⟨r₀, hother, hr₀⟩
  · have hpt : ∀ᵐ z ∂μ1, ‖L z (fun r => v r z)‖ ≤ K_L * ∏ r : Fin m, K_v r := by
      filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet] with z hz
      calc ‖L z (fun r => v r z)‖
          ≤ ‖L z‖ * ∏ r : Fin m, ‖v r z‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ K_L * ∏ r : Fin m, K_v r :=
            mul_le_mul (hL z hz)
              (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => hall r z hz)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hKL
    calc eLpNorm (fun z => L z (fun r => v r z)) 2 μ1
        ≤ eLpNorm (fun _ : PlaneCoord => K_L * ∏ r : Fin m, K_v r) 2 μ1 :=
          eLpNorm_mono_ae_real hpt
      _ ≤ ENNReal.ofReal (K_L * ∏ r : Fin m, K_v r) * (μ1 Set.univ) ^ (1 / 2 : ℝ) := by
          by_cases hμ : μ1 = 0
          · simp [hμ]
          · rw [eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμ]
            simp only [ENNReal.toReal_ofNat, one_div,
              Real.enorm_eq_ofReal (mul_nonneg hKL (Finset.prod_nonneg fun r _ => hKv r))]
            exact le_rfl
      _ = ENNReal.ofReal (K_L * ∏ r : Fin m, K_v r) * (volume (disk 1)) ^ (1 / 2 : ℝ) := by
          simp [μ1]
      _ ≤ ENNReal.ofReal (K_L * ∏ r : Fin m, K_v r) *
            ENNReal.ofReal (max 1 (Real.sqrt (volume (disk 1)).toReal)) := by gcongr
      _ = ENNReal.ofReal (K_L * (∏ r : Fin m, K_v r) * max 1 (Real.sqrt (volume (disk 1)).toReal)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hKL (Finset.prod_nonneg fun r _ => hKv r))]
  · set P_other : ℝ := ∏ r ∈ Finset.univ.erase r₀, K_v r
    have hP_nn : 0 ≤ P_other := Finset.prod_nonneg fun r _ => hKv r
    have hpt : ∀ᵐ z ∂μ1, ‖L z (fun r => v r z)‖ ≤ (K_L * P_other) * ‖v r₀ z‖ := by
      filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet] with z hz
      calc ‖L z (fun r => v r z)‖
          ≤ ‖L z‖ * ∏ r : Fin m, ‖v r z‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖L z‖ * (‖v r₀ z‖ * ∏ r ∈ Finset.univ.erase r₀, ‖v r z‖) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
        _ ≤ K_L * (‖v r₀ z‖ * P_other) := by
            refine mul_le_mul (hL z hz) ?_ (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hKL
            exact mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r hr => hother r (Finset.mem_erase.1 hr).1 z hz)
              (norm_nonneg _)
        _ = (K_L * P_other) * ‖v r₀ z‖ := by ring
    calc eLpNorm (fun z => L z (fun r => v r z)) 2 μ1
        ≤ eLpNorm (fun z => (K_L * P_other) * ‖v r₀ z‖) 2 μ1 := eLpNorm_mono_ae_real hpt
      _ = ENNReal.ofReal (K_L * P_other) * eLpNorm (v r₀) 2 μ1 := by
          rw [← eLpNorm_norm (v r₀)]
          simpa [Real.enorm_eq_ofReal (mul_nonneg hKL hP_nn)] using
            eLpNorm_const_smul (K_L * P_other) (fun z => ‖v r₀ z‖) 2 μ1
      _ ≤ ENNReal.ofReal (K_L * P_other) * ENNReal.ofReal (K_v r₀) := by gcongr
      _ = ENNReal.ofReal (K_L * ∏ r : Fin m, K_v r) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hKL hP_nn)]
          congr 1
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
          ring
      _ ≤ ENNReal.ofReal (K_L * (∏ r : Fin m, K_v r) * max 1 (Real.sqrt (volume (disk 1)).toReal)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact le_mul_of_one_le_right (mul_nonneg hKL (Finset.prod_nonneg fun r _ => hKv r)) (le_max_left _ _)

/-- Base factor constant `K0 = max 3 (1 + 3 * B)` dominating both `L∞` and `L²` bounds of `dgArg` and `dhArg`. -/
def K0 : ℝ := max 3 (1 + 3 * ctx.B)

theorem K0_pos : 0 < ctx.K0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem one_le_K0 : 1 ≤ ctx.K0 := le_trans (by norm_num) (le_max_left _ _)

theorem three_le_K0 : 3 ≤ ctx.K0 := le_max_left _ _

theorem one_add_threeB_le_K0 : 1 + 3 * ctx.B ≤ ctx.K0 := le_max_right _ _

theorem B_le_K0 : ctx.B ≤ ctx.K0 := by linarith [ctx.hB, ctx.one_add_threeB_le_K0]

theorem threeB_le_K0 : 3 * ctx.B ≤ ctx.K0 := by linarith [ctx.one_add_threeB_le_K0]

/-- Square-root volume factor `Vfac = max 1 √(vol(disk 1))`. -/
def Vfac : ℝ := let _ := ctx; max 1 (Real.sqrt (volume (disk 1)).toReal)

theorem Vfac_pos : 0 < ctx.Vfac := lt_of_lt_of_le one_pos (le_max_left _ _)

/-- Explicit uniform `L²` constant per word for `jetSumH` (depends only on `k, C, B`, independent of `p, X, e, t, u, x`). -/
def wordBoundH (w : List (Fin 2)) : ℝ :=
  (fdbTerms w).length * (5 * ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac)

/-- Global uniform bound `M_bound` for `‖H x‖` (depends only on `n, k, C, B`). -/
def M_bound (n k : ℕ) (C B : ℝ) : ℝ :=
  let K := max 3 (1 + 3 * B)
  let V := max 1 (Real.sqrt (volume (disk 1)).toReal)
  Real.sqrt (2 * n + 1) *
    (∑ j : Fin k, ∑ a : Fin j.val → Fin 2,
      ((fdbTerms (List.ofFn a)).length : ℝ) * (5 * C * (j.val + 1) ^ 2 * K ^ (j.val + 2) * V)) + 1

theorem M_bound_pos (n k : ℕ) {C B : ℝ} (hC : 0 < C) (_hB : 0 < B) : 0 < M_bound n k C B := by
  simp only [M_bound]
  have hsum_nn : 0 ≤ ∑ j : Fin k, ∑ a : Fin j.val → Fin 2,
      ((fdbTerms (List.ofFn a)).length : ℝ) *
        (5 * C * (j.val + 1) ^ 2 * (max 3 (1 + 3 * B)) ^ (j.val + 2) *
          max 1 (Real.sqrt (volume (disk 1)).toReal)) := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => ?_
    have hK : 0 ≤ max 3 (1 + 3 * B) := le_trans (by norm_num) (le_max_left _ _)
    have hV : 0 ≤ max 1 (Real.sqrt (volume (disk 1)).toReal) := le_trans zero_le_one (le_max_left _ _)
    positivity
  linarith [mul_nonneg (Real.sqrt_nonneg (2 * n + 1)) hsum_nn]

private theorem pseudoMetrizable_of_normed {F : Type*} [SeminormedAddCommGroup F] :
    TopologicalSpace.PseudoMetrizableSpace F := inferInstance

set_option synthInstance.maxHeartbeats 200000 in
/-- Measurability of `z ↦ iteratedFDeriv ℝ m A (gArg x z) (fun r => v r z)` on `disk 1`. -/
theorem aesm_iteratedFDeriv_apply {x : X} (hx : x ∈ ball (0 : X) ctx.rad) {m : ℕ}
    {v : Fin m → PlaneCoord → Args P E q n} (hv : ∀ r, AEStronglyMeasurable (v r) μ1) :
    AEStronglyMeasurable (fun z => iteratedFDeriv ℝ m ctx.A (ctx.gArg x z) (fun r => v r z)) μ1 := by
  have hA_cont : ContinuousOn (iteratedFDeriv ℝ m ctx.A) (Hood (P := P) (E := E) q n ctx.ρ) := by
    have hAt : ∀ a ∈ Hood (P := P) (E := E) q n ctx.ρ, ContinuousAt (iteratedFDeriv ℝ m ctx.A) a :=
      fun a ha => ((ctx.hA_cd.contDiffAt ((hood_isOpen q n ctx.ρ).mem_nhds ha)).iteratedFDeriv_right
        (m := 0) (by
          rw [show (0 : WithTop ℕ∞) + (m : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) from by simp]
          exact WithTop.coe_le_coe.2 le_top)).continuousAt
    exact fun a ha => (hAt a ha).continuousWithinAt
  have hAg_cont : ContinuousOn (fun z => iteratedFDeriv ℝ m ctx.A (ctx.gArg x z)) (disk 1) :=
    hA_cont.comp ((ctx.gArg_contDiffOn x).continuousOn.mono ctx.disk1_subset_disk2)
      (fun z hz => ctx.gArg_mem_hood hx (ball_subset_closedBall hz))
  haveI : SecondCountableTopologyEither PlaneCoord
      (ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n)) := ⟨Or.inl inferInstance⟩
  haveI : TopologicalSpace.PseudoMetrizableSpace
      (ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n)) :=
    pseudoMetrizable_of_normed (F := ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n))
  have hAg_m : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ m ctx.A (ctx.gArg x z)) μ1 :=
    hAg_cont.aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
  -- Evaluation `(L, u) ↦ L u` is continuous on `ContinuousMultilinearMap × (Fin m → Args)`
  have hev_cont : Continuous (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n) ×
      (Fin m → Args P E q n) => p.1 p.2) :=
    ContinuousEval.continuous_eval
  have hv_m : AEStronglyMeasurable (fun z => fun r : Fin m => v r z) μ1 := by
    have heq : (fun z => fun r : Fin m => v r z) =
        fun z => ∑ r : Fin m, Pi.single r (v r z) := by
      funext z r; simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun r _ =>
      (continuous_single r).comp_aestronglyMeasurable (hv r)
  exact hev_cont.comp_aestronglyMeasurable (hAg_m.prod_mk hv_m)

theorem dhArg_aesm (h : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    AEStronglyMeasurable (ctx.dhArg h w) μ1 := by
  have hm0 := ctx.uJet_aestronglyMeasurable h (by have := ctx.hk; omega : w.length ≤ k)
  have hm1 := ctx.uJet_aestronglyMeasurable h (by simp; have := ctx.hk; omega : (w ++ [0]).length ≤ k)
  have hm2 := ctx.uJet_aestronglyMeasurable h (by simp; have := ctx.hk; omega : (w ++ [1]).length ≤ k)
  have hL : AEStronglyMeasurable (fun z => mkCLM (fun e => ctx.uJet h (w ++ [e]) z)) μ1 := by
    have hsum : (fun z => mkCLM (fun e => ctx.uJet h (w ++ [e]) z)) =
        fun z => (EuclideanSpace.proj (0 : Fin 2)).smulRight (ctx.uJet h (w ++ [0]) z) +
          (EuclideanSpace.proj (1 : Fin 2)).smulRight (ctx.uJet h (w ++ [1]) z) := by
      funext z; simp [mkCLM, Fin.sum_univ_two]
    rw [hsum]
    exact ((ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj 0)).continuous.comp_aestronglyMeasurable hm1).add
      ((ContinuousLinearMap.smulRightL ℝ PlaneCoord (Vec n) (EuclideanSpace.proj 1)).continuous.comp_aestronglyMeasurable hm2)
  exact aestronglyMeasurable_const.prod_mk (aestronglyMeasurable_const.prod_mk
    (aestronglyMeasurable_const.prod_mk (aestronglyMeasurable_const.prod_mk (hm0.prod_mk hL))))

theorem dgArg_aesm (x : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    AEStronglyMeasurable (ctx.dgArg x w) μ1 := by
  cases w with
  | nil => exact ctx.dhArg_aesm x hw
  | cons d₁ w' =>
    cases w' with
    | nil =>
      have hconst : ctx.dgArg x [d₁] = fun z => (0, planeDir d₁, 0, 0, 0, 0) + ctx.dhArg x [d₁] z := by
        funext z; simp [dgArg, dhArg, injJet]
      rw [hconst]
      exact aestronglyMeasurable_const.add (ctx.dhArg_aesm x hw)
    | cons d₂ w'' => exact ctx.dhArg_aesm x hw

set_option maxHeartbeats 600000 in
/-- `eLpNorm` bound on `evalTermH` for any `ws ∈ fdbTerms w` (`|w| ≤ k - 1`). -/
theorem eLpNorm_evalTermH_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h₁ h₂ : X)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w) :
    eLpNorm (evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws) 2 μ1 ≤
      ENNReal.ofReal (5 * ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
  have hCnn : 0 ≤ ctx.C := ctx.hC.le
  have hK0nn : 0 ≤ ctx.K0 := ctx.K0_pos.le
  have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
  haveI : SecondCountableTopologyEither PlaneCoord (Args P E q n) := ⟨Or.inl inferInstance⟩
  haveI : TopologicalSpace.PseudoMetrizableSpace (Args P E q n) := UniformSpace.pseudoMetrizableSpace
  have hlen : ws.length ≤ w.length := fdbTerms_length_le hws
  have hne := fdbTerms_nonempty w ws hws
  have hA_bd : ∀ l : ℕ, l ≤ k + 1 → ∀ z ∈ disk 1, ‖iteratedFDeriv ℝ l ctx.A (ctx.gArg x z)‖ ≤ ctx.C :=
    fun l hl z hz => ctx.hA_bd (ctx.gArg x z) (ctx.gArg_mem_hood hx (ball_subset_closedBall hz)) l hl
  have hK0_pow : ∀ m : ℕ, m ≤ w.length + 2 → ctx.K0 ^ m ≤ ctx.K0 ^ (w.length + 2) :=
    fun m hm => pow_le_pow_right₀ ctx.one_le_K0 hm
  have hterm_scale : ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖ ≤
      ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by
    have h1 : (1 : ℝ) ≤ (w.length + 1 : ℕ) ^ 2 := by
      have : 1 ≤ w.length + 1 := Nat.succ_pos _
      exact_mod_cast Nat.one_le_pow 2 _ this
    push_cast at h1
    have hnn : 0 ≤ ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by
      positivity
    nlinarith
  -- Helper: bound for a single `dg`-slot list (with at most one `|u| ≥ k - 2` slot)
  have hdg_reg :
      (∀ r : Fin ws.length, ∀ z ∈ disk 1, ‖ctx.dgArg x (ws.get r) z‖ ≤ ctx.K0) ∨
      ∃ r₀ : Fin ws.length,
        (∀ r : Fin ws.length, r ≠ r₀ → ∀ z ∈ disk 1, ‖ctx.dgArg x (ws.get r) z‖ ≤ ctx.K0) ∧
        eLpNorm (ctx.dgArg x (ws.get r₀)) 2 μ1 ≤ ENNReal.ofReal ctx.K0 := by
    by_cases hbig : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
    · rcases hbig with ⟨r₀, hr₀⟩
      right
      refine ⟨r₀, fun r hr z hz => ?_, ?_⟩
      · have hsum := fdbTerms_two_get_sum_le hws hr
        have hlt : (ws.get r).length ≤ k - 3 := by have := ctx.hk; omega
        exact (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
      · have h2 : 2 ≤ (ws.get r₀).length := by have := ctx.hk; omega
        have hle := (fdbTerms_get_length_le hws r₀).trans hw
        exact (ctx.dgArg_eLpNorm_le hx h2 hle).trans (ENNReal.ofReal_le_ofReal ctx.three_le_K0)
    · push_neg at hbig
      left
      intro r z hz
      exact (ctx.norm_dgArg_le_Linf hx (by have := hbig r; omega) hz).trans ctx.one_add_threeB_le_K0
  -- Term 1: D^{m+2} A [h1_0, h2_0, dg...]
  have hT1 : eLpNorm (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
      (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r : Fin ws.length => ctx.dgArg x (ws.get r) z)))) 2 μ1 ≤
      ENNReal.ofReal (ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
    let v : Fin (ws.length + 2) → PlaneCoord → Args P E q n :=
      Fin.cases (ctx.h0Arg x h₁) (Fin.cases (ctx.h0Arg x h₂) (fun r => ctx.dgArg x (ws.get r)))
    let Kv : Fin (ws.length + 2) → ℝ :=
      Fin.cases (ctx.K0 * ‖h₁‖) (Fin.cases (ctx.K0 * ‖h₂‖) (fun _ => ctx.K0))
    have hKv_nn : ∀ r, 0 ≤ Kv r := fun r => by
      cases r using Fin.cases with
      | zero => dsimp only [Kv, Fin.cases_zero]; positivity
      | succ r => cases r using Fin.cases with
        | zero => dsimp only [Kv, Fin.cases_succ, Fin.cases_zero]; positivity
        | succ _ => exact ctx.K0_pos.le
    have hprod : ∏ r : Fin (ws.length + 2), Kv r = ctx.K0 ^ (ws.length + 2) * ‖h₁‖ * ‖h₂‖ := by
      simp only [Fin.prod_univ_succ, Kv, Fin.cases_zero, Fin.cases_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hreg : (∀ r, ∀ z ∈ disk 1, ‖v r z‖ ≤ Kv r) ∨
        ∃ r₀, (∀ r, r ≠ r₀ → ∀ z ∈ disk 1, ‖v r z‖ ≤ Kv r) ∧ eLpNorm (v r₀) 2 μ1 ≤ ENNReal.ofReal (Kv r₀) := by
      rcases hdg_reg with hall | ⟨r₀, hother, hr₀⟩
      · left; intro r z hz; cases r using Fin.cases with
        | zero => exact (ctx.norm_h0Arg_le hx h₁ hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
        | succ r => cases r using Fin.cases with
          | zero => exact (ctx.norm_h0Arg_le hx h₂ hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
          | succ r => exact hall r z hz
      · right; refine ⟨r₀.succ.succ, fun r hr z hz => ?_, hr₀⟩
        cases r using Fin.cases with
        | zero => exact (ctx.norm_h0Arg_le hx h₁ hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
        | succ r => cases r using Fin.cases with
          | zero => exact (ctx.norm_h0Arg_le hx h₂ hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
          | succ r => exact hother r (fun h => hr (congrArg (Fin.succ ∘ Fin.succ) h)) z hz
    have heq : (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (ws.get r) z)))) =
        (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z) (fun r => v r z)) := by
      funext z; congr 1; funext r; cases r using Fin.cases with
      | zero => rfl
      | succ r => cases r using Fin.cases <;> rfl
    rw [heq]
    refine (ctx.eLpNorm_cmm_apply_le ctx.hC.le (hA_bd (ws.length + 2) (by have := ctx.hk; omega)) hKv_nn hreg).trans ?_
    rw [hprod]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow := hK0_pow (ws.length + 2) (by omega)
    have hnn : 0 ≤ ctx.C * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by positivity
    dsimp only [Vfac] at hnn ⊢; nlinarith
  -- Term 2: D^{m+1} A [d2, dg...]
  have hT2 : eLpNorm (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
      (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r : Fin ws.length => ctx.dgArg x (ws.get r) z))) 2 μ1 ≤
      ENNReal.ofReal (ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
    let v : Fin (ws.length + 1) → PlaneCoord → Args P E q n :=
      Fin.cases (fun _ => ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r))
    let Kv : Fin (ws.length + 1) → ℝ :=
      Fin.cases (ctx.K0 * ‖h₁‖ * ‖h₂‖) (fun _ => ctx.K0)
    have hKv_nn : ∀ r, 0 ≤ Kv r := fun r => by
      cases r using Fin.cases with
      | zero => dsimp only [Kv, Fin.cases_zero]; positivity
      | succ _ => exact ctx.K0_pos.le
    have hprod : ∏ r : Fin (ws.length + 1), Kv r = ctx.K0 ^ (ws.length + 1) * ‖h₁‖ * ‖h₂‖ := by
      simp only [Fin.prod_univ_succ, Kv, Fin.cases_zero, Fin.cases_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hreg : (∀ r, ∀ z ∈ disk 1, ‖v r z‖ ≤ Kv r) ∨
        ∃ r₀, (∀ r, r ≠ r₀ → ∀ z ∈ disk 1, ‖v r z‖ ≤ Kv r) ∧ eLpNorm (v r₀) 2 μ1 ≤ ENNReal.ofReal (Kv r₀) := by
      rcases hdg_reg with hall | ⟨r₀, hother, hr₀⟩
      · left; intro r z hz; cases r using Fin.cases with
        | zero =>
          dsimp only [v, Kv, Fin.cases_zero]
          exact (ctx.norm_d2Arg_le hx h₁ h₂).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg h₁)) (norm_nonneg h₂))
        | succ r => exact hall r z hz
      · right; refine ⟨r₀.succ, fun r hr z hz => ?_, hr₀⟩
        cases r using Fin.cases with
        | zero =>
          dsimp only [v, Kv, Fin.cases_zero]
          exact (ctx.norm_d2Arg_le hx h₁ h₂).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg h₁)) (norm_nonneg h₂))
        | succ r => exact hother r (fun h => hr (congrArg Fin.succ h)) z hz
    have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r) z))) =
        (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z) (fun r => v r z)) := by
      funext z; congr 1; funext r; cases r using Fin.cases <;> rfl
    rw [heq]
    refine (ctx.eLpNorm_cmm_apply_le ctx.hC.le (hA_bd (ws.length + 1) (by omega)) hKv_nn hreg).trans ?_
    rw [hprod]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow := hK0_pow (ws.length + 1) (by omega)
    have hnn : 0 ≤ ctx.C * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by positivity
    dsimp only [Vfac] at hnn ⊢; nlinarith
  -- Helper for Terms 3 and 4: `∑ r, D^{m+1} A [h_a0, update dg r (dh_b r)]`
  have hT34 : ∀ (ha hb : X),
      eLpNorm (fun z => ∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) 2 μ1 ≤
      ENNReal.ofReal (ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖ha‖ * ‖hb‖) := by
    intro ha hb
    have hmem_r : ∀ r : Fin ws.length, AEStronglyMeasurable (fun z =>
        iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) μ1 := by
      intro r
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (fun j : Fin (ws.length + 1) => Fin.cases (ctx.h0Arg x ha) (fun i => if i = r then ctx.dhArg hb (ws.get r) else ctx.dgArg x (ws.get i)) j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases with
        | zero => rfl
        | succ i =>
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
      rw [heq]
      refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
      cases j using Fin.cases with
      | zero => exact ((ctx.h0Arg_contDiffOn x ha).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
      | succ i =>
        by_cases hi : i = r
        · simpa [hi] using ctx.dhArg_aesm hb ((fdbTerms_get_length_le hws r).trans hw)
        · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    have hsum_fn : (fun z => ∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) =
        ∑ r : Fin ws.length, fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z))) := by
      funext z; simp [Finset.sum_apply]
    rw [hsum_fn]
    calc eLpNorm (∑ r : Fin ws.length, fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) 2 μ1
        ≤ ∑ r : Fin ws.length, eLpNorm (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) 2 μ1 :=
          eLpNorm_sum_le (fun r _ => hmem_r r) (by norm_num)
      _ ≤ ∑ _r : Fin ws.length, ENNReal.ofReal (ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖ha‖ * ‖hb‖) := by
          refine Finset.sum_le_sum fun r _ => ?_
          let v : Fin (ws.length + 1) → PlaneCoord → Args P E q n :=
            Fin.cases (ctx.h0Arg x ha) (fun i => if i = r then ctx.dhArg hb (ws.get r) else ctx.dgArg x (ws.get i))
          let Kv : Fin (ws.length + 1) → ℝ :=
            Fin.cases (ctx.K0 * ‖ha‖) (fun i => if i = r then ctx.K0 * ‖hb‖ else ctx.K0)
          have hKv_nn : ∀ j, 0 ≤ Kv j := fun j => by
            cases j using Fin.cases with
            | zero => dsimp only [Kv, Fin.cases_zero]; positivity
            | succ i => by_cases hi : i = r <;> simp [Kv, hi] <;> positivity
          have hprod : ∏ j : Fin (ws.length + 1), Kv j = ctx.K0 ^ (ws.length + 1) * ‖ha‖ * ‖hb‖ := by
            rw [Fin.prod_univ_succ]
            simp only [Kv, Fin.cases_zero, Fin.cases_succ]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
            simp only [↓reduceIte]
            have hrest : ∏ i ∈ Finset.univ.erase r, (if i = r then ctx.K0 * ‖hb‖ else ctx.K0) =
                ctx.K0 ^ (ws.length - 1) := by
              calc ∏ i ∈ Finset.univ.erase r, (if i = r then ctx.K0 * ‖hb‖ else ctx.K0)
                  = ∏ _i ∈ Finset.univ.erase r, ctx.K0 :=
                    Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.1 hi).1
                _ = ctx.K0 ^ (ws.length - 1) := by
                    simp [Finset.card_erase_of_mem]
            rw [hrest]
            have hpos : 1 ≤ ws.length := Nat.pos_of_ne_zero (Fin.pos r).ne'
            have hpow_eq : ctx.K0 * (ctx.K0 * ctx.K0 ^ (ws.length - 1)) = ctx.K0 ^ (ws.length + 1) := by
              rw [← pow_succ', ← pow_succ']
              congr 1; omega
            linear_combination (‖ha‖ * ‖hb‖) * hpow_eq
          have hreg : (∀ j, ∀ z ∈ disk 1, ‖v j z‖ ≤ Kv j) ∨
              ∃ j₀, (∀ j, j ≠ j₀ → ∀ z ∈ disk 1, ‖v j z‖ ≤ Kv j) ∧ eLpNorm (v j₀) 2 μ1 ≤ ENNReal.ofReal (Kv j₀) := by
            by_cases hbig : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
            · rcases hbig with ⟨r₀, hr₀⟩
              right
              refine ⟨r₀.succ, fun j hj z hz => ?_, ?_⟩
              · cases j using Fin.cases with
                | zero => exact (ctx.norm_h0Arg_le hx ha hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
                | succ i =>
                  have hne_i : i ≠ r₀ := fun h => hj (congrArg Fin.succ h)
                  have hsum := fdbTerms_two_get_sum_le hws hne_i
                  have hlt : (ws.get i).length ≤ k - 3 := by have := ctx.hk; omega
                  by_cases hir : i = r
                  · subst hir; simpa [v, Kv] using (ctx.norm_dhArg_le_Linf hb hlt hz).trans
                      (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
                  · simpa [v, Kv, hir] using (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
              · by_cases hr0r : r₀ = r
                · subst hr0r
                  simpa [v, Kv] using (ctx.dhArg_eLpNorm_le hb ((fdbTerms_get_length_le hws r₀).trans hw)).trans
                    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ctx.three_le_K0 (norm_nonneg _)))
                · have h2 : 2 ≤ (ws.get r₀).length := by have := ctx.hk; omega
                  simpa [v, Kv, hr0r] using (ctx.dgArg_eLpNorm_le hx h2 ((fdbTerms_get_length_le hws r₀).trans hw)).trans
                    (ENNReal.ofReal_le_ofReal ctx.three_le_K0)
            · push_neg at hbig
              left; intro j z hz
              cases j using Fin.cases with
              | zero => exact (ctx.norm_h0Arg_le hx ha hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
              | succ i =>
                have hlt : (ws.get i).length ≤ k - 3 := by have := hbig i; omega
                by_cases hir : i = r
                · subst hir; simpa [v, Kv] using (ctx.norm_dhArg_le_Linf hb hlt hz).trans
                    (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
                · simpa [v, Kv, hir] using (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
          have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
              (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) =
              (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z) (fun j => v j z)) := by
            funext z; congr 1; funext j; cases j using Fin.cases with
            | zero => rfl
            | succ i =>
              by_cases hi : i = r
              · subst hi; simp [v]
              · simp [v, hi]
          rw [heq]
          refine (ctx.eLpNorm_cmm_apply_le ctx.hC.le (hA_bd (ws.length + 1) (by omega)) hKv_nn hreg).trans ?_
          rw [hprod]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow := hK0_pow (ws.length + 1) (by omega)
          have hnn : 0 ≤ ctx.C * ctx.Vfac * ‖ha‖ * ‖hb‖ := by positivity
          dsimp only [Vfac] at hnn ⊢; nlinarith
      _ = (ws.length : ℝ≥0∞) * ENNReal.ofReal (ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖ha‖ * ‖hb‖) := by
          simp
      _ ≤ ENNReal.ofReal (ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖ha‖ * ‖hb‖) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_sq : (ws.length : ℝ) ≤ (w.length + 1 : ℝ) ^ 2 := by
            have h1 : (ws.length : ℝ) ≤ w.length + 1 := by exact_mod_cast (hlen.trans (Nat.le_succ _))
            nlinarith
          have hnn : 0 ≤ ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖ha‖ * ‖hb‖ := by
            positivity
          nlinarith
  -- Term 5: `∑ r, ∑ s ≠ r, D^m A [update (update dg r dh2) s dh1]`
  have hT5 : eLpNorm (fun z => ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
      iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
        (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
          s (ctx.dhArg h₁ (ws.get s) z))) 2 μ1 ≤
      ENNReal.ofReal (ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
    have hmem_rs : ∀ r : Fin ws.length, ∀ s ∈ Finset.univ.erase r, AEStronglyMeasurable (fun z =>
        iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z))) μ1 := by
      intro r s _
      have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z))) =
          fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (fun i => if i = s then ctx.dhArg h₁ (ws.get s) z else if i = r then ctx.dhArg h₂ (ws.get r) z else ctx.dgArg x (ws.get i) z) := by
        funext z; congr 1; funext i
        by_cases his : i = s
        · subst his; simp
        · by_cases hir : i = r
          · subst hir; simp [his]
          · simp [his, hir]
      rw [heq]
      refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
      by_cases his : i = s
      · simpa [his] using ctx.dhArg_aesm h₁ ((fdbTerms_get_length_le hws s).trans hw)
      · by_cases hir : i = r
        · subst hir; simpa [his] using ctx.dhArg_aesm h₂ ((fdbTerms_get_length_le hws i).trans hw)
        · simpa [his, hir] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    have hsum_fn1 : (fun z => ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z))) =
        ∑ r : Fin ws.length, fun z => ∑ s ∈ Finset.univ.erase r,
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z)) := by
      funext z; simp [Finset.sum_apply]
    have hsum_fn2 : ∀ r : Fin ws.length,
        (fun z => ∑ s ∈ Finset.univ.erase r,
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z))) =
        ∑ s ∈ Finset.univ.erase r, fun z =>
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z)) := by
      intro r; funext z; simp [Finset.sum_apply]
    rw [hsum_fn1]
    calc eLpNorm (∑ r : Fin ws.length, fun z => ∑ s ∈ Finset.univ.erase r,
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
                s (ctx.dhArg h₁ (ws.get s) z))) 2 μ1
        ≤ ∑ r : Fin ws.length, eLpNorm (fun z => ∑ s ∈ Finset.univ.erase r,
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
                s (ctx.dhArg h₁ (ws.get s) z))) 2 μ1 :=
          eLpNorm_sum_le (fun r _ => Finset.aestronglyMeasurable_sum _ (hmem_rs r)) (by norm_num)
      _ ≤ ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r, eLpNorm (fun z =>
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
                s (ctx.dhArg h₁ (ws.get s) z))) 2 μ1 :=
          Finset.sum_le_sum fun r _ => by rw [hsum_fn2 r]; exact eLpNorm_sum_le (hmem_rs r) (by norm_num)
      _ ≤ ∑ r : Fin ws.length, ∑ _s ∈ Finset.univ.erase r,
            ENNReal.ofReal (ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s hs => ?_
          have hsr : s ≠ r := (Finset.mem_erase.1 hs).1
          let v : Fin ws.length → PlaneCoord → Args P E q n :=
            fun i => if i = s then ctx.dhArg h₁ (ws.get s) else if i = r then ctx.dhArg h₂ (ws.get r) else ctx.dgArg x (ws.get i)
          let Kv : Fin ws.length → ℝ :=
            fun i => if i = s then ctx.K0 * ‖h₁‖ else if i = r then ctx.K0 * ‖h₂‖ else ctx.K0
          have hKv_nn : ∀ i, 0 ≤ Kv i := fun i => by
            by_cases his : i = s
            · simp [Kv, his]; positivity
            · by_cases hir : i = r <;> simp [Kv, his, hir] <;> positivity
          have hprod : ∏ i : Fin ws.length, Kv i = ctx.K0 ^ ws.length * ‖h₁‖ * ‖h₂‖ := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
            have hr_mem : r ∈ Finset.univ.erase s := Finset.mem_erase.2 ⟨hsr.symm, Finset.mem_univ r⟩
            rw [← Finset.mul_prod_erase _ _ hr_mem]
            simp only [Kv, ↓reduceIte, hsr.symm]
            have hrest : ∏ i ∈ (Finset.univ.erase s).erase r,
                (if i = s then ctx.K0 * ‖h₁‖ else if i = r then ctx.K0 * ‖h₂‖ else ctx.K0) =
                ctx.K0 ^ (ws.length - 2) := by
              calc ∏ i ∈ (Finset.univ.erase s).erase r,
                    (if i = s then ctx.K0 * ‖h₁‖ else if i = r then ctx.K0 * ‖h₂‖ else ctx.K0)
                  = ∏ _i ∈ (Finset.univ.erase s).erase r, ctx.K0 :=
                    Finset.prod_congr rfl fun i hi => by
                      have h1 : i ≠ r := (Finset.mem_erase.1 hi).1
                      have h2 : i ≠ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                      simp [h1, h2]
                _ = ctx.K0 ^ (ws.length - 2) := by
                    simp only [Finset.prod_const, Finset.card_erase_of_mem hr_mem,
                      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
                    rfl
            rw [hrest]
            have h2 : 2 ≤ ws.length := by
              have hc : 2 ≤ (Finset.univ : Finset (Fin ws.length)).card :=
                Finset.one_lt_card.2 ⟨s, Finset.mem_univ s, r, Finset.mem_univ r, hsr⟩
              simpa using hc
            have hpow_eq : ctx.K0 * (ctx.K0 * ctx.K0 ^ (ws.length - 2)) = ctx.K0 ^ ws.length := by
              rw [← pow_succ', ← pow_succ']; congr 1; omega
            linear_combination (‖h₁‖ * ‖h₂‖) * hpow_eq
          have hreg : (∀ i, ∀ z ∈ disk 1, ‖v i z‖ ≤ Kv i) ∨
              ∃ r₀, (∀ i, i ≠ r₀ → ∀ z ∈ disk 1, ‖v i z‖ ≤ Kv i) ∧ eLpNorm (v r₀) 2 μ1 ≤ ENNReal.ofReal (Kv r₀) := by
            by_cases hbig : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
            · rcases hbig with ⟨r₀, hr₀⟩
              right
              refine ⟨r₀, fun i hi z hz => ?_, ?_⟩
              · have hsum := fdbTerms_two_get_sum_le hws hi
                have hlt : (ws.get i).length ≤ k - 3 := by have := ctx.hk; omega
                by_cases his : i = s
                · subst his; simpa [v, Kv] using (ctx.norm_dhArg_le_Linf h₁ hlt hz).trans
                    (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
                · by_cases hir : i = r
                  · subst hir; simpa [v, Kv, his] using (ctx.norm_dhArg_le_Linf h₂ hlt hz).trans
                      (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
                  · simpa [v, Kv, his, hir] using (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
              · by_cases hr0s : r₀ = s
                · subst hr0s
                  simpa [v, Kv] using (ctx.dhArg_eLpNorm_le h₁ ((fdbTerms_get_length_le hws r₀).trans hw)).trans
                    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ctx.three_le_K0 (norm_nonneg _)))
                · by_cases hr0r : r₀ = r
                  · subst hr0r
                    simpa [v, Kv, hr0s] using (ctx.dhArg_eLpNorm_le h₂ ((fdbTerms_get_length_le hws r₀).trans hw)).trans
                      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ctx.three_le_K0 (norm_nonneg _)))
                  · have h2 : 2 ≤ (ws.get r₀).length := by have := ctx.hk; omega
                    simpa [v, Kv, hr0s, hr0r] using (ctx.dgArg_eLpNorm_le hx h2 ((fdbTerms_get_length_le hws r₀).trans hw)).trans
                      (ENNReal.ofReal_le_ofReal ctx.three_le_K0)
            · push_neg at hbig
              left; intro i z hz
              have hlt : (ws.get i).length ≤ k - 3 := by have := hbig i; omega
              by_cases his : i = s
              · subst his; simpa [v, Kv] using (ctx.norm_dhArg_le_Linf h₁ hlt hz).trans
                  (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
              · by_cases hir : i = r
                · subst hir; simpa [v, Kv, his] using (ctx.norm_dhArg_le_Linf h₂ hlt hz).trans
                    (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
                · simpa [v, Kv, his, hir] using (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
          have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
                s (ctx.dhArg h₁ (ws.get s) z))) =
              fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z) (fun i => v i z) := by
            funext z; congr 1; funext i
            by_cases his : i = s
            · subst his; simp [v]
            · by_cases hir : i = r
              · subst hir; simp [v, his]
              · simp [v, his, hir]
          rw [heq]
          refine (ctx.eLpNorm_cmm_apply_le ctx.hC.le (hA_bd ws.length (by have := ctx.hk; omega)) hKv_nn hreg).trans ?_
          rw [hprod]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow := hK0_pow ws.length (by omega)
          have hnn : 0 ≤ ctx.C * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by positivity
          dsimp only [Vfac] at hnn ⊢; nlinarith
      _ ≤ ENNReal.ofReal (ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle_sq : (ws.length : ℝ) * (ws.length - 1 : ℕ) ≤ (w.length + 1 : ℝ) ^ 2 := by
            have h1 : (ws.length : ℝ) ≤ w.length + 1 := by exact_mod_cast (hlen.trans (Nat.le_succ _))
            have h2 : ((ws.length - 1 : ℕ) : ℝ) ≤ w.length + 1 := by
              exact_mod_cast ((Nat.sub_le _ _).trans (hlen.trans (Nat.le_succ _)))
            nlinarith
          have hnn : 0 ≤ ctx.C * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by
            positivity
          nlinarith
  -- Combine all 5 terms via `eLpNorm_add_le`
  have hm1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
      (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (ws.get r) z)))) μ1 := by
    have heq : (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (ws.get r) z)))) =
        fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
          (fun j => Fin.cases (ctx.h0Arg x h₁) (Fin.cases (ctx.h0Arg x h₂) (fun r => ctx.dgArg x (ws.get r))) j z) := by
      funext z; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [heq]
    refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
    cases j using Fin.cases with
    | zero => exact ((ctx.h0Arg_contDiffOn x h₁).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
    | succ j => cases j using Fin.cases with
      | zero => exact ((ctx.h0Arg_contDiffOn x h₂).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
      | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
  have hm2 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
      (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r) z))) μ1 := by
    have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r) z))) =
        fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (fun j => Fin.cases (fun _ => ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r)) j z) := by
      funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
    rw [heq]
    refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
    cases j using Fin.cases with
    | zero => exact aestronglyMeasurable_const
    | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
  have hm34 : ∀ ha hb : X, AEStronglyMeasurable (fun z => ∑ r : Fin ws.length,
      iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) μ1 := by
    intro ha hb
    refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
    have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) =
        fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (fun j => Fin.cases (ctx.h0Arg x ha) (fun i => if i = r then ctx.dhArg hb (ws.get r) else ctx.dgArg x (ws.get i)) j z) := by
      funext z; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ i =>
        by_cases hi : i = r
        · subst hi; simp
        · simp [hi]
    rw [heq]
    refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
    cases j using Fin.cases with
    | zero => exact ((ctx.h0Arg_contDiffOn x ha).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
    | succ i =>
      by_cases hi : i = r
      · simpa [hi] using ctx.dhArg_aesm hb ((fdbTerms_get_length_le hws r).trans hw)
      · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
  have hm5 : AEStronglyMeasurable (fun z => ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
      iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
        (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
          s (ctx.dhArg h₁ (ws.get s) z))) μ1 := by
    refine Finset.aestronglyMeasurable_sum _ fun r _ => Finset.aestronglyMeasurable_sum _ fun s _ => ?_
    have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
        (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
          s (ctx.dhArg h₁ (ws.get s) z))) =
        fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (fun i => if i = s then ctx.dhArg h₁ (ws.get s) z else if i = r then ctx.dhArg h₂ (ws.get r) z else ctx.dgArg x (ws.get i) z) := by
      funext z; congr 1; funext i
      by_cases his : i = s
      · subst his; simp
      · by_cases hir : i = r
        · subst hir; simp [his]
        · simp [his, hir]
    rw [heq]
    refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
    by_cases his : i = s
    · simpa [his] using ctx.dhArg_aesm h₁ ((fdbTerms_get_length_le hws s).trans hw)
    · by_cases hir : i = r
      · subst hir; simpa [his] using ctx.dhArg_aesm h₂ ((fdbTerms_get_length_le hws i).trans hw)
      · simpa [his, hir] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
  set S : ℝ := ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖
  have hS_nn : 0 ≤ S := by positivity
  have hT3 := hT34 h₂ h₁
  have hT4 := hT34 h₁ h₂
  have hT3' : eLpNorm (fun z => ∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
      (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₁ (ws.get r) z)))) 2 μ1 ≤
      ENNReal.ofReal S := by
    refine hT3.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [S]; ring)))
  have h12345 := eLpNorm_add_le (p := (2 : ℝ≥0∞)) (((hm1.add hm2).add (hm34 h₂ h₁)).add (hm34 h₁ h₂)) hm5 (by norm_num)
  have h1234 := eLpNorm_add_le (p := (2 : ℝ≥0∞)) ((hm1.add hm2).add (hm34 h₂ h₁)) (hm34 h₁ h₂) (by norm_num)
  have h123 := eLpNorm_add_le (p := (2 : ℝ≥0∞)) (hm1.add hm2) (hm34 h₂ h₁) (by norm_num)
  have h12 := eLpNorm_add_le (p := (2 : ℝ≥0∞)) hm1 hm2 (by norm_num)
  have hbound : eLpNorm (evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
      (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws) 2 μ1 ≤
      ENNReal.ofReal S + ENNReal.ofReal S + ENNReal.ofReal S + ENNReal.ofReal S + ENNReal.ofReal S := by
    calc eLpNorm (evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
            (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws) 2 μ1
        ≤ _ := h12345
      _ ≤ _ := add_le_add_right h1234 _
      _ ≤ _ := add_le_add_right (add_le_add_right h123 _) _
      _ ≤ _ := add_le_add_right (add_le_add_right (add_le_add_right h12 _) _) _
      _ ≤ ENNReal.ofReal S + ENNReal.ofReal S + ENNReal.ofReal S + ENNReal.ofReal S + ENNReal.ofReal S := by
          gcongr
          · exact hT1.trans (ENNReal.ofReal_le_ofReal hterm_scale)
          · exact hT2.trans (ENNReal.ofReal_le_ofReal hterm_scale)
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_add hS_nn hS_nn, ← ENNReal.ofReal_add (by linarith) hS_nn,
    ← ENNReal.ofReal_add (by linarith) hS_nn, ← ENNReal.ofReal_add (by linarith) hS_nn]
  exact ENNReal.ofReal_le_ofReal (by simp only [S]; linarith)

/-- Uniform `eLpNorm` bound on `jetSumH` for any word `w` with `|w| ≤ k - 1`. -/
theorem eLpNorm_jetSumH_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h₁ h₂ : X)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    eLpNorm (jetSumH ctx.A (ctx.gArg x) (ctx.dgArg x)
      (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) w) 2 μ1 ≤
      ENNReal.ofReal (ctx.wordBoundH w * ‖h₁‖ * ‖h₂‖) := by
  have hCnn : 0 ≤ ctx.C := ctx.hC.le
  have hK0nn : 0 ≤ ctx.K0 := ctx.K0_pos.le
  have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
  haveI : SecondCountableTopologyEither PlaneCoord (Args P E q n) := ⟨Or.inl inferInstance⟩
  haveI : TopologicalSpace.PseudoMetrizableSpace (Args P E q n) := UniformSpace.pseudoMetrizableSpace
  -- Use induction on the list `fdbTerms w` via `eLpNorm_add_le`
  suffices h : ∀ (l : List (List (List (Fin 2)))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      eLpNorm (fun z => (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum) 2 μ1 ≤
      ENNReal.ofReal (l.length * (5 * ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖)) by
    simpa [jetSumH, wordBoundH, mul_assoc] using h (fdbTerms w) (fun _ h => h)
  have hm_ws : ∀ ws ∈ fdbTerms w, AEStronglyMeasurable
      (evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws) μ1 := by
    intro ws hws
    -- We just need `AEStronglyMeasurable` of each of the 5 summands of `evalTermH`
    have h1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (ws.get r) z)))) μ1 := by
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (ws.get r) z)))) =
          fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (ctx.h0Arg x h₁) (Fin.cases (ctx.h0Arg x h₂) (fun r => ctx.dgArg x (ws.get r))) j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases <;> rfl
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
      cases j using Fin.cases with
      | zero => exact ((ctx.h0Arg_contDiffOn x h₁).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
      | succ j => cases j using Fin.cases with
        | zero => exact ((ctx.h0Arg_contDiffOn x h₂).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
        | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
    have h2 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r) z))) μ1 := by
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r) z))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (fun _ => ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r)) j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
      cases j using Fin.cases with
      | zero => exact aestronglyMeasurable_const
      | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
    have h34 : ∀ ha hb : X, AEStronglyMeasurable (fun z => ∑ r : Fin ws.length,
        iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) μ1 := by
      intro ha hb; refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (ctx.h0Arg x ha) (fun i => if i = r then ctx.dhArg hb (ws.get r) else ctx.dgArg x (ws.get i)) j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases with
        | zero => rfl
        | succ i =>
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
      cases j using Fin.cases with
      | zero => exact ((ctx.h0Arg_contDiffOn x ha).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable (ctx.disk_isOpen 1).measurableSet
      | succ i =>
        by_cases hi : i = r
        · simpa [hi] using ctx.dhArg_aesm hb ((fdbTerms_get_length_le hws r).trans hw)
        · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    have h5 : AEStronglyMeasurable (fun z => ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
        iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z))) μ1 := by
      refine Finset.aestronglyMeasurable_sum _ fun r _ => Finset.aestronglyMeasurable_sum _ fun s _ => ?_
      have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z))) =
          fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (fun i => if i = s then ctx.dhArg h₁ (ws.get s) z else if i = r then ctx.dhArg h₂ (ws.get r) z else ctx.dgArg x (ws.get i) z) := by
        funext z; congr 1; funext i
        by_cases his : i = s
        · subst his; simp
        · by_cases hir : i = r
          · subst hir; simp [his]
          · simp [his, hir]
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
      by_cases his : i = s
      · simpa [his] using ctx.dhArg_aesm h₁ ((fdbTerms_get_length_le hws s).trans hw)
      · by_cases hir : i = r
        · subst hir; simpa [his] using ctx.dhArg_aesm h₂ ((fdbTerms_get_length_le hws i).trans hw)
        · simpa [his, hir] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    exact (((h1.add h2).add (h34 h₂ h₁)).add (h34 h₁ h₂)).add h5
  intro l hl
  induction l with
  | nil => simp
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hm_t : AEStronglyMeasurable (fun z => (t.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum) μ1 := by
      have ht_sub : ∀ u ∈ t, u ∈ fdbTerms w := fun u hu => hl u (List.mem_cons_of_mem ws hu)
      clear ih hl
      induction t with
      | nil => exact aestronglyMeasurable_const
      | cons a b ihb =>
        simp only [List.map_cons, List.sum_cons]
        exact (hm_ws a (ht_sub a (List.mem_cons_self a b))).add
          (ihb fun u hu => ht_sub u (List.mem_cons_of_mem a hu))
    calc eLpNorm (fun z => evalTermH _ _ _ _ _ _ _ _ ws z + _) 2 μ1
        ≤ eLpNorm (evalTermH _ _ _ _ _ _ _ _ ws) 2 μ1 +
          eLpNorm (fun z => (t.map (fun ws => evalTermH _ _ _ _ _ _ _ _ ws z)).sum) 2 μ1 :=
          eLpNorm_add_le (hm_ws ws (hl ws (List.mem_cons_self ws t))) hm_t (by norm_num)
      _ ≤ ENNReal.ofReal (5 * ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖) +
          ENNReal.ofReal (t.length * (5 * ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖)) :=
          add_le_add (ctx.eLpNorm_evalTermH_le hx h₁ h₂ hw (hl ws (List.mem_cons_self ws t)))
            (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))
      _ = ENNReal.ofReal ((t.length + 1 : ℝ) * (5 * ctx.C * (w.length + 1) ^ 2 * ctx.K0 ^ (w.length + 2) * ctx.Vfac * ‖h₁‖ * ‖h₂‖)) := by
          rw [← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; ring

private theorem sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h1 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have h2 : 0 ≤ 2 * f _ * ∑ x ∈ _, f x :=
      mul_nonneg (mul_nonneg (by norm_num) (hf _ (Finset.mem_insert_self _ _)))
        (Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
    linarith

set_option maxHeartbeats 2000000 in
include ctx in
/-- Bundle `eLpNorm` bound from per-word `eLpNorm` bounds: if `eLpNorm (J w) 2 μ1 ≤ ofReal (E w)`
for every `|w| ≤ k - 1`, then `eLpNorm (bundle (k - 1) 0 (fun _ => 0) J) 2 μ1 ≤ ofReal (√(2n + 1) * ∑ E)`. -/
theorem eLpNorm_bundle_le {J : List (Fin 2) → PlaneCoord → Out n}
    {E : List (Fin 2) → ℝ} (hE_nn : ∀ w, 0 ≤ E w)
    (hmeas : ∀ w, w.length ≤ k - 1 → AEStronglyMeasurable (J w) μ1)
    (hbd : ∀ w, w.length ≤ k - 1 → eLpNorm (J w) 2 μ1 ≤ ENNReal.ofReal (E w)) :
    AEStronglyMeasurable (bundle (k - 1) 0 (fun _ => 0) J) μ1 ∧
    eLpNorm (bundle (k - 1) 0 (fun _ => 0) J) 2 μ1 ≤
      ENNReal.ofReal (Real.sqrt (2 * n + 1) *
        ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, E (List.ofFn a)) := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (by have := ctx.hk; omega)
  have haesm : AEStronglyMeasurable (bundle (k - 1) 0 (fun _ => 0) J) μ1 := by
    letI (j : Fin (k - 1 + 1)) : MeasurableSpace (PiLp 2 (fun _ : Fin j.val → Fin 2 => EuclideanSpace ℝ (Fin 2 × Fin n))) := borel _
    letI (j : Fin (k - 1 + 1)) : BorelSpace (PiLp 2 (fun _ : Fin j.val → Fin 2 => EuclideanSpace ℝ (Fin 2 × Fin n))) := ⟨rfl⟩
    refine measurablePiLp fun j => measurablePiLp fun a => measurablePiLp fun c => ?_
    have ha : (List.ofFn a).length ≤ k - 1 := by rw [List.length_ofFn]; exact Nat.le_of_lt_succ j.isLt
    have hc : AEStronglyMeasurable (fun z => J (List.ofFn a) z c) μ1 :=
      (continuous_apply c).comp_aestronglyMeasurable (hmeas _ ha)
    simpa [bundle] using hc
  refine ⟨haesm, ?_⟩
  -- Pointwise norm of `bundle`: `‖bundle ... z‖ ≤ √(2n + 1) * ∑ j : Fin k, ∑ a, ‖J (ofFn a) z‖`
  have hpt : ∀ z, ‖bundle (k - 1) 0 (fun _ => 0) J z‖ ≤
      Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖ := by
    intro z
    have hsq : ‖bundle (k - 1) 0 (fun _ => 0) J z‖ ^ 2 ≤
        (2 * n + 1 : ℝ) * (∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum_cast : (∑ j : Fin (k - 1 + 1), ‖bundle (k - 1) 0 (fun _ => 0) J z j‖ ^ 2) =
          ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ∑ c : Fin 2 × Fin n, (J (List.ofFn a) z c) ^ 2 := by
        refine Finset.sum_bij (fun j _ => Fin.cast hk_eq j)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun j _ => ⟨Fin.cast hk_eq.symm j, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => ?_)
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [bundle, Real.norm_eq_abs, sq_abs]
      rw [hsum_cast]
      have hinner : ∀ j : Fin k, ∀ a : Fin j.val → Fin 2,
          ∑ c : Fin 2 × Fin n, (J (List.ofFn a) z c) ^ 2 ≤ (2 * n + 1 : ℝ) * ‖J (List.ofFn a) z‖ ^ 2 := by
        intro j a
        calc ∑ c : Fin 2 × Fin n, (J (List.ofFn a) z c) ^ 2
            ≤ ∑ _c : Fin 2 × Fin n, ‖J (List.ofFn a) z‖ ^ 2 := by
              refine Finset.sum_le_sum fun c _ => ?_
              have hle : |J (List.ofFn a) z c| ≤ ‖J (List.ofFn a) z‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (J (List.ofFn a) z) c
              nlinarith [sq_abs (J (List.ofFn a) z c), abs_nonneg (J (List.ofFn a) z c)]
          _ = (2 * n : ℝ) * ‖J (List.ofFn a) z‖ ^ 2 := by
              simp [Fintype.card_prod, Fintype.card_fin]
          _ ≤ (2 * n + 1 : ℝ) * ‖J (List.ofFn a) z‖ ^ 2 := by nlinarith [sq_nonneg ‖J (List.ofFn a) z‖]
      calc ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ∑ c : Fin 2 × Fin n, (J (List.ofFn a) z c) ^ 2
          ≤ ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, (2 * n + 1 : ℝ) * ‖J (List.ofFn a) z‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => hinner j a
        _ = (2 * n + 1 : ℝ) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖ ^ 2 := by
            simp only [← Finset.mul_sum]
        _ ≤ (2 * n + 1 : ℝ) * (∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            -- `∑ x² ≤ (∑ x)²` for nonnegative terms
            calc ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖ ^ 2
                ≤ ∑ j : Fin k, (∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) ^ 2 :=
                  Finset.sum_le_sum fun j _ =>
                    sum_sq_le_sq_sum Finset.univ (fun a : Fin j.val → Fin 2 => ‖J (List.ofFn a) z‖)
                      (fun _ _ => norm_nonneg _)
              _ ≤ (∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) ^ 2 :=
                  sum_sq_le_sq_sum Finset.univ
                    (fun j : Fin k => ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hnn_rhs : 0 ≤ Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hsq' : ‖bundle (k - 1) 0 (fun _ => 0) J z‖ ^ 2 ≤
        (Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq
    nlinarith [norm_nonneg (bundle (k - 1) 0 (fun _ => 0) J z)]
  have h_rhs : eLpNorm (fun z => Real.sqrt (2 * n + 1) *
        ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) 2 μ1 ≤
      ENNReal.ofReal (Real.sqrt (2 * n + 1) *
        ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, E (List.ofFn a)) := by
    have h1 : eLpNorm (fun z => Real.sqrt (2 * n + 1) *
          ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) 2 μ1 =
        ENNReal.ofReal (Real.sqrt (2 * n + 1)) *
          eLpNorm (fun z => ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) 2 μ1 := by
      have hc := eLpNorm_const_smul (Real.sqrt (2 * n + 1))
        (fun z => ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) 2 μ1
      rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)] at hc
      exact hc
    have h2 : eLpNorm (fun z => ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) 2 μ1 ≤
        ∑ j : Fin k, eLpNorm (fun z => ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) 2 μ1 := by
      have hsum_j : (fun z => ∑ j : Fin k, ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) =
          ∑ j : Fin k, fun z => ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖ := by
        funext z; simp [Finset.sum_apply]
      rw [hsum_j]
      exact eLpNorm_sum_le (fun j _ => Finset.aestronglyMeasurable_sum _ fun a _ =>
        (hmeas _ (by rw [List.length_ofFn]; omega)).norm) (by norm_num)
    have h3 : ∀ j : Fin k,
        eLpNorm (fun z => ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) 2 μ1 ≤
        ∑ a : Fin j.val → Fin 2, ENNReal.ofReal (E (List.ofFn a)) := by
      intro j
      have hsum_a : (fun z => ∑ a : Fin j.val → Fin 2, ‖J (List.ofFn a) z‖) =
          ∑ a : Fin j.val → Fin 2, fun z => ‖J (List.ofFn a) z‖ := by
        funext z; simp [Finset.sum_apply]
      rw [hsum_a]
      refine (eLpNorm_sum_le (fun a _ => (hmeas _ (by rw [List.length_ofFn]; omega)).norm) (by norm_num)).trans ?_
      refine Finset.sum_le_sum fun a _ => ?_
      rw [eLpNorm_norm]
      exact hbd _ (by rw [List.length_ofFn]; omega)
    rw [h1]
    refine (mul_le_mul_left' (h2.trans (Finset.sum_le_sum fun j _ => h3 j)) _).trans ?_
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hE_nn _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun a _ => hE_nn _)]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact (eLpNorm_mono_ae_real (Filter.Eventually.of_forall hpt)).trans h_rhs

end InnerCtx

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner
