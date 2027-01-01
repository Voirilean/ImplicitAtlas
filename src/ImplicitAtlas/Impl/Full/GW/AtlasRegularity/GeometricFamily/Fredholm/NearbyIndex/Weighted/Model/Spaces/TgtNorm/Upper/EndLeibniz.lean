import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper.CoreDisk

/-!
# Target Norm Upper Bound: Exponential Weight Leibniz Rules

Proves weak-derivative Leibniz rules for multiplying a `HasCovJet` by
`expWt δ y = Real.exp (δ * (y 1 - 1))`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open Set MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

/-- Exponential cylindrical weight `y ↦ exp (δ * (y 1 - 1))`. -/
def expWt (δ : ℝ) (y : PlaneCoord) : ℝ := Real.exp (δ * (y 1 - 1))

private lemma contDiff_expWt (δ : ℝ) : ContDiff ℝ ∞ (expWt δ) := by
  have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp (contDiff_const.mul (h1.sub contDiff_const))

private lemma hasFDerivAt_expWt (δ : ℝ) (y : PlaneCoord) :
    HasFDerivAt (expWt δ)
      ((δ * expWt δ y) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
  have h1 : HasFDerivAt (fun z : PlaneCoord => δ * (z 1 - 1))
      (δ • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
    have hp := (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt (x := y)
    simpa using (hp.sub (hasFDerivAt_const (1 : ℝ) y)).const_mul δ
  have hexp := (Real.hasDerivAt_exp (δ * (y 1 - 1))).comp_hasFDerivAt y h1
  convert hexp using 1
  ext v
  simp [expWt]; ring

private lemma fderiv_expWt_dir0 (δ : ℝ) (y : PlaneCoord) :
    fderiv ℝ (expWt δ) y (planeDir 0) = 0 := by
  rw [(hasFDerivAt_expWt δ y).fderiv]
  simp [planeDir, EuclideanSpace.single_apply]

private lemma test_mul_expWt {U : Set PlaneCoord} {δ : ℝ} {ψ : PlaneCoord → ℝ}
    (hψ : IsChartTestFunction U ψ) :
    IsChartTestFunction U (fun y => expWt δ y * ψ y) :=
  ⟨fun m => ((contDiff_infty.mp (contDiff_expWt δ)) m).mul (hψ.1 m),
    hψ.2.1.mul_left, tsupport_mul_subset_right.trans hψ.2.2⟩

private lemma locInt_mul_expWt {U : Set PlaneCoord} (hU : IsOpen U) {δ : ℝ} {u : PlaneCoord → ℝ}
    (hu : LocallyIntegrableOn u U volume) :
    LocallyIntegrableOn (fun y => expWt δ y * u y) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hu ⊢
  intro K hKU hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (contDiff_expWt δ).continuous.continuousOn
  refine ((hu K hKU hK).norm.const_mul (max C 0)).mono'
    ((contDiff_expWt δ).continuous.aestronglyMeasurable.mul (hu K hKU hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)

private lemma locInt_const_mul {U : Set PlaneCoord} {u : PlaneCoord → ℝ}
    (hu : LocallyIntegrableOn u U volume) (c : ℝ) :
    LocallyIntegrableOn (fun y => c * u y) U volume := fun x hx =>
  let ⟨s, hs, hi⟩ := hu x hx; ⟨s, hs, hi.const_mul c⟩

private lemma integrableOn_mul_test {U : Set PlaneCoord} {u ψ : PlaneCoord → ℝ}
    (hψ : IsChartTestFunction U ψ) (hu : LocallyIntegrableOn u U volume) :
    IntegrableOn (fun y => u y * ψ y) U volume := by
  obtain ⟨C, hC⟩ := hψ.2.1.exists_bound_of_continuousOn (hψ.1 0).continuous.continuousOn
  have hi := (hu.mono_set hψ.2.2).integrableOn_isCompact hψ.2.1
  have hmul : IntegrableOn (fun y => u y * ψ y) (tsupport ψ) volume := by
    refine (hi.norm.const_mul (max C 0)).mono'
      (hi.aestronglyMeasurable.mul (hψ.1 0).continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hψ.2.1.isClosed.measurableSet] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)
  have heq : (tsupport ψ).indicator (fun y => u y * ψ y) = fun y => u y * ψ y := by
    funext y; by_cases hy : y ∈ tsupport ψ
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_not_mem hy, image_eq_zero_of_nmem_tsupport hy]
  exact (heq ▸ (integrable_indicator_iff hψ.2.1.isClosed.measurableSet).mpr hmul).integrableOn

private lemma integrableOn_mul_fderiv_test {U : Set PlaneCoord} {v : PlaneCoord}
    {u ψ : PlaneCoord → ℝ} (hψ : IsChartTestFunction U ψ)
    (hu : LocallyIntegrableOn u U volume) :
    IntegrableOn (fun y => u y * fderiv ℝ ψ y v) U volume := by
  have hcont : Continuous (fun y => fderiv ℝ ψ y v) :=
    (((hψ.1 1).fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).clm_apply contDiff_const).continuous
  obtain ⟨C, hC⟩ := hψ.2.1.exists_bound_of_continuousOn hcont.continuousOn
  have hi := (hu.mono_set hψ.2.2).integrableOn_isCompact hψ.2.1
  have hmul : IntegrableOn (fun y => u y * fderiv ℝ ψ y v) (tsupport ψ) volume := by
    refine (hi.norm.const_mul (max C 0)).mono'
      (hi.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hψ.2.1.isClosed.measurableSet] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)
  have heq : (tsupport ψ).indicator (fun y => u y * fderiv ℝ ψ y v) =
      fun y => u y * fderiv ℝ ψ y v := by
    funext y; by_cases hy : y ∈ tsupport ψ
    · simp [Set.indicator_of_mem hy]
    · have hzero : ψ =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.mp hy
      have hfd : fderiv ℝ ψ y = 0 := by
        rw [hzero.fderiv_eq]; change fderiv ℝ (fun _ => (0 : ℝ)) y = 0; simp
      simp [Set.indicator_of_not_mem hy, hfd]
  exact (heq ▸ (integrable_indicator_iff hψ.2.1.isClosed.measurableSet).mpr hmul).integrableOn

private lemma weakDeriv_mul_expWt_dir0 {U : Set PlaneCoord} (hU : IsOpen U) {δ : ℝ}
    {u v : PlaneCoord → ℝ} (h : chartWeakDeriv U (planeDir 0) u v) :
    chartWeakDeriv U (planeDir 0) (fun y => expWt δ y * u y) (fun y => expWt δ y * v y) := by
  refine ⟨locInt_mul_expWt hU h.1, locInt_mul_expWt hU h.2.1, fun ψ hψ => ?_⟩
  have hfd : ∀ y, fderiv ℝ (fun z => expWt δ z * ψ z) y (planeDir 0) =
      expWt δ y * fderiv ℝ ψ y (planeDir 0) := by
    intro y
    have h1 := ((contDiff_expWt δ).differentiable (by simp) y).hasFDerivAt
    have h2 := ((hψ.1 1).differentiable le_rfl y).hasFDerivAt
    rw [(h1.mul h2).fderiv]
    simp [fderiv_expWt_dir0, h1.fderiv, h2.fderiv]
  have hid := h.2.2 (fun z => expWt δ z * ψ z) (test_mul_expWt hψ)
  calc ∫ y in U, (expWt δ y * u y) * fderiv ℝ ψ y (planeDir 0)
      = ∫ y in U, u y * fderiv ℝ (fun z => expWt δ z * ψ z) y (planeDir 0) := by
        congr 1; funext y; rw [hfd y]; ring
    _ = -∫ y in U, v y * (expWt δ y * ψ y) := hid
    _ = -∫ y in U, (expWt δ y * v y) * ψ y := by
        congr 2; funext y; ring

private lemma weakDeriv_mul_expWt_dir1 {U : Set PlaneCoord} (hU : IsOpen U) {δ : ℝ}
    {u v : PlaneCoord → ℝ} (h : chartWeakDeriv U (planeDir 1) u v) :
    chartWeakDeriv U (planeDir 1) (fun y => expWt δ y * u y)
      (fun y => expWt δ y * v y + δ * (expWt δ y * u y)) := by
  have hlu := locInt_mul_expWt hU (δ := δ) h.1
  have hlv := locInt_mul_expWt hU (δ := δ) h.2.1
  have hlu_d : LocallyIntegrableOn (fun y => δ * (expWt δ y * u y)) U volume := locInt_const_mul hlu δ
  refine ⟨hlu, hlv.add hlu_d, fun ψ hψ => ?_⟩
  have hfd : ∀ y, fderiv ℝ (fun z => expWt δ z * ψ z) y (planeDir 1) =
      expWt δ y * fderiv ℝ ψ y (planeDir 1) + δ * expWt δ y * ψ y := by
    intro y
    have h1 := hasFDerivAt_expWt δ y
    have h2 := ((hψ.1 1).differentiable le_rfl y).hasFDerivAt
    rw [(h1.mul h2).fderiv]
    simp [planeDir, EuclideanSpace.single_apply, h2.fderiv]
    ring
  have hid := h.2.2 (fun z => expWt δ z * ψ z) (test_mul_expWt hψ)
  have hint_v := integrableOn_mul_test hψ hlv
  have hint_u := integrableOn_mul_test hψ hlu_d
  have hint_lhs := integrableOn_mul_fderiv_test (v := planeDir 1) hψ hlu
  have hsplit : (∫ y in U, u y * fderiv ℝ (fun z => expWt δ z * ψ z) y (planeDir 1)) =
      (∫ y in U, (expWt δ y * u y) * fderiv ℝ ψ y (planeDir 1)) +
        ∫ y in U, (δ * (expWt δ y * u y)) * ψ y := by
    rw [← integral_add hint_lhs hint_u]
    congr 1; funext y; rw [hfd y]; ring
  have hsum : (∫ y in U, (expWt δ y * v y + δ * (expWt δ y * u y)) * ψ y) =
      (∫ y in U, (expWt δ y * v y) * ψ y) + ∫ y in U, (δ * (expWt δ y * u y)) * ψ y := by
    rw [← integral_add hint_v hint_u]
    congr 1; funext y; ring
  have hv_eq : (∫ y in U, v y * (expWt δ y * ψ y)) = ∫ y in U, (expWt δ y * v y) * ψ y := by
    congr 1; funext y; ring
  rw [hsplit, hv_eq] at hid
  rw [hsum]
  linarith

private lemma weakDeriv_add {U : Set PlaneCoord} {v : PlaneCoord} {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ψ hψ => ?_⟩
  calc ∫ y in U, (f₁ y + f₂ y) * fderiv ℝ ψ y v
      = (∫ y in U, f₁ y * fderiv ℝ ψ y v) + ∫ y in U, f₂ y * fderiv ℝ ψ y v := by
        rw [← integral_add (integrableOn_mul_fderiv_test hψ h₁.1)
          (integrableOn_mul_fderiv_test hψ h₂.1)]
        congr 1; funext y; ring
    _ = -(∫ y in U, g₁ y * ψ y) + -(∫ y in U, g₂ y * ψ y) := by rw [h₁.2.2 ψ hψ, h₂.2.2 ψ hψ]
    _ = -∫ y in U, (g₁ y + g₂ y) * ψ y := by
        rw [← neg_add, ← integral_add (integrableOn_mul_test hψ h₁.2.1)
          (integrableOn_mul_test hψ h₂.2.1)]
        congr 2; funext y; ring

private lemma weakDeriv_const_mul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  refine ⟨locInt_const_mul h.1 c, locInt_const_mul h.2.1 c, fun ψ hψ => ?_⟩
  calc ∫ y in U, (c * f y) * fderiv ℝ ψ y v
      = c * ∫ y in U, f y * fderiv ℝ ψ y v := by
        rw [← integral_mul_left]; congr 1; funext y; ring
    _ = c * (-∫ y in U, g y * ψ y) := by rw [h.2.2 ψ hψ]
    _ = -∫ y in U, (c * g y) * ψ y := by
        rw [mul_neg, ← integral_mul_left]; congr 2; funext y; ring

private lemma weakDeriv_finset_sum {α : Type*} (s : Finset α) {U : Set PlaneCoord}
    {v : PlaneCoord} {f g : α → PlaneCoord → ℝ}
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun ψ _ => by simp⟩
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using weakDeriv_add h1 h2

/-! ### Multi-index Leibniz jet for `expWt δ * f` -/

/-- Explicit Leibniz jet `H (a, b)` for `∂₀^a ∂₁^b (expWt δ * f)`. -/
def expLeibnizJet {ι : Type} (δ : ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ) (l : ι)
    (ab : ℕ × ℕ) (y : PlaneCoord) : ℝ :=
  ∑ m ∈ Finset.range (ab.2 + 1),
    (Nat.choose ab.2 m : ℝ) * δ ^ (ab.2 - m) * (expWt δ y * G (canonicalWord (ab.1, m)) y l)

lemma expLeibnizJet_weakDerivMulti {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} (δ : ℝ) {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hG : HasCovJet U 0 k f G) (l : ι) :
    ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti U ab (fun y => expWt δ y * f y l) (expLeibnizJet δ G l ab) := by
  rintro ⟨a, b⟩ hab
  have hab_le : a + b ≤ k := (Finset.mem_filter.mp hab).2
  have hstep1 : ∀ m, m < k →
      chartWeakDeriv U (planeDir 1)
        (fun y => G (canonicalWord (0, m)) y l)
        (fun y => G (canonicalWord (0, m + 1)) y l) := by
    intro m hm
    have heq : canonicalWord (0, m + 1) = (1 : Fin 2) :: canonicalWord (0, m) := by
      simp [canonicalWord, List.replicate_succ]
    rw [heq]
    exact stepJet hU hG 1 (canonicalWord (0, m)) (by simpa [canonicalWord] using hm) l
  have hstep0 : ∀ p q, p + q < k →
      chartWeakDeriv U (planeDir 0)
        (fun y => G (canonicalWord (p, q)) y l)
        (fun y => G (canonicalWord (p + 1, q)) y l) := by
    intro p q hpq
    have heq : canonicalWord (p + 1, q) = (0 : Fin 2) :: canonicalWord (p, q) := by
      simp [canonicalWord, List.replicate_succ]
    rw [heq]
    exact stepJet hU hG 0 (canonicalWord (p, q)) (by simpa [canonicalWord] using hpq) l
  have hbase : ∀ b' : ℕ, b' ≤ k →
      chartWeakDerivWord U (List.replicate b' (planeDir 1))
        (fun y => expWt δ y * f y l) (expLeibnizJet δ G l (0, b')) := by
    intro b'
    induction b' with
    | zero =>
      intro _
      change (fun y => expWt δ y * f y l) =ᵐ[volume.restrict U] expLeibnizJet δ G l (0, 0)
      filter_upwards [(hG [] (Nat.zero_le k)).fun_comp (fun u => u l)] with y hy
      simp only [Function.comp_apply] at hy
      simp [expLeibnizJet, canonicalWord, hy]
    | succ b' ih =>
      intro hb'
      refine ⟨expLeibnizJet δ G l (0, b'), ih (by omega), ?_⟩
      have hterm : ∀ m ∈ Finset.range (b' + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose b' m : ℝ) * δ ^ (b' - m) *
              (expWt δ y * G (canonicalWord (0, m)) y l))
            (fun y => (Nat.choose b' m : ℝ) * δ ^ (b' - m) *
              (expWt δ y * G (canonicalWord (0, m + 1)) y l +
                δ * (expWt δ y * G (canonicalWord (0, m)) y l))) := by
        intro m hm
        have hmlt : m < k := by have := Finset.mem_range.mp hm; omega
        exact weakDeriv_const_mul _ (weakDeriv_mul_expWt_dir1 hU (hstep1 m hmlt))
      have hsum := weakDeriv_finset_sum (Finset.range (b' + 1)) hterm
      convert hsum using 1
      funext y
      let φ : ℕ → ℝ := fun m => expWt δ y * G (canonicalWord (0, m)) y l
      have hsplit : ∀ m ∈ Finset.range (b' + 1),
          (Nat.choose b' m : ℝ) * δ ^ (b' - m) * (φ (m + 1) + δ * φ m) =
          (Nat.choose b' m : ℝ) * δ ^ (b' - m) * φ (m + 1) +
          (Nat.choose b' m : ℝ) * δ ^ (b' + 1 - m) * φ m := by
        intro m hm
        have hle : m ≤ b' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hpow : δ ^ (b' - m) * δ = δ ^ (b' + 1 - m) := by
          rw [← pow_succ, Nat.sub_add_comm hle]
        calc (Nat.choose b' m : ℝ) * δ ^ (b' - m) * (φ (m + 1) + δ * φ m)
            = (Nat.choose b' m : ℝ) * δ ^ (b' - m) * φ (m + 1) +
              (Nat.choose b' m : ℝ) * (δ ^ (b' - m) * δ) * φ m := by ring
          _ = (Nat.choose b' m : ℝ) * δ ^ (b' - m) * φ (m + 1) +
              (Nat.choose b' m : ℝ) * δ ^ (b' + 1 - m) * φ m := by rw [hpow]
      change expLeibnizJet δ G l (0, b' + 1) y =
        ∑ m ∈ Finset.range (b' + 1),
          (Nat.choose b' m : ℝ) * δ ^ (b' - m) * (φ (m + 1) + δ * φ m)
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have h1 : (∑ m ∈ Finset.range (b' + 1),
          (Nat.choose b' m : ℝ) * δ ^ (b' - m) * φ (m + 1)) =
          (∑ m ∈ Finset.range b', (Nat.choose b' m : ℝ) * δ ^ (b' - m) * φ (m + 1)) +
            φ (b' + 1) := by
        rw [Finset.sum_range_succ]
        simp [Nat.choose_self]
      have h2 : (∑ m ∈ Finset.range (b' + 1),
          (Nat.choose b' m : ℝ) * δ ^ (b' + 1 - m) * φ m) =
          (∑ m ∈ Finset.range b', (Nat.choose b' (m + 1) : ℝ) * δ ^ (b' - m) * φ (m + 1)) +
            δ ^ (b' + 1) * φ 0 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub : b' + 1 - (m + 1) = b' - m := by omega
        rw [hsub]
      have h3 : expLeibnizJet δ G l (0, b' + 1) y =
          (∑ m ∈ Finset.range b', (Nat.choose (b' + 1) (m + 1) : ℝ) * δ ^ (b' - m) * φ (m + 1)) +
            φ (b' + 1) + δ ^ (b' + 1) * φ 0 := by
        change ∑ m ∈ Finset.range (b' + 1 + 1),
            (Nat.choose (b' + 1) m : ℝ) * δ ^ (b' + 1 - m) * φ m = _
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_zero, Nat.sub_self, pow_zero]
        have hcongr : ∑ m ∈ Finset.range b',
            (Nat.choose (b' + 1) (m + 1) : ℝ) * δ ^ (b' + 1 - (m + 1)) * φ (m + 1) =
            ∑ m ∈ Finset.range b',
            (Nat.choose (b' + 1) (m + 1) : ℝ) * δ ^ (b' - m) * φ (m + 1) :=
          Finset.sum_congr rfl fun m _ => by
            have hsub : b' + 1 - (m + 1) = b' - m := by omega
            rw [hsub]
        rw [hcongr]
      have hmid : (∑ m ∈ Finset.range b', (Nat.choose (b' + 1) (m + 1) : ℝ) * δ ^ (b' - m) * φ (m + 1)) =
          (∑ m ∈ Finset.range b', (Nat.choose b' m : ℝ) * δ ^ (b' - m) * φ (m + 1)) +
          ∑ m ∈ Finset.range b', (Nat.choose b' (m + 1) : ℝ) * δ ^ (b' - m) * φ (m + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [h1, h2, h3, hmid]; ring
  have hfull : ∀ a' : ℕ, a' + b ≤ k →
      chartWeakDerivWord U (List.replicate a' (planeDir 0) ++ List.replicate b (planeDir 1))
        (fun y => expWt δ y * f y l) (expLeibnizJet δ G l (a', b)) := by
    intro a'
    induction a' with
    | zero => intro hb; simpa using hbase b (by omega)
    | succ a' ih =>
      intro hab'
      rw [List.replicate_succ, List.cons_append]
      refine ⟨expLeibnizJet δ G l (a', b), ih (by omega), ?_⟩
      have hterm : ∀ m ∈ Finset.range (b + 1),
          chartWeakDeriv U (planeDir 0)
            (fun y => (Nat.choose b m : ℝ) * δ ^ (b - m) *
              (expWt δ y * G (canonicalWord (a', m)) y l))
            (fun y => (Nat.choose b m : ℝ) * δ ^ (b - m) *
              (expWt δ y * G (canonicalWord (a' + 1, m)) y l)) := by
        intro m hm
        have hmlt : a' + m < k := by have := Finset.mem_range.mp hm; omega
        exact weakDeriv_const_mul _ (weakDeriv_mul_expWt_dir0 hU (hstep0 a' m hmlt))
      exact weakDeriv_finset_sum (Finset.range (b + 1)) hterm
  simpa [chartWeakDerivMulti, chartDirectionWord] using hfull a hab_le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper
