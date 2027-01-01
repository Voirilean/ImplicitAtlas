import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Energy
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Hilbert
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
# Bridge from `HasCovJet` / `jE` to `chartSobolevNormVec` and `endSobolevNormVec`

Provides:
1. Conversion from `HasCovJet U 0 k f H` with `L²` control on `jE k H` to `IsChartSobolevVec`
   and an explicit upper bound on `chartSobolevNormVec`.
2. Weighted-exponential Leibniz bound on `CylinderRegion.positive 1`, converting `HasPieceNormSq`
   on `CylinderRegion.positive 0` into an upper bound on `endSobolevNormVec` of the conjugated
   remainder `y ↦ exp(δ (y 1 - 1)) • (f y - c)`.
-/

noncomputable section
open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {ι : Type} [Fintype ι]

def toFin2Word (ab : ℕ × ℕ) : List (Fin 2) :=
  List.replicate ab.1 0 ++ List.replicate ab.2 1

lemma toFin2Word_length (ab : ℕ × ℕ) : (toFin2Word ab).length = ab.1 + ab.2 := by
  simp [toFin2Word]

lemma toFin2Word_map_planeDir (ab : ℕ × ℕ) :
    (toFin2Word ab).map planeDir = chartDirectionWord ab := by
  simp [toFin2Word, chartDirectionWord, List.map_append, List.map_replicate]

lemma chartWeakDeriv_mono {U V : Set PlaneCoord} (hVU : V ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hzero1 : ∀ x, x ∉ V → f x * (fderiv ℝ φ x) v = 0 := fun x hxV => by
    have hx : x ∉ tsupport φ := fun hx => hxV (hφ.2.2 hx)
    have h0 : fderiv ℝ φ x = 0 := by
      have : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.1 hx
      rw [this.fderiv_eq, fderiv_const]; rfl
    simp [h0]
  have hzero2 : ∀ x, x ∉ V → g x * φ x = 0 := fun x hxV => by
    simp [image_eq_zero_of_nmem_tsupport (fun hx => hxV (hφ.2.2 hx))]
  have h1 : (∫ x in V, f x * (fderiv ℝ φ x) v) = ∫ x in U, f x * (fderiv ℝ φ x) v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero1).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU => hzero1 x (fun hxV => hxU (hVU hxV))).symm
  have h2 : (∫ x in V, g x * φ x) = ∫ x in U, g x * φ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero2).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU => hzero2 x (fun hxV => hxU (hVU hxV))).symm
  rw [h1, h2]; exact h.2.2 φ hφU

lemma chartWeakDerivWord_mono {U V : Set PlaneCoord} (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | _ :: w, _, _, ⟨h, hw, hd⟩ => ⟨h, chartWeakDerivWord_mono hVU w hw, chartWeakDeriv_mono hVU hd⟩

lemma chartWeakDerivWord_of_covWord {U : Set PlaneCoord} :
    ∀ (w : List (Fin 2)) {f g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f g →
      ∀ i : ι, chartWeakDerivWord U (w.map planeDir) (fun y => f y i) (fun y => g y i)
  | [], _, _, h, i => h.mono fun _ hx => congrFun hx i
  | _ :: w, _, _, ⟨h, hw, hd⟩, i =>
    ⟨fun y => h y i, chartWeakDerivWord_of_covWord w hw i, (cov_iff.1 hd) i⟩

lemma chartWeakDerivMulti_of_covJet_mono {U V : Set PlaneCoord} (hVU : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet U 0 k f H) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices k) (i : ι) :
    chartWeakDerivMulti V ab (fun y => f y i) (fun y => H (toFin2Word ab) y i) := by
  have hlen : (toFin2Word ab).length ≤ k := by
    rw [toFin2Word_length]; exact (Finset.mem_filter.1 hab).2
  unfold chartWeakDerivMulti
  rw [← toFin2Word_map_planeDir]
  exact chartWeakDerivWord_mono hVU _ (chartWeakDerivWord_of_covWord (toFin2Word ab) (hH _ hlen) i)

lemma hasCovJet_aesm {U V : Set PlaneCoord} (hVU : V ⊆ U) {k : ℕ} (hk : 1 ≤ k)
    {f : PlaneCoord → ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet U 0 k f H) :
    ∀ w : List (Fin 2), w.length ≤ k → ∀ i,
      AEStronglyMeasurable (fun y => H w y i) (volume.restrict V)
  | [], _, i => by
    obtain ⟨h, hw, hd⟩ := hH [0] (by simpa using hk)
    have hloc : LocallyIntegrableOn (fun y => h y i) U volume := (cov_iff.1 hd i).1
    have hae : (fun y => h y i) =ᵐ[volume.restrict V] (fun y => H [] y i) :=
      ae_restrict_of_ae_restrict_of_subset hVU
        ((hw.symm.trans (hH [] (Nat.zero_le _))).mono fun _ hx => congrFun hx i)
    exact (hloc.aestronglyMeasurable.mono_set hVU).congr hae
  | _ :: _, hw, i => by
    obtain ⟨_, _, hd⟩ := hH _ hw
    exact ((cov_iff.1 hd i).2.1.aestronglyMeasurable).mono_set hVU

lemma sq_le_jE {k : ℕ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    {w : List (Fin 2)} (hw : w.length ≤ k) (y : PlaneCoord) (i : ι) :
    (H w y i) ^ 2 ≤ jE k H y := by
  have h1 : (H w y i) ^ 2 ≤ frameNormSq (H w y) :=
    Finset.single_le_sum (f := fun j => (H w y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : frameNormSq (H w y) ≤ jE k H y :=
    Finset.single_le_sum (f := fun u : Word k => frameNormSq (H u.1 y))
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨w, hw⟩ : Word k))
  exact h1.trans h2

lemma lintegral_sq_le_ofReal {S : Set PlaneCoord} {g F : PlaneCoord → ℝ}
    (hF : IntegrableOn F S volume) (hF0 : ∀ y, 0 ≤ F y) (hle : ∀ y, (g y) ^ 2 ≤ F y) :
    ∫⁻ y in S, (‖g y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (∫ y in S, F y) := by
  have h1 : ∀ y, (‖g y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (F y) := fun y => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs, sq_abs] using hle y)
  calc ∫⁻ y in S, (‖g y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
      ≤ ∫⁻ y in S, ENNReal.ofReal (F y) := lintegral_mono h1
    _ = ENNReal.ofReal (∫ y in S, F y) :=
        (ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hF0)).symm

lemma toReal_rpow_half_le_sqrt {a : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x)
    (h : a ≤ ENNReal.ofReal x) : (a ^ (1 / 2 : ℝ)).toReal ≤ Real.sqrt x := by
  have hr := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / 2))
  refine hr.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hx (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx _), Real.sqrt_eq_rpow]

theorem chartSobolevNormVec_le_of_covJet_jE {U V : Set PlaneCoord}
    (hV : IsOpen V) (hVU : V ⊆ U) {k : ℕ} (hk : 1 ≤ k)
    {f : PlaneCoord → ι → ℝ} {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet U 0 k f H) (hint : IntegrableOn (jE k H) V volume) :
    IsChartSobolevVec V k 2 f ∧
      chartSobolevNormVec V k 2 f ≤
        (Fintype.card ι : ℝ) * Real.sqrt ((chartMultiIndices k).card : ℝ) *
          Real.sqrt (∫ y in V, jE k H y) := by
  have hI0 : 0 ≤ ∫ y in V, jE k H y :=
    setIntegral_nonneg hV.measurableSet fun y _ => jE_nonneg k H y
  have hjet : ∀ i : ι, HasChartWeakJet V k 2 (fun y => f y i)
      (fun ab y => H (toFin2Word ab) y i) := by
    intro i ab hab
    have hlen : (toFin2Word ab).length ≤ k := by
      rw [toFin2Word_length]; exact (Finset.mem_filter.1 hab).2
    refine ⟨chartWeakDerivMulti_of_covJet_mono hVU hH hab i, hasCovJet_aesm hVU hk hH _ hlen i, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hle : ∫⁻ y in V, ‖H (toFin2Word ab) y i‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (∫ y in V, jE k H y) := by
      simpa [enorm_eq_nnnorm] using lintegral_sq_le_ofReal hint (jE_nonneg k H) (fun y => sq_le_jE hlen y i)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top))
  refine ⟨fun i => ⟨_, hjet i⟩, ?_⟩
  unfold chartSobolevNormVec
  have hcomp : ∀ i : ι, chartSobolevNorm V k 2 (fun y => f y i) ≤
      Real.sqrt ((chartMultiIndices k).card : ℝ) * Real.sqrt (∫ y in V, jE k H y) := by
    intro i; unfold chartSobolevNorm chartSobolevENorm chartSobolevNormPow
    have hpow : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet V k 2 (fun y => f y i) G),
        chartJetNormPow V k 2 G) ≤
        ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * ∫ y in V, jE k H y) := by
      refine (iInf₂_le (fun ab y => H (toFin2Word ab) y i) (hjet i)).trans ?_
      unfold chartJetNormPow; simp only [ENNReal.toReal_ofNat]
      calc ∑ ab ∈ chartMultiIndices k, ∫⁻ y in V, (‖H (toFin2Word ab) y i‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∑ _ab ∈ chartMultiIndices k, ENNReal.ofReal (∫ y in V, jE k H y) :=
            Finset.sum_le_sum fun ab hab => lintegral_sq_le_ofReal hint (jE_nonneg k H)
              (fun y => sq_le_jE (by rw [toFin2Word_length]; exact (Finset.mem_filter.1 hab).2) y i)
        _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * ∫ y in V, jE k H y) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact toReal_rpow_half_le_sqrt (mul_nonneg (Nat.cast_nonneg _) hI0) hpow
  calc ∑ i : ι, chartSobolevNorm V k 2 (fun y => f y i)
      ≤ ∑ _i : ι, Real.sqrt ((chartMultiIndices k).card : ℝ) * Real.sqrt (∫ y in V, jE k H y) :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = (Fintype.card ι : ℝ) * Real.sqrt ((chartMultiIndices k).card : ℝ) *
          Real.sqrt (∫ y in V, jE k H y) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-! ### Exponentially weighted Leibniz bound on `CylinderRegion.positive 1` -/

def expWeight (δ c : ℝ) (y : PlaneCoord) : ℝ := c * Real.exp (δ * (y 1 - 1))

lemma expWeight_eq_prof (δ c : ℝ) : expWeight δ c = prof (fun t => c * Real.exp (δ * t)) 1 := rfl

lemma contDiff_expWeight (δ c : ℝ) : ContDiff ℝ ∞ (expWeight δ c) := by
  have hcf : ContDiff ℝ ∞ (fun t : ℝ => c * Real.exp (δ * t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  rw [expWeight_eq_prof]; exact contDiff_prof hcf 1

lemma pd_expWeight (δ c : ℝ) (d : Fin 2) :
    pd d (expWeight δ c) = if d = 1 then expWeight δ (c * δ) else fun _ => 0 := by
  have hcf : ContDiff ℝ ∞ (fun t : ℝ => c * Real.exp (δ * t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  rw [expWeight_eq_prof, pd_prof hcf 1 d]
  split_ifs with hd
  · funext y; simp only [prof, expWeight]
    have hderiv : HasDerivAt (fun t : ℝ => c * Real.exp (δ * t))
        (c * (Real.exp (δ * (y 1 - 1)) * δ)) (y 1 - 1) :=
      ((by simpa using (hasDerivAt_id (y 1 - 1)).const_mul δ : HasDerivAt (fun t : ℝ => δ * t) δ (y 1 - 1)).exp).const_mul c
    rw [hderiv.deriv]; ring
  · rfl

lemma leibR_expWeight_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ (r : List (Fin 2)) (c : ℝ) (H : List (Fin 2) → PlaneCoord → ι → ℝ)
      (y : PlaneCoord) (i : ι) (B : ℝ),
      0 ≤ B → (∀ w : List (Fin 2), w.length ≤ r.length → |H w y i| ≤ B) →
      |leibR r (expWeight δ c) H y i| ≤
        2 ^ r.length * |c| * Real.exp (δ * (y 1 - 1)) * B
  | [], c, H, y, i, B, _, hB => by
    simp only [leibR, expWeight, List.length_nil, pow_zero, one_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB [] le_rfl) (mul_nonneg (abs_nonneg c) (Real.exp_pos _).le)
  | d :: r, c, H, y, i, B, hB0, hB => by
    have h1 := leibR_expWeight_bound hδ0 hδ1 r c (fun w => H (w ++ [d])) y i B hB0
      (fun w hw => hB _ (by simpa using hw))
    have h2 : |leibR r (pd d (expWeight δ c)) H y i| ≤
        2 ^ r.length * |c| * Real.exp (δ * (y 1 - 1)) * B := by
      rw [pd_expWeight]
      split_ifs with hd
      · have h2' := leibR_expWeight_bound hδ0 hδ1 r (c * δ) H y i B hB0
          (fun w hw => hB w (le_trans hw (by simp)))
        refine h2'.trans ?_
        have hcd : |c * δ| ≤ |c| := by rw [abs_mul, abs_of_pos hδ0]; nlinarith [abs_nonneg c]
        have hnonneg : 0 ≤ (2 : ℝ) ^ r.length * Real.exp (δ * (y 1 - 1)) * B := by positivity
        nlinarith
      · rw [leibR_zero r (fun _ => (0 : ℝ)) H y i (by simp [tsupport]), abs_zero]; positivity
    simp only [leibR, List.length_cons, pow_succ]
    exact (abs_add _ _).trans (by linarith)

theorem endSobolevNormVec_exp_mul_le {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (hp : HasPieceNormSq (CylinderRegion.positive 0) 0 k δ c f s) :
    endSobolevNormVec (CylinderRegion.positive 1) k
      (fun y => Real.exp (δ * (CylinderRegion.positive 1).distance y) • (f y - c)) ≤
      (Fintype.card ι : ℝ) * (2 : ℝ) ^ k * Real.sqrt ((chartMultiIndices k).card : ℝ) *
        Real.sqrt s := by
  obtain ⟨H, hH, hint, hs⟩ := piece_elim hp
  have hs0 : 0 ≤ s := by
    have h1 : 0 ≤ frameNormSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∫ y in (CylinderRegion.positive 0).period,
        jE k H y * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) := by
      refine setIntegral_nonneg ?_ fun y _ => mul_nonneg (jE_nonneg k H y) (Real.exp_pos _).le
      have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1' : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact (measurableSet_le measurable_const h0.measurable).inter
        ((measurableSet_lt h0.measurable measurable_const).inter
          (measurableSet_le measurable_const h1'.measurable))
    linarith
  have hInt_le : ∫ y in (CylinderRegion.positive 0).period,
      jE k H y * Real.exp (2 * δ * (CylinderRegion.positive 0).distance y) ≤ s := by
    have h1 : 0 ≤ frameNormSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let r₀ := CylinderRegion.positive 0
  let r₁ := CylinderRegion.positive 1
  have hr_sub : r₁.strip ⊆ r₀.strip := fun y hy => by change 0 < y 1; exact lt_trans zero_lt_one hy
  have hp_sub : r₁.period ⊆ r₀.period := fun y hy => ⟨hy.1, hy.2.1, le_trans zero_le_one hy.2.2⟩
  have hL : HasCovJet r₁.strip 0 k (fun y i => expWeight δ 1 y * (f y - c) i)
      (leibJ (expWeight δ 1) H) :=
    hasCovJet_leibJ r₀.isOpen_strip r₁.isOpen_strip (contDiff_expWeight δ 1)
      (fun _ hy => hr_sub hy.2) hH
  have hfun_eq : (fun y => Real.exp (δ * r₁.distance y) • (f y - c)) =
      (fun y i => expWeight δ 1 y * (f y - c) i) := by
    funext y i; simp [expWeight, r₁, CylinderRegion.distance]
  rw [hfun_eq]
  have hbound_pt : ∀ (ab : ℕ × ℕ), ab ∈ chartMultiIndices k → ∀ y i,
      (leibJ (expWeight δ 1) H (toFin2Word ab) y i) ^ 2 ≤
        (4 : ℝ) ^ k * (jE k H y * Real.exp (2 * δ * r₀.distance y)) := by
    intro ab hab y i
    have hlen : (toFin2Word ab).length ≤ k := by
      rw [toFin2Word_length]; exact (Finset.mem_filter.1 hab).2
    have hlen_rev : (toFin2Word ab).reverse.length ≤ k := by simpa using hlen
    have hB := leibR_expWeight_bound hδ0 hδ1 (toFin2Word ab).reverse 1 H y i
      (Real.sqrt (jE k H y)) (Real.sqrt_nonneg _)
      (fun w hw => Real.abs_le_sqrt (sq_le_jE (hw.trans hlen_rev) y i))
    have h2pow : (2 : ℝ) ^ (toFin2Word ab).reverse.length ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ one_le_two hlen_rev
    have hB' : |leibJ (expWeight δ 1) H (toFin2Word ab) y i| ≤
        (2 : ℝ) ^ k * Real.exp (δ * (y 1 - 1)) * Real.sqrt (jE k H y) := by
      unfold leibJ; refine hB.trans ?_; simp only [abs_one, mul_one]
      have hnn : 0 ≤ Real.exp (δ * (y 1 - 1)) * Real.sqrt (jE k H y) := by positivity
      nlinarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hB' 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (jE_nonneg k H y), ← Real.exp_nat_mul] at hsq
    have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at hsq
    have hexp : Real.exp ((2 : ℕ) * (δ * (y 1 - 1))) ≤ Real.exp (2 * δ * r₀.distance y) := by
      apply Real.exp_le_exp.2; simp only [Nat.cast_ofNat, r₀, CylinderRegion.distance, sub_zero]; linarith
    calc (leibJ (expWeight δ 1) H (toFin2Word ab) y i) ^ 2
        ≤ (4 : ℝ) ^ k * Real.exp ((2 : ℕ) * (δ * (y 1 - 1))) * jE k H y := hsq
      _ ≤ (4 : ℝ) ^ k * Real.exp (2 * δ * r₀.distance y) * jE k H y := by gcongr; exact jE_nonneg k H y
      _ = (4 : ℝ) ^ k * (jE k H y * Real.exp (2 * δ * r₀.distance y)) := by ring
  have hlint : ∀ (ab : ℕ × ℕ), ab ∈ chartMultiIndices k → ∀ i,
      ∫⁻ y in r₁.period, (‖leibJ (expWeight δ 1) H (toFin2Word ab) y i‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((4 : ℝ) ^ k * s) := fun ab hab i =>
    calc ∫⁻ y in r₁.period, (‖leibJ (expWeight δ 1) H (toFin2Word ab) y i‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        ≤ ∫⁻ y in r₀.period, (‖leibJ (expWeight δ 1) H (toFin2Word ab) y i‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
          lintegral_mono_set hp_sub
      _ ≤ ENNReal.ofReal (∫ y in r₀.period, (4 : ℝ) ^ k * (jE k H y * Real.exp (2 * δ * r₀.distance y))) :=
          lintegral_sq_le_ofReal (hint.const_mul _)
            (fun y => mul_nonneg (by positivity) (mul_nonneg (jE_nonneg k H y) (Real.exp_pos _).le))
            (fun y => hbound_pt ab hab y i)
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ k * s) := by
          rw [integral_mul_left]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hInt_le (by positivity))
  have hjet : ∀ i : ι, HasEndWeakJet r₁ k (fun y => expWeight δ 1 y * (f y - c) i)
      (fun ab y => leibJ (expWeight δ 1) H (toFin2Word ab) y i) := fun i ab hab =>
    ⟨chartWeakDerivMulti_of_covJet_mono Subset.rfl hL hab i,
      lt_of_le_of_lt (hlint ab hab i) ENNReal.ofReal_lt_top⟩
  unfold endSobolevNormVec
  have hcomp : ∀ i : ι, endSobolevNorm r₁ k (fun y => expWeight δ 1 y * (f y - c) i) ≤
      (2 : ℝ) ^ k * Real.sqrt ((chartMultiIndices k).card : ℝ) * Real.sqrt s := by
    intro i; unfold endSobolevNorm
    have hpow : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ)
        (_ : HasEndWeakJet r₁ k (fun y => expWeight δ 1 y * (f y - c) i) G),
        endJetNormPow r₁ k G) ≤
        ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * ((4 : ℝ) ^ k * s)) := by
      refine (iInf₂_le (fun ab y => leibJ (expWeight δ 1) H (toFin2Word ab) y i) (hjet i)).trans ?_
      unfold endJetNormPow
      calc ∑ ab ∈ chartMultiIndices k,
              ∫⁻ y in r₁.period, (‖leibJ (expWeight δ 1) H (toFin2Word ab) y i‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∑ _ab ∈ chartMultiIndices k, ENNReal.ofReal ((4 : ℝ) ^ k * s) :=
            Finset.sum_le_sum fun ab hab => hlint ab hab i
        _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * ((4 : ℝ) ^ k * s)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hnn : 0 ≤ ((chartMultiIndices k).card : ℝ) * ((4 : ℝ) ^ k * s) := by positivity
    refine (toReal_rpow_half_le_sqrt hnn hpow).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by positivity)]
    have hsqrt4 : Real.sqrt ((4 : ℝ) ^ k) = (2 : ℝ) ^ k := by
      have : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hsqrt4]; ring
  calc ∑ i : ι, endSobolevNorm r₁ k (fun y => expWeight δ 1 y * (f y - c) i)
      ≤ ∑ _i : ι, (2 : ℝ) ^ k * Real.sqrt ((chartMultiIndices k).card : ℝ) * Real.sqrt s :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = (Fintype.card ι : ℝ) * (2 : ℝ) ^ k * Real.sqrt ((chartMultiIndices k).card : ℝ) *
          Real.sqrt s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper
