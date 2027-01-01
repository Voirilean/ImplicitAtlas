import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge

/-!
# End Remainder Regularity (`IsEndSobolevVec`)

Converts `IsPeriodicIn (CylinderRegion.positive 0) f` and
`HasPieceNormSq (CylinderRegion.positive 0) 0 k δ c f s` into
`IsEndSobolevVec (CylinderRegion.positive 1) k (fun y => Real.exp (δ * (y 1 - 1)) • (f y - c))`.
-/

noncomputable section
open scoped BigOperators ENNReal ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem

set_option maxHeartbeats 1600000

/-- Iterated directional derivative of `y ↦ exp (δ * (y 1 - s₀))`. -/
lemma dirDerivWord_exp_weight (δ s₀ : ℝ) :
    ∀ (w : List (Fin 2)) (y : PlaneCoord),
      dirDerivWord w (fun z : PlaneCoord => Real.exp (δ * (z 1 - s₀))) y =
        (if ∀ d ∈ w, d = (1 : Fin 2) then δ ^ w.length else 0) * Real.exp (δ * (y 1 - s₀))
  | [], y => by simp [dirDerivWord]
  | d :: w, y => by
    have hfun : dirDerivWord w (fun z : PlaneCoord => Real.exp (δ * (z 1 - s₀))) =
        fun z => (if ∀ d' ∈ w, d' = (1 : Fin 2) then δ ^ w.length else 0) *
          Real.exp (δ * (z 1 - s₀)) := by
      funext z; exact dirDerivWord_exp_weight δ s₀ w z
    change fderiv ℝ (dirDerivWord w (fun z : PlaneCoord => Real.exp (δ * (z 1 - s₀)))) y
      (planeDir d) = _
    rw [hfun]
    set C : ℝ := if ∀ d' ∈ w, d' = (1 : Fin 2) then δ ^ w.length else 0
    have hproj : HasFDerivAt (fun z : PlaneCoord => z 1)
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    have hlin : HasFDerivAt (fun z : PlaneCoord => δ * (z 1 - s₀))
        (δ • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      simpa using (hproj.sub_const s₀).const_mul δ
    have hexp : HasFDerivAt (fun z : PlaneCoord => Real.exp (δ * (z 1 - s₀)))
        ((Real.exp (δ * (y 1 - s₀))) •
          (δ • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ))) y := by
      simpa [smul_smul, mul_comm] using hlin.exp
    have hmul := hexp.const_mul C
    rw [hmul.fderiv]
    have hdir : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeDir d) =
        if d = 1 then 1 else 0 := by
      change (planeDir d) 1 = _
      simp [planeDir, EuclideanSpace.single_apply, eq_comm]
    simp only [ContinuousLinearMap.smul_apply, hdir, smul_eq_mul]
    fin_cases d
    · simp [C]
    · dsimp only [C]
      simp only [Fin.mk_one, ↓reduceIte, mul_one, List.mem_cons, forall_eq_or_imp, true_and,
        List.length_cons, pow_succ]
      split_ifs <;> ring

lemma abs_dirDerivWord_exp_weight (δ s₀ : ℝ) (w : List (Fin 2)) (y : PlaneCoord) :
    |dirDerivWord w (fun z : PlaneCoord => Real.exp (δ * (z 1 - s₀))) y| ≤
      |δ| ^ w.length * Real.exp (δ * (y 1 - s₀)) := by
  rw [dirDerivWord_exp_weight, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  split_ifs
  · rw [abs_pow]
  · simp [pow_nonneg (abs_nonneg δ)]

lemma sq_le_pieceJets_sum {ι : Type*} [Fintype ι] {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    {c : ι → ℝ} {w : List (Fin 2)} (hw : w.length ≤ k) (y : PlaneCoord) (i : ι) :
    ((if w = [] then f y - c else G w y) i) ^ 2 ≤
      ∑ m ∈ Finset.range (k + 1), (pieceJets c f G y m) ^ 2 := by
  cases w with
  | nil =>
    simp only [↓reduceIte]
    have hnn : 0 ≤ frameNormSq (f y - c) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0 : ((f y - c) i) ^ 2 ≤ (pieceJets c f G y 0) ^ 2 := by
      rw [pieceJets, Real.sq_sqrt hnn]
      exact Finset.single_le_sum (f := fun j => ((f y - c) j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact h0.trans (Finset.single_le_sum (f := fun m => (pieceJets c f G y m) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos k)))
  | cons d w' =>
    simp only [reduceCtorEq, ↓reduceIte]
    have hnn : 0 ≤ covTensorNormSq G (w'.length + 1) y :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm : (G (d :: w') y i) ^ 2 ≤ (pieceJets c f G y (w'.length + 1)) ^ 2 := by
      rw [pieceJets, Real.sq_sqrt hnn]
      simpa [List.length_cons] using sq_le_covTensorNormSq G (d :: w') y i
    exact hm.trans (Finset.single_le_sum (f := fun m => (pieceJets c f G y m) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by simp only [List.length_cons] at hw; omega)))

lemma sq_list_sum_le (L : List ℝ) :
    (L.sum) ^ 2 ≤ (L.length : ℝ) * (L.map (fun x => x ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have h1 : (a + t.sum) ^ 2 ≤ (1 + (t.length : ℝ)) * a ^ 2 +
        (1 + (t.length : ℝ)) * (t.map (fun x => x ^ 2)).sum := by
      have hcs : 2 * a * t.sum ≤ (t.length : ℝ) * a ^ 2 + (t.map (fun x => x ^ 2)).sum := by
        have hlen : 0 ≤ (t.length : ℝ) := Nat.cast_nonneg _
        by_cases ht : t.length = 0
        · have : t = [] := List.eq_nil_of_length_eq_zero ht
          subst this; simp
        · have hpos : (0 : ℝ) < (t.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
          have hsq : 0 ≤ (Real.sqrt (t.length : ℝ) * a - t.sum / Real.sqrt (t.length : ℝ)) ^ 2 :=
            sq_nonneg _
          have hsqrt : Real.sqrt (t.length : ℝ) ^ 2 = (t.length : ℝ) :=
            Real.sq_sqrt hlen
          have hsqrt_ne : Real.sqrt (t.length : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have h2 : 2 * a * t.sum ≤ (t.length : ℝ) * a ^ 2 + (t.sum) ^ 2 / (t.length : ℝ) := by
            have h3 : 2 * (Real.sqrt (t.length : ℝ) * a) * (t.sum / Real.sqrt (t.length : ℝ)) ≤
                (Real.sqrt (t.length : ℝ) * a) ^ 2 + (t.sum / Real.sqrt (t.length : ℝ)) ^ 2 := by
              nlinarith [sq_nonneg (Real.sqrt (t.length : ℝ) * a - t.sum / Real.sqrt (t.length : ℝ))]
            have h4 : 2 * (Real.sqrt (t.length : ℝ) * a) * (t.sum / Real.sqrt (t.length : ℝ)) =
                2 * a * t.sum := by field_simp [hsqrt_ne]; ring
            have h5 : (Real.sqrt (t.length : ℝ) * a) ^ 2 = (t.length : ℝ) * a ^ 2 := by
              rw [mul_pow, hsqrt]
            have h6 : (t.sum / Real.sqrt (t.length : ℝ)) ^ 2 = (t.sum) ^ 2 / (t.length : ℝ) := by
              rw [div_pow, hsqrt]
            linarith
          have h7 : (t.sum) ^ 2 / (t.length : ℝ) ≤ (t.map (fun x => x ^ 2)).sum := by
            rw [div_le_iff₀ hpos, mul_comm]
            exact ih
          linarith
      nlinarith
    linarith

/-- Weighted remainder on the positive end `s ≥ 1` lies in `IsEndSobolevVec`. -/
theorem isEndSobolevVec_weighted_rem {ι : Type} [Fintype ι] {k : ℕ} {δ s : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn (CylinderRegion.positive 0) f)
    (hpiece : HasPieceNormSq (CylinderRegion.positive 0) 0 k δ c f s) :
    IsEndSobolevVec (CylinderRegion.positive 1) k
      (fun y => Real.exp (δ * (y 1 - 1)) • (f y - c)) := by
  let r₀ := CylinderRegion.positive 0
  let r₁ := CylinderRegion.positive 1
  have hstrip_sub : r₁.strip ⊆ r₀.strip := fun y hy => by
    change (0 : ℝ) < y 1
    exact lt_trans zero_lt_one hy
  have hper_sub : r₁.period ⊆ r₀.period := fun y hy =>
    ⟨hy.1, hy.2.1, le_trans zero_le_one hy.2.2⟩
  rcases hpiece with ⟨G, hG, hW⟩
  let α : PlaneCoord → ℝ := fun z => Real.exp (δ * (z 1 - 1))
  have hα_sm : ContDiffOn ℝ ∞ α r₀.strip := by
    have h1 : ContDiff ℝ ∞ (fun z : PlaneCoord => z 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    exact (Real.contDiff_exp.comp (contDiff_const.mul (h1.sub contDiff_const))).contDiffOn
  let Gsub : List (Fin 2) → PlaneCoord → ι → ℝ :=
    fun w x => if w = [] then f x - c else G w x
  have hG_sub : HasCovJet r₀.strip 0 k (fun x => f x - c) Gsub :=
    hasCovJet_sub_const r₀.isOpen_strip hG c
  have hG_mul : HasCovJet r₀.strip 0 k (fun x => α x • (f x - c)) (leibnizJet α Gsub) :=
    hasCovJet_smul_smooth r₀.isOpen_strip hα_sm hG_sub
  have hG_mul₁ : HasCovJet r₁.strip 0 k (fun x => α x • (f x - c)) (leibnizJet α Gsub) :=
    hasCovJet_mono hstrip_sub r₁.isOpen_strip.measurableSet hG_mul
  intro i
  refine ⟨?_, ?_⟩
  · -- Periodicity on `r₁.strip`
    have hper₁ : ∀ᵐ y ∂(volume.restrict r₁.strip), f (y + planeDir 0) = f y :=
      ae_restrict_of_ae_restrict_of_subset hstrip_sub hper
    filter_upwards [hper₁] with y hy
    have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, hy1, hy]
  · -- Weak jet and L² integrability on `r₁.period`
    let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab y => leibnizJet α Gsub (multiWord ab) y i
    refine ⟨H, fun ab hab => ⟨?_, ?_⟩⟩
    · have hlen : (multiWord ab).length ≤ k := by
        simp only [chartMultiIndices, Finset.mem_filter] at hab
        simpa using hab.2
      unfold chartWeakDerivMulti
      rw [← multiWord_map_planeDir]
      exact chartWeakCovWord_zero_to_derivWord (hG_mul₁ (multiWord ab) hlen) i
    · have hlen : (multiWord ab).length ≤ k := by
        simp only [chartMultiIndices, Finset.mem_filter] at hab
        simpa using hab.2
      let w := multiWord ab
      let C_w : ℝ := ((wordSplits w).length : ℝ) *
        ((wordSplits w).map (fun p => (|δ| ^ p.1.length) ^ 2)).sum * Real.exp (-2 * δ)
      have hCw_nn : 0 ≤ C_w := by
        refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (Real.exp_pos _).le
        exact List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
          exact sq_nonneg _
      let E : PlaneCoord → ℝ := fun y =>
        (∑ m ∈ Finset.range (k + 1), (pieceJets c f G y m) ^ 2) *
          Real.exp (2 * δ * r₀.distance y)
      have hE_int : IntegrableOn E r₁.period volume :=
        MeasureTheory.IntegrableOn.mono_set hW.1 hper_sub
      have hE_nn : ∀ y, 0 ≤ E y := fun y =>
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
      have hpt : ∀ y, (H ab y) ^ 2 ≤ C_w * E y := by
        intro y
        have hsum_sq := sq_list_sum_le
          ((wordSplits w).map (fun p => dirDerivWord p.1 α y * Gsub p.2 y i))
        have hterm : ∀ p ∈ wordSplits w,
            (dirDerivWord p.1 α y * Gsub p.2 y i) ^ 2 ≤
              (|δ| ^ p.1.length) ^ 2 * Real.exp (-2 * δ) * E y := by
          intro p hp
          have hp2_len : p.2.length ≤ k := by
            have := wordSplits_length_sum w p hp
            have hw_len : w.length ≤ k := hlen
            omega
          have h1 : (dirDerivWord p.1 α y) ^ 2 ≤
              (|δ| ^ p.1.length) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) := by
            have habs := abs_dirDerivWord_exp_weight δ 1 p.1 y
            calc (dirDerivWord p.1 α y) ^ 2
                = |dirDerivWord p.1 α y| ^ 2 := (sq_abs _).symm
              _ ≤ (|δ| ^ p.1.length * Real.exp (δ * (y 1 - 1))) ^ 2 := by
                  gcongr
              _ = (|δ| ^ p.1.length) ^ 2 * Real.exp (2 * δ * (y 1 - 1)) := by
                  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          have h2 : (Gsub p.2 y i) ^ 2 ≤ ∑ m ∈ Finset.range (k + 1), (pieceJets c f G y m) ^ 2 :=
            sq_le_pieceJets_sum hp2_len y i
          have hexp : Real.exp (2 * δ * (y 1 - 1)) =
              Real.exp (-2 * δ) * Real.exp (2 * δ * r₀.distance y) := by
            rw [← Real.exp_add]
            congr 1
            change 2 * δ * (y 1 - 1) = -2 * δ + 2 * δ * (y 1 - 0)
            ring
          calc (dirDerivWord p.1 α y * Gsub p.2 y i) ^ 2
              = (dirDerivWord p.1 α y) ^ 2 * (Gsub p.2 y i) ^ 2 := mul_pow _ _ _
            _ ≤ ((|δ| ^ p.1.length) ^ 2 * Real.exp (2 * δ * (y 1 - 1))) *
                  (∑ m ∈ Finset.range (k + 1), (pieceJets c f G y m) ^ 2) :=
                mul_le_mul h1 h2 (sq_nonneg _)
                  (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            _ = (|δ| ^ p.1.length) ^ 2 * Real.exp (-2 * δ) * E y := by
                rw [hexp]; simp only [E]; ring
        have hlist_le : (((wordSplits w).map (fun p => dirDerivWord p.1 α y * Gsub p.2 y i)).map
            (fun x => x ^ 2)).sum ≤
            ((wordSplits w).map (fun p => (|δ| ^ p.1.length) ^ 2)).sum *
              (Real.exp (-2 * δ) * E y) := by
          rw [List.map_map]
          have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
              (∀ p ∈ L, (dirDerivWord p.1 α y * Gsub p.2 y i) ^ 2 ≤
                (|δ| ^ p.1.length) ^ 2 * (Real.exp (-2 * δ) * E y)) →
              (L.map (fun p => (dirDerivWord p.1 α y * Gsub p.2 y i) ^ 2)).sum ≤
                (L.map (fun p => (|δ| ^ p.1.length) ^ 2)).sum * (Real.exp (-2 * δ) * E y) := by
            intro L hL
            induction L with
            | nil => simp
            | cons p t ih =>
              simp only [List.map_cons, List.sum_cons, add_mul]
              exact add_le_add (hL p (List.mem_cons_self _ _))
                (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))
          exact haux (wordSplits w) fun p hp => by
            simpa [mul_assoc] using hterm p hp
        calc (H ab y) ^ 2
            ≤ (((wordSplits w).map (fun p => dirDerivWord p.1 α y * Gsub p.2 y i)).length : ℝ) *
                (((wordSplits w).map (fun p => dirDerivWord p.1 α y * Gsub p.2 y i)).map
                  (fun x => x ^ 2)).sum := hsum_sq
          _ ≤ ((wordSplits w).length : ℝ) *
                (((wordSplits w).map (fun p => (|δ| ^ p.1.length) ^ 2)).sum *
                  (Real.exp (-2 * δ) * E y)) := by
              rw [List.length_map]
              exact mul_le_mul_of_nonneg_left hlist_le (Nat.cast_nonneg _)
          _ = C_w * E y := by simp only [C_w]; ring
      have hlint : ∫⁻ y in r₁.period, (‖H ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          ENNReal.ofReal (∫ y in r₁.period, C_w * E y) := by
        calc ∫⁻ y in r₁.period, (‖H ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
            = ∫⁻ y in r₁.period, ENNReal.ofReal ((H ab y) ^ 2) := by
              refine lintegral_congr fun y => ?_
              have h1 : (‖H ab y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖H ab y‖ := by
                rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
              rw [h1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                Real.rpow_two, Real.norm_eq_abs, sq_abs]
          _ ≤ ∫⁻ y in r₁.period, ENNReal.ofReal (C_w * E y) :=
              lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpt y)
          _ = ENNReal.ofReal (∫ y in r₁.period, C_w * E y) :=
              (ofReal_integral_eq_lintegral_ofReal (hE_int.const_mul C_w)
                (ae_of_all _ fun y => mul_nonneg hCw_nn (hE_nn y))).symm
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem
