import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.Compat
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.WeakLeibniz

/-!
# Weighted End Sobolev Membership for `A.tgtMap w η`

Proves `IsEndSobolevVec (A.dummyData.endData e).region (g.D.k - 1) (tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e)`
for every bubble end `e : NodeEnd g p`, using `hasCovJet_mul_smooth` from `WeakLeibniz`
and the weighted `L²` norm bound from `g.TargetSq`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem

/-! ### 1. Exponential weight derivatives and list-sum `L²` bound -/

/-- Scalar exponential weight on the shifted positive end `s ≥ 1`. -/
def expWeight (δ : ℝ) (y : PlaneCoord) : ℝ :=
  Real.exp (δ * (y 1 - 1))

/-- Coefficient picked up by differentiating `expWeight δ` along a word `u : List (Fin 2)`. -/
def expDerivCoeff (δ : ℝ) : List (Fin 2) → ℝ
  | [] => 1
  | d :: u => if d = 0 then 0 else δ * expDerivCoeff δ u

lemma contDiff_expWeight (δ : ℝ) : ContDiff ℝ ∞ (expWeight δ) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul
      (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).sub contDiff_const))

lemma expWeight_periodic (δ : ℝ) (y : PlaneCoord) :
    expWeight δ (y + planeDir 0) = expWeight δ y := by
  simp [expWeight, planeDir, EuclideanSpace.single_apply]

lemma iterDir_expWeight (δ : ℝ) :
    ∀ (u : List (Fin 2)) (y : PlaneCoord),
      iterDir u (expWeight δ) y = expDerivCoeff δ u * expWeight δ y
  | [], y => by simp [iterDir, expDerivCoeff]
  | d :: u, y => by
    have hfun : iterDir u (expWeight δ) = fun z => expDerivCoeff δ u * expWeight δ z :=
      funext (iterDir_expWeight δ u)
    have h1 : HasFDerivAt (fun z : PlaneCoord => z 1) (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun z : PlaneCoord => δ * (z 1 - 1))
        (δ • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      simpa [sub_zero] using (h1.sub (hasFDerivAt_const (1 : ℝ) y)).const_mul δ
    have h4 : HasFDerivAt (fun z : PlaneCoord => expDerivCoeff δ u * expWeight δ z)
        (expDerivCoeff δ u • (expWeight δ y • (δ • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)))) y :=
      h2.exp.const_mul (expDerivCoeff δ u)
    change fderiv ℝ (iterDir u (expWeight δ)) y (planeDir d) = _
    rw [hfun, h4.fderiv]
    fin_cases d
    · simp [expDerivCoeff, planeDir, EuclideanSpace.single_apply]
    · simp [expDerivCoeff, planeDir, EuclideanSpace.single_apply]; ring

lemma abs_expDerivCoeff_le (δ : ℝ) :
    ∀ u : List (Fin 2), |expDerivCoeff δ u| ≤ (max 1 |δ|) ^ u.length
  | [] => by simp [expDerivCoeff]
  | d :: u => by
    have hM1 : (1 : ℝ) ≤ max 1 |δ| := le_max_left _ _
    have hMd : |δ| ≤ max 1 |δ| := le_max_right _ _
    have hM0 : 0 ≤ max 1 |δ| := le_trans zero_le_one hM1
    by_cases hd : d = 0
    · simp only [expDerivCoeff, hd, ↓reduceIte, abs_zero]
      exact pow_nonneg hM0 _
    · simp only [expDerivCoeff, hd, ↓reduceIte, abs_mul, List.length_cons, pow_succ']
      exact mul_le_mul hMd (abs_expDerivCoeff_le δ u) (abs_nonneg _) hM0

lemma list_sum_sq_le :
    ∀ L : List ℝ, L.sum ^ 2 ≤ (2 : ℝ) ^ L.length * (L.map (· ^ 2)).sum
  | [] => by simp
  | a :: l => by
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    have ih := list_sum_sq_le l
    have h2 : (a + l.sum) ^ 2 ≤ 2 * a ^ 2 + 2 * l.sum ^ 2 := by nlinarith [sq_nonneg (a - l.sum)]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ l.length := one_le_pow₀ (by norm_num)
    have hpow2 : (2 : ℝ) ^ (l.length + 1) = 2 * (2 : ℝ) ^ l.length := pow_succ' 2 l.length
    have ha_le : a ^ 2 ≤ (2 : ℝ) ^ l.length * a ^ 2 := by nlinarith [sq_nonneg a]
    rw [hpow2]
    calc (a + l.sum) ^ 2 ≤ 2 * a ^ 2 + 2 * l.sum ^ 2 := h2
      _ ≤ 2 * ((2 : ℝ) ^ l.length * a ^ 2) + 2 * ((2 : ℝ) ^ l.length * (l.map (· ^ 2)).sum) := by linarith
      _ = 2 * (2 : ℝ) ^ l.length * (a ^ 2 + (l.map (· ^ 2)).sum) := by ring

lemma list_sum_le_length_mul_of_forall {L : List ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ x ∈ L, x ≤ B) : L.sum ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    linarith

/-! ### 2. `tgtWeighted` on bubble ends lies in `IsEndSobolevVec` -/

lemma tgtMap_end_sobolev {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) (e : NodeEnd g p) :
    IsEndSobolevVec ((modelWeightedAtlasData hg hp).dummyData.endData e).region (g.D.k - 1)
      (tgtWeighted (modelWeightedAtlasData hg hp).dummyData g.D.δ (1 / 2)
        ((modelWeightedAtlasData hg hp).tgtMap w η) e) := by
  let A := modelWeightedAtlasData hg hp
  rcases htgt.2 with ⟨_, b_sq, _, hneck, _⟩
  have hneck_e := hneck e.1.1
  simp only [CylSq, e.2, ↓reduceIte] at hneck_e
  rcases hneck_e with ⟨x_t, x_f, ht_piece, hf_piece, _⟩
  have hpiece : ∃ x_e,
      ContinuousOn (g.neckForm p (w.form p η) e.1.1 e.1.2) {y | valid (p.1 e.1.1) (y 1)} ∧
      IsPeriodicIn PieceKind.bubbleEnd.region (g.neckForm p (w.form p η) e.1.1 e.1.2) ∧
      HasPieceNormSq PieceKind.bubbleEnd.region 0 (g.D.k - 1) g.D.δ 0
        (g.neckForm p (w.form p η) e.1.1 e.1.2) x_e := by
    rw [e.2]
    cases hb : e.1.2
    · exact ⟨x_f, hf_piece.1, hf_piece.2.1, hf_piece.2.2.2⟩
    · exact ⟨x_t, ht_piece.1, ht_piece.2.1, ht_piece.2.2.2⟩
  rcases hpiece with ⟨x_e, _hcont, hper, hnorm⟩
  rcases hnorm with ⟨J, hJ0, hfin, _⟩
  have hreg_eq : (A.dummyData.endData e).region = CylinderRegion.positive 1 := rfl
  have hweight_eq : A.dummyData.endWeight g.D.δ (1 / 2) e = g.D.δ := rfl
  have hsub_strip : (CylinderRegion.positive 1).strip ⊆ (CylinderRegion.positive 0).strip := by
    intro y hy
    change (0 : ℝ) < y 1
    change (1 : ℝ) < y 1 at hy
    linarith
  have hsub_period : (CylinderRegion.positive 1).period ⊆ (CylinderRegion.positive 0).period := by
    intro y hy
    exact ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
  have hsub_per_strip : (CylinderRegion.positive 1).period ⊆ (CylinderRegion.positive 0).strip := by
    intro y hy
    change (0 : ℝ) < y 1
    linarith [hy.2.2]
  have hJ1 : HasCovJet (CylinderRegion.positive 1).strip 0 (g.D.k - 1)
      (g.neckForm p (w.form p η) e.1.1 e.1.2) J :=
    hasCovJet_mono_open (CylinderRegion.positive 1).isOpen_strip
      (CylinderRegion.positive 0).isOpen_strip hsub_strip hJ0
  have hJmul : HasCovJet (CylinderRegion.positive 1).strip 0 (g.D.k - 1)
      (fun y i => expWeight g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y i)
      (leibnizJet (expWeight g.D.δ) J) :=
    hasCovJet_mul_smooth (CylinderRegion.positive 1).isOpen_strip
      (contDiff_expWeight g.D.δ).contDiffOn hJ1
  have hJ0_nil : g.neckForm p (w.form p η) e.1.1 e.1.2 =ᵐ[volume.restrict (CylinderRegion.positive 1).period]
      J [] :=
    ae_restrict_of_ae_restrict_of_subset hsub_per_strip (hJ0 [] (Nat.zero_le _))
  -- Energy integrand from `hfin`
  let E : PlaneCoord → ℝ := fun y =>
    (∑ j ∈ Finset.range ((g.D.k - 1) + 1),
      (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2) *
      Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y)
  have hE_int : IntegrableOn E (CylinderRegion.positive 1).period volume :=
    hfin.mono_measure (Measure.restrict_mono hsub_period le_rfl)
  have hE_nn : ∀ y, 0 ≤ E y := fun y =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  intro m
  -- Identify component `m` of `tgtWeighted` with `expWeight g.D.δ y * g.neckForm ... y (1, m)`
  have hcomp_eq : (fun y => tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e y m) =
      (fun y => expWeight g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, m)) := by
    funext y
    change Real.exp (g.D.δ * (y 1 - 1)) *
        g.anchored p e.1.1 e.1.2 y
          (w.form p η (g.c.cyl p e.1.1 e.1.2 y) (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) m = _
    rfl
  rw [hreg_eq, hcomp_eq]
  refine ⟨?_, ?_⟩
  · -- Periodicity on `(.positive 1).strip`
    have hper1 : (fun y => g.neckForm p (w.form p η) e.1.1 e.1.2 (y + planeDir 0)) =ᵐ[
        volume.restrict (CylinderRegion.positive 1).strip]
        g.neckForm p (w.form p η) e.1.1 e.1.2 :=
      ae_restrict_of_ae_restrict_of_subset hsub_strip hper
    filter_upwards [hper1] with y hy
    rw [expWeight_periodic, congrFun hy (1, m)]
  · -- `HasEndWeakJet (.positive 1) (g.D.k - 1)`
    let G : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
      if ab = (0, 0) then expWeight g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, m)
      else leibnizJet (expWeight g.D.δ) J (multiWord ab) y (1, m)
    refine ⟨G, fun ab hab => ?_⟩
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    have hlen : (multiWord ab).length ≤ g.D.k - 1 := by
      rw [multiWord_length]; exact hab.2
    refine ⟨?_, ?_⟩
    · -- Weak derivative word on `(.positive 1).strip`
      unfold chartWeakDerivMulti
      rw [← multiWord_map_planeDir]
      by_cases h0 : ab = (0, 0)
      · subst h0
        simp only [G, ↓reduceIte, multiWord, List.replicate_zero, List.append_nil, List.map_nil]
        exact EventuallyEq.rfl
      · simp only [G, h0, ↓reduceIte]
        exact chartWeakCovWord_zero_to_derivWord (hJmul (multiWord ab) hlen) (1, m)
    · -- `L²` finiteness on `(.positive 1).period`
      let M : ℝ := max 1 |g.D.δ|
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM0 : 0 ≤ M := le_trans zero_le_one hM1
      let C : ℝ := (2 : ℝ) ^ (2 ^ (g.D.k - 1)) * ((2 ^ (g.D.k - 1) : ℕ) : ℝ) *
        (M ^ (g.D.k - 1)) ^ 2 * Real.exp (-2 * g.D.δ)
      have hC_nn : 0 ≤ C := by positivity
      have hbound : ∀ᵐ y ∂(volume.restrict (CylinderRegion.positive 1).period),
          (G ab y) ^ 2 ≤ C * E y := by
        filter_upwards [hJ0_nil] with y hy0
        have hexp_eq : (expWeight g.D.δ y) ^ 2 =
            Real.exp (-2 * g.D.δ) * Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y) := by
          simp only [expWeight, CylinderRegion.distance, sub_zero, sq, ← Real.exp_add]
          congr 1; ring
        have hterm_le : ∀ v : List (Fin 2), v.length ≤ g.D.k - 1 →
            (J v y (1, m)) ^ 2 ≤
              ∑ j ∈ Finset.range ((g.D.k - 1) + 1),
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2 := by
          intro v hv
          cases v with
          | nil =>
            have hnn : 0 ≤ frameNormSq (g.neckForm p (w.form p η) e.1.1 e.1.2 y) :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hsq : (J [] y (1, m)) ^ 2 ≤
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y 0) ^ 2 := by
              rw [← congrFun hy0 (1, m), pieceJets, sub_zero, Real.sq_sqrt hnn]
              exact Finset.single_le_sum (f := fun i => (g.neckForm p (w.form p η) e.1.1 e.1.2 y i) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ (1, m))
            exact hsq.trans (Finset.single_le_sum
              (f := fun j => (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _)))
          | cons d v' =>
            have hnn : 0 ≤ covTensorNormSq J (v'.length + 1) y :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hsq : (J (d :: v') y (1, m)) ^ 2 ≤
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y (v'.length + 1)) ^ 2 := by
              rw [pieceJets, Real.sq_sqrt hnn]
              simpa [List.length_cons] using sq_le_covTensorNormSq J (d :: v') y (1, m)
            exact hsq.trans (Finset.single_le_sum
              (f := fun j => (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by simp at hv; omega)))
        by_cases h0 : ab = (0, 0)
        · subst h0
          simp only [G, ↓reduceIte]
          have h0_le : (g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, m)) ^ 2 ≤
              ∑ j ∈ Finset.range ((g.D.k - 1) + 1),
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2 := by
            rw [congrFun hy0 (1, m)]
            exact hterm_le [] (Nat.zero_le _)
          have hfac : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (g.D.k - 1)) * ((2 ^ (g.D.k - 1) : ℕ) : ℝ) *
              (M ^ (g.D.k - 1)) ^ 2 := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (g.D.k - 1)) := one_le_pow₀ (by norm_num)
            have h2 : (1 : ℝ) ≤ ((2 ^ (g.D.k - 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.one_le_two_pow
            have h3 : (1 : ℝ) ≤ (M ^ (g.D.k - 1)) ^ 2 := by
              exact one_le_pow₀ (one_le_pow₀ hM1)
            calc (1 : ℝ) = 1 * 1 * 1 := by ring
              _ ≤ (2 : ℝ) ^ (2 ^ (g.D.k - 1)) * ((2 ^ (g.D.k - 1) : ℕ) : ℝ) *
                  (M ^ (g.D.k - 1)) ^ 2 := by gcongr
          have hE' : (expWeight g.D.δ y * g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, m)) ^ 2 ≤
              Real.exp (-2 * g.D.δ) * E y := by
            rw [mul_pow, hexp_eq]
            dsimp only [E]
            have hpos := Real.exp_pos (-2 * g.D.δ)
            have hpos2 := Real.exp_pos (2 * g.D.δ * (CylinderRegion.positive 0).distance y)
            nlinarith
          have hCE : Real.exp (-2 * g.D.δ) * E y ≤ C * E y := by
            dsimp only [C]
            have hpos := Real.exp_pos (-2 * g.D.δ)
            have hEnn := hE_nn y
            nlinarith
          exact hE'.trans hCE
        · simp only [G, h0, ↓reduceIte, leibnizJet]
          set w0 := multiWord ab
          set L := (leibnizTerms w0).map (fun q => iterDir q.1 (expWeight g.D.δ) y * J q.2 y (1, m))
          have hL_len : L.length = 2 ^ w0.length := by
            simp [L, leibnizTerms_length]
          have hsq1 := list_sum_sq_le L
          have hmap_bound : ∀ x ∈ L.map (· ^ 2),
              x ≤ (M ^ (g.D.k - 1)) ^ 2 * Real.exp (-2 * g.D.δ) * E y := by
            intro x hx
            simp only [L, List.mem_map] at hx
            rcases hx with ⟨z, ⟨⟨u, v⟩, hmem, rfl⟩, rfl⟩
            have huv := leibnizTerms_mem_length hmem
            rw [iterDir_expWeight, mul_assoc, mul_pow, mul_pow, hexp_eq]
            have hcoeff : (expDerivCoeff g.D.δ u) ^ 2 ≤ (M ^ (g.D.k - 1)) ^ 2 := by
              have hc1 : |expDerivCoeff g.D.δ u| ≤ M ^ (g.D.k - 1) :=
                (abs_expDerivCoeff_le g.D.δ u).trans (pow_le_pow_right₀ hM1 (by omega))
              rw [← sq_abs (expDerivCoeff g.D.δ u)]
              exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
            have hJv := hterm_le v (by omega)
            dsimp only [E]
            have hpos1 := Real.exp_pos (-2 * g.D.δ)
            have hpos2 := Real.exp_pos (2 * g.D.δ * (CylinderRegion.positive 0).distance y)
            have hsum_nn : 0 ≤ ∑ j ∈ Finset.range ((g.D.k - 1) + 1),
                (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            calc (expDerivCoeff g.D.δ u) ^ 2 *
                  (Real.exp (-2 * g.D.δ) * Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y) *
                    (J v y (1, m)) ^ 2)
                ≤ (M ^ (g.D.k - 1)) ^ 2 *
                  (Real.exp (-2 * g.D.δ) * Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y) *
                    ∑ j ∈ Finset.range ((g.D.k - 1) + 1),
                      (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2) := by
                  gcongr
              _ = (M ^ (g.D.k - 1)) ^ 2 * Real.exp (-2 * g.D.δ) *
                  ((∑ j ∈ Finset.range ((g.D.k - 1) + 1),
                      (pieceJets 0 (g.neckForm p (w.form p η) e.1.1 e.1.2) J y j) ^ 2) *
                    Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y)) := by ring
          have hsum_le := list_sum_le_length_mul_of_forall
            (by positivity : 0 ≤ (M ^ (g.D.k - 1)) ^ 2 * Real.exp (-2 * g.D.δ) * E y) hmap_bound
          simp only [List.length_map, hL_len] at hsum_le
          have hpow_le : (2 : ℝ) ^ L.length ≤ (2 : ℝ) ^ (2 ^ (g.D.k - 1)) := by
            rw [hL_len]
            exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hlen)
          have hlen_le : ((2 ^ w0.length : ℕ) : ℝ) ≤ ((2 ^ (g.D.k - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlen
          calc L.sum ^ 2
              ≤ (2 : ℝ) ^ L.length * (L.map (· ^ 2)).sum := hsq1
            _ ≤ (2 : ℝ) ^ (2 ^ (g.D.k - 1)) *
                (((2 ^ w0.length : ℕ) : ℝ) * ((M ^ (g.D.k - 1)) ^ 2 * Real.exp (-2 * g.D.δ) * E y)) := by
                exact mul_le_mul hpow_le hsum_le
                  (List.sum_nonneg fun x hx => by
                    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact sq_nonneg a)
                  (by positivity)
            _ ≤ (2 : ℝ) ^ (2 ^ (g.D.k - 1)) *
                (((2 ^ (g.D.k - 1) : ℕ) : ℝ) * ((M ^ (g.D.k - 1)) ^ 2 * Real.exp (-2 * g.D.δ) * E y)) := by
                gcongr
            _ = C * E y := by dsimp only [C]; ring
      have hint_CE : IntegrableOn (fun y => C * E y) (CylinderRegion.positive 1).period volume :=
        hE_int.const_mul C
      have hlint : ∫⁻ y in (CylinderRegion.positive 1).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          ENNReal.ofReal (∫ y in (CylinderRegion.positive 1).period, C * E y) := by
        calc ∫⁻ y in (CylinderRegion.positive 1).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
            = ∫⁻ y in (CylinderRegion.positive 1).period, ENNReal.ofReal ((G ab y) ^ 2) := by
              refine lintegral_congr fun y => ?_
              have h1 : (‖G ab y‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖G ab y‖ := by
                rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
              rw [h1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                Real.rpow_two, Real.norm_eq_abs, sq_abs]
          _ ≤ ∫⁻ y in (CylinderRegion.positive 1).period, ENNReal.ofReal (C * E y) :=
              lintegral_mono_ae (hbound.mono fun y hy => ENNReal.ofReal_le_ofReal hy)
          _ = ENNReal.ofReal (∫ y in (CylinderRegion.positive 1).period, C * E y) :=
              (ofReal_integral_eq_lintegral_ofReal hint_CE
                (ae_of_all _ fun y => mul_nonneg hC_nn (hE_nn y))).symm
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem
