import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Multipliers.JetBounds

/-!
Proof of `ImplicitAtlas.Full.GW.AtlasFamilyNeck.Multipliers`
(Pardon arXiv:1309.2370v6, Appendix B.4, B.7.3–4).
-/

noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open AN EL Filter Topology Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Multipliers.Basic

set_option maxHeartbeats 1600000

private theorem neckDistance_seam (a : ℂ) (y : PlaneCoord) :
    (PieceKind.bubbleNeck (length a)).region.distance (seam a y) =
      (PieceKind.bubbleNeck (length a)).region.distance y := by
  have h1 : (seam a y) 1 = 6 * length a - y 1 := by simp [seam, plane]
  simp only [PieceKind.region, CylinderRegion.distance, h1, sub_zero]
  rw [show 6 * length a - (6 * length a - y 1) = y 1 by ring, min_comm]

private theorem integrableOn_list_sum_local {α : Type*} {s : Set PlaneCoord}
    (L : List α) (g : α → PlaneCoord → ℝ)
    (hg : ∀ x ∈ L, IntegrableOn (g x) s volume) :
    IntegrableOn (fun y => (L.map (fun x => g x y)).sum) s volume ∧
    (∫ y in s, (L.map (fun x => g x y)).sum) = (L.map (fun x => ∫ y in s, g x y)).sum := by
  induction L with
  | nil => simp [integrableOn_zero]
  | cons x xs ih =>
    have hx := hg x (List.mem_cons_self _ _)
    obtain ⟨hxs_int, hxs_eq⟩ := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
    refine ⟨hx.add hxs_int, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add hx hxs_int, hxs_eq]

private theorem list_sum_ae_eq {α : Type*} {μ : Measure PlaneCoord}
    (L : List α) (g₁ g₂ : α → PlaneCoord → ℝ)
    (h : ∀ x ∈ L, ∀ᵐ y ∂μ, g₁ x y = g₂ x y) :
    ∀ᵐ y ∂μ, (L.map (fun x => g₁ x y)).sum = (L.map (fun x => g₂ x y)).sum := by
  induction L with
  | nil => exact Filter.Eventually.of_forall fun _ => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self _ _)
    have hxs := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    filter_upwards [hx, hxs] with y hy hys
    simp only [List.map_cons, List.sum_cons, hy, hys]

private theorem finset_sum_ae_eq {α : Type*} {μ : Measure PlaneCoord}
    (s : Finset α) (g₁ g₂ : α → PlaneCoord → ℝ)
    (h : ∀ x ∈ s, ∀ᵐ y ∂μ, g₁ x y = g₂ x y) :
    ∀ᵐ y ∂μ, (∑ x ∈ s, g₁ x y) = ∑ x ∈ s, g₂ x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ => rfl
  | @insert x xs hnot ih =>
    have hx := h x (Finset.mem_insert_self _ _)
    have hxs := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    filter_upwards [hx, hxs] with y hy hys
    simp only [Finset.sum_insert hnot, hy, hys]

/-- Pointwise and integral weighted estimate for one side `(M_b, K_b, f_b)` at a single word `w`. -/
private theorem side_word_bound {I : Context} {k k' : ℕ} (hk1 : 1 ≤ k) (hk' : k' ≤ k)
    {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    {a : ℂ} (ha : a ≠ 0) (hS : 1 < length a)
    {Mb Kb : PlaneCoord → Mat I}
    (hMb_sm : ContDiffOn ℝ ∞ Mb (interior a))
    (hKb_sm : ContDiffOn ℝ ∞ Kb (interior a))
    (hB : ∀ y ∈ interior a, ∀ l : ℕ, l ≤ k' →
      (y 1 < length a - 1 → iteratedFDeriv ℝ l Mb y = 0) ∧
      ‖iteratedFDeriv ℝ l Mb y‖ ≤ C * Real.exp (-y 1) ∧
      (y 1 ∉ Icc (4 * length a - 1) (4 * length a) → iteratedFDeriv ℝ l Kb y = 0) ∧
      ‖iteratedFDeriv ℝ l Kb y‖ ≤ C)
    {fb : PlaneCoord → I.R} {v : I.R} {Gb : List (Fin 2) → PlaneCoord → I.R} {sb : ℝ}
    (hper : IsPeriodicIn PieceKind.bubbleEnd.region fb)
    (hGb : HasCovJet PieceKind.bubbleEnd.region.strip 0 k fb Gb)
    (hWb : HasWeightedNormSq (volume.restrict PieceKind.bubbleEnd.region.period) k δ
      PieceKind.bubbleEnd.region.distance (frameNormSq v) (pieceJets v fb Gb) sb)
    (w : List (Fin 2)) (hw : w.length ≤ k') :
    let S := length a
    let U := (PieceKind.bubbleNeck S).region.strip
    let P_neck := (PieceKind.bubbleNeck S).region.period
    let dR : ℝ := (Fintype.card (Row I) : ℝ)
    let dV : ℝ := (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ)
    let γ : ℝ := min (2 * (1 - δ)) (4 * δ)
    let K_word : ℝ := 6 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 +
      3 * dR * dV * C ^ 2 / (2 * (1 - δ))
    let Tb : PlaneCoord → Values I := fun z =>
      rectMatrixJet (fun y r c => matEntry Mb r c y) (shiftedJet v Gb) w z +
      rectMatrixJet (fun y r c => matEntry Mb r c y) (fun u => if u = [] then fun _ => v else 0) w z +
      rectMatrixJet (fun y r c => matEntry Kb r c y) (shiftedJet v Gb) w z
    ∃ dom : PlaneCoord → ℝ,
      (∀ z ∈ U, frameNormSq (Tb z) * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤ dom z) ∧
      IntegrableOn dom P_neck volume ∧
      (∀ᵐ z ∂(volume.restrict U), dom (z + planeDir 0) = dom z) ∧
      (∫ z in P_neck, dom z) ≤ K_word * Real.exp (-γ * (S - 1)) * sb := by
  intro S U P_neck dR dV γ K_word Tb
  have hS0 : 0 < S := by linarith
  have hU_open : IsOpen U := (PieceKind.bubbleNeck S).region.isOpen_strip
  have hU_eq : AtlasFamilyNeck.interior a = U := by
    ext y; simp only [AtlasFamilyNeck.interior, U, PieceKind.region, CylinderRegion.strip, S,
      Set.mem_setOf_eq, ha, false_or]
  have hMb_U : ContDiffOn ℝ ∞ Mb U := hU_eq ▸ hMb_sm
  have hKb_U : ContDiffOn ℝ ∞ Kb U := hU_eq ▸ hKb_sm
  obtain ⟨hsb_nn, hfv_le, hshift⟩ := bubbleEnd_shiftedJet_weighted_bound hk1 hS0 hper hGb hWb
  have hα : 0 < 2 * (1 - δ) := by linarith
  obtain ⟨htail_int, htail_le⟩ := integral_tailExp_le hS hα
  let coeff_u : ℝ := 3 * dR * dV * (2 ^ k' : ℝ) * C ^ 2 *
    (Real.exp (-2 * (S - 1)) + Real.exp (-4 * δ * (S - 1)))
  let coeff_v : ℝ := 3 * dR * dV * C ^ 2 * frameNormSq v
  let sum_u : PlaneCoord → ℝ := fun z =>
    ∑ c : Fin (Module.finrank ℝ I.V),
      ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum
  let dom : PlaneCoord → ℝ := fun z =>
    coeff_u * sum_u z + coeff_v * tailExp S (2 * (1 - δ)) z
  have hw_len : ((wordSplits w).length : ℝ) ≤ (2 ^ k' : ℝ) := by
    rw [wordSplits_length w]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hw
  have hcoeff_u_nn : 0 ≤ coeff_u := by positivity
  have hcoeff_v_nn : 0 ≤ coeff_v := by
    have := frameNormSq_nonneg v; positivity
  -- Pointwise domination on `U`
  have hpw : ∀ z ∈ U,
      frameNormSq (Tb z) * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤ dom z := by
    intro z hzU
    have hz_int : z ∈ interior a := hU_eq.symm ▸ hzU
    have hd_le_s : (PieceKind.bubbleNeck S).region.distance z ≤ z 1 := by
      simp only [PieceKind.region, CylinderRegion.distance, sub_zero]
      exact min_le_left _ _
    have hexp_d_le : Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
        Real.exp (2 * δ * z 1) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcomp : ∀ row : Row I,
        (Tb z row) ^ 2 * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
        3 * dV * (2 ^ k' : ℝ) * C ^ 2 *
          (Real.exp (-2 * (S - 1)) + Real.exp (-4 * δ * (S - 1))) * sum_u z +
        3 * dV * C ^ 2 * frameNormSq v * tailExp S (2 * (1 - δ)) z := by
      intro row
      set t1 := rectMatrixJet (fun y r c => matEntry Mb r c y) (shiftedJet v Gb) w z row
      set t2 := rectMatrixJet (fun y r c => matEntry Mb r c y)
        (fun u => if u = [] then fun _ => v else 0) w z row
      set t3 := rectMatrixJet (fun y r c => matEntry Kb r c y) (shiftedJet v Gb) w z row
      have h3 : (Tb z row) ^ 2 ≤ 3 * t1 ^ 2 + 3 * t2 ^ 2 + 3 * t3 ^ 2 := by
        change (t1 + t2 + t3) ^ 2 ≤ _
        nlinarith [sq_nonneg (t1 - t2), sq_nonneg (t2 - t3), sq_nonneg (t3 - t1)]
      -- Bound for `t1`
      have ht1 : t1 ^ 2 * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
          dV * (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-2 * (S - 1)) * sum_u z := by
        by_cases hlt : z 1 < S - 1
        · have ht1_zero : t1 = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
                (∀ p ∈ L, p.1.length ≤ k') →
                (L.map (fun p => dirDerivWord p.1 (matEntry Mb row c) z * shiftedJet v Gb p.2 z c)).sum = 0 := by
              intro L hL
              induction L with
              | nil => rfl
              | cons q qs ih =>
                have hq := hL q (List.mem_cons_self _ _)
                have h0 : iteratedFDeriv ℝ q.1.length Mb z = 0 := (hB z hz_int q.1.length hq).1 hlt
                have hdd := dirDerivWord_matEntry_eq_zero hU_open hMb_U row c q.1 hzU h0
                simp [hdd, ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))]
            exact haux (wordSplits w) (fun p hp => by have := wordSplits_length_sum w p hp; omega)
          rw [ht1_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ =>
            List.sum_nonneg fun x hx => by
              rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
              exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        · push_neg at hlt
          have h1 := sum_sq_le_card_mul_sum_sq Finset.univ (fun c : Fin (Module.finrank ℝ I.V) =>
            ((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Mb row c) z * shiftedJet v Gb p.2 z c)).sum)
          have h2 : ∀ c : Fin (Module.finrank ℝ I.V),
              (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Mb row c) z *
                shiftedJet v Gb p.2 z c)).sum) ^ 2 *
                Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
              (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-2 * (S - 1)) *
                ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by
            intro c
            have hls := list_sum_sq_le (wordSplits w)
              (fun p => dirDerivWord p.1 (matEntry Mb row c) z * shiftedJet v Gb p.2 z c)
            have hsum_le : ((wordSplits w).map (fun p =>
                (dirDerivWord p.1 (matEntry Mb row c) z * shiftedJet v Gb p.2 z c) ^ 2)).sum *
                Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
                C ^ 2 * Real.exp (-2 * (S - 1)) *
                  ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by
              have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
                  (∀ p ∈ L, p.1.length ≤ k') →
                  (L.map (fun p => (dirDerivWord p.1 (matEntry Mb row c) z * shiftedJet v Gb p.2 z c) ^ 2)).sum *
                    Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
                  C ^ 2 * Real.exp (-2 * (S - 1)) *
                    (L.map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by
                intro L hL
                induction L with
                | nil => simp
                | cons q qs ih =>
                  simp only [List.map_cons, List.sum_cons, add_mul, mul_add]
                  have hq := hL q (List.mem_cons_self _ _)
                  have hdd := (abs_dirDerivWord_matEntry_le hU_open hMb_U row c q.1 hzU).trans
                    (hB z hz_int q.1.length hq).2.1
                  have hdd_le : |dirDerivWord q.1 (matEntry Mb row c) z| ≤ C * Real.exp (-(S - 1)) :=
                    hdd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le)
                  have hdd_sq : (dirDerivWord q.1 (matEntry Mb row c) z) ^ 2 ≤ C ^ 2 * Real.exp (-2 * (S - 1)) := by
                    have hsq : (dirDerivWord q.1 (matEntry Mb row c) z) ^ 2 ≤ (C * Real.exp (-(S - 1))) ^ 2 :=
                      sq_le_sq.mpr (by
                        rw [abs_of_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)]
                        exact hdd_le)
                    have hexp2 : (Real.exp (-(S - 1))) ^ 2 = Real.exp (-2 * (S - 1)) := by
                      rw [sq, ← Real.exp_add]; congr 1; ring
                    rw [mul_pow, hexp2] at hsq
                    exact hsq
                  have hterm : (dirDerivWord q.1 (matEntry Mb row c) z * shiftedJet v Gb q.2 z c) ^ 2 *
                      Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
                      C ^ 2 * Real.exp (-2 * (S - 1)) *
                        ((shiftedJet v Gb q.2 z c) ^ 2 * Real.exp (2 * δ * z 1)) := by
                    rw [mul_pow, mul_assoc]
                    have h1m : (shiftedJet v Gb q.2 z c) ^ 2 *
                        Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
                        (shiftedJet v Gb q.2 z c) ^ 2 * Real.exp (2 * δ * z 1) :=
                      mul_le_mul_of_nonneg_left hexp_d_le (sq_nonneg _)
                    exact mul_le_mul hdd_sq h1m (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (by positivity)
                  have htail := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
                  linarith
              exact haux (wordSplits w) (fun p hp => by have := wordSplits_length_sum w p hp; omega)
            have hnonneg_sum : 0 ≤ C ^ 2 * Real.exp (-2 * (S - 1)) *
                ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum :=
              mul_nonneg (by positivity) (List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
                exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            calc (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Mb row c) z *
                    shiftedJet v Gb p.2 z c)).sum) ^ 2 *
                    Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
                ≤ ((wordSplits w).length : ℝ) *
                    (((wordSplits w).map (fun p => (dirDerivWord p.1 (matEntry Mb row c) z *
                      shiftedJet v Gb p.2 z c) ^ 2)).sum *
                      Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)) := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right hls (Real.exp_pos _).le
              _ ≤ ((wordSplits w).length : ℝ) * (C ^ 2 * Real.exp (-2 * (S - 1)) *
                    ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum) :=
                  mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
              _ ≤ (2 ^ k' : ℝ) * (C ^ 2 * Real.exp (-2 * (S - 1)) *
                    ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum) :=
                  mul_le_mul_of_nonneg_right hw_len hnonneg_sum
              _ = (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-2 * (S - 1)) *
                    ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by ring
          have hsum_c := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h2 c
          rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_c
          calc t1 ^ 2 * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
              ≤ (dV * ∑ c : Fin (Module.finrank ℝ I.V),
                  (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Mb row c) z *
                    shiftedJet v Gb p.2 z c)).sum) ^ 2) *
                  Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) := by
                exact mul_le_mul_of_nonneg_right (by simpa [t1, rectMatrixJet, dV] using h1) (Real.exp_pos _).le
            _ = dV * ((∑ c : Fin (Module.finrank ℝ I.V),
                  (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Mb row c) z *
                    shiftedJet v Gb p.2 z c)).sum) ^ 2) *
                  Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)) := by ring
            _ ≤ dV * ((2 ^ k' : ℝ) * C ^ 2 * Real.exp (-2 * (S - 1)) * sum_u z) :=
                mul_le_mul_of_nonneg_left hsum_c (Nat.cast_nonneg _)
            _ = dV * (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-2 * (S - 1)) * sum_u z := by ring
      -- Bound for `t2`
      have ht2 : t2 ^ 2 * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
          dV * C ^ 2 * frameNormSq v * tailExp S (2 * (1 - δ)) z := by
        have ht2_eq : t2 = ∑ c : Fin (Module.finrank ℝ I.V), dirDerivWord w (matEntry Mb row c) z * v c :=
          rectMatrixJet_constJet (fun y r c => matEntry Mb r c y) v w z row
        rw [ht2_eq]
        by_cases hlt : z 1 < S - 1
        · have h0 : iteratedFDeriv ℝ w.length Mb z = 0 := (hB z hz_int w.length hw).1 hlt
          have hsum0 : (∑ c : Fin (Module.finrank ℝ I.V), dirDerivWord w (matEntry Mb row c) z * v c) = 0 :=
            Finset.sum_eq_zero fun c _ => by
              rw [dirDerivWord_matEntry_eq_zero hU_open hMb_U row c w hzU h0, zero_mul]
          rw [hsum0]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          exact mul_nonneg (mul_nonneg (by positivity) (frameNormSq_nonneg v)) (tailExp_nonneg _ _ _)
        · push_neg at hlt
          have h1 := sum_sq_le_card_mul_sum_sq Finset.univ
            (fun c : Fin (Module.finrank ℝ I.V) => dirDerivWord w (matEntry Mb row c) z * v c)
          have h2 : ∑ c : Fin (Module.finrank ℝ I.V), (dirDerivWord w (matEntry Mb row c) z * v c) ^ 2 ≤
              C ^ 2 * Real.exp (-2 * z 1) * frameNormSq v := by
            rw [frameNormSq, Finset.mul_sum]
            refine Finset.sum_le_sum fun c _ => ?_
            have hdd := (abs_dirDerivWord_matEntry_le hU_open hMb_U row c w hzU).trans
              (hB z hz_int w.length hw).2.1
            have hdd_sq : (dirDerivWord w (matEntry Mb row c) z) ^ 2 ≤ C ^ 2 * Real.exp (-2 * z 1) := by
              have hsq : (dirDerivWord w (matEntry Mb row c) z) ^ 2 ≤ (C * Real.exp (-z 1)) ^ 2 :=
                sq_le_sq.mpr (by
                  rw [abs_of_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)]
                  exact hdd)
              have hexp2 : (Real.exp (-z 1)) ^ 2 = Real.exp (-2 * z 1) := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              simpa [mul_pow, hexp2] using hsq
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right hdd_sq (sq_nonneg _)
          have hexp_comb : Real.exp (-2 * z 1) * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
              tailExp S (2 * (1 - δ)) z := by
            rw [tailExp, if_pos hlt]
            calc Real.exp (-2 * z 1) * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
                ≤ Real.exp (-2 * z 1) * Real.exp (2 * δ * z 1) :=
                  mul_le_mul_of_nonneg_left hexp_d_le (Real.exp_pos _).le
              _ = Real.exp (-(2 * (1 - δ)) * z 1) := by rw [← Real.exp_add]; congr 1; ring
          calc (∑ c : Fin (Module.finrank ℝ I.V), dirDerivWord w (matEntry Mb row c) z * v c) ^ 2 *
                  Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
              ≤ (dV * (C ^ 2 * Real.exp (-2 * z 1) * frameNormSq v)) *
                  Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have h1' : (∑ c : Fin (Module.finrank ℝ I.V), dirDerivWord w (matEntry Mb row c) z * v c) ^ 2 ≤
                    dV * ∑ c : Fin (Module.finrank ℝ I.V), (dirDerivWord w (matEntry Mb row c) z * v c) ^ 2 := by
                  simpa [dV] using h1
                exact h1'.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
            _ = dV * C ^ 2 * frameNormSq v *
                  (Real.exp (-2 * z 1) * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)) := by ring
            _ ≤ dV * C ^ 2 * frameNormSq v * tailExp S (2 * (1 - δ)) z :=
                mul_le_mul_of_nonneg_left hexp_comb (mul_nonneg (by positivity) (frameNormSq_nonneg v))
      -- Bound for `t3`
      have ht3 : t3 ^ 2 * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
          dV * (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-4 * δ * (S - 1)) * sum_u z := by
        by_cases hmem : z 1 ∈ Icc (4 * S - 1) (4 * S)
        · have hd_diff : (PieceKind.bubbleNeck S).region.distance z - z 1 ≤ -2 * (S - 1) := by
            have hd_r : (PieceKind.bubbleNeck S).region.distance z ≤ 6 * S - z 1 := by
              simp only [PieceKind.region, CylinderRegion.distance, sub_zero]
              exact min_le_right _ _
            linarith [hmem.1]
          have hexp_ratio : Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
              Real.exp (-4 * δ * (S - 1)) * Real.exp (2 * δ * z 1) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith)
          have h1 := sum_sq_le_card_mul_sum_sq Finset.univ (fun c : Fin (Module.finrank ℝ I.V) =>
            ((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Kb row c) z * shiftedJet v Gb p.2 z c)).sum)
          have h2 : ∀ c : Fin (Module.finrank ℝ I.V),
              (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Kb row c) z *
                shiftedJet v Gb p.2 z c)).sum) ^ 2 *
                Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
              (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by
            intro c
            have hls := list_sum_sq_le (wordSplits w)
              (fun p => dirDerivWord p.1 (matEntry Kb row c) z * shiftedJet v Gb p.2 z c)
            have hsum_le : ((wordSplits w).map (fun p =>
                (dirDerivWord p.1 (matEntry Kb row c) z * shiftedJet v Gb p.2 z c) ^ 2)).sum *
                Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
                C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                  ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by
              have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
                  (∀ p ∈ L, p.1.length ≤ k') →
                  (L.map (fun p => (dirDerivWord p.1 (matEntry Kb row c) z * shiftedJet v Gb p.2 z c) ^ 2)).sum *
                    Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
                  C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                    (L.map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by
                intro L hL
                induction L with
                | nil => simp
                | cons q qs ih =>
                  simp only [List.map_cons, List.sum_cons, add_mul, mul_add]
                  have hq := hL q (List.mem_cons_self _ _)
                  have hdd := (abs_dirDerivWord_matEntry_le hU_open hKb_U row c q.1 hzU).trans
                    (hB z hz_int q.1.length hq).2.2.2
                  have hdd_sq : (dirDerivWord q.1 (matEntry Kb row c) z) ^ 2 ≤ C ^ 2 := by
                    simpa [abs_of_nonneg hC.le] using sq_le_sq.mpr (by rw [abs_of_nonneg hC.le]; exact hdd)
                  have hterm : (dirDerivWord q.1 (matEntry Kb row c) z * shiftedJet v Gb q.2 z c) ^ 2 *
                      Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤
                      C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                        ((shiftedJet v Gb q.2 z c) ^ 2 * Real.exp (2 * δ * z 1)) := by
                    calc (dirDerivWord q.1 (matEntry Kb row c) z * shiftedJet v Gb q.2 z c) ^ 2 *
                            Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
                        ≤ C ^ 2 * (shiftedJet v Gb q.2 z c) ^ 2 *
                            (Real.exp (-4 * δ * (S - 1)) * Real.exp (2 * δ * z 1)) := by
                          rw [mul_pow]
                          exact mul_le_mul (mul_le_mul_of_nonneg_right hdd_sq (sq_nonneg _)) hexp_ratio
                            (Real.exp_pos _).le (by positivity)
                      _ = C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                            ((shiftedJet v Gb q.2 z c) ^ 2 * Real.exp (2 * δ * z 1)) := by ring
                  have htail := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
                  linarith
              exact haux (wordSplits w) (fun p hp => by have := wordSplits_length_sum w p hp; omega)
            have hnonneg_sum : 0 ≤ C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum :=
              mul_nonneg (by positivity) (List.sum_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
                exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
            calc (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Kb row c) z *
                    shiftedJet v Gb p.2 z c)).sum) ^ 2 *
                    Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
                ≤ ((wordSplits w).length : ℝ) *
                    (((wordSplits w).map (fun p => (dirDerivWord p.1 (matEntry Kb row c) z *
                      shiftedJet v Gb p.2 z c) ^ 2)).sum *
                      Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)) := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right hls (Real.exp_pos _).le
              _ ≤ ((wordSplits w).length : ℝ) * (C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                    ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum) :=
                  mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
              _ ≤ (2 ^ k' : ℝ) * (C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                    ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum) :=
                  mul_le_mul_of_nonneg_right hw_len hnonneg_sum
              _ = (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-4 * δ * (S - 1)) *
                    ((wordSplits w).map (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum := by ring
          have hsum_c := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h2 c
          rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_c
          calc t3 ^ 2 * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
              ≤ (dV * ∑ c : Fin (Module.finrank ℝ I.V),
                  (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Kb row c) z *
                    shiftedJet v Gb p.2 z c)).sum) ^ 2) *
                  Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) := by
                exact mul_le_mul_of_nonneg_right (by simpa [t3, rectMatrixJet, dV] using h1) (Real.exp_pos _).le
            _ = dV * ((∑ c : Fin (Module.finrank ℝ I.V),
                  (((wordSplits w).map (fun p => dirDerivWord p.1 (matEntry Kb row c) z *
                    shiftedJet v Gb p.2 z c)).sum) ^ 2) *
                  Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)) := by ring
            _ ≤ dV * ((2 ^ k' : ℝ) * C ^ 2 * Real.exp (-4 * δ * (S - 1)) * sum_u z) :=
                mul_le_mul_of_nonneg_left hsum_c (Nat.cast_nonneg _)
            _ = dV * (2 ^ k' : ℝ) * C ^ 2 * Real.exp (-4 * δ * (S - 1)) * sum_u z := by ring
        · have ht3_zero : t3 = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
                (∀ p ∈ L, p.1.length ≤ k') →
                (L.map (fun p => dirDerivWord p.1 (matEntry Kb row c) z * shiftedJet v Gb p.2 z c)).sum = 0 := by
              intro L hL
              induction L with
              | nil => rfl
              | cons q qs ih =>
                have hq := hL q (List.mem_cons_self _ _)
                have h0 : iteratedFDeriv ℝ q.1.length Kb z = 0 := (hB z hz_int q.1.length hq).2.2.1 hmem
                have hdd := dirDerivWord_matEntry_eq_zero hU_open hKb_U row c q.1 hzU h0
                simp [hdd, ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))]
            exact haux (wordSplits w) (fun p hp => by have := wordSplits_length_sum w p hp; omega)
          rw [ht3_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ =>
            List.sum_nonneg fun x hx => by
              rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
              exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      have h3e := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2 * δ * (PieceKind.bubbleNeck S).region.distance z)).le
      linarith
    rw [frameNormSq, Finset.sum_mul]
    calc ∑ row : Row I, (Tb z row) ^ 2 * Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z)
        ≤ ∑ _row : Row I,
            (3 * dV * (2 ^ k' : ℝ) * C ^ 2 *
              (Real.exp (-2 * (S - 1)) + Real.exp (-4 * δ * (S - 1))) * sum_u z +
            3 * dV * C ^ 2 * frameNormSq v * tailExp S (2 * (1 - δ)) z) :=
          Finset.sum_le_sum fun row _ => hcomp row
      _ = dom z := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dom, coeff_u, coeff_v, dR]
          ring
  -- Integrability and integral bound of `dom` on `P_neck`
  have hsum_u_int : IntegrableOn sum_u P_neck volume ∧
      (∫ z in P_neck, sum_u z) ≤ dV * (2 ^ k' : ℝ) * sb := by
    have hcol : ∀ c : Fin (Module.finrank ℝ I.V),
        IntegrableOn (fun z => ((wordSplits w).map
          (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum) P_neck volume ∧
        (∫ z in P_neck, ((wordSplits w).map
          (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum) ≤
          (2 ^ k' : ℝ) * sb := by
      intro c
      have hmem_int : ∀ p ∈ wordSplits w,
          IntegrableOn (fun z => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1)) P_neck volume :=
        fun p hp => (hshift p.2 (by have := wordSplits_length_sum w p hp; omega) c).1
      obtain ⟨hint_l, heq_l⟩ := integrableOn_list_sum_local (s := P_neck) (wordSplits w)
        (fun p z => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1)) hmem_int
      refine ⟨hint_l, ?_⟩
      rw [heq_l]
      have hle_len : ((wordSplits w).map (fun p =>
          ∫ z in P_neck, (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum ≤
          ((wordSplits w).length : ℝ) * sb := by
        have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
            (∀ p ∈ L, (∫ z in P_neck, (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1)) ≤ sb) →
            (L.map (fun p => ∫ z in P_neck, (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum ≤
              (L.length : ℝ) * sb := by
          intro L hL
          induction L with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have hq := hL q (List.mem_cons_self _ _)
            have hqs := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
            linarith
        exact haux (wordSplits w) fun p hp =>
          (hshift p.2 (by have := wordSplits_length_sum w p hp; omega) c).2.1
      exact hle_len.trans (mul_le_mul_of_nonneg_right hw_len hsb_nn)
    refine ⟨integrable_finset_sum _ fun c _ => (hcol c).1, ?_⟩
    rw [integral_finset_sum _ fun c _ => (hcol c).1]
    calc ∑ c : Fin (Module.finrank ℝ I.V),
            ∫ z in P_neck, ((wordSplits w).map
              (fun p => (shiftedJet v Gb p.2 z c) ^ 2 * Real.exp (2 * δ * z 1))).sum
        ≤ ∑ _c : Fin (Module.finrank ℝ I.V), (2 ^ k' : ℝ) * sb :=
          Finset.sum_le_sum fun c _ => (hcol c).2
      _ = dV * (2 ^ k' : ℝ) * sb := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dV]; ring
  have hdom_int : IntegrableOn dom P_neck volume :=
    (hsum_u_int.1.const_mul coeff_u).add (htail_int.const_mul coeff_v)
  -- Periodicity of `dom` a.e. on `U`
  have hdom_per : ∀ᵐ z ∂(volume.restrict U), dom (z + planeDir 0) = dom z := by
    have hsum_per : ∀ᵐ z ∂(volume.restrict U), sum_u (z + planeDir 0) = sum_u z := by
      refine finset_sum_ae_eq Finset.univ _ _ fun c _ => ?_
      refine list_sum_ae_eq (wordSplits w) _ _ fun p hp => ?_
      exact (hshift p.2 (by have := wordSplits_length_sum w p hp; omega) c).2.2
    filter_upwards [hsum_per] with z hz
    simp only [dom, hz, tailExp_periodic]
  -- Integral bound
  have hdom_le : (∫ z in P_neck, dom z) ≤ K_word * Real.exp (-γ * (S - 1)) * sb := by
    rw [integral_add (hsum_u_int.1.const_mul coeff_u) (htail_int.const_mul coeff_v),
      integral_mul_left, integral_mul_left]
    have hγ1 : γ ≤ 2 * (1 - δ) := min_le_left _ _
    have hγ2 : γ ≤ 4 * δ := min_le_right _ _
    have hγ3 : γ ≤ 2 := by linarith
    have hexp1 : Real.exp (-2 * (S - 1)) ≤ Real.exp (-γ * (S - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp2 : Real.exp (-4 * δ * (S - 1)) ≤ Real.exp (-γ * (S - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp3 : Real.exp (-(2 * (1 - δ)) * (S - 1)) ≤ Real.exp (-γ * (S - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpart1 : coeff_u * (∫ z in P_neck, sum_u z) ≤
        6 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 * Real.exp (-γ * (S - 1)) * sb := by
      have h1 := mul_le_mul_of_nonneg_left hsum_u_int.2 hcoeff_u_nn
      have h2 : coeff_u * (dV * (2 ^ k' : ℝ) * sb) =
          3 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 *
            (Real.exp (-2 * (S - 1)) + Real.exp (-4 * δ * (S - 1))) * sb := by
        simp only [coeff_u]; ring
      have h3 : Real.exp (-2 * (S - 1)) + Real.exp (-4 * δ * (S - 1)) ≤ 2 * Real.exp (-γ * (S - 1)) := by
        linarith
      have h4 : 3 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 *
          (Real.exp (-2 * (S - 1)) + Real.exp (-4 * δ * (S - 1))) * sb ≤
          3 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 * (2 * Real.exp (-γ * (S - 1))) * sb := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hsb_nn
      linarith
    have hpart2 : coeff_v * (∫ z in P_neck, tailExp S (2 * (1 - δ)) z) ≤
        3 * dR * dV * C ^ 2 / (2 * (1 - δ)) * Real.exp (-γ * (S - 1)) * sb := by
      have h1 := mul_le_mul_of_nonneg_left htail_le hcoeff_v_nn
      have h2 : coeff_v * (Real.exp (-(2 * (1 - δ)) * (S - 1)) / (2 * (1 - δ))) ≤
          3 * dR * dV * C ^ 2 / (2 * (1 - δ)) * Real.exp (-γ * (S - 1)) * sb := by
        have hfac : 0 ≤ 3 * dR * dV * C ^ 2 / (2 * (1 - δ)) := by positivity
        calc coeff_v * (Real.exp (-(2 * (1 - δ)) * (S - 1)) / (2 * (1 - δ)))
            = (3 * dR * dV * C ^ 2 / (2 * (1 - δ))) *
                (frameNormSq v * Real.exp (-(2 * (1 - δ)) * (S - 1))) := by
              simp only [coeff_v]; ring
          _ ≤ (3 * dR * dV * C ^ 2 / (2 * (1 - δ))) * (sb * Real.exp (-γ * (S - 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ hfac
              exact mul_le_mul hfv_le hexp3 (Real.exp_pos _).le hsb_nn
          _ = 3 * dR * dV * C ^ 2 / (2 * (1 - δ)) * Real.exp (-γ * (S - 1)) * sb := by ring
      exact h1.trans h2
    calc coeff_u * (∫ z in P_neck, sum_u z) + coeff_v * (∫ z in P_neck, tailExp S (2 * (1 - δ)) z)
        ≤ 6 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 * Real.exp (-γ * (S - 1)) * sb +
          3 * dR * dV * C ^ 2 / (2 * (1 - δ)) * Real.exp (-γ * (S - 1)) * sb := add_le_add hpart1 hpart2
      _ = K_word * Real.exp (-γ * (S - 1)) * sb := by simp only [K_word]; ring
  exact ⟨dom, hpw, hdom_int, hdom_per, hdom_le⟩

/-- Combined estimate on one bubble neck of length `S > 1`. -/
private theorem neck_multiplier_bound {I : Context} {k : ℕ} (hk : 6 ≤ k)
    {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    {a : ℂ} (ha : a ≠ 0) (hS : 1 < length a)
    {M K : Bool → PlaneCoord → Mat I} (hB : Bounds I (k - 1) C a M K)
    {f : Bool → PlaneCoord → I.R} {v : I.R} {h : Bool → PlaneCoord → Values I} {r t : ℝ}
    (hf : CylSq true k δ 0 f v r)
    (hh : CylSq false (k - 1) δ a h 0 t)
    (hexp : ∀ y ∈ interior a, h true y = expansion a M K f v y) :
    let k' := k - 1
    let dR : ℝ := (Fintype.card (Row I) : ℝ)
    let dV : ℝ := (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ)
    let γ : ℝ := min (2 * (1 - δ)) (4 * δ)
    let K_word : ℝ := 6 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 +
      3 * dR * dV * C ^ 2 / (2 * (1 - δ))
    t ≤ (2 * ((k' + 1 : ℕ) : ℝ) * (2 ^ k' : ℝ) * K_word) * Real.exp (-γ * (length a - 1)) * r := by
  intro k' dR dV γ K_word
  set S := length a
  set U := (PieceKind.bubbleNeck S).region.strip
  set P_neck := (PieceKind.bubbleNeck S).region.period
  have hS0 : 0 < S := by linarith
  have hk1 : 1 ≤ k := by omega
  have hk'_le : k' ≤ k := Nat.sub_le k 1
  have hU_open : IsOpen U := (PieceKind.bubbleNeck S).region.isOpen_strip
  have hU_eq : AtlasFamilyNeck.interior a = U := by
    ext y; simp only [AtlasFamilyNeck.interior, U, PieceKind.region, CylinderRegion.strip, S,
      Set.mem_setOf_eq, ha, false_or]
  have hU_sub_end : U ⊆ PieceKind.bubbleEnd.region.strip := fun y hy => hy.1
  -- Unpack `hf : CylSq true k δ 0 f v r`
  simp only [CylSq, ↓reduceIte] at hf
  rcases hf with ⟨sT, sF, ⟨_, hperT, _, GT, hGT, hWT⟩, ⟨_, hperF, _, GF, hGF, hWF⟩, rfl⟩
  -- Unpack `hh : CylSq false k' δ a h 0 t`
  simp only [CylSq, ha, ↓reduceIte] at hh
  rcases hh with ⟨c_h, _, _, hc0, Gh, hGh, hfin_h, ht_eq⟩
  subst hc0
  -- Build the explicit jet `H` of `expansion a M K f v` on `U`
  have hM_entry : ∀ b r col, ContDiffOn ℝ ∞ (matEntry (M b) r col) U := fun b r col =>
    contDiffOn_matEntry (hU_eq ▸ (hB b).1) r col
  have hK_entry : ∀ b r col, ContDiffOn ℝ ∞ (matEntry (K b) r col) U := fun b r col =>
    contDiffOn_matEntry (hU_eq ▸ (hB b).2.1) r col
  let term_side : Bool → PlaneCoord → Values I := fun b z =>
    M b z (f b z) + K b z (f b z - v)
  let T_jet : Bool → List (Fin 2) → PlaneCoord → Values I := fun b w z =>
    let G := if b then GT else GF
    rectMatrixJet (fun y r c => matEntry (M b) r c y) (shiftedJet v G) w z +
    rectMatrixJet (fun y r c => matEntry (M b) r c y) (fun u => if u = [] then fun _ => v else 0) w z +
    rectMatrixJet (fun y r c => matEntry (K b) r c y) (shiftedJet v G) w z
  have hT_jet : ∀ b : Bool, HasCovJet U 0 k' (term_side b) (T_jet b) := by
    intro b
    have hGb_U : HasCovJet U 0 k' (f b) (if b then GT else GF) := by
      cases b
      · exact hasCovJet_of_le hk'_le (hasCovJet_mono hU_sub_end hU_open.measurableSet hGF)
      · exact hasCovJet_of_le hk'_le (hasCovJet_mono hU_sub_end hU_open.measurableSet hGT)
    have hshift_b := hasCovJet_shifted hU_open v hGb_U
    have hJ1 := hasCovJet_rectMatrix_smooth hU_open (hM_entry b) hshift_b
    have hJ2 := hasCovJet_rectMatrix_smooth hU_open (hM_entry b) (hasCovJet_const hU_open (k := k') v)
    have hJ3 := hasCovJet_rectMatrix_smooth hU_open (hK_entry b) hshift_b
    have hadd := hasCovJet_add hU_open (hasCovJet_add hU_open hJ1 hJ2) hJ3
    have hfun_eq : (fun x =>
        ((fun r => ∑ c : Fin (Module.finrank ℝ I.V), matEntry (M b) r c x * (f b x - v) c) +
          fun r => ∑ c : Fin (Module.finrank ℝ I.V), matEntry (M b) r c x * v c) +
          fun r => ∑ c : Fin (Module.finrank ℝ I.V), matEntry (K b) r c x * (f b x - v) c) =
        term_side b := by
      ext x r
      simp only [term_side, Pi.add_apply, mat_apply_eq_sum]
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [hfun_eq] at hadd
    exact hadd
  let T_F_seam : List (Fin 2) → PlaneCoord → Values I :=
    fun w y => (-1 : ℝ) ^ w.length • T_jet false w (seam a y)
  have hT_F_seam : HasCovJet U 0 k' (fun y => term_side false (seam a y)) T_F_seam :=
    hasCovJet_comp_seam a (hT_jet false)
  let H : List (Fin 2) → PlaneCoord → Values I := fun w y => T_jet true w y - T_F_seam w y
  have hH_jet : HasCovJet U 0 k' (expansion a M K f v) H :=
    hasCovJet_sub hU_open (hT_jet true) hT_F_seam
  -- `h true =ᵐ expansion a M K f v` on `U`, hence `Gh w =ᵐ H w` on `P_neck`
  have hh_eq_U : h true =ᵐ[volume.restrict U] expansion a M K f v := by
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with y hy
    exact hexp y (hU_eq.symm ▸ hy)
  have hGh_eq_H : ∀ w : List (Fin 2), w.length ≤ k' →
      Gh w =ᵐ[volume.restrict P_neck] H w := fun w hw =>
    ae_restrict_period_of_ae_restrict_strip (HasCovJet.ae_unique hU_open hh_eq_U hGh hH_jet w hw)
  have hh_eq_H0 : h true =ᵐ[volume.restrict P_neck] H [] := by
    have h1 := ae_restrict_period_of_ae_restrict_strip hh_eq_U
    have h2 := ae_restrict_period_of_ae_restrict_strip (hH_jet [] (Nat.zero_le k'))
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.trans hy2
  -- Get dominating functions for each word `w` on both sides `true` and `false`
  have hsideT : ∀ (w : List (Fin 2)) (hw : w.length ≤ k'),
      ∃ dom : PlaneCoord → ℝ,
        (∀ z ∈ U, frameNormSq (T_jet true w z) *
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance z) ≤ dom z) ∧
        IntegrableOn dom P_neck volume ∧
        (∫ z in P_neck, dom z) ≤ K_word * Real.exp (-γ * (S - 1)) * sT := by
    intro w hw
    obtain ⟨dom, hpw, hint, _, hle⟩ :=
      side_word_bound hk1 hk'_le hδ0 hδ1 hC ha hS (hB true).1 (hB true).2.1 (hB true).2.2
        hperT hGT hWT w hw
    exact ⟨dom, hpw, hint, hle⟩
  have hsideF : ∀ (w : List (Fin 2)) (hw : w.length ≤ k'),
      ∃ dom : PlaneCoord → ℝ,
        (∀ y ∈ U, frameNormSq (T_jet false w (seam a y)) *
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤ dom y) ∧
        IntegrableOn dom P_neck volume ∧
        (∫ y in P_neck, dom y) ≤ K_word * Real.exp (-γ * (S - 1)) * sF := by
    intro w hw
    obtain ⟨dom0, hpw0, hint0, hper0, hle0⟩ :=
      side_word_bound hk1 hk'_le hδ0 hδ1 hC ha hS (hB false).1 (hB false).2.1 (hB false).2.2
        hperF hGF hWF w hw
    obtain ⟨hint_s, heq_s⟩ := integrableOn_comp_seam_of_periodic hS0 hper0 hint0
    refine ⟨fun y => dom0 (seam a y), ?_, hint_s, heq_s.le.trans hle0⟩
    intro y hyU
    have hsyU : seam a y ∈ U := by
      have hU_im := seam_image_strip a
      change seam a y ∈ (PieceKind.bubbleNeck (length a)).region.strip
      rw [← hU_im]; exact ⟨y, hyU, rfl⟩
    rw [← neckDistance_seam a y]
    exact hpw0 (seam a y) hsyU
  choose domT hdomT_pw hdomT_int hdomT_le using hsideT
  choose domF hdomF_pw hdomF_int hdomF_le using hsideF
  -- Combine into total dominating function over all `j ≤ k'` and `w : Fin j → Fin 2`
  let domAll : PlaneCoord → ℝ := fun y =>
    ∑ j ∈ Finset.range (k' + 1),
      ∑ u : Fin j → Fin 2,
        if hj : j ≤ k' then
          2 * domT (List.ofFn u) (by simpa using hj) y +
          2 * domF (List.ofFn u) (by simpa using hj) y
        else 0
  have hdomAll_int : IntegrableOn domAll P_neck volume := by
    refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun u _ => ?_
    split_ifs with hj
    · exact ((hdomT_int (List.ofFn u) (by simpa using hj)).const_mul 2).add
        ((hdomF_int (List.ofFn u) (by simpa using hj)).const_mul 2)
    · exact integrableOn_zero
  -- Compare `weightedIntegrand` of `h true` with `domAll` a.e. on `P_neck`
  have hP_U : ∀ᵐ y ∂(volume.restrict P_neck), y ∈ U :=
    ae_restrict_period_of_ae_restrict_strip (ae_restrict_mem hU_open.measurableSet)
  have hall_G : ∀ᵐ y ∂(volume.restrict P_neck),
      ∀ j ∈ (Finset.range (k' + 1) : Set ℕ), ∀ u : Fin j → Fin 2,
        Gh (List.ofFn u) y = H (List.ofFn u) y := by
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro j hj
    rw [ae_all_iff]
    intro u
    exact hGh_eq_H (List.ofFn u) (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hae_le : ∀ᵐ y ∂(volume.restrict P_neck),
      (∑ j ∈ Finset.range (k' + 1), (pieceJets 0 (h true) Gh y j) ^ 2) *
        Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤ domAll y := by
    filter_upwards [hP_U, hh_eq_H0, hall_G] with y hyU hy0 hyG
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_le : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hword_le : ∀ u : Fin j → Fin 2,
        frameNormSq (H (List.ofFn u) y) *
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤
        2 * domT (List.ofFn u) (by simpa using hj_le) y +
        2 * domF (List.ofFn u) (by simpa using hj_le) y := by
      intro u
      set w := List.ofFn u
      have hw : w.length ≤ k' := by simpa [w] using hj_le
      have hsq2 : frameNormSq (H w y) ≤
          2 * frameNormSq (T_jet true w y) + 2 * frameNormSq (T_jet false w (seam a y)) := by
        simp only [frameNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun row _ => ?_
        have hpm : ((-1 : ℝ) ^ w.length) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hsub : H w y row = T_jet true w y row - (-1 : ℝ) ^ w.length * T_jet false w (seam a y) row := rfl
        rw [hsub]
        have : (T_jet true w y row - (-1 : ℝ) ^ w.length * T_jet false w (seam a y) row) ^ 2 ≤
            2 * (T_jet true w y row) ^ 2 +
            2 * ((-1 : ℝ) ^ w.length * T_jet false w (seam a y) row) ^ 2 := by
          nlinarith [sq_nonneg (T_jet true w y row + (-1 : ℝ) ^ w.length * T_jet false w (seam a y) row)]
        simpa [mul_pow, hpm] using this
      have hmul := mul_le_mul_of_nonneg_right hsq2
        (Real.exp_pos (2 * δ * (PieceKind.bubbleNeck S).region.distance y)).le
      have hT := hdomT_pw w hw y hyU
      have hF := hdomF_pw w hw y hyU
      linarith
    cases j with
    | zero =>
      simp only [pieceJets_zero_sq, sub_zero, hy0, hj_le, ↓reduceDIte]
      have huniv : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim u Fin.elim0
      rw [huniv, Finset.sum_singleton]
      simpa using hword_le Fin.elim0
    | succ j' =>
      simp only [pieceJets_succ_sq, covTensorNormSq, Finset.sum_mul, hj_le, ↓reduceDIte]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [hyG (j' + 1) hj u]
      exact hword_le u
  -- Integrate the inequality and bound `∫ domAll`
  have ht_le_dom : t ≤ ∫ y in P_neck, domAll y := by
    have h0 : frameNormSq (0 : Values I) = 0 := by simp [frameNormSq]
    rw [ht_eq, h0, zero_add]
    exact integral_mono_ae hfin_h hdomAll_int hae_le
  have hdomAll_le : (∫ y in P_neck, domAll y) ≤
      (2 * ((k' + 1 : ℕ) : ℝ) * (2 ^ k' : ℝ) * K_word) * Real.exp (-γ * (S - 1)) * (sT + sF) := by
    rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun u _ => by
      split_ifs with hj
      · exact ((hdomT_int _ _).const_mul 2).add ((hdomF_int _ _).const_mul 2)
      · exact integrableOn_zero]
    have hlevel : ∀ j ∈ Finset.range (k' + 1),
        (∫ y in P_neck, ∑ u : Fin j → Fin 2,
          if hj : j ≤ k' then
            2 * domT (List.ofFn u) (by simpa using hj) y +
            2 * domF (List.ofFn u) (by simpa using hj) y
          else 0) ≤
        2 * (2 ^ k' : ℝ) * K_word * Real.exp (-γ * (S - 1)) * (sT + sF) := by
      intro j hj
      have hj_le : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [integral_finset_sum _ fun u _ => by
        simp only [hj_le, ↓reduceDIte]
        exact ((hdomT_int _ _).const_mul 2).add ((hdomF_int _ _).const_mul 2)]
      have hterm : ∀ u : Fin j → Fin 2,
          (∫ y in P_neck, if hj : j ≤ k' then
            2 * domT (List.ofFn u) (by simpa using hj) y +
            2 * domF (List.ofFn u) (by simpa using hj) y
          else 0) ≤ 2 * K_word * Real.exp (-γ * (S - 1)) * (sT + sF) := by
        intro u
        simp only [hj_le, ↓reduceDIte]
        rw [integral_add ((hdomT_int _ _).const_mul 2) ((hdomF_int _ _).const_mul 2),
          integral_mul_left, integral_mul_left]
        linarith [hdomT_le (List.ofFn u) (by simpa using hj_le),
          hdomF_le (List.ofFn u) (by simpa using hj_le)]
      calc ∑ u : Fin j → Fin 2,
              (∫ y in P_neck, if hj : j ≤ k' then
                2 * domT (List.ofFn u) (by simpa using hj) y +
                2 * domF (List.ofFn u) (by simpa using hj) y
              else 0)
          ≤ ∑ _u : Fin j → Fin 2, (2 * K_word * Real.exp (-γ * (S - 1)) * (sT + sF)) :=
            Finset.sum_le_sum fun u _ => hterm u
        _ = ((2 ^ j : ℕ) : ℝ) * (2 * K_word * Real.exp (-γ * (S - 1)) * (sT + sF)) := by
            simp [Finset.sum_const, Fintype.card_fun, nsmul_eq_mul]
        _ ≤ (2 ^ k' : ℝ) * (2 * K_word * Real.exp (-γ * (S - 1)) * (sT + sF)) := by
            have hpow : ((2 ^ j : ℕ) : ℝ) ≤ (2 ^ k' : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj_le
            have hsT_nn := (bubbleEnd_shiftedJet_weighted_bound hk1 hS0 hperT hGT hWT).1
            have hsF_nn := (bubbleEnd_shiftedJet_weighted_bound hk1 hS0 hperF hGF hWF).1
            have hK_nn : 0 ≤ K_word := by
              have : 0 < 2 * (1 - δ) := by linarith
              positivity
            exact mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 2 * (2 ^ k' : ℝ) * K_word * Real.exp (-γ * (S - 1)) * (sT + sF) := by ring
    calc ∑ j ∈ Finset.range (k' + 1),
            (∫ y in P_neck, ∑ u : Fin j → Fin 2,
              if hj : j ≤ k' then
                2 * domT (List.ofFn u) (by simpa using hj) y +
                2 * domF (List.ofFn u) (by simpa using hj) y
              else 0)
        ≤ ∑ _j ∈ Finset.range (k' + 1),
            (2 * (2 ^ k' : ℝ) * K_word * Real.exp (-γ * (S - 1)) * (sT + sF)) :=
          Finset.sum_le_sum hlevel
      _ = (2 * ((k' + 1 : ℕ) : ℝ) * (2 ^ k' : ℝ) * K_word) * Real.exp (-γ * (S - 1)) * (sT + sF) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  exact ht_le_dom.trans hdomAll_le

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyNeck.Multipliers := by
  intro I g hg C hC τ hτ
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  let k' := g.D.k - 1
  let dR : ℝ := (Fintype.card (Row I) : ℝ)
  let dV : ℝ := (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ)
  let γ : ℝ := min (2 * (1 - g.D.δ)) (4 * g.D.δ)
  have hγ : 0 < γ := lt_min (by linarith) (by linarith)
  let K_word : ℝ := 6 * dR * dV ^ 2 * (2 ^ k' : ℝ) ^ 2 * C ^ 2 +
    3 * dR * dV * C ^ 2 / (2 * (1 - g.D.δ))
  let K_tot : ℝ := 2 * ((k' + 1 : ℕ) : ℝ) * (2 ^ k' : ℝ) * K_word
  have hK_tot_nn : 0 ≤ K_tot := by
    have : 0 < 2 * (1 - g.D.δ) := by linarith
    positivity
  let S₀ : ℝ := max 4 (1 + Real.log (K_tot / τ + 1) / γ)
  let ε : ℝ := Real.exp (-6 * S₀)
  have hε : 0 < ε := Real.exp_pos _
  -- Open neighborhood `{p : g.D.P | ∀ j, ‖p.1 j‖ < ε}` of `0`
  have hnhds : {p : g.D.P | ∀ j : Fin g.D.N, ‖p.1 j‖ < ε} ∈ 𝓝 (0 : g.D.P) := by
    have hopen : IsOpen {p : g.D.P | ∀ j : Fin g.D.N, ‖p.1 j‖ < ε} := by
      have heq : {p : g.D.P | ∀ j : Fin g.D.N, ‖p.1 j‖ < ε} =
          ⋂ j : Fin g.D.N, {p : g.D.P | ‖p.1 j‖ < ε} := by
        ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (((continuous_apply j).comp continuous_fst).norm) continuous_const
    exact hopen.mem_nhds fun j => by simpa using hε
  filter_upwards [hnhds] with p hp
  intro j hj M K hB f v h r t hf hh hexp
  have hnorm_pos : 0 < ‖p.1 j‖ := norm_pos_iff.mpr hj
  have hS_gt : S₀ < length (p.1 j) := by
    have hlt : ‖p.1 j‖ < Real.exp (-6 * S₀) := hp j
    have hlog : Real.log ‖p.1 j‖ < -6 * S₀ := by
      rw [← Real.log_exp (-6 * S₀)]
      exact Real.log_lt_log hnorm_pos hlt
    unfold length
    linarith
  have hS1 : 1 < length (p.1 j) := lt_of_le_of_lt (le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_left _ _)) hS_gt
  have hmain := neck_multiplier_bound hk hδ0 hδ1 hC hj hS1 hB hf hh hexp
  -- Show `K_tot * exp (-γ * (length (p.1 j) - 1)) ≤ τ` and `0 ≤ r`
  have hr_nn : 0 ≤ r := by
    simp only [CylSq, ↓reduceIte] at hf
    rcases hf with ⟨sT, sF, ⟨_, hperT, _, GT, hGT, hWT⟩, ⟨_, hperF, _, GF, hGF, hWF⟩, rfl⟩
    have h1 := (bubbleEnd_shiftedJet_weighted_bound (by omega) (by linarith : 0 < length (p.1 j)) hperT hGT hWT).1
    have h2 := (bubbleEnd_shiftedJet_weighted_bound (by omega) (by linarith : 0 < length (p.1 j)) hperF hGF hWF).1
    linarith
  have hfac_le : K_tot * Real.exp (-γ * (length (p.1 j) - 1)) ≤ τ := by
    have hS_log : 1 + Real.log (K_tot / τ + 1) / γ < length (p.1 j) :=
      lt_of_le_of_lt (le_max_right _ _) hS_gt
    have harg : Real.log (K_tot / τ + 1) < γ * (length (p.1 j) - 1) := by
      have : Real.log (K_tot / τ + 1) / γ < length (p.1 j) - 1 := by linarith
      linarith [(div_lt_iff₀ hγ).mp this]
    have hexp_lt : Real.exp (-γ * (length (p.1 j) - 1)) < (K_tot / τ + 1)⁻¹ := by
      rw [show -γ * (length (p.1 j) - 1) = -(γ * (length (p.1 j) - 1)) by ring, Real.exp_neg]
      rw [inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
      rw [← Real.exp_log (show 0 < K_tot / τ + 1 by positivity)]
      exact Real.exp_lt_exp.mpr harg
    have hmul : K_tot * Real.exp (-γ * (length (p.1 j) - 1)) ≤ K_tot * (K_tot / τ + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_lt.le hK_tot_nn
    have hpos : 0 < K_tot / τ + 1 := by positivity
    have hle_tau : K_tot * (K_tot / τ + 1)⁻¹ ≤ τ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      have : τ * (K_tot / τ + 1) = K_tot + τ := by field_simp [hτ.ne']
      linarith
    exact hmul.trans hle_tau
  exact hmain.trans (mul_le_mul_of_nonneg_right hfac_le hr_nn)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Multipliers.Basic
end
