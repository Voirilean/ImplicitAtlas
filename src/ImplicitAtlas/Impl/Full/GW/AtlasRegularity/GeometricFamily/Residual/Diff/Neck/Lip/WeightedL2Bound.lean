import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeightedL2

/-!
# Quantitative Weighted `L²_δ` Norm Bounds (`WeightedL2Bound`)

Quantitative companion to `Exist/WeightedL2.lean`, tracking explicit bounds on
`weightedL2Sq r δ f := ∫ y in r.period, (f y) ^ 2 * Real.exp (2 * δ * r.distance y)`
under addition, finite sums, list sums, bounded multipliers, exponential decay,
`mulJet`, `HasPieceNormSq` assembly, and `HasPieceNormSq` extraction.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped BigOperators Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

set_option maxHeartbeats 2000000

/-- Weighted `L²_δ` squared norm on `r.period`. -/
def weightedL2Sq (r : CylinderRegion) (δ : ℝ) (f : PlaneCoord → ℝ) : ℝ :=
  ∫ y in r.period, (f y) ^ 2 * Real.exp (2 * δ * r.distance y)

lemma weightedL2Sq_nonneg (r : CylinderRegion) (δ : ℝ) (f : PlaneCoord → ℝ) :
    0 ≤ weightedL2Sq r δ f :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

lemma weightedL2Sq_congr_ae {r : CylinderRegion} {δ : ℝ} {f g : PlaneCoord → ℝ}
    (hfg : f =ᵐ[volume.restrict r.period] g) :
    weightedL2Sq r δ f = weightedL2Sq r δ g := by
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  rw [hy]

lemma weightedL2Sq_add_le {r : CylinderRegion} {δ : ℝ} {f g : PlaneCoord → ℝ}
    (hf : InWeightedL2 r δ f) (hg : InWeightedL2 r δ g) :
    weightedL2Sq r δ (fun y => f y + g y) ≤ 2 * weightedL2Sq r δ f + 2 * weightedL2Sq r δ g := by
  have hsum : InWeightedL2 r δ (fun y => f y + g y) := inWeightedL2_add hf hg
  have hdom : IntegrableOn (fun y =>
      2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
      2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y))) r.period volume :=
    (hf.2.const_mul 2).add (hg.2.const_mul 2)
  have hle : weightedL2Sq r δ (fun y => f y + g y) ≤
      ∫ y in r.period, (2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
        2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y))) := by
    refine integral_mono hsum.2 hdom fun y => ?_
    have hsq : (f y + g y) ^ 2 ≤ 2 * (f y) ^ 2 + 2 * (g y) ^ 2 := by nlinarith [sq_nonneg (f y - g y)]
    calc (f y + g y) ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ (2 * (f y) ^ 2 + 2 * (g y) ^ 2) * Real.exp (2 * δ * r.distance y) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = 2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
          2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
  rw [integral_add (hf.2.const_mul 2) (hg.2.const_mul 2),
      integral_mul_left, integral_mul_left] at hle
  exact hle

lemma weightedL2Sq_finset_sum_le {α : Type*} {r : CylinderRegion} {δ : ℝ}
    (s : Finset α) (f : α → PlaneCoord → ℝ) (h : ∀ a ∈ s, InWeightedL2 r δ (f a)) :
    weightedL2Sq r δ (fun y => ∑ a ∈ s, f a y) ≤
      (s.card : ℝ) * ∑ a ∈ s, weightedL2Sq r δ (f a) := by
  have hsum : InWeightedL2 r δ (fun y => ∑ a ∈ s, f a y) := inWeightedL2_finset_sum s f h
  have hdom : IntegrableOn (fun y =>
      (s.card : ℝ) * ∑ a ∈ s, (f a y) ^ 2 * Real.exp (2 * δ * r.distance y)) r.period volume :=
    (MeasureTheory.integrable_finset_sum s fun a ha => (h a ha).2).const_mul (s.card : ℝ)
  have hle : weightedL2Sq r δ (fun y => ∑ a ∈ s, f a y) ≤
      ∫ y in r.period, (s.card : ℝ) * ∑ a ∈ s, (f a y) ^ 2 * Real.exp (2 * δ * r.distance y) := by
    refine integral_mono hsum.2 hdom fun y => ?_
    have hcs : (∑ a ∈ s, f a y) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a y) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    calc (∑ a ∈ s, f a y) ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ ((s.card : ℝ) * ∑ a ∈ s, (f a y) ^ 2) * Real.exp (2 * δ * r.distance y) :=
          mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
      _ = (s.card : ℝ) * ∑ a ∈ s, (f a y) ^ 2 * Real.exp (2 * δ * r.distance y) := by
          rw [mul_assoc, Finset.sum_mul]
  rw [integral_mul_left, integral_finset_sum s fun a ha => (h a ha).2] at hle
  exact hle

lemma weightedL2Sq_list_sum_le {r : CylinderRegion} {δ : ℝ}
    (L : List (PlaneCoord → ℝ)) (h : ∀ f ∈ L, InWeightedL2 r δ f) :
    weightedL2Sq r δ (fun y => (L.map fun f => f y).sum) ≤
      (L.length : ℝ) * (L.map (weightedL2Sq r δ)).sum := by
  have hsum : InWeightedL2 r δ (fun y => (L.map fun f => f y).sum) := inWeightedL2_list_sum L h
  have hlist_int : ∀ M : List (PlaneCoord → ℝ), (∀ f ∈ M, InWeightedL2 r δ f) →
      IntegrableOn (fun y => (M.map fun f => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)).sum)
        r.period volume ∧
      (∫ y in r.period, (M.map fun f => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)).sum) =
        (M.map (weightedL2Sq r δ)).sum := by
    intro M; induction M with
    | nil => intro _; exact ⟨integrable_zero _ _ _, by simp⟩
    | cons f fs ih =>
      intro hM
      have hf := hM f (List.mem_cons_self f fs)
      obtain ⟨hfs_int, hfs_eq⟩ := ih fun g hg => hM g (List.mem_cons_of_mem f hg)
      refine ⟨hf.2.add hfs_int, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [integral_add hf.2 hfs_int, hfs_eq]; rfl
  obtain ⟨hM_int, hM_eq⟩ := hlist_int L h
  have hcs_list : ∀ (M : List ℝ), M.sum ^ 2 ≤ (M.length : ℝ) * (M.map fun x => x ^ 2).sum := by
    intro M
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M.length)))
      (f := fun i : Fin M.length => M.get i)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have hsum1 : ∑ i : Fin M.length, M.get i = M.sum := by
      rw [← List.sum_ofFn, List.ofFn_get]
    have hsum2 : ∑ i : Fin M.length, (M.get i) ^ 2 = (M.map fun x => x ^ 2).sum := by
      rw [← List.sum_ofFn, show List.ofFn (fun i : Fin M.length => (M.get i) ^ 2) =
        M.map (fun x => x ^ 2) by
          refine List.ext_get (by simp) fun n h1 h2 => by simp]
    rwa [hsum1, hsum2] at h1
  have hle : weightedL2Sq r δ (fun y => (L.map fun f => f y).sum) ≤
      ∫ y in r.period, (L.length : ℝ) *
        (L.map fun f => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)).sum := by
    refine integral_mono hsum.2 (hM_int.const_mul (L.length : ℝ)) fun y => ?_
    have h1 := hcs_list (L.map fun f => f y)
    simp only [List.length_map, List.map_map] at h1
    have hmul_sum : ∀ (M : List (PlaneCoord → ℝ)) (c : ℝ),
        (M.map fun f => (f y) ^ 2).sum * c = (M.map fun f => (f y) ^ 2 * c).sum := by
      intro M c; induction M with | nil => simp | cons f fs ih => simp [add_mul, ih]
    calc (L.map fun f => f y).sum ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ ((L.length : ℝ) * (L.map (fun f => (f y) ^ 2)).sum) * Real.exp (2 * δ * r.distance y) :=
          mul_le_mul_of_nonneg_right (by simpa [Function.comp_def] using h1) (Real.exp_pos _).le
      _ = (L.length : ℝ) * (L.map fun f => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)).sum := by
          rw [mul_assoc, hmul_sum]
  rw [integral_mul_left, hM_eq] at hle
  exact hle

lemma weightedL2Sq_mul_bdd_left_le {r : CylinderRegion} {δ : ℝ} {a g : PlaneCoord → ℝ} {C : ℝ}
    (ha_m : AEStronglyMeasurable a (volume.restrict r.period))
    (ha_b : ∀ᵐ y ∂(volume.restrict r.period), ‖a y‖ ≤ C)
    (hg : InWeightedL2 r δ g) :
    weightedL2Sq r δ (fun y => a y * g y) ≤ C ^ 2 * weightedL2Sq r δ g := by
  have hprod := inWeightedL2_mul_bdd_left ha_m ha_b hg
  have hle : weightedL2Sq r δ (fun y => a y * g y) ≤
      ∫ y in r.period, C ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
    refine integral_mono_ae hprod.2 (hg.2.const_mul (C ^ 2)) ?_
    filter_upwards [ha_b] with y hy
    have ha2 : (a y) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]; exact sq_le_sq' (by linarith [norm_nonneg (a y)]) hy
    calc (a y * g y) ^ 2 * Real.exp (2 * δ * r.distance y)
        = (a y) ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
      _ ≤ C ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
          mul_le_mul_of_nonneg_right ha2 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  rwa [integral_mul_left] at hle

lemma weightedL2Sq_of_ae_bound_exp_le {r : CylinderRegion} {δ : ℝ} {f : PlaneCoord → ℝ} {C : ℝ}
    (hexp : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
    (hf_m : AEStronglyMeasurable f (volume.restrict r.period))
    (hf_b : ∀ᵐ y ∂(volume.restrict r.period), ‖f y‖ ≤ C * (Real.exp (-δ * r.distance y)) ^ 2) :
    weightedL2Sq r δ f ≤ C ^ 2 * ∫ y in r.period, Real.exp (-2 * δ * r.distance y) := by
  have hfl2 := inWeightedL2_of_ae_bound_exp hexp hf_m hf_b
  have hle : weightedL2Sq r δ f ≤ ∫ y in r.period, C ^ 2 * Real.exp (-2 * δ * r.distance y) := by
    refine integral_mono_ae hfl2.2 (hexp.const_mul (C ^ 2)) ?_
    filter_upwards [hf_b] with y hy
    have hf2 : (f y) ^ 2 ≤ (C * (Real.exp (-δ * r.distance y)) ^ 2) ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg (f y)]) hy
    calc (f y) ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ (C * (Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y) :=
          mul_le_mul_of_nonneg_right hf2 (Real.exp_pos _).le
      _ = C ^ 2 * Real.exp (-2 * δ * r.distance y) := by
          have h1 : ((Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y) =
              Real.exp (-2 * δ * r.distance y) := by
            simp only [sq, ← Real.exp_add]; congr 1; ring
          calc (C * (Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y)
              = C ^ 2 * (((Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
            _ = C ^ 2 * Real.exp (-2 * δ * r.distance y) := by rw [h1]
  rwa [integral_mul_left] at hle

/-- Quantitative `HasPieceNormSq` assembly from uniform `weightedL2Sq` bounds on all jet components. -/
lemma hasPieceNormSq_bound_of_inWeightedL2 {ι : Type} [Fintype ι]
    {r : CylinderRegion} {k : ℕ} {δ B : ℝ} (hB : 0 ≤ B)
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet r.strip 0 k f J)
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (hl2 : ∀ w : List (Fin 2), w.length ≤ k → ∀ i : ι,
      InWeightedL2 r δ (fun y => J w y i) ∧ weightedL2Sq r δ (fun y => J w y i) ≤ B) :
    ∃ s : ℝ, HasPieceNormSq r 0 k δ 0 f s ∧
      s ≤ ((k + 1 : ℝ) * (2 : ℝ) ^ k * (Fintype.card ι : ℝ)) * B := by
  have hf_ae : f =ᵐ[volume.restrict r.period] J [] := by
    have h0 : ∀ᵐ y ∂(volume.restrict r.strip), f y = J [] y := hJ [] (Nat.zero_le k)
    rw [ae_restrict_iff' r.isOpen_strip.measurableSet] at h0
    filter_upwards [hae, ae_restrict_of_ae (μ := volume) (s := r.period) h0] with y hy hpy using hpy hy
  have hint_j : ∀ j ∈ Finset.range (k + 1),
      IntegrableOn (fun y => (pieceJets (0 : ι → ℝ) f J y j) ^ 2 *
        Real.exp (2 * δ * r.distance y)) r.period volume ∧
      (∫ y in r.period, (pieceJets (0 : ι → ℝ) f J y j) ^ 2 *
        Real.exp (2 * δ * r.distance y)) ≤ (2 : ℝ) ^ k * (Fintype.card ι : ℝ) * B := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      have hsq : ∀ y : PlaneCoord, (pieceJets (0 : ι → ℝ) f J y 0) ^ 2 *
          Real.exp (2 * δ * r.distance y) =
          ∑ i : ι, (f y i) ^ 2 * Real.exp (2 * δ * r.distance y) := fun y => by
        simp only [pieceJets, Pi.zero_apply, sub_zero, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
      simp_rw [hsq]
      have hi : ∀ i : ι, InWeightedL2 r δ (fun y => f y i) ∧ weightedL2Sq r δ (fun y => f y i) ≤ B := fun i => by
        have hcon : (fun y => f y i) =ᵐ[volume.restrict r.period] (fun y => J [] y i) :=
          hf_ae.mono fun y hy => congrFun hy i
        exact ⟨inWeightedL2_congr_ae (Filter.EventuallyEq.symm hcon) (hl2 [] (Nat.zero_le k) i).1,
          (weightedL2Sq_congr_ae hcon).trans_le (hl2 [] (Nat.zero_le k) i).2⟩
      refine ⟨MeasureTheory.integrable_finset_sum Finset.univ fun i _ => (hi i).1.2, ?_⟩
      rw [integral_finset_sum Finset.univ fun i _ => (hi i).1.2]
      have hsum_le : ∑ i : ι, weightedL2Sq r δ (fun y => f y i) ≤ (Fintype.card ι : ℝ) * B := by
        calc ∑ i : ι, weightedL2Sq r δ (fun y => f y i)
            ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (hi i).2
          _ = (Fintype.card ι : ℝ) * B := by simp
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc ∑ i : ι, weightedL2Sq r δ (fun y => f y i)
          ≤ 1 * ((Fintype.card ι : ℝ) * B) := by linarith
        _ ≤ (2 : ℝ) ^ k * ((Fintype.card ι : ℝ) * B) :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
        _ = (2 : ℝ) ^ k * (Fintype.card ι : ℝ) * B := by ring
    | succ m =>
      have hsq : ∀ y : PlaneCoord, (pieceJets (0 : ι → ℝ) f J y (m + 1)) ^ 2 *
          Real.exp (2 * δ * r.distance y) =
          ∑ w : Fin (m + 1) → Fin 2, ∑ i : ι,
            (J (List.ofFn w) y i) ^ 2 * Real.exp (2 * δ * r.distance y) := fun y => by
        simp only [pieceJets, covTensorNormSq, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.sum_mul]
      simp_rw [hsq]
      have hw_int : ∀ w : Fin (m + 1) → Fin 2,
          IntegrableOn (fun y => ∑ i : ι, (J (List.ofFn w) y i) ^ 2 * Real.exp (2 * δ * r.distance y))
            r.period volume := fun w =>
        MeasureTheory.integrable_finset_sum Finset.univ fun i _ =>
          (hl2 (List.ofFn w) (by rw [List.length_ofFn]; exact hjle) i).1.2
      refine ⟨MeasureTheory.integrable_finset_sum Finset.univ fun w _ => hw_int w, ?_⟩
      rw [integral_finset_sum Finset.univ fun w _ => hw_int w]
      calc ∑ w : Fin (m + 1) → Fin 2,
              ∫ y in r.period, ∑ i : ι, (J (List.ofFn w) y i) ^ 2 * Real.exp (2 * δ * r.distance y)
          = ∑ w : Fin (m + 1) → Fin 2, ∑ i : ι, weightedL2Sq r δ (fun y => J (List.ofFn w) y i) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            exact integral_finset_sum Finset.univ fun i _ =>
              (hl2 (List.ofFn w) (by rw [List.length_ofFn]; exact hjle) i).1.2
        _ ≤ ∑ _w : Fin (m + 1) → Fin 2, ∑ _i : ι, B :=
            Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
              (hl2 (List.ofFn w) (by rw [List.length_ofFn]; exact hjle) i).2
        _ = (2 : ℝ) ^ (m + 1) * ((Fintype.card ι : ℝ) * B) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ k * ((Fintype.card ι : ℝ) * B) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjle) (by positivity)
        _ = (2 : ℝ) ^ k * (Fintype.card ι : ℝ) * B := by ring
  have htot : IntegrableOn (fun y => (∑ j ∈ Finset.range (k + 1),
      (pieceJets (0 : ι → ℝ) f J y j) ^ 2) * Real.exp (2 * δ * r.distance y)) r.period volume := by
    simp_rw [Finset.sum_mul]
    exact MeasureTheory.integrable_finset_sum _ fun j hj => (hint_j j hj).1
  refine ⟨weightedIntegral (volume.restrict r.period) k δ r.distance (pieceJets 0 f J),
    ⟨J, hJ, htot, by simp [frameNormSq]⟩, ?_⟩
  change (∫ y in r.period, (∑ j ∈ Finset.range (k + 1),
      (pieceJets (0 : ι → ℝ) f J y j) ^ 2) * Real.exp (2 * δ * r.distance y)) ≤ _
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ fun j hj => (hint_j j hj).1]
  calc ∑ j ∈ Finset.range (k + 1), ∫ y in r.period,
          (pieceJets (0 : ι → ℝ) f J y j) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ ∑ _j ∈ Finset.range (k + 1), (2 : ℝ) ^ k * (Fintype.card ι : ℝ) * B :=
        Finset.sum_le_sum fun j hj => (hint_j j hj).2
    _ = ((k + 1 : ℝ) * (2 : ℝ) ^ k * (Fintype.card ι : ℝ)) * B := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Quantitative extraction of `weightedL2Sq ≤ s` for all non-empty jet derivatives from
`HasPieceNormSq r 0 k δ c f s`. -/
lemma weightedL2Sq_of_hasPieceNormSq {ι : Type} [Fintype ι]
    {r : CylinderRegion} {k : ℕ} {δ s : ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (hpn : HasPieceNormSq r 0 k δ c f s) :
    ∃ J : List (Fin 2) → PlaneCoord → ι → ℝ,
      HasCovJet r.strip 0 k f J ∧
      ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ k → ∀ i : ι,
        InWeightedL2 r δ (fun y => J w y i) ∧ weightedL2Sq r δ (fun y => J w y i) ≤ s := by
  rcases hpn with ⟨J, hJ, hfin, hs⟩
  refine ⟨J, hJ, fun w hw1 hwk i => ?_⟩
  have hmeas : AEStronglyMeasurable (fun y => J w y i) (volume.restrict r.period) := by
    have hm_strip : AEStronglyMeasurable (fun y => J w y i) (volume.restrict r.strip) := by
      cases w with
      | nil => simp at hw1
      | cons d w' =>
        rcases hJ (d :: w') hwk with ⟨_, _, gd, hwd, hgd⟩
        exact (hwd i).2.1.aestronglyMeasurable.congr (hgd.mono fun y hy => by
          have h1 := congrFun hy i
          simp only [Pi.add_apply, Pi.zero_apply, Matrix.zero_mulVec, add_zero] at h1
          exact h1.symm)
    have hm_ind : AEStronglyMeasurable (r.strip.indicator (fun y => J w y i)) volume :=
      (aestronglyMeasurable_indicator_iff r.isOpen_strip.measurableSet).mpr hm_strip
    refine (hm_ind.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [hae] with y hy
    exact Set.indicator_of_mem hy (fun y => J w y i)
  have hpt : ∀ y : PlaneCoord,
      (J w y i) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        weightedIntegrand k δ r.distance (pieceJets c f J) y := fun y => by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hmem : w.length ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hwk)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem)
    cases hlen : w.length with
    | zero => omega
    | succ m =>
      simp only [pieceJets, covTensorNormSq, frameNormSq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      let wf : Fin (m + 1) → Fin 2 := fun l => w.get (l.cast hlen.symm)
      have hwf : List.ofFn wf = w := by
        refine List.ext_get (by rw [List.length_ofFn, hlen]) fun n h1 h2 => ?_
        rw [List.get_ofFn]; rfl
      have h1 : (J w y i) ^ 2 ≤ ∑ i' : ι, (J (List.ofFn wf) y i') ^ 2 := by
        rw [hwf]
        exact Finset.single_le_sum (f := fun i' : ι => (J w y i') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact h1.trans (Finset.single_le_sum
        (f := fun wf' : Fin (m + 1) → Fin 2 => ∑ i' : ι, (J (List.ofFn wf') y i') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ wf))
  have hint : IntegrableOn (fun y => (J w y i) ^ 2 * Real.exp (2 * δ * r.distance y)) r.period volume :=
    hfin.mono' ((hmeas.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hpt y)
  refine ⟨⟨hmeas, hint⟩, ?_⟩
  have hmono : weightedL2Sq r δ (fun y => J w y i) ≤
      weightedIntegral (volume.restrict r.period) k δ r.distance (pieceJets c f J) :=
    integral_mono hint hfin hpt
  have hc0 : 0 ≤ frameNormSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [hs]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
