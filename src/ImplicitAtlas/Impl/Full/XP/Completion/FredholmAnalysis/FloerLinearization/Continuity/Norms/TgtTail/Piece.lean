import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Data
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Jets

/-!
The multiplier estimate on one plane piece: nearby almost complex structures and nearby tube
logarithms give a small multiplier difference.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff Topology ENNReal

theorem enorm_add_bound {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun y => f y + g y) ∧
      chartSobolevENorm U k 2 (fun y => f y + g y) ^ 2 ≤
        2 * (chartSobolevENorm U k 2 f ^ 2 + chartSobolevENorm U k 2 g ^ 2) := by
  obtain ⟨G, hG⟩ := hf
  obtain ⟨H, hH⟩ := hg
  have hj : HasChartWeakJet U k 2 (fun y => f y + g y) (fun ab y => G ab y + H ab y) :=
    fun ab hab => ⟨Topo.word_add hU _ _ _ _ _ (hG ab hab).1 (hH ab hab).1,
      (hG ab hab).2.add (hH ab hab).2⟩
  refine ⟨⟨_, hj⟩, ?_⟩
  have h1 := ENNReal.rpow_le_rpow (Tube.enorm_le_jet hj) (show (0:ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h1
  norm_num [ENNReal.rpow_two] at h1
  refine h1.trans ?_
  have hf2 := Tube.jet_le_enorm hU (k := k) (f := f) (H := G) (fun ab hab => (hG ab hab).1)
  have hg2 := Tube.jet_le_enorm hU (k := k) (f := g) (H := H) (fun ab hab => (hH ab hab).1)
  refine le_trans ?_ (mul_le_mul_left' (add_le_add hf2 hg2) 2)
  rw [Tube.jetPow_eq, Tube.jetPow_eq, Tube.jetPow_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun ab hab => ?_
  have hm : AEMeasurable (fun y => ENNReal.ofReal ((G ab y)^2)) (volume.restrict U) :=
    ((hG ab hab).2.1.aemeasurable.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' hm, ← lintegral_const_mul' 2 _ (by norm_num)]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (G ab y - H ab y)]

section Piece

variable {T : FloerTarget} {p q : FloerEnd T} {o : FloerEnd T} (A : FloerTube o)
  (Pm : FloerRealTransport T)

/-- The data vector with the three coefficient blocks set to zero. -/
def bse (z : ℝ × ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ)) : ℝ × (Fin (dN A.n) → ℝ) :=
  (z.1, mk z.2.1 z.2.2.1 z.2.2.2 0 0 0)

/-- The full data vector. -/
def Fd (J1 Ja J0 : ℝ → AlmostComplexStructure T.I T.M) (s : PlaneCoord → ℝ)
    (v0 v : PlaneCoord → Fin A.n → ℝ) (y : PlaneCoord) : Fin (dN A.n) → ℝ :=
  mk (s y) (v0 y) (v y)
    (entries (Kj A (J1 (s y)) (y 0) (v y)) - entries (Kj A (Ja (s y)) (y 0) (v y)))
    (entries (Kj A (Ja (s y)) (y 0) (v y)))
    (entries (Kj A (J0 (s y)) (y 0) (v0 y)))

def Om : Set (ℝ × ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ)) :=
  {z | (z.1, z.2.2.1, z.2.2.2) ∈ domPair A Pm}

theorem cont_mk {X : Type*} [TopologicalSpace X] {n : ℕ} {S : Set X} {s : X → ℝ}
    {v0 v1 : X → Fin n → ℝ} {m1 m2 m0 : X → Fin n × Fin n → ℝ}
    (hs : ContinuousOn s S) (h0 : ContinuousOn v0 S) (h1 : ContinuousOn v1 S)
    (h2 : ContinuousOn m1 S) (h3 : ContinuousOn m2 S) (h4 : ContinuousOn m0 S) :
    ContinuousOn (fun y => mk (s y) (v0 y) (v1 y) (m1 y) (m2 y) (m0 y)) S := by
  refine continuousOn_pi.2 fun i => ?_
  unfold mk
  rcases (ee n).symm i with a | a | a | a | a | a
  · exact hs
  · exact (continuous_apply a).comp_continuousOn h0
  · exact (continuous_apply a).comp_continuousOn h1
  · exact (continuous_apply a).comp_continuousOn h2
  · exact (continuous_apply a).comp_continuousOn h3
  · exact (continuous_apply a).comp_continuousOn h4

theorem norm_mk_le {n : ℕ} {s B : ℝ} {v0 v1 : Fin n → ℝ} {m1 m2 m0 : Fin n × Fin n → ℝ}
    (hB : 0 ≤ B) (hs : |s| ≤ B) (h0 : ∀ j, |v0 j| ≤ B) (h1 : ∀ j, |v1 j| ≤ B)
    (h2 : ∀ j, |m1 j| ≤ B) (h3 : ∀ j, |m2 j| ≤ B) (h4 : ∀ j, |m0 j| ≤ B) :
    ‖mk s v0 v1 m1 m2 m0‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold mk
  rcases (ee n).symm i with a | a | a | a | a | a
  · exact hs
  · exact h0 a
  · exact h1 a
  · exact h2 a
  · exact h3 a
  · exact h4 a

set_option maxHeartbeats 1600000 in
theorem piece (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound)
    (k' : ℕ) (δ' : ℝ) (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ)
    (a : FloerPair T p q) (P0 : FloerCylinderPath T p q)
    {m : ℕ} (hm : 4 ≤ m) {U2 U V : Set PlaneCoord} (hU2 : IsOpen U2) (hU : IsOpen U)
    (hV : IsOpen V) (hUU2 : IsChartRelCompact U U2) (hVU : IsChartRelCompact V U)
    (hU2b : Bornology.IsBounded U2)
    (I0 : Set (ℝ × ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ))) (hI0 : IsCompact I0)
    (hI0d : I0 ⊆ Om A Pm) (R : ℝ≥0∞) (hR : R ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ O, Topo.PairOpen k' δ' tubes cut O ∧ a ∈ O ∧ ∀ c ∈ O,
      ∀ (s : PlaneCoord → ℝ) (v0 va vc : PlaneCoord → Fin A.n → ℝ),
        ContinuousOn s U2 → ContinuousOn v0 U2 → ContinuousOn va U2 → ContinuousOn vc U2 →
        (∀ y ∈ U2, (y 0, s y, v0 y, va y) ∈ I0) → (∀ y ∈ U2, (y 0, s y, v0 y, vc y) ∈ I0) →
        IsChartSobolev U2 m 2 s → (∀ i, IsChartSobolev U2 m 2 (fun y => v0 y i)) →
        (∀ i, IsChartSobolev U2 m 2 (fun y => va y i)) →
        (∀ i, IsChartSobolev U2 m 2 (fun y => vc y i - va y i)) →
        chartSobolevENorm U2 m 2 s ≤ R →
        (∑ i, chartSobolevENorm U2 m 2 (fun y => v0 y i)) ≤ R →
        (∑ i, chartSobolevENorm U2 m 2 (fun y => va y i)) ≤ R →
        (∑ i, chartSobolevENorm U2 m 2 (fun y => vc y i - va y i)) ≤ ENNReal.ofReal η →
        ∀ g : PlaneCoord → Fin A.n → ℝ, (∀ i, IsChartSobolev U m 2 (fun y => g y i)) →
          (∀ j, IsChartSobolev V m 2 (fun y =>
            (PhiM A Pm (y 0, Fd A c.1.J a.1.J P0.J s v0 vc y) -
              PhiM A Pm (y 0, Fd A a.1.J a.1.J P0.J s v0 va y)) (g y) j)) ∧
          (∑ j, chartSobolevENorm V m 2 (fun y =>
            (PhiM A Pm (y 0, Fd A c.1.J a.1.J P0.J s v0 vc y) -
              PhiM A Pm (y 0, Fd A a.1.J a.1.J P0.J s v0 va y)) (g y) j)) ≤
            ENNReal.ofReal ε * ∑ i, chartSobolevENorm U m 2 (fun y => g y i) := by
  obtain ⟨L1, hL1⟩ : ∃ L : ℝ × (Fin (dN A.n) → ℝ) →L[ℝ] ℝ × ℝ × (Fin A.n → ℝ), ∀ z,
      L z = (sc z.2, z.1, v1c z.2) :=
    ⟨(sc.comp (ContinuousLinearMap.snd ℝ _ _)).prod ((ContinuousLinearMap.fst ℝ _ _).prod
      (v1c.comp (ContinuousLinearMap.snd ℝ _ _))), fun _ => rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L : ℝ × (Fin (dN A.n) → ℝ) →L[ℝ] ℝ × ℝ × (Fin A.n → ℝ), ∀ z,
      L z = (sc z.2, z.1, v0c z.2) :=
    ⟨(sc.comp (ContinuousLinearMap.snd ℝ _ _)).prod ((ContinuousLinearMap.fst ℝ _ _).prod
      (v0c.comp (ContinuousLinearMap.snd ℝ _ _))), fun _ => rfl⟩
  have hbsec : Continuous (bse A) := by
    refine continuous_fst.prod_mk (continuous_iff_continuousOn_univ.2 (cont_mk ?_ ?_ ?_ ?_ ?_ ?_))
    · exact (continuous_fst.comp continuous_snd).continuousOn
    · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
    · exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
    all_goals exact continuousOn_const
  obtain ⟨K1, hK1def⟩ : ∃ K : Set (ℝ × (Fin (dN A.n) → ℝ)), K = bse A '' I0 := ⟨_, rfl⟩
  have hK1 : IsCompact K1 := hK1def ▸ hI0.image hbsec
  obtain ⟨W, hWdef⟩ : ∃ W : Set (ℝ × (Fin (dN A.n) → ℝ)), W = L1 ⁻¹' dom3 A ∩ L0 ⁻¹' dom3 A :=
    ⟨_, rfl⟩
  have hW : IsOpen W := by
    rw [hWdef]
    exact ((isOpen_dom3 A).preimage L1.continuous).inter ((isOpen_dom3 A).preimage L0.continuous)
  have hK1W : K1 ⊆ W := by
    rw [hK1def, hWdef]
    rintro _ ⟨z, hz, rfl⟩
    have h := hI0d hz
    refine ⟨?_, ?_⟩
    · show L1 (bse A z) ∈ dom3 A
      rw [hL1]
      show (z.1, v1c (mk z.2.1 z.2.2.1 z.2.2.2 0 0 0)) ∈ domS A
      rw [v1c_mk]; exact h.2.1
    · show L0 (bse A z) ∈ dom3 A
      rw [hL0]
      show (z.1, v0c (mk z.2.1 z.2.2.1 z.2.2.2 0 0 0)) ∈ domS A
      rw [v0c_mk]; exact h.1
  obtain ⟨Rc, hRcdef⟩ : ∃ r : ℝ≥0∞, r = (2 * (R^2 + 1)) ^ (1/2 : ℝ) := ⟨_, rfl⟩
  have hRc : Rc ≠ ⊤ := by
    rw [hRcdef]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top hR, by norm_num⟩))
  obtain ⟨R1, hR1def⟩ : ∃ r : ℝ≥0∞, r = R + (R + (R + (A.n : ℝ≥0∞) * Rc)) := ⟨_, rfl⟩
  have hR1 : R1 ≠ ⊤ := by
    rw [hR1def]
    exact ENNReal.add_ne_top.2 ⟨hR, ENNReal.add_ne_top.2 ⟨hR, ENNReal.add_ne_top.2
      ⟨hR, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hRc⟩⟩⟩
  obtain ⟨C, hC0, hC⟩ := hc (dN A.n) m hm U2 U hU2 hU hUU2 K1 hK1 R1 hR1
  -- coefficient functions
  obtain ⟨kf, hkf⟩ : ∃ kf : (ℝ → AlmostComplexStructure T.I T.M) →
      (ℝ × (Fin (dN A.n) → ℝ) →L[ℝ] ℝ × ℝ × (Fin A.n → ℝ)) → Fin A.n × Fin A.n →
      ℝ × (Fin (dN A.n) → ℝ) → ℝ, ∀ J L ij z,
      kf J L ij z = Kj A (J (L z).1) (L z).2.1 (L z).2.2 (Pi.single ij.2 1) ij.1 :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hks : ∀ (P : FloerCylinderPath T p q) (L : ℝ × (Fin (dN A.n) → ℝ) →L[ℝ]
      ℝ × ℝ × (Fin A.n → ℝ)) (ij), (∀ z ∈ W, L z ∈ dom3 A) → ContDiffOn ℝ ∞ (kf P.J L ij) W := by
    intro P L ij h
    exact ((Kj_smooth A P ij.1 ij.2).comp L.contDiff.contDiffOn h).congr fun z _ => hkf _ _ _ _
  have hW1 : ∀ z ∈ W, L1 z ∈ dom3 A := by
    intro z hz; rw [hWdef] at hz; exact hz.1
  have hW0 : ∀ z ∈ W, L0 z ∈ dom3 A := by
    intro z hz; rw [hWdef] at hz; exact hz.2
  have hMa : ∀ ij, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ≤ m, ∀ z ∈ K1,
      ‖iteratedFDeriv ℝ r (kf a.1.J L1 ij) z‖ ≤ M :=
    fun ij => deriv_bdd hW (hks a.1 L1 ij hW1) hK1 hK1W m
  have hM0 : ∀ ij, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ≤ m, ∀ z ∈ K1,
      ‖iteratedFDeriv ℝ r (kf P0.J L0 ij) z‖ ≤ M :=
    fun ij => deriv_bdd hW (hks P0 L0 ij hW0) hK1 hK1W m
  choose Ma hMa0 hMab using hMa
  choose M0 hM00 hM0b using hM0
  obtain ⟨Sa, hSadef⟩ : ∃ s : ℝ, s = ∑ ij, Ma ij := ⟨_, rfl⟩
  obtain ⟨S0, hS0def⟩ : ∃ s : ℝ, s = ∑ ij, M0 ij := ⟨_, rfl⟩
  have hSa0 : 0 ≤ Sa := hSadef ▸ Finset.sum_nonneg fun _ _ => hMa0 _
  have hS00 : 0 ≤ S0 := hS0def ▸ Finset.sum_nonneg fun _ _ => hM00 _
  have hMaS : ∀ ij, Ma ij ≤ Sa := fun ij =>
    hSadef ▸ Finset.single_le_sum (f := Ma) (fun _ _ => hMa0 _) (Finset.mem_univ ij)
  have hM0S : ∀ ij, M0 ij ≤ S0 := fun ij =>
    hS0def ▸ Finset.single_le_sum (f := M0) (fun _ _ => hM00 _) (Finset.mem_univ ij)
  -- the final multiplier
  obtain ⟨BI, hBI⟩ : ∃ B : ℝ, ∀ z ∈ I0, ‖z‖ ≤ B := hI0.isBounded.exists_norm_le
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = |BI| + Sa + S0 + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  obtain ⟨K2, hK2def⟩ : ∃ K : Set (ℝ × (Fin (dN A.n) → ℝ)),
      K = {z | (z.1, sc z.2, v0c z.2, v1c z.2) ∈ I0 ∧ ‖z.2‖ ≤ B} := ⟨_, rfl⟩
  have hK2 : IsCompact K2 := by
    have hcl : IsClosed K2 := by
      rw [hK2def]
      refine (hI0.isClosed.preimage ?_).inter (isClosed_le (continuous_norm.comp continuous_snd)
        continuous_const)
      exact continuous_fst.prod_mk ((sc.continuous.comp continuous_snd).prod_mk
        ((v0c.continuous.comp continuous_snd).prod_mk (v1c.continuous.comp continuous_snd)))
    refine ((hI0.image continuous_fst).prod (isCompact_closedBall
      (0 : Fin (dN A.n) → ℝ) B)).of_isClosed_subset hcl ?_
    rw [hK2def]
    rintro z ⟨h1, h2⟩
    exact ⟨⟨_, h1, rfl⟩, by rwa [mem_closedBall, dist_zero_right]⟩
  have hK2W : K2 ⊆ domF A Pm := by
    rw [hK2def]
    rintro z ⟨h1, -⟩
    exact hI0d h1
  obtain ⟨R2, hR2def⟩ : ∃ r : ℝ≥0∞, r = R + (R + (R + (0 +
      (((Finset.univ : Finset (Fin A.n × Fin A.n)).card : ℝ≥0∞) * ENNReal.ofReal (C * Sa) +
       ((Finset.univ : Finset (Fin A.n × Fin A.n)).card : ℝ≥0∞) * ENNReal.ofReal (C * S0))))) :=
    ⟨_, rfl⟩
  have hR2 : R2 ≠ ⊤ := by
    rw [hR2def]
    refine ENNReal.add_ne_top.2 ⟨hR, ENNReal.add_ne_top.2 ⟨hR, ENNReal.add_ne_top.2 ⟨hR,
      ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.add_ne_top.2 ⟨?_, ?_⟩⟩⟩⟩⟩ <;>
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  obtain ⟨ηf, hηf, hfin⟩ := hl (dN A.n) A.n A.n m hm U V hU hV hVU (domF A Pm) K2
    (isOpen_domF A Pm) hK2 hK2W (PhiM A Pm) (PhiM_smooth A Pm) R2 hR2 ε hε
  -- the difference of the coefficient of `a` at the two logarithms
  obtain ⟨l, hldef⟩ : ∃ l : ℕ, l = Fintype.card (Fin A.n × Fin A.n) := ⟨_, rfl⟩
  obtain ⟨e⟩ : Nonempty (Fin l ≃ Fin A.n × Fin A.n) :=
    ⟨(finCongr hldef).trans (Fintype.equivFin _).symm⟩
  obtain ⟨Φ2, hΦ2⟩ : ∃ Φ : ℝ × (Fin (dN A.n) → ℝ) → (Fin 1 → ℝ) →L[ℝ] (Fin l → ℝ),
      ∀ z, Φ z = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight
        (fun j => kf a.1.J L1 (e j) z) := ⟨_, fun _ => rfl⟩
  have hΦ2s : ContDiffOn ℝ ∞ Φ2 W := by
    have h : ContDiffOn ℝ ∞ (fun z => (fun j => kf a.1.J L1 (e j) z)) W :=
      contDiffOn_pi.2 fun j => hks a.1 L1 (e j) hW1
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin 1 → ℝ) (Fin l → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)).contDiff.comp_contDiffOn
        h).congr fun z _ => hΦ2 z
  obtain ⟨N1, hN1def⟩ : ∃ N : ℝ≥0∞, N = chartSobolevENorm U2 m 2 (fun _ => (1:ℝ)) := ⟨_, rfl⟩
  have h1S : IsChartSobolev U2 m 2 (fun _ => (1:ℝ)) := sob_smooth hU2 hU2b contDiff_const
  have hN1 : N1 ≠ ⊤ := hN1def ▸ enorm_ne_top h1S
  obtain ⟨ε3, hε3def⟩ : ∃ x : ℝ, x = ηf / (3 * (N1.toReal + 1)) := ⟨_, rfl⟩
  have hε3 : 0 < ε3 := by
    have := ENNReal.toReal_nonneg (a := N1)
    rw [hε3def]; positivity
  obtain ⟨η3, hη3, h3⟩ := hl (dN A.n) 1 l m hm U2 U hU2 hU hUU2 W K1 hW hK1 hK1W Φ2 hΦ2s
    R1 hR1 ε3 hε3
  obtain ⟨cn, hcn⟩ : ∃ x : ℝ, x = ((Finset.univ : Finset (Fin A.n × Fin A.n)).card : ℝ) :=
    ⟨_, rfl⟩
  have hcn0 : 0 ≤ cn := hcn ▸ Nat.cast_nonneg _
  obtain ⟨εm, hεmdef⟩ : ∃ x : ℝ, x = min 1 (ηf / (3 * (cn * C + 1))) := ⟨_, rfl⟩
  have hεm : 0 < εm := by
    rw [hεmdef]; exact lt_min one_pos (by positivity)
  obtain ⟨O, hO, haO, hOb⟩ := J_nbhd A k' δ' tubes cut a L1 K1 hK1
    (fun z hz => hW1 z (hK1W hz)) m εm hεm
  refine ⟨min (min (ηf/3) η3) 1, lt_min (lt_min (by positivity) hη3) one_pos, O, hO, haO, ?_⟩
  intro c hcO s v0 va vc hsc hv0c hvac hvcc hIa hIc hsS hv0S hvaS hdS hsR hv0R hvaR hdR g hg
  -- base data
  obtain ⟨β, hβ⟩ : ∃ β : (PlaneCoord → Fin A.n → ℝ) → PlaneCoord → Fin (dN A.n) → ℝ,
      ∀ v y, β v y = mk (s y) (v0 y) (v y) 0 0 0 := ⟨_, fun _ _ => rfl⟩
  have hβK : ∀ v : PlaneCoord → Fin A.n → ℝ, (∀ y ∈ U2, (y 0, s y, v0 y, v y) ∈ I0) →
      ∀ y ∈ U2, (y 0, β v y) ∈ K1 := by
    intro v h y hy
    rw [hK1def, hβ]
    exact ⟨_, h y hy, rfl⟩
  have hβc : ∀ v : PlaneCoord → Fin A.n → ℝ, ContinuousOn v U2 → ContinuousOn (β v) U2 := by
    intro v hv
    have : β v = fun y => mk (s y) (v0 y) (v y) 0 0 0 := funext (hβ v)
    rw [this]
    exact cont_mk hsc hv0c hv continuousOn_const continuousOn_const continuousOn_const
  have hzero : chartSobolevENorm U2 m 2 (fun _ => (0:ℝ)) = 0 := Topo.enorm_zero _
  have hβsum : ∀ v : PlaneCoord → Fin A.n → ℝ,
      (∑ i, chartSobolevENorm U2 m 2 (fun y => β v y i)) =
        chartSobolevENorm U2 m 2 s + ((∑ j, chartSobolevENorm U2 m 2 (fun y => v0 y j)) +
          ∑ j, chartSobolevENorm U2 m 2 (fun y => v y j)) := by
    intro v
    simp only [hβ]
    rw [sum_fun_mk (chartSobolevENorm U2 m 2) s v0 v (fun _ => 0) (fun _ => 0) (fun _ => 0)]
    simp only [Pi.zero_apply, hzero, Finset.sum_const_zero, add_zero]
  have hvcS : ∀ i, IsChartSobolev U2 m 2 (fun y => vc y i) ∧
      chartSobolevENorm U2 m 2 (fun y => vc y i) ≤ Rc := by
    intro i
    have h := enorm_add_bound hU2 (hvaS i) (hdS i)
    have e1 : (fun y => va y i + (vc y i - va y i)) = fun y => vc y i := by
      funext y; ring
    rw [e1] at h
    refine ⟨h.1, ?_⟩
    have ha1 : chartSobolevENorm U2 m 2 (fun y => va y i) ≤ R :=
      (Finset.single_le_sum (f := fun i => chartSobolevENorm U2 m 2 (fun y => va y i))
        (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hvaR
    have hd1 : chartSobolevENorm U2 m 2 (fun y => vc y i - va y i) ≤ 1 := by
      refine (Finset.single_le_sum (f := fun i =>
        chartSobolevENorm U2 m 2 (fun y => vc y i - va y i))
        (fun _ _ => zero_le _) (Finset.mem_univ i)).trans (hdR.trans ?_)
      exact ENNReal.ofReal_le_one.2 (min_le_right _ _)
    have h2 : chartSobolevENorm U2 m 2 (fun y => vc y i) ^ 2 ≤ 2 * (R^2 + 1) := by
      refine h.2.trans (mul_le_mul_left' (add_le_add (pow_le_pow_left' ha1 2) ?_) 2)
      exact (pow_le_pow_left' hd1 2).trans_eq (one_pow 2)
    have h3 := ENNReal.rpow_le_rpow h2 (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h3
    norm_num at h3
    rw [hRcdef]
    norm_num
    exact h3
  have hRca : R ≤ Rc := by
    have h : R^2 ≤ 2 * (R^2 + 1) := by
      rw [two_mul]
      exact le_add_right (le_add_right le_rfl)
    have h3 := ENNReal.rpow_le_rpow h (show (0:ℝ) ≤ 1/2 by norm_num)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h3
    norm_num at h3
    rw [hRcdef]; norm_num; exact h3
  have hsum_va : (∑ j, chartSobolevENorm U2 m 2 (fun y => va y j)) ≤ (A.n : ℝ≥0∞) * Rc := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact ((Finset.single_le_sum (f := fun i => chartSobolevENorm U2 m 2 (fun y => va y i))
      (fun _ _ => zero_le _) (Finset.mem_univ j)).trans hvaR).trans hRca
  have hsum_vc : (∑ j, chartSobolevENorm U2 m 2 (fun y => vc y j)) ≤ (A.n : ℝ≥0∞) * Rc := by
    refine le_trans (Finset.sum_le_sum fun j _ => (hvcS j).2) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hβR : ∀ v : PlaneCoord → Fin A.n → ℝ,
      (∑ j, chartSobolevENorm U2 m 2 (fun y => v y j)) ≤ (A.n : ℝ≥0∞) * Rc →
      (∑ i, chartSobolevENorm U2 m 2 (fun y => β v y i)) ≤ R1 := by
    intro v hv
    rw [hβsum v, hR1def]
    exact add_le_add hsR (add_le_add hv0R (hv.trans (le_add_left le_rfl)))
  have hcomp : ∀ (v : PlaneCoord → Fin A.n → ℝ), ContinuousOn v U2 →
      (∀ y ∈ U2, (y 0, s y, v0 y, v y) ∈ I0) →
      (∑ j, chartSobolevENorm U2 m 2 (fun y => v y j)) ≤ (A.n : ℝ≥0∞) * Rc →
      ∀ Φ : ℝ × (Fin (dN A.n) → ℝ) → ℝ, ContDiffOn ℝ ∞ Φ W → ∀ M : ℝ, 0 ≤ M →
        (∀ r ≤ m, ∀ z ∈ K1, ‖iteratedFDeriv ℝ r Φ z‖ ≤ M) →
        IsChartSobolev U m 2 (fun y => Φ (y 0, β v y)) ∧
          chartSobolevENorm U m 2 (fun y => Φ (y 0, β v y)) ≤ ENNReal.ofReal (C * M) :=
    fun v hv hI hvR Φ hΦ M hM hbd => hC W hW hK1W Φ hΦ M hM hbd (β v) (hβc v hv) (hβK v hI)
      (hβR v hvR)
  -- identification of the coefficient entries
  have hbL1 : ∀ (v : PlaneCoord → Fin A.n → ℝ) (y : PlaneCoord),
      L1 (y 0, β v y) = (s y, y 0, v y) := by
    intro v y; rw [hL1, hβ]; simp
  have hbL0 : ∀ (v : PlaneCoord → Fin A.n → ℝ) (y : PlaneCoord),
      L0 (y 0, β v y) = (s y, y 0, v0 y) := by
    intro v y; rw [hL0, hβ]; simp
  have hka : ∀ (J : ℝ → AlmostComplexStructure T.I T.M) (v : PlaneCoord → Fin A.n → ℝ)
      (y : PlaneCoord) (ij), entries (Kj A (J (s y)) (y 0) (v y)) ij =
        kf J L1 ij (y 0, β v y) := by
    intro J v y ij; rw [hkf, hbL1]; rfl
  have hk0 : ∀ (v : PlaneCoord → Fin A.n → ℝ) (y : PlaneCoord) (ij),
      entries (Kj A (P0.J (s y)) (y 0) (v0 y)) ij = kf P0.J L0 ij (y 0, β v y) := by
    intro v y ij; rw [hkf, hbL0]; rfl
  have hUU2' : U ⊆ U2 := subset_closure.trans hUU2.2
  have hkaS : ∀ ij, IsChartSobolev U m 2 (fun y => entries (Kj A (a.1.J (s y)) (y 0) (va y)) ij)
      ∧ chartSobolevENorm U m 2 (fun y => entries (Kj A (a.1.J (s y)) (y 0) (va y)) ij) ≤
        ENNReal.ofReal (C * Sa) := by
    intro ij
    simp only [hka a.1.J va]
    exact hcomp va hvac hIa hsum_va _ (hks a.1 L1 ij hW1) Sa hSa0
      (fun r hr z hz => (hMab ij r hr z hz).trans (hMaS ij))
  have hk0S : ∀ ij, chartSobolevENorm U m 2
      (fun y => entries (Kj A (P0.J (s y)) (y 0) (v0 y)) ij) ≤ ENNReal.ofReal (C * S0) := by
    intro ij
    simp only [hk0 va]
    exact (hcomp va hvac hIa hsum_va _ (hks P0 L0 ij hW0) S0 hS00
      (fun r hr z hz => (hM0b ij r hr z hz).trans (hM0S ij))).2
  have hdiffB : ∀ (ij), ∀ r ≤ m, ∀ z ∈ K1,
      ‖iteratedFDeriv ℝ r (fun z => kf c.1.J L1 ij z - kf a.1.J L1 ij z) z‖ ≤ εm := by
    intro ij r hr z hz
    have h := hOb c hcO z hz r hr ij.1 ij.2
    have e1 : (fun z => kf c.1.J L1 ij z - kf a.1.J L1 ij z) = fun y =>
        Kj A (c.1.J (L1 y).1) (L1 y).2.1 (L1 y).2.2 (Pi.single ij.2 1) ij.1 -
          Kj A (a.1.J (L1 y).1) (L1 y).2.1 (L1 y).2.2 (Pi.single ij.2 1) ij.1 := by
      funext y; rw [hkf, hkf]
    rw [e1]; exact h
  have hm1S : ∀ ij, IsChartSobolev U m 2 (fun y =>
        entries (Kj A (c.1.J (s y)) (y 0) (vc y)) ij -
          entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij) ∧
      chartSobolevENorm U m 2 (fun y => entries (Kj A (c.1.J (s y)) (y 0) (vc y)) ij -
          entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij) ≤ ENNReal.ofReal (C * εm) := by
    intro ij
    simp only [hka c.1.J vc, hka a.1.J vc]
    exact hcomp vc hvcc hIc hsum_vc (fun z => kf c.1.J L1 ij z - kf a.1.J L1 ij z)
      ((hks c.1 L1 ij hW1).sub (hks a.1 L1 ij hW1)) εm hεm.le (hdiffB ij)
  -- the change of the coefficient of `a`
  have hβdiff : (∑ i, chartSobolevENorm U2 m 2 (fun y => β vc y i - β va y i)) =
      ∑ i, chartSobolevENorm U2 m 2 (fun y => vc y i - va y i) := by
    have e1 : ∀ y, β vc y - β va y = mk 0 0 (vc y - va y) 0 0 0 := by
      intro y
      rw [hβ, hβ, mk_sub]
      simp
    have e2 : ∀ i, (fun y => β vc y i - β va y i) =
        fun y => mk (0:ℝ) 0 (vc y - va y) 0 0 0 i := by
      intro i; funext y; exact congrFun (e1 y) i
    simp only [e2]
    rw [sum_fun_mk (chartSobolevENorm U2 m 2) (fun _ => (0:ℝ)) (fun _ => 0)
      (fun y => vc y - va y) (fun _ => 0) (fun _ => 0) (fun _ => 0)]
    simp only [Pi.zero_apply, Pi.sub_apply, hzero, Finset.sum_const_zero, add_zero, zero_add]
  have h2 := h3 (β vc) (β va) (fun _ _ => 1) (hβc vc hvcc) (hβc va hvac) (hβK vc hIc)
    (hβK va hIa) (hβR va hsum_va)
    (hβdiff ▸ hdR.trans (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _))))
    (fun _ => h1S)
  have e2 : ∀ (j : Fin l), (fun y => (Φ2 (y 0, β vc y) - Φ2 (y 0, β va y)) (fun _ => 1) j) =
      fun y => entries (Kj A (a.1.J (s y)) (y 0) (vc y)) (e j) -
        entries (Kj A (a.1.J (s y)) (y 0) (va y)) (e j) := by
    intro j; funext y
    rw [hka a.1.J vc, hka a.1.J va, hΦ2, hΦ2]
    simp
  have hm2S : ∀ ij, IsChartSobolev U m 2 (fun y =>
      entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij -
        entries (Kj A (a.1.J (s y)) (y 0) (va y)) ij) := by
    intro ij
    have h := h2.1 (e.symm ij)
    rw [e2, e.apply_symm_apply] at h
    exact h
  have hm2R : (∑ ij : Fin A.n × Fin A.n, chartSobolevENorm U m 2 (fun y =>
      entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij -
        entries (Kj A (a.1.J (s y)) (y 0) (va y)) ij)) ≤ ENNReal.ofReal ε3 * N1 := by
    have h := h2.2
    simp only [e2] at h
    rw [Equiv.sum_comp e (fun ij => chartSobolevENorm U m 2 (fun y =>
      entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij -
        entries (Kj A (a.1.J (s y)) (y 0) (va y)) ij))] at h
    refine h.trans_eq ?_
    rw [hN1def]
    simp
  -- apply the final multiplier
  have hFc : ∀ (J : ℝ → AlmostComplexStructure T.I T.M) (hJ : ∀ ij, ContDiffOn ℝ ∞ (kf J L1 ij) W)
      (v : PlaneCoord → Fin A.n → ℝ), ContinuousOn v U2 →
      (∀ y ∈ U2, (y 0, s y, v0 y, v y) ∈ I0) → ContinuousOn (Fd A J a.1.J P0.J s v0 v) U := by
    intro J hJ v hv hI
    have hmap : ContinuousOn (fun y => (y 0, β v y)) U2 :=
      (Tube.cont0.continuousOn).prod (hβc v hv)
    have hin : MapsTo (fun y => (y 0, β v y)) U2 W := fun y hy => hK1W (hβK v hI y hy)
    have hcK : ∀ Φ : ℝ × (Fin (dN A.n) → ℝ) → ℝ, ContinuousOn Φ W →
        ContinuousOn (fun y => Φ (y 0, β v y)) U := fun Φ hΦ => (hΦ.comp hmap hin).mono hUU2'
    refine cont_mk (hsc.mono hUU2') (hv0c.mono hUU2') (hv.mono hUU2') ?_ ?_ ?_
    · refine continuousOn_pi.2 fun ij => ?_
      simp only [Pi.sub_apply, hka J v, hka a.1.J v]
      exact (hcK _ (hJ ij).continuousOn).sub (hcK _ (hks a.1 L1 ij hW1).continuousOn)
    · refine continuousOn_pi.2 fun ij => ?_
      simp only [hka a.1.J v]
      exact hcK _ (hks a.1 L1 ij hW1).continuousOn
    · refine continuousOn_pi.2 fun ij => ?_
      simp only [hk0 v]
      exact hcK _ (hks P0 L0 ij hW0).continuousOn
  have hFK : ∀ (J : ℝ → AlmostComplexStructure T.I T.M) (v : PlaneCoord → Fin A.n → ℝ),
      (∀ y ∈ U2, (y 0, s y, v0 y, v y) ∈ I0) →
      (∀ y ∈ U2, ∀ ij : Fin A.n × Fin A.n, |entries (Kj A (J (s y)) (y 0) (v y)) ij -
        entries (Kj A (a.1.J (s y)) (y 0) (v y)) ij| ≤ 1) →
      ∀ y ∈ U, (y 0, Fd A J a.1.J P0.J s v0 v y) ∈ K2 := by
    intro J v hI hd y hy
    have hy2 := hUU2' hy
    have hz := hI y hy2
    rw [hK2def]
    refine ⟨?_, ?_⟩
    · show (y 0, sc (Fd A J a.1.J P0.J s v0 v y), v0c (Fd A J a.1.J P0.J s v0 v y),
          v1c (Fd A J a.1.J P0.J s v0 v y)) ∈ I0
      unfold Fd
      rw [sc_mk, v0c_mk, v1c_mk]
      exact hz
    have hnz := hBI _ hz
    have hBI' : ‖(y 0, s y, v0 y, v y)‖ ≤ |BI| := hnz.trans (le_abs_self _)
    simp only [Prod.norm_def, max_le_iff] at hBI'
    have hle : |BI| ≤ B := by rw [hBdef]; linarith
    have hkK : (y 0, β v y) ∈ K1 := hβK v hI y hy2
    refine norm_mk_le hB0 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← Real.norm_eq_abs]; exact hBI'.2.1.trans hle
    · intro j; rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (v0 y) j).trans (hBI'.2.2.1.trans hle)
    · intro j; rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (v y) j).trans (hBI'.2.2.2.trans hle)
    · intro ij
      rw [Pi.sub_apply]
      refine (hd y hy2 ij).trans ?_
      rw [hBdef]; linarith [abs_nonneg BI]
    · intro ij
      have h := hMab ij 0 (Nat.zero_le _) _ hkK
      rw [norm_iteratedFDeriv_zero, ← hka a.1.J v, Real.norm_eq_abs] at h
      refine h.trans ((hMaS ij).trans ?_)
      rw [hBdef]; linarith [abs_nonneg BI]
    · intro ij
      have h := hM0b ij 0 (Nat.zero_le _) _ hkK
      rw [norm_iteratedFDeriv_zero, ← hk0 v, Real.norm_eq_abs] at h
      refine h.trans ((hM0S ij).trans ?_)
      rw [hBdef]; linarith [abs_nonneg BI]
  have hdc : ∀ y ∈ U2, ∀ ij : Fin A.n × Fin A.n,
      |entries (Kj A (c.1.J (s y)) (y 0) (vc y)) ij -
        entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij| ≤ 1 := by
    intro y hy ij
    have h := hdiffB ij 0 (Nat.zero_le _) _ (hβK vc hIc y hy)
    rw [norm_iteratedFDeriv_zero, ← hka c.1.J vc, ← hka a.1.J vc, Real.norm_eq_abs] at h
    exact h.trans (hεmdef ▸ min_le_left _ _)
  have hUzero : chartSobolevENorm U m 2 (fun _ => (0:ℝ)) = 0 := Topo.enorm_zero _
  have hFaR : (∑ i, chartSobolevENorm U m 2 (fun y => Fd A a.1.J a.1.J P0.J s v0 va y i)) ≤ R2 := by
    unfold Fd
    rw [sum_fun_mk (chartSobolevENorm U m 2) s v0 va
      (fun y => entries (Kj A (a.1.J (s y)) (y 0) (va y)) -
        entries (Kj A (a.1.J (s y)) (y 0) (va y)))
      (fun y => entries (Kj A (a.1.J (s y)) (y 0) (va y)))
      (fun y => entries (Kj A (P0.J (s y)) (y 0) (v0 y))), hR2def]
    have hr : ∀ f : PlaneCoord → ℝ, chartSobolevENorm U m 2 f ≤ chartSobolevENorm U2 m 2 f :=
      fun f => enorm_mono_set hU hU2 hUU2' f
    refine add_le_add ((hr _).trans hsR) (add_le_add
      ((Finset.sum_le_sum fun j _ => hr _).trans hv0R) (add_le_add
      ((Finset.sum_le_sum fun j _ => hr _).trans hvaR) (add_le_add ?_ (add_le_add ?_ ?_))))
    · simp only [Pi.sub_apply, sub_self, hUzero, Finset.sum_const_zero, le_refl]
    · refine (Finset.sum_le_sum fun ij _ => (hkaS ij).2).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · refine (Finset.sum_le_sum fun ij _ => hk0S ij).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
  have hFd : (∑ i, chartSobolevENorm U m 2 (fun y => Fd A c.1.J a.1.J P0.J s v0 vc y i -
      Fd A a.1.J a.1.J P0.J s v0 va y i)) ≤ ENNReal.ofReal ηf := by
    have e1 : ∀ i, (fun y => Fd A c.1.J a.1.J P0.J s v0 vc y i -
        Fd A a.1.J a.1.J P0.J s v0 va y i) =
        fun y => mk (0:ℝ) 0 (vc y - va y)
          (entries (Kj A (c.1.J (s y)) (y 0) (vc y)) -
            entries (Kj A (a.1.J (s y)) (y 0) (vc y)))
          (entries (Kj A (a.1.J (s y)) (y 0) (vc y)) -
            entries (Kj A (a.1.J (s y)) (y 0) (va y))) 0 i := by
      intro i; funext y
      have h : Fd A c.1.J a.1.J P0.J s v0 vc y - Fd A a.1.J a.1.J P0.J s v0 va y =
          mk (0:ℝ) 0 (vc y - va y)
            (entries (Kj A (c.1.J (s y)) (y 0) (vc y)) -
              entries (Kj A (a.1.J (s y)) (y 0) (vc y)))
            (entries (Kj A (a.1.J (s y)) (y 0) (vc y)) -
              entries (Kj A (a.1.J (s y)) (y 0) (va y))) 0 := by
        unfold Fd
        rw [mk_sub]
        simp only [sub_self, sub_zero]
      exact congrFun h i
    simp only [e1]
    rw [sum_fun_mk (chartSobolevENorm U m 2) (fun _ => (0:ℝ)) (fun _ => 0)
      (fun y => vc y - va y)
      (fun y => entries (Kj A (c.1.J (s y)) (y 0) (vc y)) -
        entries (Kj A (a.1.J (s y)) (y 0) (vc y)))
      (fun y => entries (Kj A (a.1.J (s y)) (y 0) (vc y)) -
        entries (Kj A (a.1.J (s y)) (y 0) (va y))) (fun _ => 0)]
    simp only [Pi.zero_apply, Pi.sub_apply, hUzero, Finset.sum_const_zero, add_zero, zero_add]
    have t1 : (∑ j, chartSobolevENorm U m 2 (fun y => vc y j - va y j)) ≤
        ENNReal.ofReal (ηf/3) :=
      (Finset.sum_le_sum fun j _ => enorm_mono_set hU hU2 hUU2' _).trans (hdR.trans
        (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _))))
    have t2 : (∑ ij : Fin A.n × Fin A.n, chartSobolevENorm U m 2 (fun y =>
        entries (Kj A (c.1.J (s y)) (y 0) (vc y)) ij -
          entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij)) ≤ ENNReal.ofReal (ηf/3) := by
      refine (Finset.sum_le_sum fun ij _ => (hm1S ij).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← hcn,
        ← ENNReal.ofReal_mul hcn0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : εm ≤ ηf / (3 * (cn * C + 1)) := hεmdef ▸ min_le_right _ _
      have h2 : (cn * C + 1) * (ηf / (3 * (cn * C + 1))) = ηf / 3 := by
        have : (0:ℝ) < cn * C + 1 := by positivity
        field_simp
        ring
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ cn * C + 1 by positivity)
      nlinarith
    have t3 : (∑ ij : Fin A.n × Fin A.n, chartSobolevENorm U m 2 (fun y =>
        entries (Kj A (a.1.J (s y)) (y 0) (vc y)) ij -
          entries (Kj A (a.1.J (s y)) (y 0) (va y)) ij)) ≤ ENNReal.ofReal (ηf/3) := by
      refine hm2R.trans ?_
      rw [← ENNReal.ofReal_toReal hN1, ← ENNReal.ofReal_mul hε3.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hN0 := ENNReal.toReal_nonneg (a := N1)
      have h2 : ε3 * (N1.toReal + 1) = ηf / 3 := by
        rw [hε3def]; field_simp; ring
      nlinarith [hε3.le]
    refine (add_le_add t1 (add_le_add t2 t3)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact hfin (Fd A c.1.J a.1.J P0.J s v0 vc) (Fd A a.1.J a.1.J P0.J s v0 va) g
    (hFc c.1.J (fun ij => hks c.1 L1 ij hW1) vc hvcc hIc)
    (hFc a.1.J (fun ij => hks a.1 L1 ij hW1) va hvac hIa)
    (hFK c.1.J vc hIc hdc)
    (hFK a.1.J va hIa (fun y _ ij => by rw [sub_self, abs_zero]; exact zero_le_one))
    hFaR hFd hg

end Piece

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
