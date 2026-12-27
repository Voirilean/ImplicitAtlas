import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic

/-!
# Closedness of the graph of the Floer derivative (Pardon (C.13.4))

The weak equation `D ξ = η` passes to the limit when `ξₙ → ξ` in the source norm and `ηₙ → η` in
the target norm.  On a fixed patch the source norm controls the first weak derivatives in `L²`
(`patchBound`), and both norms give almost everywhere convergence of the values along a
subsequence.  The principal part is continuous in the value and the first derivative.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Closed

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- The multi-index of the first derivative in the direction `d`. -/
def firstIndex (d : Fin 2) : ℕ × ℕ := if d = 0 then (1, 0) else (0, 1)

theorem firstIndex_mem {k : ℕ} (hk : 1 ≤ k) (d : Fin 2) : firstIndex d ∈ chartMultiIndices k := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    firstIndex]
  split <;> omega

theorem weakDeriv_congr_left {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g h : PlaneCoord → ℝ} (e : f =ᵐ[volume.restrict U] g) (H : chartWeakDeriv U v g h) :
    chartWeakDeriv U v f h := by
  refine ⟨(locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK => ?_, H.2.1,
    fun φ hφ => ?_⟩
  · exact (H.1.integrableOn_compact_subset hKU hK).congr
      (ae_restrict_of_ae_restrict_of_subset hKU e.symm)
  · rw [← H.2.2 φ hφ]
    exact integral_congr_ae (e.mono fun x hx => by simp only [hx])

theorem jet_first {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k 2 f G)
    (d : Fin 2) : chartWeakDeriv U (planeDir d) f (G (firstIndex d)) := by
  have hw : chartDirectionWord (firstIndex d) = [planeDir d] := by
    fin_cases d <;> rfl
  have h := (hG _ (firstIndex_mem hk d)).1
  unfold chartWeakDerivMulti at h
  rw [hw] at h
  obtain ⟨g, hfg, hd⟩ := h
  change f =ᵐ[volume.restrict U] g at hfg
  exact weakDeriv_congr_left hU hfg hd

theorem eLpNorm_le_norm {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k 2 f G) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices k) :
    eLpNorm (G ab) 2 (volume.restrict U) ≤ ENNReal.ofReal (chartSobolevNorm U k 2 f) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpow : chartSobolevNormPow U k 2 f = chartJetNormPow U k 2 G :=
    weakJetNormAgreement_ae U hU k 2 f G hG
  have hfin : chartJetNormPow U k 2 G ≠ ⊤ := by
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.2 fun cd hcd => ?_).ne
    have := (hG cd hcd).2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_nnnorm two_ne_zero ENNReal.two_ne_top, h2] at this
    rw [h2]
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 this
  have hE : chartSobolevENorm U k 2 f ≠ ⊤ := by
    unfold chartSobolevENorm
    rw [hpow, h2]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  unfold chartSobolevNorm
  rw [ENNReal.ofReal_toReal hE]
  unfold chartSobolevENorm
  rw [hpow, eLpNorm_eq_lintegral_rpow_nnnorm two_ne_zero ENNReal.two_ne_top, h2]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  unfold chartJetNormPow
  rw [h2]
  exact Finset.single_le_sum (f := fun cd => ∫⁻ x in U, (‖G cd x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
    (fun _ _ => zero_le _) hab

theorem alongNorm_nonneg' {X : FloerCylinderInput} (c : FloerNormChoice X) (m : ℕ) (δ : ℝ)
    (f : FloerAlong X) : 0 ≤ c.alongNorm m δ f := by
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_)
    (Finset.sum_nonneg fun b _ => ENNReal.toReal_nonneg)
  exact Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg

/-- The principal part is continuous in the value and the first derivative. -/
theorem continuous_value {F : FloerCylinderInput} (C : FloerConnectionData F) (a : F.target.M)
    (z : ℝ × ℝ) (du : (ℝ × ℝ) →L[ℝ] F.target.E) (w : ℝ × ℝ) :
    Continuous fun q : F.target.E × F.target.E × F.target.E =>
      floerPrincipalValue C .trajectory a z q.1 du
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight q.2.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight q.2.2) w := by
  unfold floerPrincipalValue floerPrincipalTensor cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply]
  fun_prop

/-- **The weak equation is closed** under convergence in the source and target norms. -/
theorem weakEquation_of_tendsto :
    ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
      (cs ct : FloerNormChoice x.raw) (ξs : ℕ → FloerAlong x.raw) (ηs : ℕ → FloerForms x.raw)
      (ξ : FloerAlong x.raw) (η : FloerForms x.raw),
      (∀ n, ξs n ∈ cs.sourceCarrier) → (∀ n, ηs n ∈ ct.targetCarrier) →
      ξ ∈ cs.sourceCarrier → η ∈ ct.targetCarrier →
      Filter.Tendsto (fun n => cs.sourceNorm (ξs n - ξ)) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => ct.targetNorm (ηs n - η)) Filter.atTop (nhds 0) →
      (∀ n, FloerWeakEquation C .trajectory (ξs n) (ηs n)) →
      FloerWeakEquation C .trajectory ξ η := by
  intro x C cs ct ξs ηs ξ η hξs hηs hξ hη hts htt heq P
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  have hk1 : 1 ≤ x.raw.k := by omega
  -- a subsequence with summable errors
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop, cs.sourceNorm (ξs n - ξ) ≤ (1 / 2 : ℝ) ^ j ∧
      ct.targetNorm (ηs n - η) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
      with n h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have hsemi := Seminorm.alongSeminorm x cs x.raw.k
  have hdiff : ∀ n, ξs n - ξ ∈ cs.sourceCarrier := by
    intro n
    have h1 := (hsemi.2.2.1 (-1) ξ hξ).1
    have h2 := (hsemi.2.1 (ξs n) (hξs n) _ h1).1
    rw [neg_one_smul, ← sub_eq_add_neg] at h2
    exact h2
  have hcv : ∀ᵐ y : PlaneCoord, Tendsto (fun j => (ξs (φ j) - ξ) y) atTop (𝓝 0) :=
    hsemi.2.2.2 (fun j => ξs (φ j) - ξ) (fun j => hdiff _) (fun j => (hφ j).1)
  -- the two components of the forms
  have hsemi1 := Seminorm.alongSeminorm x ct (x.raw.k - 1)
  have hcomp : ∀ (ζ : FloerForms x.raw), ζ ∈ ct.targetCarrier → ∀ d : Fin 2,
      (fun y => ζ y (planeDir d)) ∈ {f : FloerAlong x.raw | IsPeriodicAE f ∧
        x.raw.IsLocalSobolev (x.raw.k - 1) f ∧ ∀ b, IsFloerTail (x.raw.k - 1) x.raw.δ ct.cut
          (x.raw.tubeExpr b (ct.tube b) f)} := by
    intro ζ hζ d
    refine ⟨?_, (hζ.2.2 d).1, (hζ.2.2 d).2⟩
    filter_upwards [hζ.1] with y hy
    rw [hy]
  have hηcv : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      Tendsto (fun j => (ηs (φ j) y - η y) (planeDir d)) atTop (𝓝 0) := by
    intro d
    refine hsemi1.2.2.2 (fun j y => (ηs (φ j) y - η y) (planeDir d)) (fun j => ?_) (fun j => ?_)
    · have h1 := (hsemi1.2.2.1 (-1) _ (hcomp η hη d)).1
      have h2 := (hsemi1.2.1 _ (hcomp _ (hηs (φ j)) d) _ h1).1
      have e : (fun y => (ηs (φ j) y - η y) (planeDir d)) =
          (fun y => ηs (φ j) y (planeDir d)) + (-1 : ℝ) • fun y => η y (planeDir d) := by
        funext y
        simp [sub_eq_add_neg]
      change (fun y => (ηs (φ j) y - η y) (planeDir d)) ∈ _
      rw [e]
      exact h2
    · refine le_trans ?_ (hφ j).2
      exact Finset.single_le_sum (f := fun d : Fin 2 => ct.alongNorm (x.raw.k - 1) x.raw.δ
        (fun y => (ηs (φ j) - η) y (planeDir d)))
        (fun d _ => alongNorm_nonneg' ct _ _ _) (Finset.mem_univ d)
  -- a first jet of the limit in the patch
  obtain ⟨U0, _, hj0⟩ := (heq 0 P).1
  have hsobξ : ∀ i : Fin P.dim, IsChartSobolev P.region x.raw.k 2 (fun y => P.expr ξ y i) :=
    hξ.2.1 P
  choose Gξ hGξ using hsobξ
  let V : FloerColumns x.raw := fun d y => P.frame.symm (fun i => Gξ i (firstIndex d) y)
  have hVjet : P.WeakColumns (P.vCoord ξ) V := by
    intro d i
    have h := jet_first P.isOpen_region hk1 (hGξ i) d
    have e2 : (fun y => P.frame (V d y) i) = Gξ i (firstIndex d) := by
      funext y
      exact congrFun (P.frame.apply_symm_apply _) i
    rw [e2]
    exact h
  refine ⟨⟨U0, V, hj0.1, hVjet⟩, fun U V' hjet => ?_⟩
  -- jets of the differences
  have hsobD : ∀ j (i : Fin P.dim), IsChartSobolev P.region x.raw.k 2
      (fun y => P.expr (ξs (φ j) - ξ) y i) := fun j => (hdiff (φ j)).2.1 P
  choose Gd hGd using hsobD
  obtain ⟨Cp, hCp, hbound⟩ := Bound.patchBound x cs x.raw.k (by omega) le_rfl P
  have hDcv : ∀ (d : Fin 2) (i : Fin P.dim), ∀ᵐ y ∂(volume.restrict P.region),
      Tendsto (fun j => Gd j i (firstIndex d) y) atTop (𝓝 0) := by
    intro d i
    have hm := firstIndex_mem hk1 d
    obtain ⟨M, hM⟩ : ∃ M : ℕ, Cp < 2 ^ M := pow_unbounded_of_one_lt Cp one_lt_two
    have hb : ∀ j, eLpNorm (Gd (j + M) i (firstIndex d)) 2 (volume.restrict P.region) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      intro j
      refine (eLpNorm_le_norm P.isOpen_region (hGd (j + M) i) hm).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1 : chartSobolevNorm P.region x.raw.k 2
            (fun y => P.expr (ξs (φ (j + M)) - ξ) y i) ≤
          chartSobolevNormVec P.region x.raw.k 2 (P.expr (ξs (φ (j + M)) - ξ)) :=
        Finset.single_le_sum (f := fun i : Fin P.dim => chartSobolevNorm P.region x.raw.k 2
          fun y => P.expr (ξs (φ (j + M)) - ξ) y i) (fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_univ i)
      have h2 := hbound _ (hdiff (φ (j + M))).1 (hdiff (φ (j + M))).2.1 (hdiff (φ (j + M))).2.2
      have h3 : cs.alongNorm x.raw.k x.raw.δ (ξs (φ (j + M)) - ξ) ≤ (1 / 2 : ℝ) ^ (j + M) :=
        (hφ (j + M)).1
      calc _ ≤ Cp * (1 / 2 : ℝ) ^ (j + M) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hCp))
        _ ≤ 2 ^ M * (1 / 2 : ℝ) ^ (j + M) := mul_le_mul_of_nonneg_right hM.le (by positivity)
        _ = (1 / 2 : ℝ) ^ j := by
            rw [pow_add, mul_left_comm, ← mul_pow]
            norm_num
    have h := Seminorm.ae_tendsto_zero_of_eLpNorm (volume.restrict P.region)
      (fun j => Gd (j + M) i (firstIndex d))
      (fun j => (hGd (j + M) i _ hm).2.aestronglyMeasurable) hb
    filter_upwards [h] with y hy
    exact (tendsto_add_atTop_iff_nat M).1 hy
  let Vj : ℕ → FloerColumns x.raw := fun j d y =>
    V' d y + P.frame.symm (fun i => Gd j i (firstIndex d) y)
  have hVj : ∀ j, P.IsFirstJet (ξs (φ j)) U (Vj j) := by
    intro j
    refine ⟨hjet.1, fun d i => ?_⟩
    have h := Seminorm.weakDeriv_add P.isOpen_region (hjet.2 d i)
      (jet_first P.isOpen_region hk1 (hGd j i) d)
    have e1 : (fun y => P.frame (P.vCoord (ξs (φ j)) y) i) =
        fun y => P.frame (P.vCoord ξ y) i + P.expr (ξs (φ j) - ξ) y i := by
      funext y
      have hs : ξs (φ j) = ξ + (ξs (φ j) - ξ) := by abel
      have he := Seminorm.expr_add P ξ (ξs (φ j) - ξ) y
      rw [← hs] at he
      exact congrFun he i
    have e2 : (fun y => P.frame (Vj j d y) i) =
        fun y => P.frame (V' d y) i + Gd j i (firstIndex d) y := by
      funext y
      change P.frame (V' d y + P.frame.symm (fun i => Gd j i (firstIndex d) y)) i = _
      rw [map_add, P.frame.apply_symm_apply]
      rfl
    rw [e1, e2]
    exact h
  have hform : ∀ j, ∀ᵐ y ∂(volume.restrict P.region), ∀ v : PlaneCoord,
      x.raw.toCoords P.base (x.raw.liftMap y) (ηs (φ j) y v) =
        floerPrincipalValue C .trajectory P.base (floerTS y) (P.vCoord (ξs (φ j)) y)
          (FloerColumns.atPoint (F := x.raw) U y) (FloerColumns.atPoint (F := x.raw) (Vj j) y)
          (floerTS v) :=
    fun j => (heq (φ j) P).2 U (Vj j) (hVj j)
  filter_upwards [ae_all_iff.2 hform, ae_restrict_of_ae hcv, ae_restrict_of_ae (hηcv 0),
    ae_restrict_of_ae (hηcv 1), ae_all_iff.2 (fun d => ae_all_iff.2 (hDcv d))] with y hf hξy h0 h1 hD
  intro v
  -- the values
  have hξt : Tendsto (fun j => ξs (φ j) y) atTop (𝓝 (ξ y)) :=
    tendsto_sub_nhds_zero_iff.1 hξy
  have hvt : Tendsto (fun j => P.vCoord (ξs (φ j)) y) atTop (𝓝 (P.vCoord ξ y)) :=
    ((x.raw.toCoords P.base (x.raw.liftMap y)).continuous.tendsto _).comp hξt
  have hVt : ∀ d : Fin 2, Tendsto (fun j => Vj j d y) atTop (𝓝 (V' d y)) := by
    intro d
    have hz : Tendsto (fun j => (fun i => Gd j i (firstIndex d) y : Fin P.dim → ℝ)) atTop
        (𝓝 0) := tendsto_pi_nhds.2 fun i => hD d i
    have h := (P.frame.symm.continuous.tendsto 0).comp hz
    rw [map_zero] at h
    simpa using h.const_add (V' d y)
  have hηt : Tendsto (fun j => ηs (φ j) y v) atTop (𝓝 (η y v)) := by
    have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext i
      fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    have ht : ∀ d : Fin 2, Tendsto (fun j => ηs (φ j) y (planeDir d)) atTop
        (𝓝 (η y (planeDir d))) := by
      intro d
      refine tendsto_sub_nhds_zero_iff.1 ?_
      have hd : Tendsto (fun j => (ηs (φ j) y - η y) (planeDir d)) atTop (𝓝 0) := by
        fin_cases d
        · exact h0
        · exact h1
      exact hd
    have hsum := ((ht 0).const_smul (v 0)).add ((ht 1).const_smul (v 1))
    have hlin : ∀ L : PlaneCoord →L[ℝ] x.raw.target.E,
        L v = v 0 • L (planeDir 0) + v 1 • L (planeDir 1) := by
      intro L
      conv_lhs => rw [hv]
      rw [_root_.map_add, _root_.map_smul, _root_.map_smul]
    rw [hlin (η y)]
    exact hsum.congr fun j => (hlin (ηs (φ j) y)).symm
  have hL : Tendsto (fun j => x.raw.toCoords P.base (x.raw.liftMap y) (ηs (φ j) y v)) atTop
      (𝓝 (x.raw.toCoords P.base (x.raw.liftMap y) (η y v))) :=
    ((x.raw.toCoords P.base (x.raw.liftMap y)).continuous.tendsto _).comp hηt
  have hR := ((continuous_value C P.base (floerTS y) (FloerColumns.atPoint (F := x.raw) U y)
    (floerTS v)).tendsto (P.vCoord ξ y, V' 0 y, V' 1 y)).comp
    (hvt.prod_mk_nhds ((hVt 0).prod_mk_nhds (hVt 1)))
  exact tendsto_nhds_unique hL (hR.congr fun j => (hf j v).symm)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Closed

end
