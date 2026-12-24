import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.WeakClosedGraph
import ImplicitAtlas.Specs.Full.EL.SobolevLegality

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem index_mem {k a b : ℕ} :
    (a, b) ∈ chartMultiIndices k ↔ a + b ≤ k := by
  simp [chartMultiIndices]
  omega

private theorem classNorm_eq_jet {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord →ₘ[volume.restrict U] ℝ}
    {F : ℕ × ℕ → PlaneCoord → ℝ} (hF : HasChartWeakJet U k p f F) :
    chartSobolevClassNorm U k p f = (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevClassNorm chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU k p f F hF]

private theorem subJet {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {f g : PlaneCoord →ₘ[volume.restrict U] ℝ}
    {F G : ℕ × ℕ → PlaneCoord → ℝ}
    (hF : HasChartWeakJet U k p f F) (hG : HasChartWeakJet U k p g G) :
    HasChartWeakJet U k p (f - g : PlaneCoord →ₘ[volume.restrict U] ℝ)
      (fun ab x => F ab x - G ab x) := by
  apply congrJet U k p _ _ _ (AEEqFun.coeFn_sub f g).symm
  simpa only [neg_one_mul, ← sub_eq_add_neg] using
    addJet U hU k p hp _ _ F _ hF (smulJet U k p (-1) g G hG)

private theorem jetStep {U : Set PlaneCoord} (hU : IsOpen U)
    {v : PlaneCoord} {w : List PlaneCoord} {f a b : PlaneCoord → ℝ}
    (ha : chartWeakDerivWord U w f a)
    (hb : chartWeakDerivWord U (v :: w) f b)
    (a' b' : Lp ℝ p (volume.restrict U))
    (ea : (a' : PlaneCoord → ℝ) =ᵐ[volume.restrict U] a)
    (eb : (b' : PlaneCoord → ℝ) =ᵐ[volume.restrict U] b)
    (la : LocallyIntegrableOn (a' : PlaneCoord → ℝ) U volume)
    (lb : LocallyIntegrableOn (b' : PlaneCoord → ℝ) U volume) :
    chartWeakDeriv U v a' b' := by
  obtain ⟨c, hc, hd⟩ := hb
  have e := weakWordUnique_ae U hU w f f a c Filter.EventuallyEq.rfl ha hc
  refine ⟨la, lb, fun φ hφ => ?_⟩
  rw [show (∫ x in U, a' x * fderiv ℝ φ x v) = ∫ x in U, c x * fderiv ℝ φ x v by
    apply integral_congr_ae
    filter_upwards [ea.trans e] with x hx
    rw [hx], hd.2.2 φ hφ]
  congr 1
  apply integral_congr_ae
  filter_upwards [eb] with x hx
  rw [hx]

private theorem lpLocal {U : Set PlaneCoord} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : Lp ℝ p (volume.restrict U)) : LocallyIntegrableOn (a : PlaneCoord → ℝ) U volume := by
  intro x hx
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall x 1
  letI : IsFiniteMeasure ((volume.restrict U).restrict K) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hK.measure_lt_top (μ := volume.restrict U)⟩
  refine ⟨K ∩ U, inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x zero_lt_one))
    self_mem_nhdsWithin, ?_⟩
  simpa only [IntegrableOn, Measure.restrict_restrict hK.isClosed.measurableSet] using
    ((Lp.memℒp a).restrict K).integrable hp

private theorem lpDist {U : Set PlaneCoord} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a b : Lp ℝ p (volume.restrict U)) {f g : PlaneCoord → ℝ}
    (ha : (a : PlaneCoord → ℝ) =ᵐ[volume.restrict U] f)
    (hb : (b : PlaneCoord → ℝ) =ᵐ[volume.restrict U] g) :
    dist a b = (eLpNorm (fun x => f x - g x) p (volume.restrict U)).toReal := by
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub a b).trans (ha.sub hb))]

set_option maxHeartbeats 1000000 in
private theorem completeClasses (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ)
    (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (u : ℕ → PlaneCoord →ₘ[volume.restrict U] ℝ)
    (hu : ∀ n, u n ∈ ChartSobolevClasses U k p)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i j, m ≤ i → m ≤ j →
      chartSobolevClassNorm U k p (u i - u j) < ε) :
    ∃ v ∈ ChartSobolevClasses U k p, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i, m ≤ i →
      chartSobolevClassNorm U k p (u i - v) < ε := by
  classical
  letI : Fact (1 ≤ p) := ⟨hp.1.le⟩
  change ∀ n, ∃ J, HasChartWeakJet U k p (u n) J at hu
  choose J hJ using hu
  let A (n : ℕ) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :=
    ((hJ n ab hab).2).toLp (J n ab)
  have aRep (n : ℕ) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      (A n ab hab : PlaneCoord → ℝ) =ᵐ[volume.restrict U] J n ab :=
    (hJ n ab hab).2.coeFn_toLp
  have closeCoord (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      CauchySeq (fun n => A n ab hab) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := hc ε hε
    refine ⟨m, fun i hi j hj => ?_⟩
    rw [lpDist _ _ (aRep i ab hab) (aRep j ab hab)]
    have hd := subJet hU hp (hJ i) (hJ j)
    have hb := (jetNormBounds U hU k p hp _ (fun cd hcd => (hd cd hcd).2)).1 ab hab
    exact hb.trans_lt ((classNorm_eq_jet hU hd) ▸ hm i j hi hj)
  have limits (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      ∃ B : Lp ℝ p (volume.restrict U), Tendsto (fun n => A n ab hab) atTop (𝓝 B) :=
    cauchySeq_tendsto_of_complete (closeCoord ab hab)
  choose B hB using limits
  have h00 : (0, 0) ∈ chartMultiIndices k := index_mem.mpr (by simp)
  let F (ab : ℕ × ℕ) : PlaneCoord → ℝ :=
    if h : ab ∈ chartMultiIndices k then B ab h else fun _ => 0
  have fEq (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      F ab = (B ab hab : PlaneCoord → ℝ) := dif_pos hab
  have edge (ab cd : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k)
      (hcd : cd ∈ chartMultiIndices k) (v : PlaneCoord)
      (hw : chartDirectionWord cd = v :: chartDirectionWord ab) :
      chartWeakDeriv U v (F ab) (F cd) := by
    rw [fEq ab hab, fEq cd hcd]
    apply weakDerivLimit U hU p hp v (fun n => A n ab hab) (fun n => A n cd hcd)
    · intro ε hε
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (hB ab hab) ε hε
      exact ⟨m, fun n hn => by
        rw [← lpDist _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl]
        exact hm n hn⟩
    · intro ε hε
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (hB cd hcd) ε hε
      exact ⟨m, fun n hn => by
        rw [← lpDist _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl]
        exact hm n hn⟩
    · intro n
      have hd := (hJ n cd hcd).1
      change chartWeakDerivWord U (chartDirectionWord cd) (u n) (J n cd) at hd
      rw [hw] at hd
      exact jetStep hU (hJ n ab hab).1 hd _ _ (aRep n ab hab) (aRep n cd hcd)
        (lpLocal hp.1.le _) (lpLocal hp.1.le _)
  have words (a b : ℕ) (h : a + b ≤ k) :
      chartWeakDerivMulti U (a, b) (F (0, 0)) (F (a, b)) := by
    induction a with
    | zero =>
      induction b with
      | zero => exact Filter.EventuallyEq.rfl
      | succ b ih =>
        have hb : 0 + b ≤ k := by omega
        have hw : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
          simp [chartDirectionWord, List.replicate_succ]
        unfold chartWeakDerivMulti
        rw [hw]
        exact ⟨F (0, b), ih hb, edge _ _ (index_mem.mpr hb) (index_mem.mpr h) _ hw⟩
    | succ a ih =>
      have ha : a + b ≤ k := by omega
      have hw : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      unfold chartWeakDerivMulti
      rw [hw]
      exact ⟨F (a, b), ih ha, edge _ _ (index_mem.mpr ha) (index_mem.mpr h) _ hw⟩
  let v : PlaneCoord →ₘ[volume.restrict U] ℝ := (B (0, 0) h00).1
  have hF : HasChartWeakJet U k p v F := by
    apply congrJet U k p (F (0, 0)) v F
    · rw [fEq _ h00]
    · intro ab hab
      exact ⟨words ab.1 ab.2 (index_mem.mp hab), fEq ab hab ▸ Lp.memℒp (B ab hab)⟩
  refine ⟨v, ⟨F, hF⟩, fun ε hε => ?_⟩
  let D (ab : ℕ × ℕ) (n : ℕ) := (eLpNorm (fun x => J n ab x - F ab x) p
    (volume.restrict U)).toReal
  have td (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      Tendsto (D ab) atTop (𝓝 0) := by
    have e (n : ℕ) : dist (A n ab hab) (B ab hab) = D ab n :=
      lpDist _ _ (aRep n ab hab) (Filter.EventuallyEq.of_eq (fEq ab hab).symm)
    have he : (fun n => dist (A n ab hab) (B ab hab)) = D ab := funext e
    have ht := (hB ab hab).dist
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => B ab hab) atTop (𝓝 (B ab hab)))
    rw [dist_self] at ht
    exact he ▸ ht
  have tsum : Tendsto (fun n => ∑ ab ∈ chartMultiIndices k, D ab n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum (chartMultiIndices k) td
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp tsum ε hε
  refine ⟨m, fun i hi => ?_⟩
  have hd := subJet hU hp (hJ i) hF
  rw [classNorm_eq_jet hU hd]
  apply ((jetNormBounds U hU k p hp _ fun ab hab => (hd ab hab).2).2).trans_lt
  exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hm i hi)

theorem chartClassBanach (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) : ChartClassBanach U k p := by
  letI : Fact (1 ≤ p) := ⟨hp.1.le⟩
  have hzero : HasChartWeakJet U k p
      ((0 : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) (fun _ _ => 0) :=
    congrJet U k p _ _ _ AEEqFun.coeFn_zero.symm (zeroJet U k p)
  have qpos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  have zeroNorm : chartSobolevClassNorm U k p 0 = 0 := by
    rw [classNorm_eq_jet hU hzero]
    simp [chartJetNormPow, ENNReal.zero_rpow_of_pos qpos,
      ENNReal.zero_rpow_of_pos (inv_pos.mpr qpos)]
  refine ⟨⟨_, hzero⟩, ?_, ?_, ?_, completeClasses U hU k p hp⟩
  · rintro f ⟨F, hF⟩ g ⟨G, hG⟩
    have hsum := congrJet U k p _ _ _ (AEEqFun.coeFn_add f g).symm
      (addJet U hU k p hp f g F G hF hG)
    refine ⟨⟨_, hsum⟩, ?_⟩
    rw [classNorm_eq_jet hU hsum, classNorm_eq_jet hU hF, classNorm_eq_jet hU hG]
    exact jetNormAdd U hU k p hp F G (fun ab hab => (hF ab hab).2) (fun ab hab => (hG ab hab).2)
  · rintro c f ⟨F, hF⟩
    have hs := congrJet U k p _ _ _ (AEEqFun.coeFn_smul c f).symm
      (smulJet U k p c f F hF)
    refine ⟨⟨_, hs⟩, ?_⟩
    rw [classNorm_eq_jet hU hs, classNorm_eq_jet hU hF]
    exact jetNormSmul U hU k p hp c F (fun ab hab => (hF ab hab).2)
  · rintro f ⟨F, hF⟩
    refine ⟨ENNReal.toReal_nonneg, fun hn => ?_, fun hf => hf ▸ zeroNorm⟩
    have h00 : (0, 0) ∈ chartMultiIndices k := index_mem.mpr (by simp)
    let a := (hF (0, 0) h00).2.toLp (F (0, 0))
    have ha : (a : PlaneCoord → ℝ) =ᵐ[volume.restrict U] F (0, 0) :=
      (hF (0, 0) h00).2.coeFn_toLp
    have hb := (jetNormBounds U hU k p hp F (fun ab hab => (hF ab hab).2)).1 (0, 0) h00
    rw [← classNorm_eq_jet hU hF, hn, ← eLpNorm_congr_ae ha, ← Lp.norm_def] at hb
    have az : a = 0 := norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    have hf : (f : PlaneCoord → ℝ) =ᵐ[volume.restrict U] F (0, 0) := (hF (0, 0) h00).1
    apply AEEqFun.ext
    exact hf.trans (ha.symm.trans (az ▸ Filter.EventuallyEq.rfl))

end ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
