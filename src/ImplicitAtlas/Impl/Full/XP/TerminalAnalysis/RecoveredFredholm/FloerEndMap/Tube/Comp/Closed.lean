import Mathlib
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

/-- A single weak star cluster point of the duals of bounded Hilbert
vectors, represented by Riesz. Every genuinely converging scalar
inner-product sequence retains its limit at that same vector. -/
theorem boundedHilbertCluster {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (q : ℕ → H) (R : ℝ) (hb : ∀ n, ‖q n‖ ≤ R) :
    ∃ Q : H, ‖Q‖ ≤ R ∧ ∀ (v : H) (c : ℝ),
      Tendsto (fun n => ⟪q n, v⟫_ℝ) atTop (𝓝 c) → ⟪Q, v⟫_ℝ = c := by
  let w : ℕ → WeakDual ℝ H := fun n =>
    WeakDual.toNormedDual.symm (InnerProductSpace.toDual ℝ H (q n))
  let B : Set (WeakDual ℝ H) := WeakDual.toNormedDual ⁻¹' Metric.closedBall 0 R
  have hB : IsCompact B := WeakDual.isCompact_closedBall ℝ (0 : NormedSpace.Dual ℝ H) R
  have hw (n : ℕ) : w n ∈ B := by
    change dist (WeakDual.toNormedDual (w n)) 0 ≤ R
    simpa [w, dist_zero_right] using hb n
  have hmap : Filter.map w atTop ≤ Filter.principal B :=
    tendsto_principal.mpr (Eventually.of_forall hw)
  obtain ⟨x, hxB, hxc⟩ := hB.exists_clusterPt hmap
  let Q : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toNormedDual x)
  have hxnorm : ‖WeakDual.toNormedDual x‖ ≤ R := by
    change dist (WeakDual.toNormedDual x) 0 ≤ R at hxB
    simpa [dist_zero_right] using hxB
  refine ⟨Q, ?_, ?_⟩
  · simpa [Q] using hxnorm
  · intro v c ht
    have hvn (n : ℕ) : w n v = ⟪q n, v⟫_ℝ := by
      change WeakDual.toNormedDual (w n) v = _
      simp only [w, LinearEquiv.apply_symm_apply, InnerProductSpace.toDual_apply]
    have htv : Tendsto (fun z : WeakDual ℝ H => z v) (Filter.map w atTop) (𝓝 c) := by
      change Filter.map (fun z : WeakDual ℝ H => z v) (Filter.map w atTop) ≤ _
      rw [Filter.map_map]
      exact ht.congr (fun n => (hvn n).symm)
    have hc := hxc.map (WeakDual.eval_continuous v).continuousAt htv
    have heq : x v = c := by
      letI : NeBot (𝓝 (x v) ⊓ 𝓝 c) := hc
      exact tendsto_nhds_unique (f := id)
        (show Tendsto id (𝓝 (x v) ⊓ 𝓝 c) (𝓝 (x v)) from by rw [Filter.Tendsto, Filter.map_id]; exact inf_le_left)
        (show Tendsto id (𝓝 (x v) ⊓ 𝓝 c) (𝓝 c) from by rw [Filter.Tendsto, Filter.map_id]; exact inf_le_right)
    rw [show ⟪Q, v⟫_ℝ = WeakDual.toNormedDual x v from InnerProductSpace.toDual_symm_apply]
    exact heq


private theorem index_mem {k a b : ℕ} :
    (a, b) ∈ chartMultiIndices k ↔ a + b ≤ k := by
  simp [chartMultiIndices]
  omega


private theorem jetStep {p : ℝ≥0∞} {U : Set PlaneCoord} (hU : IsOpen U)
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


private theorem direction_compactSupport {φ : PlaneCoord → ℝ}
    (hφ : HasCompactSupport φ) (v : PlaneCoord) :
    HasCompactSupport (fun x => fderiv ℝ φ x v) := by
  apply hφ.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply support_fderiv_subset ℝ
  intro hzero
  exact hx (by simp [hzero])



private theorem innerRep {V : Set PlaneCoord} (a b : Lp ℝ 2 (volume.restrict V))
    {f g : PlaneCoord → ℝ} (hf : (a : PlaneCoord → ℝ) =ᵐ[volume.restrict V] f)
    (hg : (b : PlaneCoord → ℝ) =ᵐ[volume.restrict V] g) :
    ⟪a, b⟫_ℝ = ∫ x in V, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- The same finite Hilbert product contains every actual weak derivative. -/
private abbrev JetHilbert (V : Set PlaneCoord) (k : ℕ) :=
  PiLp 2 (fun _ : (chartMultiIndices k : Finset (ℕ × ℕ)) => Lp ℝ 2 (volume.restrict V))

private def jetSingle {V : Set PlaneCoord} {k : ℕ}
    (i : (chartMultiIndices k : Finset (ℕ × ℕ))) (u : Lp ℝ 2 (volume.restrict V)) :
    JetHilbert V k :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm (Pi.single i u)

private theorem inner_jetSingle {V : Set PlaneCoord} {k : ℕ}
    (Q : JetHilbert V k) (i : (chartMultiIndices k : Finset (ℕ × ℕ)))
    (u : Lp ℝ 2 (volume.restrict V)) :
    ⟪Q, jetSingle i u⟫_ℝ = ⟪Q i, u⟫_ℝ := by
  rw [PiLp.inner_apply]
  change (∑ j : (chartMultiIndices k : Finset (ℕ × ℕ)), ⟪Q j, Pi.single (f := fun _ : (chartMultiIndices k : Finset (ℕ × ℕ)) => Lp ℝ 2 (volume.restrict V)) i u j⟫_ℝ) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    rw [Pi.single_eq_of_ne hne, inner_zero_right]
  · simp

private theorem actualJetHilbertNorm (V : Set PlaneCoord) (k : ℕ)
    (Q : JetHilbert V k) (G : ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) 2 (volume.restrict V))
    (ha : ∀ i : (chartMultiIndices k : Finset (ℕ × ℕ)),
      (Q i : PlaneCoord → ℝ) =ᵐ[volume.restrict V] G i.val) :
    ‖Q‖ = (chartJetNormPow V k 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := by norm_num [IsSobolevExponent]
  rw [PiLp.norm_eq_of_L2, jetNorm_eq V k hp G hG]
  have hsum : (∑ i : (chartMultiIndices k : Finset (ℕ × ℕ)), ‖Q i‖ ^ 2) =
      ∑ ab ∈ chartMultiIndices k, (eLpNorm (G ab) 2 (volume.restrict V)).toReal ^ 2 := by
    calc
      _ = ∑ i : (chartMultiIndices k : Finset (ℕ × ℕ)),
          (eLpNorm (G i.val) 2 (volume.restrict V)).toReal ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Lp.norm_def, eLpNorm_congr_ae (ha i)]
      _ = _ := by
        exact Finset.sum_coe_sort (chartMultiIndices k)
          (fun ab : ℕ × ℕ => (eLpNorm (G ab) 2 (volume.restrict V)).toReal ^ 2)
  rw [hsum, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_natCast]

private theorem jetENorm_ne_top (V : Set PlaneCoord) (k : ℕ)
    (G : ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) 2 (volume.restrict V)) :
    chartJetNormPow V k 2 G ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
  apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
  unfold chartJetNormPow
  apply ENNReal.sum_ne_top.mpr
  intro ab hab
  rw [lintegral_nnnorm_rpow_eq _ (by norm_num [IsSobolevExponent])]
  exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hG ab hab).eLpNorm_ne_top

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem compositionWeakClosed (V : Set PlaneCoord) (hV : IsOpen V) (k : ℕ)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (f : PlaneCoord → ℝ) (fs : ℕ → PlaneCoord → ℝ)
    (hf : Memℒp f 2 (volume.restrict V))
    (hs : ∀ a, IsChartSobolev V k 2 (fs a))
    (hb : ∀ a, chartSobolevENorm V k 2 (fs a) ≤ C)
    (ht : Tendsto (fun a => eLpNorm (fun y => fs a y - f y) 2 (volume.restrict V))
      atTop (𝓝 0)) :
    IsChartSobolev V k 2 f ∧ chartSobolevENorm V k 2 f ≤ C := by
  classical
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  letI : CompleteSpace (Lp ℝ 2 (volume.restrict V)) := inferInstance
  let E : JetHilbert V k ≃L[ℝ]
      ((i : (chartMultiIndices k : Finset (ℕ × ℕ))) → Lp ℝ 2 (volume.restrict V)) :=
    PiLp.continuousLinearEquiv 2 ℝ _
  letI : CompleteSpace (JetHilbert V k) := by
    apply completeSpace_iff_isComplete_univ.mpr
    apply E.isUniformEmbedding.isComplete_iff.mp
    rw [Set.image_univ, E.surjective.range_eq]
    exact completeSpace_iff_isComplete_univ.mp inferInstance
  choose J hJ using hs
  let q (n : ℕ) : JetHilbert V k :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm
      (fun i => (hJ n i.val i.property).2.toLp (J n i.val))
  have hrep (n : ℕ) (i : (chartMultiIndices k : Finset (ℕ × ℕ))) :
      (q n i : PlaneCoord → ℝ) =ᵐ[volume.restrict V] J n i.val :=
    (hJ n i.val i.property).2.coeFn_toLp
  have hqb (n : ℕ) : ‖q n‖ ≤ C.toReal := by
    rw [actualJetHilbertNorm V k (q n) (J n) (fun ab hab => (hJ n ab hab).2) (hrep n)]
    have hh := hb n
    unfold chartSobolevENorm at hh
    rw [weakJetNormAgreement_ae V hV k 2 (fs n) (J n) (hJ n)] at hh
    exact ENNReal.toReal_mono hC hh
  obtain ⟨Q, hQnorm, hQ⟩ := boundedHilbertCluster q C.toReal hqb
  have h00 : (0, 0) ∈ chartMultiIndices k := index_mem.mpr (by simp)
  let i0 : (chartMultiIndices k : Finset (ℕ × ℕ)) := ⟨(0,0),h00⟩
  let F0 := hf.toLp f
  have h0rep (n : ℕ) : (q n i0 : PlaneCoord → ℝ) =ᵐ[volume.restrict V] fs n := by
    have hword : fs n =ᵐ[volume.restrict V] J n (0,0) := by
      simpa [chartWeakDerivMulti, chartDirectionWord, chartWeakDerivWord] using (hJ n (0,0) h00).1
    exact (hrep n i0).trans hword.symm
  have hdist (n : ℕ) : dist (q n i0) F0 =
      (eLpNorm (fun y => fs n y - f y) 2 (volume.restrict V)).toReal :=
    lpDist _ _ (h0rep n) hf.coeFn_toLp
  have htR : Tendsto (fun n => (eLpNorm (fun y => fs n y - f y) 2 (volume.restrict V)).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht
  have hzeroConv : Tendsto (fun n => q n i0) atTop (𝓝 F0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htR ε hε
    refine ⟨m, fun n hn => ?_⟩
    rw [hdist]
    exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hm n hn)
  have hQ0 : Q i0 = F0 := by
    let u := Q i0 - F0
    have hlim := hzeroConv.inner (𝕜 := ℝ) (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => u) atTop (𝓝 u))
    have he : Tendsto (fun n => ⟪q n, jetSingle i0 u⟫_ℝ) atTop (𝓝 ⟪F0, u⟫_ℝ) :=
      hlim.congr (fun n => (inner_jetSingle (q n) i0 u).symm)
    have h := hQ (jetSingle i0 u) _ he
    rw [inner_jetSingle] at h
    have hz : ⟪u,u⟫_ℝ = 0 := by
      change ⟪Q i0 - F0,u⟫_ℝ = 0
      rw [inner_sub_left, h, sub_self]
    rw [real_inner_self_eq_norm_sq] at hz
    have hu : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u])
    exact sub_eq_zero.mp hu
  let F (ab : ℕ × ℕ) : PlaneCoord → ℝ :=
    if h : ab ∈ chartMultiIndices k then Q ⟨ab,h⟩ else fun _ => 0
  have fEq (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      F ab = (Q ⟨ab,hab⟩ : PlaneCoord → ℝ) := dif_pos hab
  have edge (ab cd : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k)
      (hcd : cd ∈ chartMultiIndices k) (v : PlaneCoord)
      (hw : chartDirectionWord cd = v :: chartDirectionWord ab) :
      chartWeakDeriv V v (F ab) (F cd) := by
    rw [fEq ab hab, fEq cd hcd]
    let ia : (chartMultiIndices k : Finset (ℕ × ℕ)) := ⟨ab,hab⟩
    let ib : (chartMultiIndices k : Finset (ℕ × ℕ)) := ⟨cd,hcd⟩
    refine ⟨lpLocal (by norm_num) (Q ia), lpLocal (by norm_num) (Q ib), ?_⟩
    intro φ hφ
    have hφ2 : Memℒp φ 2 (volume.restrict V) :=
      (hφ.1 0).continuous.memℒp_of_hasCompactSupport hφ.2.1
    have hdφcont : Continuous (fun x => fderiv ℝ φ x v) :=
      ((hφ.1 1).continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ2 : Memℒp (fun x => fderiv ℝ φ x v) 2 (volume.restrict V) :=
      hdφcont.memℒp_of_hasCompactSupport (direction_compactSupport hφ.2.1 v)
    let u := hdφ2.toLp (fun x => fderiv ℝ φ x v)
    let w := hφ2.toLp φ
    let test := jetSingle ia u + jetSingle ib w
    have ip (P : JetHilbert V k) :
        ⟪P,test⟫_ℝ = (∫ x in V, P ia x * fderiv ℝ φ x v) +
          (∫ x in V, P ib x * φ x) := by
      simp only [test, inner_add_right, inner_jetSingle]
      rw [innerRep (P ia) u Filter.EventuallyEq.rfl hdφ2.coeFn_toLp,
        innerRep (P ib) w Filter.EventuallyEq.rfl hφ2.coeFn_toLp]
    have izero (n : ℕ) : ⟪q n,test⟫_ℝ = 0 := by
      have hd := (hJ n cd hcd).1
      change chartWeakDerivWord V (chartDirectionWord cd) (fs n) (J n cd) at hd
      rw [hw] at hd
      have hn := jetStep hV (hJ n ab hab).1 hd (q n ia) (q n ib)
        (hrep n ia) (hrep n ib) (lpLocal (by norm_num) _) (lpLocal (by norm_num) _)
      rw [ip, hn.2.2 φ hφ]
      ring
    have hlu : Tendsto (fun n => ⟪q n,test⟫_ℝ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun n => (izero n).symm)
    have h := hQ test 0 hlu
    rw [ip] at h
    change (∫ x in V, Q ia x * fderiv ℝ φ x v) = -(∫ x in V, Q ib x * φ x)
    linarith
  have words (a b : ℕ) (h : a + b ≤ k) :
      chartWeakDerivMulti V (a, b) (F (0,0)) (F (a,b)) := by
    induction a with
    | zero =>
      induction b with
      | zero => exact Filter.EventuallyEq.rfl
      | succ b ih =>
        have hb : 0 + b ≤ k := by omega
        have hw : chartDirectionWord (0,b+1) = planeDir 1 :: chartDirectionWord (0,b) := by
          simp [chartDirectionWord, List.replicate_succ]
        unfold chartWeakDerivMulti
        rw [hw]
        exact ⟨F (0,b), ih hb, edge _ _ (index_mem.mpr hb) (index_mem.mpr h) _ hw⟩
    | succ a ih =>
      have ha : a + b ≤ k := by omega
      have hw : chartDirectionWord (a+1,b) = planeDir 0 :: chartDirectionWord (a,b) := by
        simp [chartDirectionWord, List.replicate_succ]
      unfold chartWeakDerivMulti
      rw [hw]
      exact ⟨F (a,b), ih ha, edge _ _ (index_mem.mpr ha) (index_mem.mpr h) _ hw⟩
  have hFmem (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
      Memℒp (F ab) 2 (volume.restrict V) := fEq ab hab ▸ Lp.memℒp (Q ⟨ab,hab⟩)
  have hF₀ : F (0,0) =ᵐ[volume.restrict V] f := by
    rw [fEq _ h00]
    change (Q i0 : PlaneCoord → ℝ) =ᵐ[volume.restrict V] f
    rw [hQ0]
    exact hf.coeFn_toLp
  have hF : HasChartWeakJet V k 2 f F := by
    apply congrJet V k 2 (F (0,0)) f F hF₀
    intro ab hab
    exact ⟨words ab.1 ab.2 (index_mem.mp hab), hFmem ab hab⟩
  refine ⟨⟨F,hF⟩, ?_⟩
  unfold chartSobolevENorm
  rw [weakJetNormAgreement_ae V hV k 2 f F hF]
  apply (ENNReal.toReal_le_toReal (jetENorm_ne_top V k F hFmem) hC).mp
  rw [← actualJetHilbertNorm V k Q F hFmem]
  · exact hQnorm
  · intro i
    rw [fEq i.val i.property]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
