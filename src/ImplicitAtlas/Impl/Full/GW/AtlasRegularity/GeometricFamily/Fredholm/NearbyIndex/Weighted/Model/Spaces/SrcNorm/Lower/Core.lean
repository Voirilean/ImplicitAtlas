import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Ordered
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Jets
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport
import ImplicitAtlas.Specs.Full.EL.SectionBanach

/-!
# Core Disk Norm Bound and General `HasCovJet` → `chartSobolevNormVec` Estimate

1. Proves `weightedIntegral_le_chartSobolevNormVec_sq`: on any open set `U`, the unweighted
   `HasCovJet` squared integral of `f` is bounded by a `k`-dependent constant times
   `(chartSobolevNormVec U k 2 f) ^ 2`.
2. Proves that for every core disk chart `.inl i`, `puncturedCore (.inl i) = disk 1`.
3. Bounds each core disk contribution `a i` by `C(k) * (puncturedSobolevNorm ... ) ^ 2` and
   establishes `IsChartSobolevVec (puncturedCore (.inl i)) k 2 ((A.srcMap w ξ).1 (.inl i))`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open MeasureTheory Set

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

/-! ### General `L²` and `HasCovJet` to `chartSobolevNormVec` bridge -/

lemma integrable_sq_of_memℒp {μ : Measure PlaneCoord} {g : PlaneCoord → ℝ}
    (hg : Memℒp g 2 μ) :
    Integrable (fun x => (g x) ^ 2) μ := by
  have h : Integrable (fun x => ‖g x‖ ^ (2 : ℝ≥0∞).toReal) μ :=
    hg.integrable_norm_rpow (by norm_num) (by norm_num)
  exact h.congr (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])

lemma integral_sq_eq_eLpNorm_sq {μ : Measure PlaneCoord} {g : PlaneCoord → ℝ}
    (hg : Memℒp g 2 μ) :
    ∫ x, (g x) ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hint : Integrable (fun x => (g x) ^ 2) μ := integrable_sq_of_memℒp hg
  have hlint : ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (g x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    have h1 : (‖g x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖g x‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hel : eLpNorm g 2 μ = (ENNReal.ofReal (∫ x, (g x) ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2]
    simpa [enorm_eq_nnnorm] using congrArg (· ^ (1 / 2 : ℝ)) hlint
  have hnn : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [hel, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]

lemma sum_sq_le_sq_sum_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, (f a) ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∑ b ∈ s, f b := Finset.sum_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hih := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    nlinarith

/-- On any open set `U`, the unweighted `HasCovJet` energy integral is bounded by
`(2 ^ (k + 1) : ℝ) * (chartSobolevNormVec U k 2 f) ^ 2`. -/
theorem weightedIntegral_le_chartSobolevNormVec_sq {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k f J) (hsob : IsChartSobolevVec U k 2 f) :
    IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J x j) ^ 2) U volume ∧
    ∫ x in U, ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J x j) ^ 2 ≤
      ((2 : ℝ) ^ (k + 1)) * (chartSobolevNormVec U k 2 f) ^ 2 := by
  choose G hG using hsob
  have hord : HasCovJet U 0 k f (fun w x m => G m (degree w) x) := orderedJet hU hG
  have hword_ae : ∀ w : List (Fin 2), w.length ≤ k →
      J w =ᵐ[volume.restrict U] (fun x m => G m (degree w) x) :=
    fun w hw => wordUnique hU w (hJ w hw) (hord w hw)
  have hf_ae : ∀ m : ι, (fun x => f x m) =ᵐ[volume.restrict U] G m (0, 0) :=
    fun m => (hG m (0, 0) (by simp [chartMultiIndices])).1
  have hG_int : ∀ m : ι, ∀ ab ∈ chartMultiIndices k,
      IntegrableOn (fun x => (G m ab x) ^ 2) U volume := fun m ab hab =>
    integrable_sq_of_memℒp (hG m ab hab).2
  have hG_sq_le : ∀ m : ι, ∀ ab ∈ chartMultiIndices k,
      ∫ x in U, (G m ab x) ^ 2 ≤ (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 := by
    intro m ab hab
    have hle := le_cnorm hU ⟨G m, hG m⟩ (fun ab' hab' => (hG m ab' hab').1) hab
    rw [integral_sq_eq_eLpNorm_sq (hG m ab hab).2]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle.2 2
  have hterm : ∀ j ∈ Finset.range (k + 1),
      IntegrableOn (fun x => (pieceJets 0 f J x j) ^ 2) U volume ∧
      ∫ x in U, (pieceJets 0 f J x j) ^ 2 ≤
        ((2 : ℝ) ^ j) * ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      have hae : (fun x => (pieceJets 0 f J x 0) ^ 2) =ᵐ[volume.restrict U]
          (fun x => ∑ m : ι, (G m (0, 0) x) ^ 2) := by
        have hall : ∀ᵐ x ∂(volume.restrict U), ∀ m : ι, f x m = G m (0, 0) x :=
          ae_all_iff.mpr hf_ae
        filter_upwards [hall] with x hx
        rw [pieceJets_sq_zero']
        exact Finset.sum_congr rfl fun m _ => by rw [hx m]
      have hint : IntegrableOn (fun x => ∑ m : ι, (G m (0, 0) x) ^ 2) U volume :=
        integrable_finset_sum _ fun m _ => hG_int m (0, 0) (by simp [chartMultiIndices])
      refine ⟨hint.congr_fun_ae hae.symm, ?_⟩
      rw [integral_congr_ae hae, integral_finset_sum _ fun m _ =>
        hG_int m (0, 0) (by simp [chartMultiIndices])]
      simp only [pow_zero, one_mul]
      exact Finset.sum_le_sum fun m _ => hG_sq_le m (0, 0) (by simp [chartMultiIndices])
    | succ n =>
      have hae_u : ∀ u : Fin (n + 1) → Fin 2,
          (fun x => ∑ m : ι, (J (List.ofFn u) x m) ^ 2) =ᵐ[volume.restrict U]
          (fun x => ∑ m : ι, (G m (degree (List.ofFn u)) x) ^ 2) := by
        intro u
        have hw : (List.ofFn u).length ≤ k := by simpa using hjk
        filter_upwards [hword_ae (List.ofFn u) hw] with x hx
        exact Finset.sum_congr rfl fun m _ => by rw [congrFun hx m]
      have hae : (fun x => (pieceJets 0 f J x (n + 1)) ^ 2) =ᵐ[volume.restrict U]
          (fun x => ∑ u : Fin (n + 1) → Fin 2, ∑ m : ι, (G m (degree (List.ofFn u)) x) ^ 2) := by
        have hall := ae_all_iff.mpr hae_u
        filter_upwards [hall] with x hx
        rw [pieceJets_sq_succ']
        exact Finset.sum_congr rfl fun u _ => hx u
      have hint_u : ∀ u : Fin (n + 1) → Fin 2,
          IntegrableOn (fun x => ∑ m : ι, (G m (degree (List.ofFn u)) x) ^ 2) U volume := by
        intro u
        have hmem : degree (List.ofFn u) ∈ chartMultiIndices k :=
          degree_mem (by simpa using hjk)
        exact integrable_finset_sum _ fun m _ => hG_int m _ hmem
      have hint : IntegrableOn
          (fun x => ∑ u : Fin (n + 1) → Fin 2, ∑ m : ι, (G m (degree (List.ofFn u)) x) ^ 2)
          U volume :=
        integrable_finset_sum _ fun u _ => hint_u u
      refine ⟨hint.congr_fun_ae hae.symm, ?_⟩
      rw [integral_congr_ae hae, integral_finset_sum _ fun u _ => hint_u u]
      have hle_u : ∀ u : Fin (n + 1) → Fin 2,
          ∫ x in U, (∑ m : ι, (G m (degree (List.ofFn u)) x) ^ 2) ≤
            ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 := by
        intro u
        have hmem : degree (List.ofFn u) ∈ chartMultiIndices k :=
          degree_mem (by simpa using hjk)
        rw [integral_finset_sum _ fun m _ => hG_int m _ hmem]
        exact Finset.sum_le_sum fun m _ => hG_sq_le m _ hmem
      calc ∑ u : Fin (n + 1) → Fin 2, ∫ x in U, ∑ m : ι, (G m (degree (List.ofFn u)) x) ^ 2
          ≤ ∑ _u : Fin (n + 1) → Fin 2, ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 :=
            Finset.sum_le_sum fun u _ => hle_u u
        _ = ((Fintype.card (Fin (n + 1) → Fin 2) : ℝ)) *
              ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((2 : ℝ) ^ (n + 1)) * ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 := by
            simp
  refine ⟨integrable_finset_sum _ fun j hj => (hterm j hj).1, ?_⟩
  rw [integral_finset_sum _ fun j hj => (hterm j hj).1]
  have hsum_le : ∑ j ∈ Finset.range (k + 1), ∫ x in U, (pieceJets 0 f J x j) ^ 2 ≤
      (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j) *
        ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => (hterm j hj).2
  have hgeom : ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) := by
    have h := geom_sum_mul (2 : ℝ) (k + 1)
    linarith
  have hsq : ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 ≤
      (chartSobolevNormVec U k 2 f) ^ 2 := by
    unfold chartSobolevNormVec
    exact sum_sq_le_sq_sum_nonneg Finset.univ fun m _ => ENNReal.toReal_nonneg
  have hnn : 0 ≤ ∑ m : ι, (chartSobolevNorm U k 2 (fun x => f x m)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hsum_le.trans (mul_le_mul hgeom hsq hnn (by positivity))

/-! ### Core disk punctured core equals `disk 1` and norm bound -/

lemma puncturedCore_inl_eq_disk {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl i) = disk 1 := by
  ext y
  constructor
  · exact fun hy => hy.1
  · intro hy1
    refine ⟨hy1, ?_⟩
    rintro ⟨_, ⟨e, rfl⟩, w, hw_exc, heq⟩
    have hcore := hg.2.1.2 p hp
    have hdisj := hcore.2.2.1
    have hy2 : y ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hy1
    have hpos_mem : g.c.pos p i y ∈ g.c.disks p 2 := ⟨i, y, hy2, rfl⟩
    have hw_norm : ‖w‖ ≤ Real.exp (-2) := by
      change w ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) at hw_exc
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_exc
    have hw_disk : w ∈ disk 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hw_norm (Real.exp_lt_one_iff.mpr (by norm_num))
    have hν_eq : g.c.pos p i y =
        g.c.pair p e.1.1 (if e.1.2 then (planeToC w, 0) else (0, planeToC w)) := by
      have h1 : (g.D.norm p).ν (nodeDiscMap hg hp e w) = (g.D.norm p).ν (g.c.patch p i y) :=
        congrArg (g.D.norm p).ν heq
      rw [nodeDiscMap_nu hg hp e hw_disk] at h1
      exact h1.symm
    have hmid_mem : g.c.pos p i y ∈ g.c.middle p (Real.exp (-1)) := by
      refine ⟨e.1.1, (if e.1.2 then (planeToC w, 0) else (0, planeToC w)), ?_, hν_eq.symm⟩
      have hlt : ‖planeToC w‖ < Real.exp (-1) := by
        rw [norm_planeToC]
        exact lt_of_le_of_lt hw_norm (Real.exp_lt_exp.mpr (by norm_num))
      cases hb : e.1.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ann, mem_setOf_eq, zero_mul, e.2,
          norm_zero, Real.exp_pos, hlt, and_self]
      · simp only [hb, ↓reduceIte, ann, mem_setOf_eq, mul_zero, e.2,
          norm_zero, Real.exp_pos, hlt, and_self]
    exact Set.disjoint_left.mp hdisj hpos_mem hmid_mem

lemma srcMap_inl_eq_coreField {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (ξ : ↥(FrozenSubspace w p)) (i : Fin g.c.m) {y : PlaneCoord}
    (hy : y ∈ disk 2) :
    ((modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inl i) y =
      g.coreField p (w.fld p ξ.1) i y := by
  change g.frame i ((coreDiskChart hg hp i) ((coreDiskChart hg hp i).symm y))
      (w.fld p ξ.1 ((g.D.norm p).ν ((coreDiskChart hg hp i).symm y))) =
    g.frame i y (w.fld p ξ.1 (g.c.pos p i y))
  rw [(coreDiskChart hg hp i).right_inv hy]
  rfl

lemma core_isChartSobolevVec_and_bound {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (ξ : ↥(FrozenSubspace w p)) (i : Fin g.c.m) {r : ℝ}
    (hcomp : CompactSq g.D.k (g.coreField p (w.fld p ξ.1) i) r) :
    let A := modelWeightedAtlasData hg hp
    IsChartSobolevVec (A.dummyData.puncturedCore (.inl i)) g.D.k 2 ((A.srcMap w ξ).1 (.inl i)) ∧
    r ≤ ((2 : ℝ) ^ (g.D.k + 1)) *
      (A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1) ^ 2 := by
  intro A
  rcases hcomp with ⟨hcont, J, hJ, hW⟩
  obtain ⟨hint, hr⟩ := compactSq_data hW
  have hJ1 : HasCovJet (disk 1) 0 g.D.k (g.coreField p (w.fld p ξ.1) i) J :=
    hasCovJet_mono unitDisk_subset Metric.isOpen_ball.measurableSet hJ
  have hsob_core : IsChartSobolevVec (disk 1) g.D.k 2 (g.coreField p (w.fld p ξ.1) i) :=
    fun m => (isChartSobolev_of_hasCovJet Metric.isOpen_ball
      (hcont.mono unitDisk_subset) hJ1 hint m).1
  have hEqOn : ∀ y ∈ disk 1,
      (A.srcMap w ξ).1 (.inl i) y = g.coreField p (w.fld p ξ.1) i y :=
    fun y hy => srcMap_inl_eq_coreField w hg hp ξ i (unitDisk_subset hy)
  have hpcore : A.dummyData.puncturedCore (.inl i) = disk 1 :=
    puncturedCore_inl_eq_disk hg hp i
  have hsob_src : IsChartSobolevVec (disk 1) g.D.k 2 ((A.srcMap w ξ).1 (.inl i)) := by
    intro m
    obtain ⟨G, hG⟩ := hsob_core m
    have hae : (fun y => g.coreField p (w.fld p ξ.1) i y m) =ᵐ[volume.restrict (disk 1)]
        (fun y => (A.srcMap w ξ).1 (.inl i) y m) :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy => by
        dsimp only; rw [hEqOn y hy]
    exact ⟨G, (hasChartWeakJet_congr hae G).mp hG⟩
  have hnorm_eq : chartSobolevNormVec (disk 1) g.D.k 2 (g.coreField p (w.fld p ξ.1) i) =
      chartSobolevNormVec (A.dummyData.puncturedCore (.inl i)) g.D.k 2
        ((A.srcMap w ξ).1 (.inl i)) := by
    rw [hpcore]
    exact (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.chartSobolevNormVec_eq_of_eq_on
      Metric.isOpen_ball g.D.k hEqOn).symm
  refine ⟨hpcore ▸ hsob_src, ?_⟩
  have hbd := (weightedIntegral_le_chartSobolevNormVec_sq Metric.isOpen_ball hJ1 hsob_core).2
  change ∫ x in disk 1, _ ≤ ((2 : ℝ) ^ (g.D.k + 1)) *
    chartSobolevNormVec (disk 1) g.D.k 2 (g.coreField p (w.fld p ξ.1) i) ^ 2 at hbd
  rw [← hr, hnorm_eq] at hbd
  have hsingle : chartSobolevNormVec (A.dummyData.puncturedCore (.inl i)) g.D.k 2
      ((A.srcMap w ξ).1 (.inl i)) ≤
      A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1 :=
    Finset.single_le_sum
      (f := fun a : ModelChart g p =>
        chartSobolevNormVec (A.dummyData.puncturedCore a) g.D.k 2 ((A.srcMap w ξ).1 a))
      (fun a _ => cnorm_nonneg _ _ _) (Finset.mem_univ (Sum.inl i : ModelChart g p))
  exact hbd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cnorm_nonneg _ _ _) hsingle 2) (by positivity))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower
