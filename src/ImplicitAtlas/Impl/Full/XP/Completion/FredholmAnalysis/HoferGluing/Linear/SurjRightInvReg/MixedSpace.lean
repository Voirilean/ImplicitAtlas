import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.HalfWeight
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.RotationBase
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
# Mixed-weight Banach spaces and `halfExpWeight` Banach isomorphisms

Constructs:
1. A `FloerNormChoice` with `2 ≤ c.cut` and prescribed tube `c.tube b₀ = A` on the gluing end `b₀`.
2. Quantitative norm-comparability bounds for `mulAlongHalf b₀ (±δ)` and `mulFormsHalf b₀ (±δ)`
   between the mixed-weight norm (`0` on end `b₀`, `δ` on end `!b₀`) and the standard `δ`-weighted
   norm.
3. Complete `Carrier` structures `mixedSourceSpace` and `mixedTargetSpace`, their complete Banach
   realizations `(W₀, srcRel)` and `(Y₀, tgtRel)`, and the continuous linear equivalences
   `W₀ ≃L[ℝ] W_c` and `Y₀ ≃L[ℝ] Y_c` induced by `mulAlongHalf b₀ (-δ)` and `mulFormsHalf b₀ (-δ)`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (axisMulJet axisMulJet_weak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

/-! ### 1. Prescribed-tube `FloerNormChoice` with `2 ≤ c.cut` -/

/-- Build a `FloerNormChoice` for `m.stage.includeData.1.raw` with `2 ≤ c.cut` and
`c.tube b₀ = A`. -/
def mkTubeNormChoice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀)) :
    { c : FloerNormChoice m.stage.includeData.1.raw // 2 ≤ c.cut ∧ c.tube b₀ = A } := by
  let X := m.stage.includeData.1.raw
  let tubes : ∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b) := fun b =>
    if h : b = b₀ then h ▸ A else m.src.choice.tube b
  have h1 := eventually_inTube X.map b₀ (tubes b₀)
  have h2 := eventually_inTube X.map (!b₀) (tubes (!b₀))
  have h3 : ∀ᶠ N : ℝ in atTop, (2 : ℝ) ≤ N := eventually_ge_atTop (2 : ℝ)
  have hex : ∃ N : ℝ, 2 ≤ N ∧ ∀ b : Bool, X.map.inTube b (tubes b) N := by
    obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := ((h1.and h2).and h3).exists
    refine ⟨N, hN3, fun b => ?_⟩
    by_cases hb : b = b₀
    · subst hb; exact hN1
    · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbn; exact hN2
  let N : ℝ := Classical.choose hex
  have hN2 : 2 ≤ N := (Classical.choose_spec hex).1
  have hin : ∀ b : Bool, X.map.inTube b (tubes b) N := (Classical.choose_spec hex).2
  let c : FloerNormChoice X :=
    IndexAdd.mkNormChoice X N (by linarith) tubes hin
  refine ⟨c, hN2, ?_⟩
  change tubes b₀ = A
  simp [tubes]

/-! ### 2. Tail norm bound for `exp (α * y 1)` multiplication -/

private theorem iteratedDeriv_exp_mul (α : ℝ) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun t : ℝ => Real.exp (α * t)) s = α ^ r * Real.exp (α * s) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv r (fun t : ℝ => Real.exp (α * t)) =
        fun t => α ^ r * Real.exp (α * t) := funext ih
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ => α ^ r * Real.exp (α * t))
        (α ^ r * (Real.exp (α * s) * (α * 1))) s :=
      ((hasDerivAt_id s |>.const_mul α).exp).const_mul (α ^ r)
    rw [hd.deriv, pow_succ]
    ring

private theorem mem_multiIndices_iff' {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Multiplying a weighted tail of weight `δ` by `exp (α * y 1)` is bounded from `floerTailNorm`
at weight `δ` to `floerTailNorm` at weight `δ - α`. -/
theorem floerTailNorm_mul_exp_le {n m : ℕ} (δ α N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → Fin n → ℝ), IsFloerTail m δ N f →
      floerTailNorm m (δ - α) N (fun y i => Real.exp (α * y 1) * f y i) ≤
        C * floerTailNorm m δ N f := by
  let ψ : ℝ → ℝ := fun s => Real.exp (α * s)
  have hψ : ContDiff ℝ ∞ ψ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  let Cpow : ℝ := 1 + ∑ ab ∈ chartMultiIndices m,
    ∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) ^ 2
  have hCpow_pos : 0 < Cpow := by
    have hnn : 0 ≤ ∑ ab ∈ chartMultiIndices m,
        ∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [Cpow]; linarith
  refine ⟨Real.sqrt Cpow, Real.sqrt_pos.2 hCpow_pos, fun f hf => ?_⟩
  obtain ⟨G, hG, hfin⟩ := hf
  let G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i => axisMulJet ψ (G i)
  have hG' : FloerTailJet m N (fun y i => Real.exp (α * y 1) * f y i) G' := by
    intro i ab hab
    have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
    refine ⟨axisMulJet_weak (Seminorm.isOpen_endStrip' N) hψ
      (fun cd hcd => (hG i cd hcd).1) hmem, ?_, ?_⟩
    · intro y
      dsimp only [G', axisMulJet]
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [(hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.1 y]
    · dsimp only [G', axisMulJet]
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hder : AEStronglyMeasurable (fun y : PlaneCoord => iteratedDeriv (ab.2 - j) ψ (y 1))
          (volume.restrict (endStrip N)) := by
        have hfn : (fun y : PlaneCoord => iteratedDeriv (ab.2 - j) ψ (y 1)) =
            fun y => α ^ (ab.2 - j) * Real.exp (α * y 1) :=
          funext fun y => iteratedDeriv_exp_mul α (ab.2 - j) (y 1)
        rw [hfn]
        exact aestronglyMeasurable_const.mul
          (Real.continuous_exp.comp (continuous_const.mul
            (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      exact (aestronglyMeasurable_const.mul hder).mul
        (hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.2
  have hpow_le : floerTailJetPow m (δ - α) N G' ≤ ENNReal.ofReal Cpow * floerTailJetPow m δ N G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : ∀ ab ∈ chartMultiIndices m,
        (∫⁻ y in endPeriod N, ENNReal.ofReal ((G' i ab y) ^ 2 * Real.exp (2 * (δ - α) * y 1))) ≤
          ENNReal.ofReal (∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) ^ 2) *
          ∑ cd ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro ab hab
      have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
      set Cab : ℝ := ∑ j ∈ Finset.range (ab.2 + 1),
        ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) ^ 2 with hCab_def
      have hCab0 : 0 ≤ Cab := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpt : ∀ y : PlaneCoord,
          ENNReal.ofReal ((G' i ab y) ^ 2 * Real.exp (2 * (δ - α) * y 1)) ≤
            ENNReal.ofReal Cab * ∑ j ∈ Finset.range (ab.2 + 1),
              ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        intro y
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul hCab0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hG'eq : G' i ab y = Real.exp (α * y 1) *
            ∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y := by
          dsimp only [G', axisMulJet]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [iteratedDeriv_exp_mul]
          ring
        rw [hG'eq]
        have hcs : (∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y) ^ 2 ≤
            Cab * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have hexp_comb : (Real.exp (α * y 1)) ^ 2 * Real.exp (2 * (δ - α) * y 1) =
            Real.exp (2 * δ * y 1) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        calc (Real.exp (α * y 1) * ∑ j ∈ Finset.range (ab.2 + 1),
                ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y) ^ 2 *
              Real.exp (2 * (δ - α) * y 1)
            = (∑ j ∈ Finset.range (ab.2 + 1),
                ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y) ^ 2 *
              ((Real.exp (α * y 1)) ^ 2 * Real.exp (2 * (δ - α) * y 1)) := by ring
          _ = (∑ j ∈ Finset.range (ab.2 + 1),
                ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y) ^ 2 *
              Real.exp (2 * δ * y 1) := by rw [hexp_comb]
          _ ≤ (Cab * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) *
              Real.exp (2 * δ * y 1) :=
              mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
          _ = Cab * ∑ j ∈ Finset.range (ab.2 + 1),
                (G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1) := by
              rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
      calc (∫⁻ y in endPeriod N, ENNReal.ofReal ((G' i ab y) ^ 2 * Real.exp (2 * (δ - α) * y 1)))
          ≤ ∫⁻ y in endPeriod N, ENNReal.ofReal Cab * ∑ j ∈ Finset.range (ab.2 + 1),
              ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal Cab * ∫⁻ y in endPeriod N, ∑ j ∈ Finset.range (ab.2 + 1),
              ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal Cab * ∑ j ∈ Finset.range (ab.2 + 1),
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            congr 1
            refine lintegral_finset_sum' _ fun j hj => ?_
            have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hm1 := ((hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.2.mono_measure
              (Seminorm.restrict_endPeriod_le N)).aemeasurable
            have hm2 : AEMeasurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1))
                (volume.restrict (endPeriod N)) :=
              (Real.continuous_exp.comp (continuous_const.mul
                (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aemeasurable
            exact ((hm1.pow_const 2).mul hm2).ennreal_ofReal
        _ ≤ ENNReal.ofReal Cab * ∑ cd ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            refine mul_le_mul_left' ?_ _
            have hsub : (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)) ⊆ chartMultiIndices m := by
              intro cd hcd
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hcd
              have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact mem_multiIndices_iff'.2 (by omega)
            have hinj : Set.InjOn (fun j : ℕ => (ab.1, j)) (Finset.range (ab.2 + 1) : Set ℕ) :=
              fun _ _ _ _ h => (Prod.mk.inj h).2
            rw [← Finset.sum_image (f := fun cd => ∫⁻ y in endPeriod N,
              ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1))) (fun x hx y hy h => hinj hx hy h)]
            exact Finset.sum_le_sum_of_subset hsub
    calc (∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G' i ab y) ^ 2 * Real.exp (2 * (δ - α) * y 1)))
        ≤ ∑ ab ∈ chartMultiIndices m,
            (ENNReal.ofReal (∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) ^ 2) *
            ∑ cd ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1))) :=
          Finset.sum_le_sum hterm
      _ = (∑ ab ∈ chartMultiIndices m, ENNReal.ofReal (∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) ^ 2)) *
          ∑ cd ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal Cpow *
          ∑ cd ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          refine mul_le_mul_right' ?_ _
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [Cpow]; linarith)
  rw [Seminorm.floerTailNorm_eq hG', Seminorm.floerTailNorm_eq hG]
  rw [Seminorm.floerTailJetPow_eq hG', Seminorm.floerTailJetPow_eq hG] at hpow_le
  have hq : Seminorm.jetQ m (δ - α) N G' ≤ ENNReal.ofReal (Real.sqrt Cpow) * Seminorm.jetQ m δ N G := by
    have h1 := ENNReal.rpow_le_rpow hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      FloerModels.sq_rpow_half, FloerModels.sq_rpow_half] at h1
    have hsq : ENNReal.ofReal Cpow ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt Cpow) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hCpow_pos]
    rwa [hsq] at h1
  have hGf : Seminorm.jetQ m δ N G ≠ ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG] at hfin
    intro htop
    rw [htop, sq, ENNReal.top_mul_top] at hfin
    exact lt_irrefl ⊤ hfin
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGf) hq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hto
  exact hto

/-! ### 3. Mixed-weight seminorm properties -/

/-- Periodic sections of local class `W^{m,2}` with mixed-weight tails (`0` on `b₀`, `δ` on `!b₀`). -/
def mixedAlongSet (X : FloerCylinderInput) (c : FloerNormChoice X) (m : ℕ) (b₀ : Bool) :
    Set (FloerAlong X) :=
  {ξ | IsPeriodicAE ξ ∧ X.IsLocalSobolev m ξ ∧
    ∀ b, IsFloerTail m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) ξ)}

theorem mixedAlongNorm_nonneg {X : FloerCylinderInput} (c : FloerNormChoice X) (m : ℕ) (b₀ : Bool)
    (ξ : FloerAlong X) : 0 ≤ mixedAlongNorm c m X.δ b₀ ξ :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem mixedAlongSeminorm_zero {X : FloerCylinderInput} (c : FloerNormChoice X) (m : ℕ)
    (b₀ : Bool) (f : FloerAlong X) (hf : ∀ᵐ y : PlaneCoord, f y = 0) :
    f ∈ mixedAlongSet X c m b₀ ∧ mixedAlongNorm c m X.δ b₀ f = 0 := by
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  have hper : IsPeriodicAE f := by
    filter_upwards [hf, Seminorm.ae_shift (planeDir 0) hf] with y h0 h1
    rw [h0, h1]
  have hexpr : ∀ (P : FloerPatch X) (i : Fin P.dim),
      (fun y => P.expr f y i) =ᵐ[volume.restrict P.region] fun _ => 0 := by
    intro P i
    filter_upwards [ae_restrict_of_ae hf] with y hy
    rw [Seminorm.expr_zero P f y hy]
    rfl
  have hloc : X.IsLocalSobolev m f := fun P i =>
    ⟨_, (hasChartWeakJet_congr (hexpr P i).symm _).mp (zeroJet P.region m 2)⟩
  have htail : ∀ b, FloerTailJet m c.cut (X.tubeExpr b (c.tube b) f) (fun _ _ _ => 0) := by
    intro b
    refine Seminorm.jet_zero (ae_restrict_of_ae ?_)
    filter_upwards [Seminorm.ae_reflect b hf] with y hy
    exact Seminorm.tubeExpr_zero b (c.tube b) f y hy
  have htailS : ∀ b, IsFloerTail m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) f) :=
    fun b => Seminorm.isFloerTail_iff_jetQ.2
      ⟨_, htail b, by rw [Seminorm.jetQ_zero]; exact ENNReal.zero_lt_top⟩
  refine ⟨⟨hper, hloc, htailS⟩, ?_⟩
  unfold mixedAlongNorm chartSobolevNormVec
  have h1 : ∀ j, ∑ i, chartSobolevNorm (c.patch j).region m 2
      (fun y => (c.patch j).expr f y i) = 0 := by
    intro j
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [chartSobolevNorm_congr_ae (hexpr (c.patch j) i)]
    exact chartNorm_zero _ (c.patch j).isOpen_region m 2 h2
  have h3 : ∀ b, floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) f) = 0 := by
    intro b
    rw [Seminorm.floerTailNorm_eq (htail b), Seminorm.jetQ_zero]
    rfl
  simp only [h1, h3, Finset.sum_const_zero, add_zero]

theorem mixedAlongSeminorm_add {X : FloerCylinderInput} (c : FloerNormChoice X) (m : ℕ)
    (b₀ : Bool) {f g : FloerAlong X}
    (hf : f ∈ mixedAlongSet X c m b₀) (hg : g ∈ mixedAlongSet X c m b₀) :
    f + g ∈ mixedAlongSet X c m b₀ ∧
      mixedAlongNorm c m X.δ b₀ (f + g) ≤
        mixedAlongNorm c m X.δ b₀ f + mixedAlongNorm c m X.δ b₀ g := by
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  have hper : IsPeriodicAE (f + g) := by
    filter_upwards [hf.1, hg.1] with y h1 h3
    simp only [Pi.add_apply, h1, h3]
  have hexpr : ∀ (P : FloerPatch X) (i : Fin P.dim),
      (fun y => P.expr (f + g) y i) = fun y => P.expr f y i + P.expr g y i := by
    intro P i; funext y; rw [Seminorm.expr_add]; rfl
  have hloc : X.IsLocalSobolev m (f + g) := by
    intro P i
    obtain ⟨F, hF⟩ := hf.2.1 P i
    obtain ⟨G, hG⟩ := hg.2.1 P i
    rw [hexpr P i]
    exact ⟨_, addJet P.region P.isOpen_region m 2 h2 _ _ F G hF hG⟩
  have htail : ∀ b, IsFloerTail m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) (f + g)) ∧
      floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) (f + g)) ≤
        floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) f) +
        floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) g) := by
    intro b
    obtain ⟨G, hG, hGf⟩ := Seminorm.isFloerTail_iff_jetQ.1 (hf.2.2 b)
    obtain ⟨H, hH, hHf⟩ := Seminorm.isFloerTail_iff_jetQ.1 (hg.2.2 b)
    have hsum := Seminorm.jet_add hG hH
    rw [← Seminorm.tubeExpr_add] at hsum
    have hle := Seminorm.jetQ_add_le (δ := mixedEndWeight X.δ b₀ b) hG hH
    refine ⟨Seminorm.isFloerTail_iff_jetQ.2 ⟨_, hsum,
      hle.trans_lt (ENNReal.add_lt_top.2 ⟨hGf, hHf⟩)⟩, ?_⟩
    rw [Seminorm.floerTailNorm_eq hsum, Seminorm.floerTailNorm_eq hG, Seminorm.floerTailNorm_eq hH]
    exact ENNReal.toReal_le_add hle hGf.ne hHf.ne
  refine ⟨⟨hper, hloc, fun b => (htail b).1⟩, ?_⟩
  have hN : (∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr (f + g))) ≤
      (∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f)) +
      ∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr g) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold chartSobolevNormVec
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hexpr (c.patch j) i]
    exact chartNorm_add_le _ (c.patch j).isOpen_region m 2 h2 _ _
      (hf.2.1 (c.patch j) i) (hg.2.1 (c.patch j) i)
  have hT : (∑ b : Bool, floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) (f + g))) ≤
      (∑ b : Bool, floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) f)) +
      ∑ b : Bool, floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) g) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => (htail b).2
  unfold mixedAlongNorm
  linarith

theorem mixedAlongSeminorm_smul {X : FloerCylinderInput} (c : FloerNormChoice X) (m : ℕ)
    (b₀ : Bool) (a : ℝ) {f : FloerAlong X} (hf : f ∈ mixedAlongSet X c m b₀) :
    a • f ∈ mixedAlongSet X c m b₀ ∧
      mixedAlongNorm c m X.δ b₀ (a • f) = |a| * mixedAlongNorm c m X.δ b₀ f := by
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  have hper : IsPeriodicAE (a • f) := by
    filter_upwards [hf.1] with y h1
    simp only [Pi.smul_apply, h1]
  have hexpr : ∀ (P : FloerPatch X) (i : Fin P.dim),
      (fun y => P.expr (a • f) y i) = fun y => a * P.expr f y i := by
    intro P i; funext y; rw [Seminorm.expr_smul]; rfl
  have hloc : X.IsLocalSobolev m (a • f) := by
    intro P i
    obtain ⟨F, hF⟩ := hf.2.1 P i
    rw [hexpr P i]
    exact ⟨_, smulJet P.region m 2 a _ F hF⟩
  have htail : ∀ b, IsFloerTail m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) (a • f)) ∧
      floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) (a • f)) =
        |a| * floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) f) := by
    intro b
    obtain ⟨G, hG, hGf⟩ := Seminorm.isFloerTail_iff_jetQ.1 (hf.2.2 b)
    have hs := Seminorm.jet_smul a hG
    rw [← Seminorm.tubeExpr_smul] at hs
    refine ⟨Seminorm.isFloerTail_iff_jetQ.2 ⟨_, hs, by
      rw [Seminorm.jetQ_smul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hGf⟩, ?_⟩
    rw [Seminorm.floerTailNorm_eq hs, Seminorm.floerTailNorm_eq hG, Seminorm.jetQ_smul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]
  refine ⟨⟨hper, hloc, fun b => (htail b).1⟩, ?_⟩
  have hN : (∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr (a • f))) =
      |a| * ∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold chartSobolevNormVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hexpr (c.patch j) i]
    exact chartNorm_smul _ (c.patch j).isOpen_region m 2 h2 a _ (hf.2.1 (c.patch j) i)
  unfold mixedAlongNorm
  rw [hN, mul_add]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => (htail b).2

theorem mixedAlongSet_congr {X : FloerCylinderInput} {c : FloerNormChoice X} {m : ℕ} {b₀ : Bool}
    {u v : FloerAlong X} (hu : u ∈ mixedAlongSet X c m b₀) (h : AEEqOnPlane u v) :
    v ∈ mixedAlongSet X c m b₀ ∧ mixedAlongNorm c m X.δ b₀ v = mixedAlongNorm c m X.δ b₀ u := by
  have hd : ∀ᵐ y : PlaneCoord, (v - u) y = 0 := by
    filter_upwards [h] with y hy
    rw [Pi.sub_apply, hy, sub_self]
  obtain ⟨hdS, hd0⟩ := mixedAlongSeminorm_zero c m b₀ (v - u) hd
  have hv := mixedAlongSeminorm_add c m b₀ hu hdS
  have e : u + (v - u) = v := by abel
  rw [e] at hv
  have hneg := mixedAlongSeminorm_smul c m b₀ (-1) hdS
  have hu' := mixedAlongSeminorm_add c m b₀ hv.1 hneg.1
  have e' : v + (-1 : ℝ) • (v - u) = u := by rw [neg_one_smul]; abel
  rw [e', hneg.2, hd0, mul_zero, add_zero] at hu'
  rw [hd0, add_zero] at hv
  exact ⟨hv.1, le_antisymm hv.2 hu'.2⟩

/-! ### 4. Norm comparability for `mulAlongHalf` -/

private theorem floerTailNorm_congr_ae {n m : ℕ} {δ N : ℝ}
    {f g : PlaneCoord → Fin n → ℝ}
    (hfg : f =ᵐ[volume.restrict (endStrip N)] g)
    (hf : IsFloerTail m δ N f) :
    floerTailNorm m δ N g = floerTailNorm m δ N f := by
  obtain ⟨G, hG, _⟩ := hf
  have hGg : FloerTailJet m N g G := fun i ab hab => by
    have hcomp : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] fun y => g y i :=
      hfg.mono fun y hy => congrArg (fun v => v i) hy
    exact ⟨Tube.word_congr_left hcomp _ _ (hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
  rw [Seminorm.floerTailNorm_eq hGg, Seminorm.floerTailNorm_eq hG]

private theorem mulAlongHalf_patch_bound {X : FloerCylinderInput} (c : FloerNormChoice X)
    (m : ℕ) (b₀ : Bool) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : FloerAlong X, X.IsLocalSobolev m ξ →
      (∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region m 2
        ((c.patch j).expr (mulAlongHalf b₀ α ξ))) ≤
      C * ∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr ξ) := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hpatch : ∀ j : Fin c.m, ∃ Cj : ℝ, 0 < Cj ∧ ∀ ξ : FloerAlong X, X.IsLocalSobolev m ξ →
      chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr (mulAlongHalf b₀ α ξ)) ≤
        Cj * chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr ξ) := by
    intro j
    let P := c.patch j
    let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ :=
      fun y => Matrix.diagonal (fun _ => halfExpWeight b₀ α y)
    have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i l => M y i l) Set.univ := fun r => by
      refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun l => ?_
      by_cases hil : i = l
      · subst hil
        simpa [M] using ((contDiff_halfExpWeight b₀ α).of_le (mod_cast le_top)).contDiffOn
      · simpa [M, hil] using (contDiffOn_const (c := (0 : ℝ)))
    obtain ⟨Cj, hCj, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
      (Fin P.dim) Set.univ isOpen_univ M hM m 2 hp P.region P.isOpen_region
      ⟨P.isCompact_closure, Set.subset_univ _⟩
    refine ⟨Cj, hCj, fun ξ hξ => ?_⟩
    have hres := (hmul (P.expr ξ) (hξ P)).2
    have heq : (fun y => (M y).mulVec (P.expr ξ y)) = P.expr (mulAlongHalf b₀ α ξ) := by
      funext y i
      simp only [M, Matrix.mulVec_diagonal, FloerPatch.expr, mulAlongHalf, _root_.map_smul,
        Pi.smul_apply, smul_eq_mul]
    rwa [heq] at hres
  choose Cj hCj hCj_le using hpatch
  let C : ℝ := 1 + ∑ j : Fin c.m, Cj j
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ j : Fin c.m, Cj j := Finset.sum_nonneg fun j _ => (hCj j).le
    dsimp only [C]; linarith
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (hCj_le j ξ hξ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hle : Cj j ≤ ∑ l : Fin c.m, Cj l :=
    Finset.single_le_sum (fun l _ => (hCj l).le) (Finset.mem_univ j)
  dsimp only [C]; linarith

/-- `mulAlongHalf b₀ (-X.δ)` is bounded from `mixedAlongNorm` to `c.alongNorm`. -/
theorem alongNorm_mulAlongHalf_le {X : FloerCylinderInput} {c : FloerNormChoice X}
    (hc : 2 ≤ c.cut) (m : ℕ) (b₀ : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ mixedAlongSet X c m b₀,
      c.alongNorm m X.δ (mulAlongHalf b₀ (-X.δ) ξ) ≤ C * mixedAlongNorm c m X.δ b₀ ξ := by
  obtain ⟨Cp, hCp, hpatch⟩ := mulAlongHalf_patch_bound c m b₀ (-X.δ)
  obtain ⟨Ct, hCt, htail_exp⟩ :=
    floerTailNorm_mul_exp_le (n := (c.tube b₀).n) (m := m) 0 (-X.δ) c.cut
  let C : ℝ := max Cp (max Ct 1)
  have hC : 0 < C := lt_of_lt_of_le hCp (le_max_left _ _)
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  have hP := (hpatch ξ hξ.2.1).trans (mul_le_mul_of_nonneg_right (le_max_left Cp (max Ct 1))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  have hT : (∑ b : Bool, floerTailNorm m X.δ c.cut (X.tubeExpr b (c.tube b) (mulAlongHalf b₀ (-X.δ) ξ))) ≤
      C * ∑ b : Bool, floerTailNorm m (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b = b₀
    · subst hb
      have h0 : IsFloerTail m 0 c.cut (X.tubeExpr b (c.tube b) ξ) := by
        simpa [mixedEndWeight] using hξ.2.2 b
      have hagree : (fun y i => Real.exp ((-X.δ) * y 1) * X.tubeExpr b (c.tube b) ξ y i) =ᵐ[
          volume.restrict (endStrip c.cut)]
          X.tubeExpr b (c.tube b) (mulAlongHalf b (-X.δ) ξ) := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        funext i
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_self b (-X.δ) hy2]
        rfl
      have hsub : (0 : ℝ) - (-X.δ) = X.δ := by ring
      have hte := htail_exp _ h0
      rw [hsub] at hte
      have hcongr := floerTailNorm_congr_ae hagree (hsub ▸ FloerLinearization.Index.isFloerTail_mul_exp (α := -X.δ) h0)
      rw [hcongr]
      have hC_ge : Ct ≤ C := (le_max_left Ct 1).trans (le_max_right Cp _)
      simpa [mixedEndWeight] using hte.trans (mul_le_mul_of_nonneg_right hC_ge ENNReal.toReal_nonneg)
    · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbn
      have h0 : IsFloerTail m X.δ c.cut (X.tubeExpr (!b₀) (c.tube (!b₀)) ξ) := by
        simpa [mixedEndWeight] using hξ.2.2 (!b₀)
      have hagree : X.tubeExpr (!b₀) (c.tube (!b₀)) ξ =ᵐ[volume.restrict (endStrip c.cut)]
          X.tubeExpr (!b₀) (c.tube (!b₀)) (mulAlongHalf b₀ (-X.δ) ξ) := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        funext i
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_other b₀ (-X.δ) hy2, one_smul]
      rw [floerTailNorm_congr_ae hagree h0]
      have hC_ge : (1 : ℝ) ≤ C := (le_max_right Ct 1).trans (le_max_right Cp _)
      simpa [mixedEndWeight] using le_mul_of_one_le_left ENNReal.toReal_nonneg hC_ge
  unfold FloerNormChoice.alongNorm mixedAlongNorm
  linarith

/-- `mulAlongHalf b₀ X.δ` is bounded from `c.alongNorm` to `mixedAlongNorm`. -/
theorem mixedAlongNorm_mulAlongHalf_le {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) (m : ℕ) (b₀ : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ alongSet x c m,
      mixedAlongNorm c m x.raw.δ b₀ (mulAlongHalf b₀ x.raw.δ ξ) ≤
        C * c.alongNorm m x.raw.δ ξ := by
  obtain ⟨Cp, hCp, hpatch⟩ := mulAlongHalf_patch_bound c m b₀ x.raw.δ
  obtain ⟨Ct, hCt, htail_exp⟩ :=
    floerTailNorm_mul_exp_le (n := (c.tube b₀).n) (m := m) x.raw.δ x.raw.δ c.cut
  let C : ℝ := max Cp (max Ct 1)
  have hC : 0 < C := lt_of_lt_of_le hCp (le_max_left _ _)
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  have hP := (hpatch ξ hξ.2.1).trans (mul_le_mul_of_nonneg_right (le_max_left Cp (max Ct 1))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  have hT : (∑ b : Bool, floerTailNorm m (mixedEndWeight x.raw.δ b₀ b) c.cut
        (x.raw.tubeExpr b (c.tube b) (mulAlongHalf b₀ x.raw.δ ξ))) ≤
      C * ∑ b : Bool, floerTailNorm m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b = b₀
    · subst hb
      have h0 : IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ) := hξ.2.2 b
      have hagree : (fun y i => Real.exp (x.raw.δ * y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) =ᵐ[
          volume.restrict (endStrip c.cut)]
          x.raw.tubeExpr b (c.tube b) (mulAlongHalf b x.raw.δ ξ) := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        funext i
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_self b x.raw.δ hy2]
        rfl
      have hsub : x.raw.δ - x.raw.δ = 0 := sub_self _
      have hte := htail_exp _ h0
      rw [hsub] at hte
      have hcongr := floerTailNorm_congr_ae hagree (hsub ▸ FloerLinearization.Index.isFloerTail_mul_exp (α := x.raw.δ) h0)
      simp only [mixedEndWeight, ↓reduceIte]
      rw [hcongr]
      have hC_ge : Ct ≤ C := (le_max_left Ct 1).trans (le_max_right Cp _)
      exact hte.trans (mul_le_mul_of_nonneg_right hC_ge ENNReal.toReal_nonneg)
    · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbn
      have h0 : IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr (!b₀) (c.tube (!b₀)) ξ) := hξ.2.2 (!b₀)
      have hagree : x.raw.tubeExpr (!b₀) (c.tube (!b₀)) ξ =ᵐ[volume.restrict (endStrip c.cut)]
          x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (mulAlongHalf b₀ x.raw.δ ξ) := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        funext i
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_other b₀ x.raw.δ hy2, one_smul]
      simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte]
      rw [floerTailNorm_congr_ae hagree h0]
      have hC_ge : (1 : ℝ) ≤ C := (le_max_right Ct 1).trans (le_max_right Cp _)
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg hC_ge
  unfold FloerNormChoice.alongNorm mixedAlongNorm
  linarith

/-! ### 5. Completeness and `Carrier` structures for mixed-weight spaces -/

private theorem mulAlongHalf_mem_alongSet {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) (m : ℕ) (b₀ : Bool) {ξ : FloerAlong x.raw}
    (hξ : ξ ∈ mixedAlongSet x.raw c m b₀) :
    mulAlongHalf b₀ (-x.raw.δ) ξ ∈ alongSet x c m := by
  refine ⟨?_, ?_, fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    simp only [mulAlongHalf, halfExpWeight_periodic, hy]
  · intro P
    let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ :=
      fun y => Matrix.diagonal (fun _ => halfExpWeight b₀ (-x.raw.δ) y)
    have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i l => M y i l) Set.univ := fun r => by
      refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun l => ?_
      by_cases hil : i = l
      · subst hil
        simpa [M] using ((contDiff_halfExpWeight b₀ (-x.raw.δ)).of_le (mod_cast le_top)).contDiffOn
      · simpa [M, hil] using (contDiffOn_const (c := (0 : ℝ)))
    have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
    obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
      (Fin P.dim) Set.univ isOpen_univ M hM m 2 hp P.region P.isOpen_region
      ⟨P.isCompact_closure, Set.subset_univ _⟩
    have hres := (hmul (P.expr ξ) (hξ.2.1 P)).1
    have heq : (fun y => (M y).mulVec (P.expr ξ y)) = P.expr (mulAlongHalf b₀ (-x.raw.δ) ξ) := by
      funext y i
      simp only [M, Matrix.mulVec_diagonal, FloerPatch.expr, mulAlongHalf, _root_.map_smul,
        Pi.smul_apply, smul_eq_mul]
    rwa [heq] at hres
  · by_cases hb : b = b₀
    · subst hb
      have h0 : IsFloerTail m 0 c.cut (x.raw.tubeExpr b (c.tube b) ξ) := by
        simpa [mixedEndWeight] using hξ.2.2 b
      have h1 := FloerLinearization.Index.isFloerTail_mul_exp (α := -x.raw.δ) h0
      have hsub : (0 : ℝ) - (-x.raw.δ) = x.raw.δ := by ring
      rw [hsub] at h1
      obtain ⟨G, hG, hfin⟩ := h1
      refine ⟨G, fun i ab hab => ?_, hfin⟩
      have hagree : (fun y => Real.exp ((-x.raw.δ) * y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) =ᵐ[
          volume.restrict (endStrip c.cut)]
          fun y => x.raw.tubeExpr b (c.tube b) (mulAlongHalf b (-x.raw.δ) ξ) y i := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_self b (-x.raw.δ) hy2]
        rfl
      exact ⟨Tube.word_congr_left hagree _ _ (hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbn
      have h0 : IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr (!b₀) (c.tube (!b₀)) ξ) := by
        simpa [mixedEndWeight] using hξ.2.2 (!b₀)
      obtain ⟨G, hG, hfin⟩ := h0
      refine ⟨G, fun i ab hab => ?_, hfin⟩
      have hagree : (fun y => x.raw.tubeExpr (!b₀) (c.tube (!b₀)) ξ y i) =ᵐ[
          volume.restrict (endStrip c.cut)]
          fun y => x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (mulAlongHalf b₀ (-x.raw.δ) ξ) y i := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_other b₀ (-x.raw.δ) hy2, one_smul]
      exact ⟨Tube.word_congr_left hagree _ _ (hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2⟩

private theorem mulAlongHalf_mem_mixedAlongSet {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) (m : ℕ) (b₀ : Bool) {ξ : FloerAlong x.raw}
    (hξ : ξ ∈ alongSet x c m) :
    mulAlongHalf b₀ x.raw.δ ξ ∈ mixedAlongSet x.raw c m b₀ := by
  refine ⟨?_, ?_, fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    simp only [mulAlongHalf, halfExpWeight_periodic, hy]
  · intro P
    let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ :=
      fun y => Matrix.diagonal (fun _ => halfExpWeight b₀ x.raw.δ y)
    have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i l => M y i l) Set.univ := fun r => by
      refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun l => ?_
      by_cases hil : i = l
      · subst hil
        simpa [M] using ((contDiff_halfExpWeight b₀ x.raw.δ).of_le (mod_cast le_top)).contDiffOn
      · simpa [M, hil] using (contDiffOn_const (c := (0 : ℝ)))
    have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
    obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
      (Fin P.dim) Set.univ isOpen_univ M hM m 2 hp P.region P.isOpen_region
      ⟨P.isCompact_closure, Set.subset_univ _⟩
    have hres := (hmul (P.expr ξ) (hξ.2.1 P)).1
    have heq : (fun y => (M y).mulVec (P.expr ξ y)) = P.expr (mulAlongHalf b₀ x.raw.δ ξ) := by
      funext y i
      simp only [M, Matrix.mulVec_diagonal, FloerPatch.expr, mulAlongHalf, _root_.map_smul,
        Pi.smul_apply, smul_eq_mul]
    rwa [heq] at hres
  · by_cases hb : b = b₀
    · subst hb
      have h1 := FloerLinearization.Index.isFloerTail_mul_exp (α := x.raw.δ) (hξ.2.2 b)
      rw [sub_self] at h1
      obtain ⟨G, hG, hfin⟩ := h1
      simp only [mixedEndWeight, ↓reduceIte]
      refine ⟨G, fun i ab hab => ?_, hfin⟩
      have hagree : (fun y => Real.exp (x.raw.δ * y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) =ᵐ[
          volume.restrict (endStrip c.cut)]
          fun y => x.raw.tubeExpr b (c.tube b) (mulAlongHalf b x.raw.δ ξ) y i := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_self b x.raw.δ hy2]
        rfl
      exact ⟨Tube.word_congr_left hagree _ _ (hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hbn
      obtain ⟨G, hG, hfin⟩ := hξ.2.2 (!b₀)
      simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte]
      refine ⟨G, fun i ab hab => ?_, hfin⟩
      have hagree : (fun y => x.raw.tubeExpr (!b₀) (c.tube (!b₀)) ξ y i) =ᵐ[
          volume.restrict (endStrip c.cut)]
          fun y => x.raw.tubeExpr (!b₀) (c.tube (!b₀)) (mulAlongHalf b₀ x.raw.δ ξ) y i := by
        refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
        have hy2 : 2 ≤ y 1 := le_trans hc hy.le
        simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
          smul_eq_mul, halfExpWeight_reflectAt_other b₀ x.raw.δ hy2, one_smul]
      exact ⟨Tube.word_congr_left hagree _ _ (hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2⟩

private theorem mulAlongHalf_add {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f g : FloerAlong X) :
    mulAlongHalf b₀ α (f + g) = mulAlongHalf b₀ α f + mulAlongHalf b₀ α g := by
  funext y
  simp only [mulAlongHalf, Pi.add_apply, smul_add]

private theorem mulAlongHalf_smul {X : FloerCylinderInput}
    (b₀ : Bool) (α r : ℝ) (f : FloerAlong X) :
    mulAlongHalf b₀ α (r • f) = r • mulAlongHalf b₀ α f := by
  funext y
  dsimp only [mulAlongHalf, Pi.smul_apply]
  rw [smul_comm]

private theorem mulAlongHalf_sum {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) {ι : Type*} (s : Finset ι) (f : ι → FloerAlong X) :
    mulAlongHalf b₀ α (∑ i ∈ s, f i) = ∑ i ∈ s, mulAlongHalf b₀ α (f i) := by
  funext y
  simp only [mulAlongHalf, Finset.sum_apply, Finset.smul_sum]

private theorem mulAlongHalf_sub {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f g : FloerAlong X) :
    mulAlongHalf b₀ α (f - g) = mulAlongHalf b₀ α f - mulAlongHalf b₀ α g := by
  funext y
  simp only [mulAlongHalf, Pi.sub_apply, smul_sub]

private theorem mulAlongHalf_cancel {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f : FloerAlong X) :
    mulAlongHalf b₀ α (mulAlongHalf b₀ (-α) f) = f := by
  funext y
  simp only [mulAlongHalf, smul_smul, halfExpWeight_mul_neg, one_smul]

private theorem mulAlongHalf_cancel_neg {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f : FloerAlong X) :
    mulAlongHalf b₀ (-α) (mulAlongHalf b₀ α f) = f := by
  funext y
  simp only [mulAlongHalf, smul_smul, mul_comm (halfExpWeight b₀ (-α) y),
    halfExpWeight_mul_neg, one_smul]

/-- Completeness of `mixedAlongSet` pulled back from `FloerModels.along_complete` via
`mulAlongHalf b₀ (-δ)`. -/
theorem mixedAlong_complete {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k) (b₀ : Bool)
    (f : ℕ → FloerAlong x.raw) (hf : ∀ n, f n ∈ mixedAlongSet x.raw c m b₀)
    (hn : ∀ n, mixedAlongNorm c m x.raw.δ b₀ (f n) ≤ (1 / 4 : ℝ) ^ n) :
    ∃ g ∈ mixedAlongSet x.raw c m b₀,
      Tendsto (fun N => mixedAlongNorm c m x.raw.δ b₀ (g - ∑ i ∈ Finset.range N, f i))
        atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := alongNorm_mulAlongHalf_le (X := x.raw) hc m b₀
  obtain ⟨C₂, hC₂, hle₂⟩ := mixedAlongNorm_mulAlongHalf_le (x := x) hc m b₀
  let f' : ℕ → FloerAlong x.raw := fun n => C₁⁻¹ • mulAlongHalf b₀ (-x.raw.δ) (f n)
  have hf'_mem : ∀ n, f' n ∈ alongSet x c m := fun n =>
    ((Seminorm.alongSeminorm x c m).2.2.1 C₁⁻¹ _ (mulAlongHalf_mem_alongSet hc m b₀ (hf n))).1
  have hf'_norm : ∀ n, c.alongNorm m x.raw.δ (f' n) ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    rw [((Seminorm.alongSeminorm x c m).2.2.1 C₁⁻¹ _ (mulAlongHalf_mem_alongSet hc m b₀ (hf n))).2,
      abs_of_pos (inv_pos.2 hC₁)]
    have h1 := hle₁ (f n) (hf n)
    have h2 : C₁⁻¹ * c.alongNorm m x.raw.δ (mulAlongHalf b₀ (-x.raw.δ) (f n)) ≤
        C₁⁻¹ * (C₁ * mixedAlongNorm c m x.raw.δ b₀ (f n)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hC₁.le)
    rw [inv_mul_cancel_left₀ hC₁.ne'] at h2
    exact h2.trans (hn n)
  obtain ⟨_, hg'mem, hlim'⟩ := FloerModels.along_complete (x := x) (c := c) hm hmk f' hf'_mem hf'_norm
  let g' : FloerAlong x.raw := fun y => ∑' n, f' n y
  let g : FloerAlong x.raw := C₁ • mulAlongHalf b₀ x.raw.δ g'
  have hg_mem : g ∈ mixedAlongSet x.raw c m b₀ :=
    (mixedAlongSeminorm_smul c m b₀ C₁ (mulAlongHalf_mem_mixedAlongSet hc m b₀ hg'mem)).1
  refine ⟨g, hg_mem, ?_⟩
  have hbound : ∀ N : ℕ, mixedAlongNorm c m x.raw.δ b₀ (g - ∑ i ∈ Finset.range N, f i) ≤
      (C₂ * C₁) * c.alongNorm m x.raw.δ (g' - ∑ i ∈ Finset.range N, f' i) := by
    intro N
    have hdiff_mem : g' - ∑ i ∈ Finset.range N, f' i ∈ alongSet x c m := by
      have hsum_mem : ∑ i ∈ Finset.range N, f' i ∈ alongSet x c m := by
        induction N with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact ((Seminorm.alongSeminorm x c m).1 0 (Eventually.of_forall fun _ => rfl)).1
        | succ k ih =>
          rw [Finset.sum_range_succ]
          exact ((Seminorm.alongSeminorm x c m).2.1 _ ih _ (hf'_mem k)).1
      have hneg := ((Seminorm.alongSeminorm x c m).2.2.1 (-1) _ hsum_mem).1
      have hadd := ((Seminorm.alongSeminorm x c m).2.1 _ hg'mem _ hneg).1
      rwa [neg_one_smul, ← sub_eq_add_neg] at hadd
    have heq : g - ∑ i ∈ Finset.range N, f i =
        C₁ • mulAlongHalf b₀ x.raw.δ (g' - ∑ i ∈ Finset.range N, f' i) := by
      rw [mulAlongHalf_sub, mulAlongHalf_sum, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f']
      rw [mulAlongHalf_smul, smul_comm C₁ C₁⁻¹, ← smul_assoc, smul_eq_mul,
        inv_mul_cancel₀ hC₁.ne', one_smul, mulAlongHalf_cancel]
    rw [heq, (mixedAlongSeminorm_smul c m b₀ C₁
      (mulAlongHalf_mem_mixedAlongSet hc m b₀ hdiff_mem)).2, abs_of_pos hC₁]
    have h2 := hle₂ _ hdiff_mem
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₁.le]
  have hz : Tendsto (fun N => (C₂ * C₁) * c.alongNorm m x.raw.δ (g' - ∑ i ∈ Finset.range N, f' i))
      atTop (𝓝 0) := by
    have h := hlim'.const_mul (C₂ * C₁)
    rwa [mul_zero] at h
  exact squeeze_zero (fun _ => mixedAlongNorm_nonneg c m b₀ _) hbound hz

/-- Mixed-weight source `Carrier`. -/
def mixedSourceSpace (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (b₀ : Bool)
    (hc : 2 ≤ c.cut) : Carrier (FloerAlong x.raw) where
  sub :=
    { carrier := mixedSourceCarrier c b₀
      zero_mem' := (mixedAlongSeminorm_zero c x.raw.k b₀ 0 (Eventually.of_forall fun _ => rfl)).1
      add_mem' := fun ha hb => (mixedAlongSeminorm_add c x.raw.k b₀ ha hb).1
      smul_mem' := fun r _ ha => (mixedAlongSeminorm_smul c x.raw.k b₀ r ha).1 }
  nrm := mixedSourceNorm c b₀
  nrm_add _ ha _ hb := (mixedAlongSeminorm_add c x.raw.k b₀ ha hb).2
  nrm_smul r _ ha := (mixedAlongSeminorm_smul c x.raw.k b₀ r ha).2
  complete f hf hn := mixedAlong_complete hc (four_le_order x) le_rfl b₀ f hf hn

/-! ### 6. Mixed-weight target `Carrier` -/

theorem mixedTargetNorm_nonneg {X : FloerCylinderInput} (c : FloerNormChoice X) (b₀ : Bool)
    (η : FloerForms X) : 0 ≤ mixedTargetNorm c b₀ η :=
  Finset.sum_nonneg fun _ _ => mixedAlongNorm_nonneg c (X.k - 1) b₀ _

theorem mixedTarget_zero {X : FloerCylinderInput} (c : FloerNormChoice X) (b₀ : Bool) :
    (0 : FloerForms X) ∈ mixedTargetCarrier c b₀ := by
  refine ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ _ => by simp, fun d => ?_⟩
  have h0 := (mixedAlongSeminorm_zero c (X.k - 1) b₀ 0 (Eventually.of_forall fun _ => rfl)).1
  exact ⟨h0.2.1, h0.2.2⟩

theorem mixedTarget_add {X : FloerCylinderInput} (c : FloerNormChoice X) (b₀ : Bool)
    {η θ : FloerForms X} (hη : η ∈ mixedTargetCarrier c b₀) (hθ : θ ∈ mixedTargetCarrier c b₀) :
    η + θ ∈ mixedTargetCarrier c b₀ ∧
      mixedTargetNorm c b₀ (η + θ) ≤ mixedTargetNorm c b₀ η + mixedTargetNorm c b₀ θ := by
  have hcomp : ∀ d : Fin 2, (fun y => η y (planeDir d)) ∈ mixedAlongSet X c (X.k - 1) b₀ ∧
      (fun y => θ y (planeDir d)) ∈ mixedAlongSet X c (X.k - 1) b₀ := fun d =>
    ⟨⟨hη.1.mono fun y hy => congrArg (fun L => L (planeDir d)) hy, (hη.2.2 d).1, (hη.2.2 d).2⟩,
     ⟨hθ.1.mono fun y hy => congrArg (fun L => L (planeDir d)) hy, (hθ.2.2 d).1, (hθ.2.2 d).2⟩⟩
  have hadd := fun d => mixedAlongSeminorm_add c (X.k - 1) b₀ (hcomp d).1 (hcomp d).2
  refine ⟨⟨?_, ?_, fun d => ⟨(hadd d).1.2.1, (hadd d).1.2.2⟩⟩, ?_⟩
  · filter_upwards [hη.1, hθ.1] with y a b; simp only [Pi.add_apply, a, b]
  · filter_upwards [hη.2.1, hθ.2.1] with y a b v
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply, a v, b v, _root_.map_add]; abel
  · unfold mixedTargetNorm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ => (hadd d).2

theorem mixedTarget_smul {X : FloerCylinderInput} (c : FloerNormChoice X) (b₀ : Bool)
    (r : ℝ) {η : FloerForms X} (hη : η ∈ mixedTargetCarrier c b₀) :
    r • η ∈ mixedTargetCarrier c b₀ ∧
      mixedTargetNorm c b₀ (r • η) = |r| * mixedTargetNorm c b₀ η := by
  have hcomp : ∀ d : Fin 2, (fun y => η y (planeDir d)) ∈ mixedAlongSet X c (X.k - 1) b₀ :=
    fun d => ⟨hη.1.mono fun y hy => congrArg (fun L => L (planeDir d)) hy,
      (hη.2.2 d).1, (hη.2.2 d).2⟩
  have hsmul := fun d => mixedAlongSeminorm_smul c (X.k - 1) b₀ r (hcomp d)
  refine ⟨⟨?_, ?_, fun d => ⟨(hsmul d).1.2.1, (hsmul d).1.2.2⟩⟩, ?_⟩
  · filter_upwards [hη.1] with y a; simp only [Pi.smul_apply, a]
  · filter_upwards [hη.2.1] with y a v
    simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, a v, _root_.map_smul, smul_neg]
  · unfold mixedTargetNorm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => (hsmul d).2

theorem targetNorm_mulFormsHalf_le {X : FloerCylinderInput} {c : FloerNormChoice X}
    (hc : 2 ≤ c.cut) (b₀ : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ mixedTargetCarrier c b₀,
      c.targetNorm (mulFormsHalf b₀ (-X.δ) η) ≤ C * mixedTargetNorm c b₀ η := by
  obtain ⟨C, hC, hle⟩ := alongNorm_mulAlongHalf_le (X := X) hc (X.k - 1) b₀
  refine ⟨C, hC, fun η hη => ?_⟩
  unfold FloerNormChoice.targetNorm mixedTargetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hd : (fun y => η y (planeDir d)) ∈ mixedAlongSet X c (X.k - 1) b₀ :=
    ⟨hη.1.mono fun y hy => congrArg (fun L => L (planeDir d)) hy, (hη.2.2 d).1, (hη.2.2 d).2⟩
  exact hle _ hd

theorem mixedTargetNorm_mulFormsHalf_le {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) (b₀ : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ c.targetCarrier,
      mixedTargetNorm c b₀ (mulFormsHalf b₀ x.raw.δ η) ≤ C * c.targetNorm η := by
  obtain ⟨C, hC, hle⟩ := mixedAlongNorm_mulAlongHalf_le (x := x) hc (x.raw.k - 1) b₀
  refine ⟨C, hC, fun η hη => ?_⟩
  unfold FloerNormChoice.targetNorm mixedTargetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hd : (fun y => η y (planeDir d)) ∈ alongSet x c (x.raw.k - 1) :=
    ⟨hη.1.mono fun y hy => congrArg (fun L => L (planeDir d)) hy, (hη.2.2 d).1, (hη.2.2 d).2⟩
  exact hle _ hd

private theorem mulFormsHalf_add {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f g : FloerForms X) :
    mulFormsHalf b₀ α (f + g) = mulFormsHalf b₀ α f + mulFormsHalf b₀ α g := by
  funext y
  simp only [mulFormsHalf, Pi.add_apply, smul_add]

private theorem mulFormsHalf_smul {X : FloerCylinderInput}
    (b₀ : Bool) (α r : ℝ) (f : FloerForms X) :
    mulFormsHalf b₀ α (r • f) = r • mulFormsHalf b₀ α f := by
  funext y
  dsimp only [mulFormsHalf, Pi.smul_apply]
  rw [smul_comm]

private theorem mulFormsHalf_sum {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) {ι : Type*} (s : Finset ι) (f : ι → FloerForms X) :
    mulFormsHalf b₀ α (∑ i ∈ s, f i) = ∑ i ∈ s, mulFormsHalf b₀ α (f i) := by
  funext y
  simp only [mulFormsHalf, Finset.sum_apply, Finset.smul_sum]

private theorem mulFormsHalf_sub {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f g : FloerForms X) :
    mulFormsHalf b₀ α (f - g) = mulFormsHalf b₀ α f - mulFormsHalf b₀ α g := by
  funext y
  simp only [mulFormsHalf, Pi.sub_apply, smul_sub]

private theorem mulFormsHalf_cancel {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f : FloerForms X) :
    mulFormsHalf b₀ α (mulFormsHalf b₀ (-α) f) = f := by
  funext y
  simp only [mulFormsHalf, smul_smul, halfExpWeight_mul_neg, one_smul]

private theorem mulFormsHalf_cancel_neg {X : FloerCylinderInput}
    (b₀ : Bool) (α : ℝ) (f : FloerForms X) :
    mulFormsHalf b₀ (-α) (mulFormsHalf b₀ α f) = f := by
  funext y
  simp only [mulFormsHalf, smul_smul, mul_comm (halfExpWeight b₀ (-α) y),
    halfExpWeight_mul_neg, one_smul]

/-- Completeness of `mixedTargetCarrier` pulled back from `FloerModels.target_complete`. -/
theorem mixedTarget_complete {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) (b₀ : Bool)
    (f : ℕ → FloerForms x.raw) (hf : ∀ n, f n ∈ mixedTargetCarrier c b₀)
    (hn : ∀ n, mixedTargetNorm c b₀ (f n) ≤ (1 / 4 : ℝ) ^ n) :
    ∃ g ∈ mixedTargetCarrier c b₀,
      Tendsto (fun N => mixedTargetNorm c b₀ (g - ∑ i ∈ Finset.range N, f i)) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := targetNorm_mulFormsHalf_le (X := x.raw) hc b₀
  obtain ⟨C₂, hC₂, hle₂⟩ := mixedTargetNorm_mulFormsHalf_le (x := x) hc b₀
  let f' : ℕ → FloerForms x.raw := fun n => C₁⁻¹ • mulFormsHalf b₀ (-x.raw.δ) (f n)
  have hf'_mem : ∀ n, f' n ∈ c.targetCarrier := fun n =>
    FloerModels.target_smul c C₁⁻¹ (mulFormsHalf_mem_targetCarrier hc b₀ (hf n))
  have hf'_norm : ∀ n, c.targetNorm (f' n) ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    rw [FloerModels.targetNorm_smul c C₁⁻¹ (mulFormsHalf_mem_targetCarrier hc b₀ (hf n)),
      abs_of_pos (inv_pos.2 hC₁)]
    have h1 := hle₁ (f n) (hf n)
    have h2 : C₁⁻¹ * c.targetNorm (mulFormsHalf b₀ (-x.raw.δ) (f n)) ≤
        C₁⁻¹ * (C₁ * mixedTargetNorm c b₀ (f n)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hC₁.le)
    rw [inv_mul_cancel_left₀ hC₁.ne'] at h2
    exact h2.trans (hn n)
  obtain ⟨g', hg'mem, hlim'⟩ := FloerModels.target_complete c f' hf'_mem hf'_norm
  let g : FloerForms x.raw := C₁ • mulFormsHalf b₀ x.raw.δ g'
  have hg_mem : g ∈ mixedTargetCarrier c b₀ :=
    (mixedTarget_smul c b₀ C₁ (mulFormsHalf_mem_mixedTargetCarrier hc b₀ hg'mem)).1
  refine ⟨g, hg_mem, ?_⟩
  have hbound : ∀ N : ℕ, mixedTargetNorm c b₀ (g - ∑ i ∈ Finset.range N, f i) ≤
      (C₂ * C₁) * c.targetNorm (g' - ∑ i ∈ Finset.range N, f' i) := by
    intro N
    have hdiff_mem : g' - ∑ i ∈ Finset.range N, f' i ∈ c.targetCarrier := by
      have hsum_mem : ∑ i ∈ Finset.range N, f' i ∈ c.targetCarrier := by
        induction N with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact FloerModels.target_zero c
        | succ k ih => rw [Finset.sum_range_succ]; exact FloerModels.target_add c ih (hf'_mem k)
      simpa [sub_eq_add_neg, neg_one_smul] using
        FloerModels.target_add c hg'mem (FloerModels.target_smul c (-1) hsum_mem)
    have heq : g - ∑ i ∈ Finset.range N, f i =
        C₁ • mulFormsHalf b₀ x.raw.δ (g' - ∑ i ∈ Finset.range N, f' i) := by
      rw [mulFormsHalf_sub, mulFormsHalf_sum, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f']
      rw [mulFormsHalf_smul, smul_comm C₁ C₁⁻¹, ← smul_assoc, smul_eq_mul,
        inv_mul_cancel₀ hC₁.ne', one_smul, mulFormsHalf_cancel]
    rw [heq, (mixedTarget_smul c b₀ C₁ (mulFormsHalf_mem_mixedTargetCarrier hc b₀ hdiff_mem)).2,
      abs_of_pos hC₁]
    have h2 := hle₂ _ hdiff_mem
    nlinarith [mul_le_mul_of_nonneg_left h2 hC₁.le]
  have hz : Tendsto (fun N => (C₂ * C₁) * c.targetNorm (g' - ∑ i ∈ Finset.range N, f' i))
      atTop (𝓝 0) := by
    have h := hlim'.const_mul (C₂ * C₁)
    rwa [mul_zero] at h
  exact squeeze_zero (fun _ => mixedTargetNorm_nonneg c b₀ _) hbound hz

/-- Mixed-weight target `Carrier`. -/
def mixedTargetSpace (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (b₀ : Bool)
    (hc : 2 ≤ c.cut) : Carrier (FloerForms x.raw) where
  sub :=
    { carrier := mixedTargetCarrier c b₀
      zero_mem' := mixedTarget_zero c b₀
      add_mem' := fun ha hb => (mixedTarget_add c b₀ ha hb).1
      smul_mem' := fun r _ ha => (mixedTarget_smul c b₀ r ha).1 }
  nrm := mixedTargetNorm c b₀
  nrm_add _ ha _ hb := (mixedTarget_add c b₀ ha hb).2
  nrm_smul r _ ha := (mixedTarget_smul c b₀ r ha).2
  complete f hf hn := mixedTarget_complete hc b₀ f hf hn

/-! ### 7. Existence of complete mixed-weight realizations and Banach isomorphisms -/

/-- Existence of a complete mixed-weight source realization `(W₀, srcRel)` together with
a.e.-representative invariance. -/
theorem exists_mixedSourceModel (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (b₀ : Bool)
    (hc : 2 ≤ c.cut) :
    ∃ (W₀ : Type) (_ : NormedAddCommGroup W₀) (_ : NormedSpace ℝ W₀) (_ : CompleteSpace W₀)
      (srcRel : W₀ → FloerAlong x.raw → Prop),
      IsClassRealization W₀ srcRel (mixedSourceCarrier c b₀) (mixedSourceNorm c b₀) ∧
      ∀ w ξ ξ', srcRel w ξ → AEEqOnPlane ξ ξ' → ξ' ∈ mixedSourceCarrier c b₀ → srcRel w ξ' := by
  obtain ⟨W₀, _, _, rel, r⟩ := (mixedSourceSpace x c b₀ hc).exists_realization
  have r' : IsClassRealization W₀ rel (mixedSourceCarrier c b₀) (mixedSourceNorm c b₀) := r
  refine ⟨W₀, inferInstance, inferInstance, Carrier.completeSpace r, rel, r',
    fun w ξ ξ' hw he hξ' => ?_⟩
  obtain ⟨w', hw'⟩ := r'.surj ξ' hξ'
  have h := r'.rel_add _ _ _ _ hw (r'.rel_smul (-1) _ _ hw')
  have h0 : w + (-1 : ℝ) • w' = 0 := by
    rw [← norm_eq_zero, r'.norm_rep _ _ h]
    refine (mixedAlongSeminorm_zero c x.raw.k b₀ _ ?_).2
    filter_upwards [he] with y hy
    rw [Pi.add_apply, Pi.smul_apply, hy, neg_one_smul, add_neg_cancel]
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rwa [h0]

/-- Existence of a complete mixed-weight target realization `(Y₀, tgtRel)` together with
a.e.-representative invariance. -/
theorem exists_mixedTargetModel (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (b₀ : Bool)
    (hc : 2 ≤ c.cut) :
    ∃ (Y₀ : Type) (_ : NormedAddCommGroup Y₀) (_ : NormedSpace ℝ Y₀) (_ : CompleteSpace Y₀)
      (tgtRel : Y₀ → FloerForms x.raw → Prop),
      IsClassRealization Y₀ tgtRel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀) ∧
      ∀ y η η', tgtRel y η → AEEqOnPlane η η' → η' ∈ mixedTargetCarrier c b₀ → tgtRel y η' := by
  obtain ⟨Y₀, _, _, rel, r⟩ := (mixedTargetSpace x c b₀ hc).exists_realization
  have r' : IsClassRealization Y₀ rel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀) := r
  refine ⟨Y₀, inferInstance, inferInstance, Carrier.completeSpace r, rel, r',
    fun y η η' hy he hη' => ?_⟩
  obtain ⟨y', hy'⟩ := r'.surj η' hη'
  have h := r'.rel_add _ _ _ _ hy (r'.rel_smul (-1) _ _ hy')
  have h0 : y + (-1 : ℝ) • y' = 0 := by
    rw [← norm_eq_zero, r'.norm_rep _ _ h]
    refine Finset.sum_eq_zero fun d _ => (mixedAlongSeminorm_zero c (x.raw.k - 1) b₀ _ ?_).2
    filter_upwards [he] with z hz
    show (η z + (-1 : ℝ) • η' z) (planeDir d) = 0
    rw [hz, neg_one_smul, add_neg_cancel]; rfl
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  rwa [h0]

/-- Continuous linear equivalence `W₀ ≃L[ℝ] W_c` induced by `mulAlongHalf b₀ (-x.raw.δ)`. -/
theorem exists_mixedSourceEquiv {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) (b₀ : Bool)
    {W₀ W_c : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [NormedAddCommGroup W_c] [NormedSpace ℝ W_c]
    {srcRel : W₀ → FloerAlong x.raw → Prop}
    (r₀ : IsClassRealization W₀ srcRel (mixedSourceCarrier c b₀) (mixedSourceNorm c b₀))
    (ms : FloerSourceModel x W_c) (hms : ms.choice = c) :
    ∃ e : W₀ ≃L[ℝ] W_c,
      (∀ w₀ ξ, srcRel w₀ ξ → ms.rel (e w₀) (mulAlongHalf b₀ (-x.raw.δ) ξ)) ∧
      (∀ w ξ, ms.rel w ξ → srcRel (e.symm w) (mulAlongHalf b₀ x.raw.δ ξ)) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := alongNorm_mulAlongHalf_le (X := x.raw) hc x.raw.k b₀
  obtain ⟨C₂, hC₂, hle₂⟩ := mixedAlongNorm_mulAlongHalf_le (x := x) hc x.raw.k b₀
  have fwd : ∀ w₀ : W₀, ∃ v : W_c, ∀ ξ, srcRel w₀ ξ → ms.rel v (mulAlongHalf b₀ (-x.raw.δ) ξ) := by
    intro w₀
    obtain ⟨ξ₀, hξ₀⟩ := r₀.exists_rep w₀
    have hm' : mulAlongHalf b₀ (-x.raw.δ) ξ₀ ∈ ms.choice.sourceCarrier := by
      rw [hms]; exact mulAlongHalf_mem_sourceCarrier hc b₀ (r₀.rep_mem _ _ hξ₀)
    obtain ⟨v, hv⟩ := ms.isRealization.surj _ hm'
    refine ⟨v, fun ξ hξ => ?_⟩
    have hsub := r₀.rel_add _ _ _ _ hξ₀ (r₀.rel_smul (-1) _ _ hξ)
    have h0 : mixedSourceNorm c b₀ (ξ₀ + (-1 : ℝ) • ξ) = 0 := by
      rw [← r₀.norm_rep _ _ hsub, neg_one_smul, add_neg_cancel, norm_zero]
    have h0' : c.alongNorm x.raw.k x.raw.δ (mulAlongHalf b₀ (-x.raw.δ) (ξ₀ + (-1 : ℝ) • ξ)) = 0 := by
      have hbd := hle₁ _ (r₀.rep_mem _ _ hsub)
      have hnn := FloerModels.alongNorm_nonneg (x := x) (c := c) (m := x.raw.k)
        (mulAlongHalf b₀ (-x.raw.δ) (ξ₀ + (-1 : ℝ) • ξ))
      change mixedAlongNorm c x.raw.k x.raw.δ b₀ (ξ₀ + (-1 : ℝ) • ξ) = 0 at h0
      rw [h0, mul_zero] at hbd
      exact le_antisymm hbd hnn
    have hm1 : mulAlongHalf b₀ (-x.raw.δ) ξ ∈ ms.choice.sourceCarrier := by
      rw [hms]; exact mulAlongHalf_mem_sourceCarrier hc b₀ (r₀.rep_mem _ _ hξ)
    obtain ⟨v', hv'⟩ := ms.isRealization.surj _ hm1
    have hvsub := ms.isRealization.rel_add _ _ _ _ hv (ms.isRealization.rel_smul (-1) _ _ hv')
    have hveq : v + (-1 : ℝ) • v' = 0 := by
      rw [← norm_eq_zero, ms.isRealization.norm_rep _ _ hvsub]
      have heq : mulAlongHalf b₀ (-x.raw.δ) ξ₀ + (-1 : ℝ) • mulAlongHalf b₀ (-x.raw.δ) ξ =
          mulAlongHalf b₀ (-x.raw.δ) (ξ₀ + (-1 : ℝ) • ξ) := by
        rw [mulAlongHalf_add, mulAlongHalf_smul]
      rw [heq, hms]; exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hveq
    rwa [hveq]
  have bwd : ∀ w : W_c, ∃ u : W₀, ∀ ξ, ms.rel w ξ → srcRel u (mulAlongHalf b₀ x.raw.δ ξ) := by
    intro w
    obtain ⟨ξ₀, hξ₀⟩ := ms.isRealization.exists_rep w
    have hm' : mulAlongHalf b₀ x.raw.δ ξ₀ ∈ mixedSourceCarrier c b₀ :=
      mulAlongHalf_mem_mixedSourceCarrier hc b₀ (hms ▸ ms.isRealization.rep_mem _ _ hξ₀)
    obtain ⟨u, hu⟩ := r₀.surj _ hm'
    refine ⟨u, fun ξ hξ => ?_⟩
    have hsub := ms.isRealization.rel_add _ _ _ _ hξ₀ (ms.isRealization.rel_smul (-1) _ _ hξ)
    have h0 : c.alongNorm x.raw.k x.raw.δ (ξ₀ + (-1 : ℝ) • ξ) = 0 := by
      have := ms.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hms] at this
      exact this.symm
    have h0' : mixedSourceNorm c b₀ (mulAlongHalf b₀ x.raw.δ (ξ₀ + (-1 : ℝ) • ξ)) = 0 := by
      have hbd := hle₂ _ (hms ▸ ms.isRealization.rep_mem _ _ hsub)
      have hnn := mixedAlongNorm_nonneg c x.raw.k b₀ (mulAlongHalf b₀ x.raw.δ (ξ₀ + (-1 : ℝ) • ξ))
      rw [h0, mul_zero] at hbd
      exact le_antisymm hbd hnn
    have hm1 : mulAlongHalf b₀ x.raw.δ ξ ∈ mixedSourceCarrier c b₀ :=
      mulAlongHalf_mem_mixedSourceCarrier hc b₀ (hms ▸ ms.isRealization.rep_mem _ _ hξ)
    obtain ⟨u', hu'⟩ := r₀.surj _ hm1
    have husub := r₀.rel_add _ _ _ _ hu (r₀.rel_smul (-1) _ _ hu')
    have hueq : u + (-1 : ℝ) • u' = 0 := by
      rw [← norm_eq_zero, r₀.norm_rep _ _ husub]
      have heq : mulAlongHalf b₀ x.raw.δ ξ₀ + (-1 : ℝ) • mulAlongHalf b₀ x.raw.δ ξ =
          mulAlongHalf b₀ x.raw.δ (ξ₀ + (-1 : ℝ) • ξ) := by
        rw [mulAlongHalf_add, mulAlongHalf_smul]
      rw [heq]; exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hueq
    rwa [hueq]
  choose f hf using fwd
  choose g hg using bwd
  let Lf : W₀ →ₗ[ℝ] W_c :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨ξ, hξ⟩ := r₀.exists_rep u
        obtain ⟨ζ, hζ⟩ := r₀.exists_rep v
        have h1 := hf _ _ (r₀.rel_add _ _ _ _ hξ hζ)
        rw [mulAlongHalf_add] at h1
        exact ms.isRealization.unique _ _ _ h1
          (ms.isRealization.rel_add _ _ _ _ (hf _ _ hξ) (hf _ _ hζ))
      map_smul' := fun r u => by
        obtain ⟨ξ, hξ⟩ := r₀.exists_rep u
        have h1 := hf _ _ (r₀.rel_smul r _ _ hξ)
        rw [mulAlongHalf_smul] at h1
        exact ms.isRealization.unique _ _ _ h1
          (ms.isRealization.rel_smul r _ _ (hf _ _ hξ)) }
  let Lg : W_c →ₗ[ℝ] W₀ :=
    { toFun := g
      map_add' := fun u v => by
        obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
        obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
        have h1 := hg _ _ (ms.isRealization.rel_add _ _ _ _ hξ hζ)
        rw [mulAlongHalf_add] at h1
        exact r₀.unique _ _ _ h1 (r₀.rel_add _ _ _ _ (hg _ _ hξ) (hg _ _ hζ))
      map_smul' := fun r u => by
        obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
        have h1 := hg _ _ (ms.isRealization.rel_smul r _ _ hξ)
        rw [mulAlongHalf_smul] at h1
        exact r₀.unique _ _ _ h1 (r₀.rel_smul r _ _ (hg _ _ hξ)) }
  have hgf : ∀ u : W₀, g (f u) = u := fun u => by
    obtain ⟨ξ, hξ⟩ := r₀.exists_rep u
    have h1 := hg _ _ (hf _ _ hξ)
    rw [mulAlongHalf_cancel] at h1
    exact r₀.unique _ _ _ h1 hξ
  have hfg : ∀ v : W_c, f (g v) = v := fun v => by
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep v
    have h1 := hf _ _ (hg _ _ hξ)
    rw [mulAlongHalf_cancel_neg] at h1
    exact ms.isRealization.unique _ _ _ h1 hξ
  have hLf_cont : Continuous Lf :=
    (Lf.mkContinuous C₁ fun u => by
      obtain ⟨ξ, hξ⟩ := r₀.exists_rep u
      change ‖f u‖ ≤ C₁ * ‖u‖
      rw [r₀.norm_rep _ _ hξ, ms.isRealization.norm_rep _ _ (hf _ _ hξ), hms]
      exact hle₁ ξ (r₀.rep_mem _ _ hξ)).continuous
  have hLg_cont : Continuous Lg :=
    (Lg.mkContinuous C₂ fun v => by
      obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep v
      change ‖g v‖ ≤ C₂ * ‖v‖
      rw [ms.isRealization.norm_rep _ _ hξ, r₀.norm_rep _ _ (hg _ _ hξ), hms]
      exact hle₂ ξ (hms ▸ ms.isRealization.rep_mem _ _ hξ)).continuous
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear Lf Lg (LinearMap.ext hfg) (LinearMap.ext hgf)
           continuous_toFun := hLf_cont
           continuous_invFun := hLg_cont }, hf, hg⟩

/-- Continuous linear equivalence `Y₀ ≃L[ℝ] Y_c` induced by `mulFormsHalf b₀ (-x.raw.δ)`. -/
theorem exists_mixedTargetEquiv {x : FloerOperatorDatum} {c : FloerNormChoice x.raw}
    (hc : 2 ≤ c.cut) (b₀ : Bool)
    {Y₀ Y_c : Type} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Y_c] [NormedSpace ℝ Y_c]
    {tgtRel : Y₀ → FloerForms x.raw → Prop}
    (r₀ : IsClassRealization Y₀ tgtRel (mixedTargetCarrier c b₀) (mixedTargetNorm c b₀))
    (mt : FloerTargetModel x Y_c) (hmt : mt.choice = c) :
    ∃ e : Y₀ ≃L[ℝ] Y_c,
      (∀ y₀ η, tgtRel y₀ η → mt.rel (e y₀) (mulFormsHalf b₀ (-x.raw.δ) η)) ∧
      (∀ y η, mt.rel y η → tgtRel (e.symm y) (mulFormsHalf b₀ x.raw.δ η)) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := targetNorm_mulFormsHalf_le (X := x.raw) hc b₀
  obtain ⟨C₂, hC₂, hle₂⟩ := mixedTargetNorm_mulFormsHalf_le (x := x) hc b₀
  have fwd : ∀ y₀ : Y₀, ∃ v : Y_c, ∀ η, tgtRel y₀ η → mt.rel v (mulFormsHalf b₀ (-x.raw.δ) η) := by
    intro y₀
    obtain ⟨η₀, hη₀⟩ := r₀.exists_rep y₀
    have hm' : mulFormsHalf b₀ (-x.raw.δ) η₀ ∈ mt.choice.targetCarrier := by
      rw [hmt]; exact mulFormsHalf_mem_targetCarrier hc b₀ (r₀.rep_mem _ _ hη₀)
    obtain ⟨v, hv⟩ := mt.isRealization.surj _ hm'
    refine ⟨v, fun η hη => ?_⟩
    have hsub := r₀.rel_add _ _ _ _ hη₀ (r₀.rel_smul (-1) _ _ hη)
    have h0 : mixedTargetNorm c b₀ (η₀ + (-1 : ℝ) • η) = 0 := by
      rw [← r₀.norm_rep _ _ hsub, neg_one_smul, add_neg_cancel, norm_zero]
    have h0' : c.targetNorm (mulFormsHalf b₀ (-x.raw.δ) (η₀ + (-1 : ℝ) • η)) = 0 := by
      have hbd := hle₁ _ (r₀.rep_mem _ _ hsub)
      have hnn : 0 ≤ c.targetNorm (mulFormsHalf b₀ (-x.raw.δ) (η₀ + (-1 : ℝ) • η)) :=
        Finset.sum_nonneg fun _ _ => FloerModels.alongNorm_nonneg _
      rw [h0, mul_zero] at hbd
      exact le_antisymm hbd hnn
    have hm1 : mulFormsHalf b₀ (-x.raw.δ) η ∈ mt.choice.targetCarrier := by
      rw [hmt]; exact mulFormsHalf_mem_targetCarrier hc b₀ (r₀.rep_mem _ _ hη)
    obtain ⟨v', hv'⟩ := mt.isRealization.surj _ hm1
    have hvsub := mt.isRealization.rel_add _ _ _ _ hv (mt.isRealization.rel_smul (-1) _ _ hv')
    have hveq : v + (-1 : ℝ) • v' = 0 := by
      rw [← norm_eq_zero, mt.isRealization.norm_rep _ _ hvsub]
      have heq : mulFormsHalf b₀ (-x.raw.δ) η₀ + (-1 : ℝ) • mulFormsHalf b₀ (-x.raw.δ) η =
          mulFormsHalf b₀ (-x.raw.δ) (η₀ + (-1 : ℝ) • η) := by
        rw [mulFormsHalf_add, mulFormsHalf_smul]
      rw [heq, hmt]; exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hveq
    rwa [hveq]
  have bwd : ∀ y : Y_c, ∃ u : Y₀, ∀ η, mt.rel y η → tgtRel u (mulFormsHalf b₀ x.raw.δ η) := by
    intro y
    obtain ⟨η₀, hη₀⟩ := mt.isRealization.exists_rep y
    have hm' : mulFormsHalf b₀ x.raw.δ η₀ ∈ mixedTargetCarrier c b₀ :=
      mulFormsHalf_mem_mixedTargetCarrier hc b₀ (hmt ▸ mt.isRealization.rep_mem _ _ hη₀)
    obtain ⟨u, hu⟩ := r₀.surj _ hm'
    refine ⟨u, fun η hη => ?_⟩
    have hsub := mt.isRealization.rel_add _ _ _ _ hη₀ (mt.isRealization.rel_smul (-1) _ _ hη)
    have h0 : c.targetNorm (η₀ + (-1 : ℝ) • η) = 0 := by
      have := mt.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero, hmt] at this
      exact this.symm
    have h0' : mixedTargetNorm c b₀ (mulFormsHalf b₀ x.raw.δ (η₀ + (-1 : ℝ) • η)) = 0 := by
      have hbd := hle₂ _ (hmt ▸ mt.isRealization.rep_mem _ _ hsub)
      have hnn := mixedTargetNorm_nonneg c b₀ (mulFormsHalf b₀ x.raw.δ (η₀ + (-1 : ℝ) • η))
      rw [h0, mul_zero] at hbd
      exact le_antisymm hbd hnn
    have hm1 : mulFormsHalf b₀ x.raw.δ η ∈ mixedTargetCarrier c b₀ :=
      mulFormsHalf_mem_mixedTargetCarrier hc b₀ (hmt ▸ mt.isRealization.rep_mem _ _ hη)
    obtain ⟨u', hu'⟩ := r₀.surj _ hm1
    have husub := r₀.rel_add _ _ _ _ hu (r₀.rel_smul (-1) _ _ hu')
    have hueq : u + (-1 : ℝ) • u' = 0 := by
      rw [← norm_eq_zero, r₀.norm_rep _ _ husub]
      have heq : mulFormsHalf b₀ x.raw.δ η₀ + (-1 : ℝ) • mulFormsHalf b₀ x.raw.δ η =
          mulFormsHalf b₀ x.raw.δ (η₀ + (-1 : ℝ) • η) := by
        rw [mulFormsHalf_add, mulFormsHalf_smul]
      rw [heq]; exact h0'
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hueq
    rwa [hueq]
  choose f hf using fwd
  choose g hg using bwd
  let Lf : Y₀ →ₗ[ℝ] Y_c :=
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨η, hη⟩ := r₀.exists_rep u
        obtain ⟨θ, hθ⟩ := r₀.exists_rep v
        have h1 := hf _ _ (r₀.rel_add _ _ _ _ hη hθ)
        rw [mulFormsHalf_add] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_add _ _ _ _ (hf _ _ hη) (hf _ _ hθ))
      map_smul' := fun r u => by
        obtain ⟨η, hη⟩ := r₀.exists_rep u
        have h1 := hf _ _ (r₀.rel_smul r _ _ hη)
        rw [mulFormsHalf_smul] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_smul r _ _ (hf _ _ hη)) }
  let Lg : Y_c →ₗ[ℝ] Y₀ :=
    { toFun := g
      map_add' := fun u v => by
        obtain ⟨η, hη⟩ := mt.isRealization.exists_rep u
        obtain ⟨θ, hθ⟩ := mt.isRealization.exists_rep v
        have h1 := hg _ _ (mt.isRealization.rel_add _ _ _ _ hη hθ)
        rw [mulFormsHalf_add] at h1
        exact r₀.unique _ _ _ h1 (r₀.rel_add _ _ _ _ (hg _ _ hη) (hg _ _ hθ))
      map_smul' := fun r u => by
        obtain ⟨η, hη⟩ := mt.isRealization.exists_rep u
        have h1 := hg _ _ (mt.isRealization.rel_smul r _ _ hη)
        rw [mulFormsHalf_smul] at h1
        exact r₀.unique _ _ _ h1 (r₀.rel_smul r _ _ (hg _ _ hη)) }
  have hgf : ∀ u : Y₀, g (f u) = u := fun u => by
    obtain ⟨η, hη⟩ := r₀.exists_rep u
    have h1 := hg _ _ (hf _ _ hη)
    rw [mulFormsHalf_cancel] at h1
    exact r₀.unique _ _ _ h1 hη
  have hfg : ∀ v : Y_c, f (g v) = v := fun v => by
    obtain ⟨η, hη⟩ := mt.isRealization.exists_rep v
    have h1 := hf _ _ (hg _ _ hη)
    rw [mulFormsHalf_cancel_neg] at h1
    exact mt.isRealization.unique _ _ _ h1 hη
  have hLf_cont : Continuous Lf :=
    (Lf.mkContinuous C₁ fun u => by
      obtain ⟨η, hη⟩ := r₀.exists_rep u
      change ‖f u‖ ≤ C₁ * ‖u‖
      rw [r₀.norm_rep _ _ hη, mt.isRealization.norm_rep _ _ (hf _ _ hη), hmt]
      exact hle₁ η (r₀.rep_mem _ _ hη)).continuous
  have hLg_cont : Continuous Lg :=
    (Lg.mkContinuous C₂ fun v => by
      obtain ⟨η, hη⟩ := mt.isRealization.exists_rep v
      change ‖g v‖ ≤ C₂ * ‖v‖
      rw [mt.isRealization.norm_rep _ _ hη, r₀.norm_rep _ _ (hg _ _ hη), hmt]
      exact hle₂ η (hmt ▸ mt.isRealization.rep_mem _ _ hη)).continuous
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear Lf Lg (LinearMap.ext hfg) (LinearMap.ext hgf)
           continuous_toFun := hLf_cont
           continuous_invFun := hLg_cont }, hf, hg⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
