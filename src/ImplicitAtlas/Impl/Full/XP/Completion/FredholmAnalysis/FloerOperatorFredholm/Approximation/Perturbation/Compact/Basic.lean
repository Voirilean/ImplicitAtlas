import ImplicitAtlas.Specs.Full.EL.FloerDerivativeTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Rellich
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Basic

/-!
# The difference of the linearised operators of two Floer cylinders is compact

Pardon, arXiv:1309.2370v6, proof of C.11.1 with B.5 and C.4–C.5.  Let `U` be a smooth cylinder
which is the orbit far out and agrees with `u` up to the pullback transport `τ`.  In the complete
weighted models of the two cylinders, the difference `f A e⁻¹ - A₀` of the transported
linearisation and the linearisation at `U` is compact: on the compact part the difference is a
term of order zero with a `W^{k-1,2}` coefficient, and far out it is a term of order zero whose
coefficient is small with the first jet of the tube coordinates of `u`.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
  (WeightedL2 isOpen_endStrip)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (pt)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (sob_add sob_mono sob_restrict indices_mem)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tail_weighted contDiffOn_logAt)
open scoped Manifold ContDiff Topology ENNReal

theorem jetPow_mono {n k k' : ℕ} (h : k ≤ k') (δ N : ℝ)
    (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) :
    floerTailJetPow k δ N G ≤ floerTailJetPow k' δ N G := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset fun ab hab => ?_
  obtain ⟨a, b⟩ := ab
  exact indices_mem.2 ((indices_mem.1 hab).trans h)

theorem indices_sub {k k' : ℕ} (h : k ≤ k') {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices k) :
    ab ∈ chartMultiIndices k' := by
  obtain ⟨a, b⟩ := ab
  exact indices_mem.2 ((indices_mem.1 hab).trans h)

/-- The analytic core: along solutions of the two weak equations with bounded source norm, the
differences of the transported values and the values at `U` have a Cauchy subsequence. -/
theorem core (x : FloerOperatorDatum) (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q) (hU : U.weighted x.raw.k x.raw.δ)
    (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true))
    (hfar : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
        else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (C : FloerConnectionData x.raw) (c0 : FloerNormChoice x.raw) :
    ∃ (cs : FloerNormChoice x.raw)
      (ct : FloerNormChoice (⟨{ x.raw with map := U }, hU⟩ : FloerOperatorDatum).raw),
      ∀ (ξ : ℕ → FloerAlong x.raw) (η : ℕ → FloerForms x.raw)
        (η₀ : ℕ → FloerForms (⟨{ x.raw with map := U }, hU⟩ : FloerOperatorDatum).raw) (R : ℝ),
        (∀ l, ξ l ∈ cs.sourceCarrier) → (∀ l, cs.sourceNorm (ξ l) ≤ R) →
        (∀ l, FloerWeakEquation C .trajectory (ξ l) (η l)) →
        (∀ l, FloerWeakEquation (conn0 C U hU) .trajectory (τ.along U (ξ l)) (η₀ l)) →
        (∀ l, τ.forms U (η l) + (-1 : ℝ) • η₀ l ∈ ct.targetCarrier) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun p : ℕ × ℕ => ct.targetNorm
          ((τ.forms U (η (φ p.1)) + (-1 : ℝ) • η₀ (φ p.1)) +
            (-1 : ℝ) • (τ.forms U (η (φ p.2)) + (-1 : ℝ) • η₀ (φ p.2)))) atTop (𝓝 0) := by
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  have hδ : 0 < x.raw.δ := x.raw.small.2.1
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  choose s0 σ Rc I hσ hσ0 hσ1 hI hs0 hJ hH hτ hσI using fun b => remote_const τ b
  choose Ro hRo using fun b => orbit_far U hfar b
  choose Wc Ψ ρ T ε hWo hρ hWρ hΨ h0 hmem hΨeq using fun b (d : Fin 2) =>
    exists_tail_coef τ C (c0.tube b) (σ b) (s0 b) d
  choose Cst hCst lam0 hlam0 hwin using fun b d =>
    window_bound (m := x.raw.k - 1) (by omega) (Ψ b d) (Wc b d) (hWo b d) (ρ b d) (hρ b d)
      (hWρ b d) (hΨ b d) (h0 b d)
  have htail := fun b => tjet_tail x c0 b
  choose Gh hGh using fun b => tail_weighted (htail b)
  have hPh : ∀ b, floerTailJetPow (x.raw.k - 1) x.raw.δ c0.cut (Gh b) ≠ ⊤ := fun b =>
    jetPow_ne_top fun i ab hab => (hGh b i ab hab).2
  obtain ⟨H, hH'⟩ : ∃ H : Bool → ℝ, ∀ b,
      ((((c0.tube b).n + ((c0.tube b).n + (c0.tube b).n) : ℕ)) : ℝ) *
        Real.sqrt (3 * (floerTailJetPow (x.raw.k - 1) x.raw.δ c0.cut (Gh b)).toReal) = H b :=
    ⟨_, fun _ => rfl⟩
  have hwC : ∀ b, ContDiffOn ℝ 2 (x.raw.map.logAt b (c0.tube b)) (endStrip c0.cut) := fun b =>
    contDiffOn_logAt x c0 b
  choose Ts hTs using fun b d => small_of_tail (by omega : 4 ≤ x.raw.k - 1) hδ
    (tjet_periodic (logAt_periodic' b (c0.tube b))) (tjet_continuousOn (hwC b)) (htail b)
    (hρ b d)
  have hev : ∀ᶠ M : ℝ in atTop, c0.cut ≤ M ∧ (∀ b, Rc b ≤ M ∧ Ro b < M) ∧
      ∀ b d, Ts b d ≤ M ∧ Real.exp (-(x.raw.δ * M)) * (H b + 1) ≤ lam0 b d := by
    refine (eventually_ge_atTop _).and ((eventually_all.2 fun b =>
      (eventually_ge_atTop _).and (eventually_gt_atTop _)).and
      (eventually_all.2 fun b => eventually_all.2 fun d => (eventually_ge_atTop _).and ?_))
    have h1 : Tendsto (fun M : ℝ => Real.exp (-(x.raw.δ * M)) * (H b + 1)) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).mul_const (H b + 1)
      rwa [zero_mul] at h2
    exact h1.eventually_le_const (hlam0 b d)
  obtain ⟨M, hM0, hMb, hMbd⟩ := hev.exists
  have hMnn : 0 ≤ M := c0.zero_le_cut.trans hM0
  obtain ⟨m, z, r, hr, hra, hrb, hcov⟩ := exists_disc_cover U (M + 1)
  obtain ⟨n, ⟨eE⟩⟩ : ∃ n, Nonempty (x.raw.target.E ≃L[ℝ] (Fin n → ℝ)) :=
    ⟨_, ⟨(Module.finBasis ℝ x.raw.target.E).equivFun.toContinuousLinearEquiv⟩⟩
  have hbc : ∀ (c : PlaneCoord) (s : ℝ), IsCompact (closure (ball c s)) := fun c s =>
    (isCompact_closedBall c s).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsub : ∀ j (s : ℝ), s ≤ r j → closure (ball (z j) s) ⊆ closedBall (z j) (r j) :=
    fun j s h => closure_ball_subset_closedBall.trans (closedBall_subset_closedBall h)
  have hins : ∀ (c : PlaneCoord) (s t : ℝ), s < t → closure (ball c s) ⊆ ball c t :=
    fun c s t h => closure_ball_subset_closedBall.trans (closedBall_subset_ball h)
  have r4 : ∀ j, r j / 4 ≤ r j := fun j => by linarith [hr j]
  have r2 : ∀ j, r j / 2 ≤ r j := fun j => by linarith [hr j]
  have r34 : ∀ j, 3 * r j / 4 ≤ r j := fun j => by linarith [hr j]
  -- the norm of the source
  obtain ⟨cs, -, hcsnorm, hcstail, hcsob⟩ : ∃ cs : FloerNormChoice x.raw,
      cs.cut = M ∧ cs.sourceNorm = (fun ξ : FloerAlong x.raw =>
        (∑ j, chartSobolevNormVec (ball (z j) (r j / 2)) x.raw.k 2 (fun y =>
          eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
            x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ y)))) +
          ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ M (x.raw.tubeExpr b (c0.tube b) ξ)) ∧
      (∀ ξ ∈ cs.sourceCarrier, ∀ b,
        IsFloerTail x.raw.k x.raw.δ M (x.raw.tubeExpr b (c0.tube b) ξ)) ∧
      (∀ ξ ∈ cs.sourceCarrier, ∀ j, IsChartSobolevVec (ball (z j) (r j / 2)) x.raw.k 2
        (fun y => eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ y)))) := by
    let cs : FloerNormChoice x.raw :=
      { cut := M
        zero_le_cut := hMnn
        tube := c0.tube
        inTube := fun b y hy => c0.inTube b y (hM0.trans hy)
        m := m
        patch := fun j =>
          { base := x.raw.liftMap (z j)
            dim := n
            frame := eE
            region := ball (z j) (r j / 2)
            isOpen_region := isOpen_ball
            isCompact_closure := hbc _ _
            inPatch := fun y hy => hra j (hsub j _ (r2 j) hy) }
        covers := fun y hy => by
          obtain ⟨j, hj⟩ := mem_iUnion.1
            (hcov ⟨hy.1, hy.2.1, hy.2.2.trans (le_add_of_nonneg_right zero_le_one)⟩)
          exact mem_iUnion.2 ⟨j, ball_subset_ball (by linarith [hr j]) hj⟩ }
    exact ⟨cs, rfl, rfl, fun ξ hξ b => hξ.2.2 b, fun ξ hξ j => hξ.2.1 (cs.patch j)⟩
  -- the norm of the target
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  obtain ⟨ct, hctn, hctt⟩ : ∃ ct : FloerNormChoice x₀.raw,
      ct.targetNorm = (fun θ : FloerForms x₀.raw => ∑ d : Fin 2,
        ((∑ j, chartSobolevNormVec (ball (z j) (r j / 4)) (x.raw.k - 1) 2 (fun y =>
          eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
            x.raw.toCoords (U.outward true (z j)) (U.outward true y))
              ((show PlaneCoord →L[ℝ] x.raw.target.E from θ y) (planeDir d))))) +
          ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ (M + 1)
            (x₀.raw.tubeExpr b (c0.tube b)
              (fun y => (show PlaneCoord →L[ℝ] x.raw.target.E from θ y) (planeDir d))))) ∧
      (∀ θ ∈ ct.targetCarrier, ∀ (d : Fin 2) (b : Bool),
        IsFloerTail (x.raw.k - 1) x.raw.δ (M + 1) (x₀.raw.tubeExpr b (c0.tube b)
          (fun y => (show PlaneCoord →L[ℝ] x.raw.target.E from θ y) (planeDir d)))) := by
    let ct : FloerNormChoice x₀.raw :=
      { cut := M + 1
        zero_le_cut := add_nonneg hMnn zero_le_one
        tube := c0.tube
        inTube := fun b => inTube_of_orbit U b (c0.tube b) (Ro b) (M + 1) (hRo b)
          (by linarith [(hMb b).2])
        m := m
        patch := fun j =>
          { base := U.outward true (z j)
            dim := n
            frame := eE
            region := ball (z j) (r j / 4)
            isOpen_region := isOpen_ball
            isCompact_closure := hbc _ _
            inPatch := fun y hy => hrb j (hsub j _ (r4 j) hy) }
        covers := fun y hy => hcov hy }
    exact ⟨ct, rfl, fun θ hθ d b => (hθ.2.2 d).2 b⟩
  refine ⟨cs, ct, fun ξ η η₀ R hξ hR hw hw0 hκ => ?_⟩
  have hξ2 : ∀ l, x.raw.IsLocalSobolev x.raw.k (ξ l) := fun l => (hξ l).2.1
  -- the discs
  obtain ⟨g, hg⟩ : ∃ g : Fin m → ℕ → PlaneCoord → Fin n → ℝ, ∀ j l y,
      g j l y = eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ l y)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hgf : ∀ j l, g j l = fun y => eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ l y)) := fun j l =>
    funext (hg j l)
  have hgW : ∀ j l, IsChartSobolevVec (ball (z j) (r j / 2)) x.raw.k 2 (g j l) := fun j l => by
    rw [hgf]
    exact hcsob _ (hξ l) j
  have hgC : ∀ j l, chartSobolevNormVec (ball (z j) (r j / 2)) x.raw.k 2 (g j l) ≤ R := by
    intro j l
    refine le_trans ?_ (hR l)
    rw [hcsnorm, hgf]
    exact le_trans (Finset.single_le_sum (f := fun j =>
      chartSobolevNormVec (ball (z j) (r j / 2)) x.raw.k 2 (fun y =>
        eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ l y))))
      (fun _ _ => normVec_nonneg _ _ _) (Finset.mem_univ j))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg' _))
  obtain ⟨φ0, hφ0, hR0⟩ := region_rellich (k := x.raw.k) (by omega)
    (fun j => ball (z j) (3 * r j / 8)) (fun j => ball (z j) (r j / 2)) (fun _ => isOpen_ball)
    (fun _ => hbc _ _) (fun _ => isOpen_ball)
    (fun j => hins _ _ _ (by linarith [hr j])) g R hgW hgC
  -- the ends
  obtain ⟨χ, hχ⟩ : ∃ χ : (b : Bool) → ℕ → PlaneCoord → Fin (c0.tube b).n → ℝ,
      ∀ b l, χ b l = x.raw.tubeExpr b (c0.tube b) (ξ l) := ⟨_, fun _ _ => rfl⟩
  have hχt : ∀ b l, IsFloerTail x.raw.k x.raw.δ M (χ b l) := fun b l => by
    rw [hχ]
    exact hcstail _ (hξ l) b
  have hχn : ∀ b l, floerTailNorm x.raw.k x.raw.δ M (χ b l) ≤ R := by
    intro b l
    refine le_trans ?_ (hR l)
    rw [hcsnorm, hχ]
    exact le_trans (Finset.single_le_sum (f := fun b =>
      floerTailNorm x.raw.k x.raw.δ M (x.raw.tubeExpr b (c0.tube b) (ξ l)))
      (fun _ _ => floerTailNorm_nonneg' _) (Finset.mem_univ b))
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => normVec_nonneg _ _ _))
  choose F hF hFpow using fun b l => exists_jet_of_norm (hχt b l) (hχn b l)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ≥0∞, ENNReal.ofReal (R ^ 2) + 1 = B := ⟨_, rfl⟩
  have hB : B ≠ ⊤ := hBdef ▸ ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hFB : ∀ b l, floerTailJetPow x.raw.k x.raw.δ M (F b l) ≤ B := fun b l =>
    hBdef ▸ hFpow b l
  have hFw : ∀ b l, ∀ i, ∀ ab ∈ chartMultiIndices x.raw.k,
      chartWeakDerivMulti (endStrip M) ab (fun y => χ b l y i) (F b l i ab) ∧
        WeightedL2 x.raw.δ M (F b l i ab) := fun b l =>
    weighted_of_jet (hF b l) (ne_top_of_le_ne_top hB (hFB b l))
  have hper : ∀ b l, IsPeriodicAE (χ b l) := fun b l => by
    rw [hχ]
    exact periodic_tubeExpr x.raw b (c0.tube b) (hξ l).1
  obtain ⟨φ1, hφ1, hR1⟩ := windows_rellich (k := x.raw.k) (by omega) hδ.le hMnn
    (fun l => χ false (φ0 l)) (fun l => hper _ _) (fun l => F false (φ0 l))
    (fun l => hFw _ _) B hB (fun l => hFB _ _)
  obtain ⟨φ2, hφ2, hR2⟩ := windows_rellich (k := x.raw.k) (by omega) hδ.le hMnn
    (fun l => χ true (φ0 (φ1 l))) (fun l => hper _ _) (fun l => F true (φ0 (φ1 l)))
    (fun l => hFw _ _) B hB (fun l => hFB _ _)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℕ, ∀ l, φ0 (φ1 (φ2 l)) = φ l := ⟨_, fun _ => rfl⟩
  have hpat : ∀ j, Tendsto (fun p : ℕ × ℕ => chartSobolevNormVec (ball (z j) (3 * r j / 8))
      (x.raw.k - 1) 2 (g j (φ p.1) - g j (φ p.2))) atTop (𝓝 0) := by
    intro j
    have h := tendsto_pairs_comp (u := fun i i' => chartSobolevNormVec (ball (z j) (3 * r j / 8))
      (x.raw.k - 1) 2 (g j (φ0 i) - g j (φ0 i'))) (hR0 j) (ψ := fun l => φ1 (φ2 l))
      (hφ1.comp hφ2)
    simp only [hφdef] at h
    exact h
  have hwin' : ∀ b (j : ℕ), Tendsto (fun p : ℕ × ℕ => chartSobolevNormVec winU (x.raw.k - 1) 2
      ((fun y => χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j))) -
        (fun y => χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j))))) atTop (𝓝 0) := by
    intro b j
    cases b
    · have h := tendsto_pairs_comp (u := fun i i' => chartSobolevNormVec winU (x.raw.k - 1) 2
        ((fun y => χ false (φ0 (φ1 i)) (y + pt 0 (M + 1 / 4 + j))) -
          (fun y => χ false (φ0 (φ1 i')) (y + pt 0 (M + 1 / 4 + j))))) (hR1 j) (ψ := φ2) hφ2
      simp only [hφdef] at h
      exact h
    · have h := hR2 j
      simp only [hφdef] at h
      exact h
  have hφm : StrictMono φ := by
    have h : StrictMono (fun l => φ0 (φ1 (φ2 l))) := hφ0.comp (hφ1.comp hφ2)
    simpa only [hφdef] using h
  refine ⟨φ, hφm, ?_⟩
  -- the weak equations in coordinates
  have hid : ∀ j l, ∀ᵐ y ∂volume.restrict (ball (z j) (3 * r j / 4)), ∀ d : Fin 2,
      (show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.toCoords (U.outward true (z j)) (U.outward true y))
          ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U (η l) y) (planeDir d) -
            (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ l y) (planeDir d)) =
        xiVal τ C (x.raw.liftMap (z j)) (U.outward true (z j)) d
          (pack U (x.raw.liftMap (z j)) (U.outward true (z j)) y)
          ((show x.raw.target.E →L[ℝ] x.raw.target.E from
            x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ l y)) := fun j l =>
    ae_identity C τ U hU hsm hdom _ _ isOpen_ball (hbc _ _)
      (fun y hy => hra j (hsub j _ (r34 j) hy)) (fun y hy => hrb j (hsub j _ (r34 j) hy))
      (ξ l) (hξ2 l) (η l) (η₀ l) (hw l) (hw0 l)
  choose Cp hCp hpb using fun j (d : Fin 2) =>
    patch_bound τ C U hsm hdom (x.raw.liftMap (z j)) (U.outward true (z j)) eE d
      (O := ball (z j) (3 * r j / 4)) (U1 := ball (z j) (3 * r j / 8))
      (V1 := ball (z j) (r j / 4)) isOpen_ball (hbc _ _)
      (fun y hy => hra j (hsub j _ (r34 j) hy)) (fun y hy => hrb j (hsub j _ (r34 j) hy))
      isOpen_ball ⟨hbc _ _, hins _ _ _ (by linarith [hr j])⟩ isOpen_ball
      ⟨hbc _ _, hins _ _ _ (by linarith [hr j])⟩
  have hfi : ∀ b d l, ∀ᵐ y ∂volume.restrict (endStrip M),
      Ψ b d (y 0, tjet (x.raw.map.logAt b (c0.tube b)) y) (χ b l y) =
        x₀.raw.tubeExpr b (c0.tube b)
          (fun z => (show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U (η l) z) (planeDir d) -
            (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ l z) (planeDir d)) y := by
    intro b d l
    rw [hχ]
    exact far_identity x C τ U hU hsm hdom b (c0.tube b) c0.cut (c0.inTube b) (hwC b) (ξ l)
      (hξ2 l) (η l) (η₀ l) (hw l) (hw0 l) d (σ b) (hσ b) (hσ0 b) (hσ1 b) (s0 b) (I b) (hI b)
      (hs0 b) (hJ b) (hH b) (hτ b) M hM0 (fun y hy => hRo b y ((hMb b).2.trans hy))
      (fun y hy => hσI b y ((hMb b).1.trans_lt hy)) (Ψ b d) (ρ b d) (T b d) (ε b d)
      (fun y hy => hTs b d y ((hMbd b d).1.trans_lt hy)) (hmem b d) (hΨeq b d)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℕ → FloerForms x₀.raw, ∀ l,
      τ.forms U (η l) + (-1 : ℝ) • η₀ l = κ l := ⟨_, fun _ => rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℕ × ℕ → Fin 2 → FloerAlong x₀.raw, ∀ p d y,
      (show PlaneCoord →L[ℝ] x.raw.target.E from
        (κ (φ p.1) + (-1 : ℝ) • κ (φ p.2)) y) (planeDir d) = θ p d y :=
    ⟨_, fun _ _ _ => rfl⟩
  have hθ : ∀ p d y, θ p d y =
      ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U (η (φ p.1)) y) (planeDir d) -
        (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ (φ p.1) y) (planeDir d)) -
      ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U (η (φ p.2)) y) (planeDir d) -
        (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ (φ p.2) y) (planeDir d)) := by
    intro p d y
    rw [← hθdef, ← hκdef, ← hκdef]
    show ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U (η (φ p.1)) y) (planeDir d) +
          (-1 : ℝ) • (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ (φ p.1) y) (planeDir d)) +
        (-1 : ℝ) •
          ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U (η (φ p.2)) y) (planeDir d) +
            (-1 : ℝ) • (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ (φ p.2) y) (planeDir d)) = _
    simp only [neg_one_smul, ← sub_eq_add_neg]
  have hκmem : ∀ p : ℕ × ℕ, κ (φ p.1) + (-1 : ℝ) • κ (φ p.2) ∈ ct.targetCarrier := fun p => by
    rw [← hκdef, ← hκdef]
    exact FloerModels.target_add ct (hκ _) (FloerModels.target_smul ct (-1) (hκ _))
  have e : (fun p : ℕ × ℕ => ct.targetNorm
      ((τ.forms U (η (φ p.1)) + (-1 : ℝ) • η₀ (φ p.1)) +
        (-1 : ℝ) • (τ.forms U (η (φ p.2)) + (-1 : ℝ) • η₀ (φ p.2)))) =
      fun p => ∑ d : Fin 2,
        ((∑ j, chartSobolevNormVec (ball (z j) (r j / 4)) (x.raw.k - 1) 2 (fun y =>
          eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
            x.raw.toCoords (U.outward true (z j)) (U.outward true y)) (θ p d y)))) +
          ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ (M + 1)
            (x₀.raw.tubeExpr b (c0.tube b) (θ p d))) := by
    funext p
    rw [hκdef, hκdef, hctn]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : (fun y => (show PlaneCoord →L[ℝ] x.raw.target.E from
        (κ (φ p.1) + (-1 : ℝ) • κ (φ p.2)) y) (planeDir d)) = θ p d := funext (hθdef p d)
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun b _ => ?_)
    · exact congrArg _ (funext fun y => by rw [hθdef])
    · rw [e1]
  rw [e]
  have hpatch : ∀ (d : Fin 2) (j : Fin m), Tendsto (fun p : ℕ × ℕ =>
      chartSobolevNormVec (ball (z j) (r j / 4)) (x.raw.k - 1) 2 (fun y =>
        eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords (U.outward true (z j)) (U.outward true y)) (θ p d y))))
      atTop (𝓝 0) := by
    intro d j
    have hbound : ∀ p : ℕ × ℕ,
        chartSobolevNormVec (ball (z j) (r j / 4)) (x.raw.k - 1) 2 (fun y =>
          eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
            x.raw.toCoords (U.outward true (z j)) (U.outward true y)) (θ p d y))) ≤
        (Cp j d).toReal * chartSobolevNormVec (ball (z j) (3 * r j / 8)) (x.raw.k - 1) 2
          (g j (φ p.1) - g j (φ p.2)) := by
      intro p
      obtain ⟨v, hv⟩ : ∃ v : PlaneCoord → x.raw.target.E, ∀ y,
          eE.symm (g j (φ p.1) y - g j (φ p.2) y) = v y := ⟨_, fun _ => rfl⟩
      have hev : ∀ y, eE (v y) = g j (φ p.1) y - g j (φ p.2) y := fun y => by
        rw [← hv, eE.apply_symm_apply]
      have hT : ∀ l i, IsChartSobolev (ball (z j) (3 * r j / 8)) (x.raw.k - 1) 2
          (fun y => g j l y i) := fun l i =>
        sob_mono (by omega) (sob_restrict isOpen_ball isOpen_ball
          (ball_subset_ball (by linarith [hr j])) (hgW j l i))
      have hvS : ∀ i, IsChartSobolev (ball (z j) (3 * r j / 8)) (x.raw.k - 1) 2
          (fun y => eE (v y) i) := by
        intro i
        have h2 := sob_add isOpen_ball (hT (φ p.1) i) (sob_const_mul' (-1) (hT (φ p.2) i))
        have e2 : (fun y => eE (v y) i) =
            fun y => g j (φ p.1) y i + (-1) * g j (φ p.2) y i := by
          funext y
          rw [hev, Pi.sub_apply]
          ring
        rw [e2]
        exact h2
      obtain ⟨hmemV, hbd⟩ := hpb j d v hvS
      have hae : ∀ i, (fun y => eE (xiVal τ C (x.raw.liftMap (z j)) (U.outward true (z j)) d
            (pack U (x.raw.liftMap (z j)) (U.outward true (z j)) y) (v y)) i)
          =ᵐ[volume.restrict (ball (z j) (r j / 4))]
          fun y => eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
            x.raw.toCoords (U.outward true (z j)) (U.outward true y)) (θ p d y)) i := by
        intro i
        have hsubV : ball (z j) (r j / 4) ⊆ ball (z j) (3 * r j / 4) :=
          ball_subset_ball (by linarith [hr j])
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubV (hid j (φ p.1)),
          ae_restrict_of_ae_restrict_of_subset hsubV (hid j (φ p.2))] with y h1 h2
        have e1 : v y = (show x.raw.target.E →L[ℝ] x.raw.target.E from
              x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ (φ p.1) y) -
            (show x.raw.target.E →L[ℝ] x.raw.target.E from
              x.raw.toCoords (x.raw.liftMap (z j)) (x.raw.liftMap y)) (ξ (φ p.2) y) := by
          rw [← hv, hg, hg, ← _root_.map_sub, eE.symm_apply_apply]
        have key : xiVal τ C (x.raw.liftMap (z j)) (U.outward true (z j)) d
              (pack U (x.raw.liftMap (z j)) (U.outward true (z j)) y) (v y) =
            (show x.raw.target.E →L[ℝ] x.raw.target.E from
              x.raw.toCoords (U.outward true (z j)) (U.outward true y)) (θ p d y) := by
          rw [e1, ← xiL_apply, _root_.map_sub, xiL_apply, xiL_apply, ← h1 d, ← h2 d, hθ,
            ← _root_.map_sub]
        exact congrArg (fun w => eE w i) key
      have hn : ∀ i, chartSobolevNorm (ball (z j) (r j / 4)) (x.raw.k - 1) 2
            (fun y => eE ((show x.raw.target.E →L[ℝ] x.raw.target.E from
              x.raw.toCoords (U.outward true (z j)) (U.outward true y)) (θ p d y)) i) =
          chartSobolevNorm (ball (z j) (r j / 4)) (x.raw.k - 1) 2
            (fun y => eE (xiVal τ C (x.raw.liftMap (z j)) (U.outward true (z j)) d
              (pack U (x.raw.liftMap (z j)) (U.outward true (z j)) y) (v y)) i) := fun i =>
        ((ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant _ isOpen_ball _ 2
          two_exp _ _ (hae i) (hmemV i)).2.2).symm
      have hsumT : ∑ i, chartSobolevENorm (ball (z j) (3 * r j / 8)) (x.raw.k - 1) 2
          (fun y => eE (v y) i) ≠ ⊤ :=
        (ENNReal.sum_lt_top.2 fun i _ => (enorm_fin isOpen_ball (hvS i)).lt_top).ne
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hCp j d) hsumT) hbd
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ => enorm_fin isOpen_ball (hmemV i),
        ENNReal.toReal_sum fun i _ => enorm_fin isOpen_ball (hvS i)] at h1
      have e3 : ∀ i, (fun y => eE (v y) i) = fun y => (g j (φ p.1) - g j (φ p.2)) y i :=
        fun i => funext fun y => by
          rw [hev]
          rfl
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => hn i)) (h1.trans (le_of_eq ?_))
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [e3]
      rfl
    refine squeeze_zero (fun p => normVec_nonneg _ _ _) hbound ?_
    have h1 := (hpat j).const_mul (Cp j d).toReal
    rwa [mul_zero] at h1
  have htailT : ∀ (d : Fin 2) (b : Bool), Tendsto (fun p : ℕ × ℕ =>
      floerTailNorm (x.raw.k - 1) x.raw.δ (M + 1) (x₀.raw.tubeExpr b (c0.tube b) (θ p d)))
      atTop (𝓝 0) := by
    intro d b
    obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ≥0∞,
        ENNReal.ofReal (Real.exp (2 * x.raw.δ * (7 / 4)) * (H b + 1) ^ 2) * (Cst b d) ^ 2 = Kc :=
      ⟨_, rfl⟩
    have hKc : Kc ≠ ⊤ :=
      hKcdef ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (hCst b d))
    have h4B : 4 * B ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hB
    refine tendsto_of_remainder (fun p => floerTailNorm_nonneg' _)
      (fun (j : ℕ) (p : ℕ × ℕ) => chartSobolevNormVec winU (x.raw.k - 1) 2
        ((fun y => χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j))) -
          (fun y => χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j)))))
      (fun j => hwin' b j) Kc.toReal (((c0.tube b).n : ℝ) ^ 2 * 9 * (4 * B).toReal) hδ
      (fun J p => ?_)
    have hθt : IsFloerTail (x.raw.k - 1) x.raw.δ (M + 1)
        (x₀.raw.tubeExpr b (c0.tube b) (θ p d)) := by
      have h := hctt _ (hκmem p) d b
      have e1 : (fun y => (show PlaneCoord →L[ℝ] x.raw.target.E from
          (κ (φ p.1) + (-1 : ℝ) • κ (φ p.2)) y) (planeDir d)) = θ p d := funext (hθdef p d)
      rwa [e1] at h
    obtain ⟨G, hG, -⟩ := hθt
    obtain ⟨hdiff, hpow⟩ := jet_diff (hFw b (φ p.1)) (hFw b (φ p.2))
    have hq : ∀ᵐ y ∂volume.restrict (endStrip M),
        x₀.raw.tubeExpr b (c0.tube b) (θ p d) y =
          Ψ b d (y 0, tjet (x.raw.map.logAt b (c0.tube b)) y)
            (χ b (φ p.1) y - χ b (φ p.2) y) := by
      filter_upwards [hfi b d (φ p.1), hfi b d (φ p.2)] with y h1 h2
      rw [_root_.map_sub, h1, h2, ← tubeExpr_sub]
      exact congrArg (fun f => x₀.raw.tubeExpr b (c0.tube b) f y) (funext fun z => hθ p d z)
    have hs := series_bound (m := x.raw.k - 1) (n := (c0.tube b).n) (M0 := c0.cut) (M := M)
      hδ.le hM0 hMnn (Ψ b d) (Cst b d) (lam0 b d) (hwin b d)
      (tjet (x.raw.map.logAt b (c0.tube b))) (tjet_continuousOn (hwC b)) (Gh b) (hGh b) _ rfl
      (hPh b) (H b) (hH' b) (hMbd b d).2 (fun y => χ b (φ p.1) y - χ b (φ p.2) y)
      (fun i ab y => F b (φ p.1) i ab y - F b (φ p.2) i ab y)
      (fun i ab hab => hdiff i ab (indices_sub (Nat.sub_le _ _) hab))
      (x₀.raw.tubeExpr b (c0.tube b) (θ p d)) hq G (fun i ab hab => (hG i ab hab).1) J Kc hKcdef
    refine floerTailNorm_le_jet hG (add_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) (Real.exp_pos _).le))
      (hs.trans ?_)
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ =>
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) (Real.exp_pos _).le),
      ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)]
    refine add_le_add (Finset.sum_le_sum fun j _ => le_of_eq ?_) ?_
    · have hS : ∀ l i, IsChartSobolev winU (x.raw.k - 1) 2
          (fun y => χ b l (y + pt 0 (M + 1 / 4 + j)) i) := fun l i =>
        sob_mono (by omega) (window_jet hδ.le
          (show M ≤ M + 1 / 4 + j by
            have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
            linarith) (hFw b l i)).1
      have hSd : ∀ i, IsChartSobolev winU (x.raw.k - 1) 2 (fun y =>
          χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j)) i -
            χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j)) i) := by
        intro i
        have h2 := sob_add isOpen_winU (hS (φ p.1) i) (sob_const_mul' (-1) (hS (φ p.2) i))
        have e2 : (fun y => χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j)) i -
              χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j)) i) =
            fun y => χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j)) i +
              (-1) * χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j)) i := by
          funext y
          ring
        rw [e2]
        exact h2
      have e4 : (∑ i, chartSobolevENorm winU (x.raw.k - 1) 2 (fun y =>
            χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j)) i -
              χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j)) i)) =
          ENNReal.ofReal (chartSobolevNormVec winU (x.raw.k - 1) 2
            ((fun y => χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j))) -
              (fun y => χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j))))) := by
        unfold chartSobolevNormVec
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ?_]
        · refine Finset.sum_congr rfl fun i _ => ?_
          exact (ENNReal.ofReal_toReal (enorm_fin isOpen_winU (hSd i))).symm
        · exact ENNReal.toReal_nonneg
      show Kc * (∑ i, chartSobolevENorm winU (x.raw.k - 1) 2 (fun y =>
          χ b (φ p.1) (y + pt 0 (M + 1 / 4 + j)) i -
            χ b (φ p.2) (y + pt 0 (M + 1 / 4 + j)) i)) ^ 2 = _
      rw [e4, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKc,
        ENNReal.ofReal_pow (normVec_nonneg _ _ _)]
    · rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (by positivity)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKc]
      have hJP : floerTailJetPow (x.raw.k - 1) x.raw.δ M
          (fun i ab y => F b (φ p.1) i ab y - F b (φ p.2) i ab y) ≤ 4 * B := by
        refine (jetPow_mono (Nat.sub_le _ _) _ _ _).trans (hpow.trans ?_)
        refine (add_le_add (mul_le_mul_left' (hFB b (φ p.1)) 2)
          (mul_le_mul_left' (hFB b (φ p.2)) 2)).trans (le_of_eq ?_)
        ring
      have e5 : ENNReal.ofReal (((c0.tube b).n : ℝ) ^ 2 * 9 * (4 * B).toReal) =
          ((c0.tube b).n : ℝ≥0∞) ^ 2 * 9 * (4 * B) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h4B,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      rw [e5]
      refine (mul_le_mul_left' hJP _).trans (le_of_eq ?_)
      ring
  have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin 2)) fun d _ =>
    (tendsto_finset_sum (Finset.univ : Finset (Fin m)) fun j _ => hpatch d j).add
      (tendsto_finset_sum (Finset.univ : Finset Bool) fun b _ => htailT d b)
  have e0 : (∑ _d : Fin 2, ((∑ _j : Fin m, (0 : ℝ)) + ∑ _b : Bool, (0 : ℝ))) = 0 := by
    simp
  rw [e0] at hsum
  exact hsum

/-- **The difference of the linearised operators is compact.** -/
theorem proved :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      ∀ (τ : FloerPullbackTransport x.raw)
        (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
        (hU : U.weighted x.raw.k x.raw.δ),
        ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) →
        (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
          U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
            else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
        (∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom) →
        ∀ (W Y : Type)
          [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
          [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
          (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
          RealizesFloerDerivativeOn ms mt A →
        ∀ (W₀ Y₀ : Type)
          [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [CompleteSpace W₀]
          [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
          (ms₀ : FloerSourceModel ⟨{ x.raw with map := U }, hU⟩ W₀)
          (mt₀ : FloerTargetModel ⟨{ x.raw with map := U }, hU⟩ Y₀)
          (A₀ : W₀ →L[ℝ] Y₀),
          RealizesFloerDerivativeOn ms₀ mt₀ A₀ →
        ∀ (e : W ≃L[ℝ] W₀) (f : Y ≃L[ℝ] Y₀),
          (∀ (w : W) (ξ : FloerAlong x.raw), ms.rel w ξ → ms₀.rel (e w) (τ.along U ξ)) →
          (∀ (w : Y) (η : FloerForms x.raw), mt.rel w η → mt₀.rel (f w) (τ.forms U η)) →
          IsCompactOperator (fun w : W₀ =>
            ((f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W)) - A₀) w) := by
  intro x _ τ U hU hsm hfar hdom W Y _ _ _ _ _ _ ms mt A hA W₀ Y₀ _ _ _ _ _ _ ms₀ mt₀ A₀ hA₀
    e f he hf
  obtain ⟨C⟩ := hA.1
  obtain ⟨cs, ct, hcore⟩ := core x τ U hU hsm hfar hdom C ms.choice
  obtain ⟨Ws, iW1, iW2, iW3, msS, hms⟩ := FloerModels.exists_sourceModel cs
  obtain ⟨Y', iY1, iY2, iY3, mtT, hmt⟩ := FloerModels.exists_targetModel ct
  obtain ⟨Es, hEs, -⟩ := FloerModels.proved.2.2.1 x W Ws ms msS
  obtain ⟨E, hE, -⟩ := FloerModels.proved.2.2.2 _ Y₀ Y' mt₀ mtT
  obtain ⟨K, hK⟩ : ∃ K : W₀ →L[ℝ] Y₀,
      (f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W)) - A₀ = K := ⟨_, rfl⟩
  rw [hK]
  have hreal := msS.isRealization
  rw [hms] at hreal
  have hreal' := mtT.isRealization
  rw [hmt] at hreal'
  have hcomp : IsCompactOperator ((E : Y₀ →L[ℝ] Y').comp K) := by
    refine
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.compact_of_subseq
        _ fun w' hw' => ?_
    choose ξ hξ using fun l => ms.isRealization.exists_rep (e.symm (w' l))
    have hξs : ∀ l, msS.rel (Es (e.symm (w' l))) (ξ l) := fun l => hEs _ _ (hξ l)
    have hξc : ∀ l, ξ l ∈ cs.sourceCarrier := fun l => hreal.rep_mem _ _ (hξs l)
    have hξn : ∀ l, cs.sourceNorm (ξ l) ≤
        ‖(Es : W →L[ℝ] Ws)‖ * ‖(e.symm : W₀ →L[ℝ] W)‖ := fun l => by
      rw [← hreal.norm_rep _ _ (hξs l)]
      refine ((Es : W →L[ℝ] Ws).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ((e.symm : W₀ →L[ℝ] W).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hw' l))
    choose η hη using fun l => mt.isRealization.exists_rep (A (e.symm (w' l)))
    have hηm : ∀ l, η l ∈ mt.choice.targetCarrier := fun l =>
      mt.isRealization.rep_mem _ _ (hη l)
    have hw1 : ∀ l, FloerWeakEquation C .trajectory (ξ l) (η l) := fun l =>
      (hA.2 C _ _ (hξ l) _ (hηm l)).1 (hη l)
    choose η₀ hη₀ using fun l => mt₀.isRealization.exists_rep (A₀ (w' l))
    have h0m : ∀ l, η₀ l ∈ mt₀.choice.targetCarrier := fun l =>
      mt₀.isRealization.rep_mem _ _ (hη₀ l)
    have hrel0 : ∀ l, ms₀.rel (w' l) (τ.along U (ξ l)) := fun l => by
      have h := he _ _ (hξ l)
      rwa [e.apply_symm_apply] at h
    have hw2 : ∀ l, FloerWeakEquation (conn0 C U hU) .trajectory (τ.along U (ξ l)) (η₀ l) :=
      fun l => (hA₀.2 (conn0 C U hU) _ _ (hrel0 l) _ (h0m l)).1 (hη₀ l)
    have hκrel : ∀ l, mt₀.rel (K (w' l)) (τ.forms U (η l) + (-1 : ℝ) • η₀ l) := fun l => by
      have h1 := hf _ _ (hη l)
      have h2 := mt₀.isRealization.rel_add _ _ _ _ h1
        (mt₀.isRealization.rel_smul (-1) _ _ (hη₀ l))
      have e2 : K (w' l) = f (A (e.symm (w' l))) + (-1 : ℝ) • A₀ (w' l) := by
        rw [neg_one_smul, ← sub_eq_add_neg, ← hK]
        rfl
      rw [e2]
      exact h2
    have hκs : ∀ l, mtT.rel (E (K (w' l))) (τ.forms U (η l) + (-1 : ℝ) • η₀ l) := fun l =>
      hE _ _ (hκrel l)
    obtain ⟨φ, hφ, hlim⟩ := hcore ξ η η₀ _ hξc hξn hw1 hw2
      (fun l => hreal'.rep_mem _ _ (hκs l))
    refine ⟨φ, hφ, ?_⟩
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine hlim.congr fun p => ?_
    have h := hreal'.norm_rep _ _
      (hreal'.rel_add _ _ _ _ (hκs (φ p.1)) (hreal'.rel_smul (-1) _ _ (hκs (φ p.2))))
    rw [neg_one_smul, ← sub_eq_add_neg, ← dist_eq_norm] at h
    exact h.symm
  have h := hcomp.clm_comp (E.symm : Y' →L[ℝ] Y₀)
  have e1 : (fun w : W₀ => K w) =
      (E.symm : Y' →L[ℝ] Y₀) ∘ ((E : Y₀ →L[ℝ] Y').comp K) := by
    funext w
    simp
  rw [e1]
  exact h

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
