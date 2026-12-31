import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TrajHomology

/-!
# Assembly Lemmas for Uniform Total Energy Bound

Combines `TrajHomology`, `PieceApprox`, `FloerIntegral`, and `BubbleArea` to bound the
truncated main-cylinder energy plus bubble sphere energy of any Floer trajectory `a` against a
fixed reference trajectory `a₀`, and lifts the bound from finite rectangles `[-N, N]` to `univ`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.BubbleArea
  ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIntegral
  ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.HamEndLimit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceApprox
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TrajHomology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.EnergyAssemble

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

lemma sum_one_div_succ_le_one (k : ℕ) :
    ∑ _i : Fin k, (1 / ((k : ℝ) + 1)) ≤ 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_le_one (by positivity)]
  linarith

lemma symp_area_le (gX : GoodAtlas E X) {k k₀ : ℕ}
    (a : FloerTrajectory σ γm γp k) (a₀ : FloerTrajectory σ γm γp k₀)
    (R₁ R₂ : Fin k → ℝ) (R₁₀ R₂₀ : Fin k₀ → ℝ)
    (ha_ev : ∀ i : Fin k, ∀ᶠ m in atTop,
      |ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1))) -
        ((∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi),
            diskDensity M (mainCylC a i) ⟨s, t⟩) +
          loopBdVal M gX m (fun t => (a.building.orbit i.succ).angleLoop (t : AN.AngleCircle)) -
          loopBdVal M gX m (fun t => (a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle)))| ≤
        1 / ((k : ℝ) + 1))
    (h0_ev : ∀ j : Fin k₀, ∀ᶠ m in atTop,
      |ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a₀ j) (-1) 1))) -
        ((∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi),
            diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
          loopBdVal M gX m (fun t => (a₀.building.orbit j.succ).angleLoop (t : AN.AngleCircle)) -
          loopBdVal M gX m (fun t => (a₀.building.orbit j.castSucc).angleLoop (t : AN.AngleCircle)))| ≤
        1 / ((k₀ : ℝ) + 1)) :
    (∑ i : Fin k, ∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi),
      diskDensity M (mainCylC a i) ⟨s, t⟩) +
    (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      if h : c ≠ a.tree.main (a.tree.pieceOf c) then
        omegaVal M gX (relClass
          (pushChain ⟨a.building.map (a.tree.pieceOf c) c,
            (bubble_smooth_and_cr a c h).1.continuous⟩ 2 sphereParamCycle)
          (pushChain_relCycles _ (fun _ h0 => h0.elim) 2 sphereParamCycle_mem_cycles))
      else 0) ≤
    ((∑ j : Fin k₀, ∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi),
      diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
    ∑ c ∈ Finset.univ.filter (fun c : a₀.tree.Branch => c ≠ a₀.tree.main (a₀.tree.pieceOf c)),
      if h : c ≠ a₀.tree.main (a₀.tree.pieceOf c) then
        omegaVal M gX (relClass
          (pushChain ⟨a₀.building.map (a₀.tree.pieceOf c) c,
            (bubble_smooth_and_cr a₀ c h).1.continuous⟩ 2 sphereParamCycle)
          (pushChain_relCycles _ (fun _ h0 => h0.elim) 2 sphereParamCycle_mem_cycles))
      else 0) + 2 := by
  have hev := (((ev_trajSingChain_eventually_eq gX a a₀).and
    ((ev_trajSingChain_eq_sum gX a).and (ev_trajSingChain_eq_sum gX a₀))).and
    (((Filter.eventually_all_finset Finset.univ).mpr fun i _ => ha_ev i).and
     ((Filter.eventually_all_finset Finset.univ).mpr fun j _ => h0_ev j)))
  obtain ⟨m, ⟨heq, hsum_a, hsum_a0⟩, hma, hm0⟩ := hev.exists
  have hka := sum_one_div_succ_le_one k
  have hk0 := sum_one_div_succ_le_one k₀
  have h1a : ∑ i : Fin k, (ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1))) -
      ((∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi), diskDensity M (mainCylC a i) ⟨s, t⟩) +
        loopBdVal M gX m (fun t => (a.building.orbit i.succ).angleLoop (t : AN.AngleCircle)) -
        loopBdVal M gX m (fun t => (a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle)))) ≥ -1 := by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => (abs_le.mp (hma i (Finset.mem_univ i))).1
    rw [Finset.sum_neg_distrib] at this; linarith
  have h10 : ∑ j : Fin k₀, (ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a₀ j) (-1) 1))) -
      ((∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi), diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
        loopBdVal M gX m (fun t => (a₀.building.orbit j.succ).angleLoop (t : AN.AngleCircle)) -
        loopBdVal M gX m (fun t => (a₀.building.orbit j.castSucc).angleLoop (t : AN.AngleCircle)))) ≤ 1 :=
    le_trans (Finset.sum_le_sum fun j _ => (abs_le.mp (hm0 j (Finset.mem_univ j))).2) hk0
  have htel_a : ∑ i : Fin k,
      (loopBdVal M gX m (fun t => (a.building.orbit i.succ).angleLoop (t : AN.AngleCircle)) -
       loopBdVal M gX m (fun t => (a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle))) =
      loopBdVal M gX m (fun t => γp.angleLoop (t : AN.AngleCircle)) -
      loopBdVal M gX m (fun t => γm.angleLoop (t : AN.AngleCircle)) := by
    rw [fin_telescope (fun j => loopBdVal M gX m (fun t => (a.building.orbit j).angleLoop (t : AN.AngleCircle))),
      (orbit_last_eq a).1, (orbit_first_eq a).1]
  have htel_0 : ∑ j : Fin k₀,
      (loopBdVal M gX m (fun t => (a₀.building.orbit j.succ).angleLoop (t : AN.AngleCircle)) -
       loopBdVal M gX m (fun t => (a₀.building.orbit j.castSucc).angleLoop (t : AN.AngleCircle))) =
      loopBdVal M gX m (fun t => γp.angleLoop (t : AN.AngleCircle)) -
      loopBdVal M gX m (fun t => γm.angleLoop (t : AN.AngleCircle)) := by
    rw [fin_telescope (fun j => loopBdVal M gX m (fun t => (a₀.building.orbit j).angleLoop (t : AN.AngleCircle))),
      (orbit_last_eq a₀).1, (orbit_first_eq a₀).1]
  have hrew_a : ∑ i : Fin k, (ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1))) -
      ((∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi), diskDensity M (mainCylC a i) ⟨s, t⟩) +
        loopBdVal M gX m (fun t => (a.building.orbit i.succ).angleLoop (t : AN.AngleCircle)) -
        loopBdVal M gX m (fun t => (a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle)))) =
      (∑ i : Fin k, ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1)))) -
      (∑ i : Fin k, ∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi), diskDensity M (mainCylC a i) ⟨s, t⟩) -
      (loopBdVal M gX m (fun t => γp.angleLoop (t : AN.AngleCircle)) -
       loopBdVal M gX m (fun t => γm.angleLoop (t : AN.AngleCircle))) := by
    simp_rw [show ∀ x y z w : ℝ, x - (y + z - w) = x - y - (z - w) by intros; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htel_a]
  have hrew_0 : ∑ j : Fin k₀, (ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a₀ j) (-1) 1))) -
      ((∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi), diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
        loopBdVal M gX m (fun t => (a₀.building.orbit j.succ).angleLoop (t : AN.AngleCircle)) -
        loopBdVal M gX m (fun t => (a₀.building.orbit j.castSucc).angleLoop (t : AN.AngleCircle)))) =
      (∑ j : Fin k₀, ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a₀ j) (-1) 1)))) -
      (∑ j : Fin k₀, ∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi), diskDensity M (mainCylC a₀ j) ⟨s, t⟩) -
      (loopBdVal M gX m (fun t => γp.angleLoop (t : AN.AngleCircle)) -
       loopBdVal M gX m (fun t => γm.angleLoop (t : AN.AngleCircle))) := by
    simp_rw [show ∀ x y z w : ℝ, x - (y + z - w) = x - y - (z - w) by intros; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htel_0]
  rw [hrew_a] at h1a; rw [hrew_0] at h10
  linarith

lemma rect_energy_le_bound (gX : GoodAtlas E X) (R : SmoothRetractData E X)
    {F : (Fin n → ℝ) × X × ℝ → ℝ} {C_H : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ F
      (AN.floerSimplex n ×ˢ Set.univ))
    (hFeq : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ),
      F (p.val, x, τ) = σ.hamiltonian p x (τ : AN.FloerTime))
    (hCH : 0 ≤ C_H)
    (hFbd : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (v : Fin n → ℝ),
        |fderivWithin ℝ (fun q : Fin n → ℝ => F (q, x, τ)) (AN.floerSimplex n) p.val v| ≤
          C_H * ‖v‖)
    {K_E M_X C_col : ℝ} (hKE : 0 ≤ K_E) (hCcol : 0 ≤ C_col)
    (htame : ∀ (p : AN.FloerSimplex n) (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      @norm (EuclideanSpace ℝ (Fin R.dim)) _
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x v) ^ 2 ≤
        K_E * M.symp.omega x v ((σ.almostComplex p).endo x v))
    (hham : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ),
      @norm (EuclideanSpace ℝ (Fin R.dim)) _
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin R.dim)) R.embed x
          (AN.hamiltonianField M.symp (fun y => σ.hamiltonian p y (τ : AN.FloerTime)) x)) ≤ M_X)
    (hcol : ∀ (g₀ g₁ : ℝ → X) (δ : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₀ → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₁ →
      0 ≤ δ → δ ≤ R.eps / 2 →
      (∀ t, dist (R.embed (g₀ t)) (R.embed (g₁ t)) ≤ δ) →
      |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
        diskDensity M (fun z : ℂ => collarMap R g₀ g₁ (z.im, z.re)) ⟨s, t⟩| ≤
        C_col * δ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (‖deriv (R.embed ∘ g₀) t‖ + ‖deriv (R.embed ∘ g₁) t‖))
    {k k₀ : ℕ} (a : FloerTrajectory σ γm γp k) (a₀ : FloerTrajectory σ γm γp k₀)
    (R₁₀ R₂₀ : Fin k₀ → ℝ)
    (h0_ev : ∀ j : Fin k₀, ∀ᶠ m in atTop,
      |ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a₀ j) (-1) 1))) -
        ((∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi),
            diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
          loopBdVal M gX m (fun t => (a₀.building.orbit j.succ).angleLoop (t : AN.AngleCircle)) -
          loopBdVal M gX m (fun t => (a₀.building.orbit j.castSucc).angleLoop (t : AN.AngleCircle)))| ≤
        1 / ((k₀ : ℝ) + 1)) (N : ℕ) :
    let A₀ : ℝ :=
      (∑ j : Fin k₀, ∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi),
        diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
      ∑ c ∈ Finset.univ.filter (fun c : a₀.tree.Branch => c ≠ a₀.tree.main (a₀.tree.pieceOf c)),
        if h : c ≠ a₀.tree.main (a₀.tree.pieceOf c) then
          omegaVal M gX (relClass
            (pushChain ⟨a₀.building.map (a₀.tree.pieceOf c) c,
              (bubble_smooth_and_cr a₀ c h).1.continuous⟩ 2 sphereParamCycle)
            (pushChain_relCycles _ (fun _ h0 => h0.elim) 2 sphereParamCycle_mem_cycles))
        else 0
    let Hdiff : ℝ := hamOrbitInt σ (Fin.last n) γp - hamOrbitInt σ 0 γm
    let Cdiff : ℝ := coordSum (AN.FloerSimplex.vertex (Fin.last n)) -
      coordSum (AN.FloerSimplex.vertex (0 : Fin (n + 1)))
    let B : ℝ := max (A₀ + 2 + (Hdiff + 1) + C_H * (Cdiff + 1)) 0
    (∑ i : Fin k, ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ),
      ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2)) +
    (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      bubbleBranchEnergyOn σ a.toData c Set.univ) ≤ ENNReal.ofReal B := by
  intro A₀ Hdiff Cdiff B
  have ha_ex : ∀ i : Fin k, ∃ R₁ R₂ : ℝ, R₁ ≤ -(N : ℝ) ∧ (N : ℝ) ≤ R₂ ∧ R₁ < 0 ∧ 0 < R₂ ∧
      (∀ᶠ m in atTop,
        |ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1))) -
          ((∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
              diskDensity M (mainCylC a i) ⟨s, t⟩) +
            loopBdVal M gX m (fun t => (a.building.orbit i.succ).angleLoop (t : AN.AngleCircle)) -
            loopBdVal M gX m (fun t => (a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle)))| ≤
          1 / ((k : ℝ) + 1)) ∧
      |(1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) -
        (hamOrbitInt σ (a.line.vertex i.succ) (a.building.orbit i.succ) -
         hamOrbitInt σ (a.line.vertex i.castSucc) (a.building.orbit i.castSucc))| ≤ 1 / ((k : ℝ) + 1) ∧
      coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁) ≤
        coordSum (AN.FloerSimplex.vertex (a.line.vertex i.succ)) -
        coordSum (AN.FloerSimplex.vertex (a.line.vertex i.castSucc)) + 1 / ((k : ℝ) + 1) := fun i =>
    exists_good_slice_pair gX R hKE hCcol htame hham hcol a i (N : ℝ) (η := 1 / ((k : ℝ) + 1)) (by positivity)
  choose R₁ R₂ hR₁N hR₂N hR₁0 hR₂0 ha_ev ha_ham ha_coord using ha_ex
  have hsymp_le := symp_area_le gX a a₀ R₁ R₂ R₁₀ R₂₀ ha_ev h0_ev
  have hham_le : ∑ i : Fin k, (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (σ.hamiltonian (a.line.line i (R₂ i)) (mainCylR a i (t, R₂ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
       σ.hamiltonian (a.line.line i (R₁ i)) (mainCylR a i (t, R₁ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) ≤
      Hdiff + 1 := by
    have hka := sum_one_div_succ_le_one k
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => (abs_le.mp (ha_ham i)).2
    rw [Finset.sum_sub_distrib,
      fin_telescope (fun j => hamOrbitInt σ (a.line.vertex j) (a.building.orbit j)),
      (orbit_last_eq a).2.1, (orbit_first_eq a).2.1] at h1
    dsimp only [Hdiff]; linarith
  have hcoord_le : ∑ i : Fin k, (coordSum (a.line.line i (R₂ i)) - coordSum (a.line.line i (R₁ i))) ≤
      Cdiff + 1 := by
    have hka := sum_one_div_succ_le_one k
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha_coord i
    rw [Finset.sum_add_distrib,
      fin_telescope (fun j => coordSum (AN.FloerSimplex.vertex (a.line.vertex j))),
      (orbit_last_eq a).2.2, (orbit_first_eq a).2.2] at h1
    dsimp only [Cdiff]; linarith
  let rhs : Fin k → ℝ := fun i =>
    (∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi),
      diskDensity M (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I)) +
    (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
      (σ.hamiltonian (a.line.line i (R₂ i)) (mainCylR a i (t, R₂ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
       σ.hamiltonian (a.line.line i (R₁ i)) (mainCylR a i (t, R₁ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
    C_H * (coordSum (a.line.line i (R₂ i)) - coordSum (a.line.line i (R₁ i)))
  have hrhs : ∀ i : Fin k,
      (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ),
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2)) ≤
        ENNReal.ofReal (rhs i) ∧ 0 ≤ rhs i := fun i => by
    have hfi := floerEnergy_rect_le hF hFeq hCH hFbd a i (by linarith [hR₁0 i, hR₂0 i] : R₁ i ≤ R₂ i)
    refine ⟨le_trans (MeasureTheory.lintegral_mono_set
      (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc (hR₁N i) (hR₂N i)))) hfi.1, hfi.2⟩
  let bubR : a.tree.Branch → ℝ := fun c =>
    if h : c ≠ a.tree.main (a.tree.pieceOf c) then
      omegaVal M gX (relClass
        (pushChain ⟨a.building.map (a.tree.pieceOf c) c,
          (bubble_smooth_and_cr a c h).1.continuous⟩ 2 sphereParamCycle)
        (pushChain_relCycles _ (fun _ h0 => h0.elim) 2 sphereParamCycle_mem_cycles))
    else 0
  have hbubR : ∀ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      bubbleBranchEnergyOn σ a.toData c Set.univ ≤ ENNReal.ofReal (bubR c) ∧ 0 ≤ bubR c := fun c hc => by
    have hne : c ≠ a.tree.main (a.tree.pieceOf c) := (Finset.mem_filter.mp hc).2
    simp only [bubR, dif_pos hne]
    exact bubbleBranchEnergyOn_le_omegaVal gX a c hne
  have htot_le : (∑ i : Fin k, rhs i) +
      (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)), bubR c) ≤ B := by
    have hsum_rhs : ∑ i : Fin k, rhs i =
        (∑ i : Fin k, ∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (mainCylC a i) ⟨s, t⟩) +
        (∑ i : Fin k, (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i (R₂ i)) (mainCylR a i (t, R₂ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (a.line.line i (R₁ i)) (mainCylR a i (t, R₁ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
        C_H * (∑ i : Fin k, (coordSum (a.line.line i (R₂ i)) - coordSum (a.line.line i (R₁ i)))) := by
      simp only [rhs, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun s _ =>
        intervalIntegral.integral_congr fun t _ => ?_
      congr 1; apply Complex.ext <;> simp
    rw [hsum_rhs]
    have h3 : C_H * (∑ i : Fin k, (coordSum (a.line.line i (R₂ i)) - coordSum (a.line.line i (R₁ i)))) ≤
        C_H * (Cdiff + 1) := mul_le_mul_of_nonneg_left hcoord_le hCH
    have h123 : ((∑ i : Fin k, ∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (mainCylC a i) ⟨s, t⟩) +
        (∑ i : Fin k, (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i (R₂ i)) (mainCylR a i (t, R₂ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (a.line.line i (R₁ i)) (mainCylR a i (t, R₁ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
        C_H * (∑ i : Fin k, (coordSum (a.line.line i (R₂ i)) - coordSum (a.line.line i (R₁ i))))) +
        (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)), bubR c) ≤
        A₀ + 2 + (Hdiff + 1) + C_H * (Cdiff + 1) := by
      have hsum := add_le_add (add_le_add hsymp_le hham_le) h3
      have hrew : ((∑ i : Fin k, ∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi),
            diskDensity M (mainCylC a i) ⟨s, t⟩) +
          (∑ i : Fin k, (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
            (σ.hamiltonian (a.line.line i (R₂ i)) (mainCylR a i (t, R₂ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
             σ.hamiltonian (a.line.line i (R₁ i)) (mainCylR a i (t, R₁ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
          C_H * (∑ i : Fin k, (coordSum (a.line.line i (R₂ i)) - coordSum (a.line.line i (R₁ i))))) +
          (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)), bubR c) =
          ((∑ i : Fin k, ∫ s in R₁ i..R₂ i, ∫ t in (0 : ℝ)..(2 * Real.pi),
            diskDensity M (mainCylC a i) ⟨s, t⟩) +
          (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)), bubR c)) +
          (∑ i : Fin k, (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
            (σ.hamiltonian (a.line.line i (R₂ i)) (mainCylR a i (t, R₂ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
             σ.hamiltonian (a.line.line i (R₁ i)) (mainCylR a i (t, R₁ i)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
          C_H * (∑ i : Fin k, (coordSum (a.line.line i (R₂ i)) - coordSum (a.line.line i (R₁ i)))) := by ring
      rw [hrew]; exact hsum
    exact le_trans h123 (le_max_left _ _)
  calc (∑ i : Fin k, ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ),
          ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2)) +
        (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
          bubbleBranchEnergyOn σ a.toData c Set.univ)
      ≤ (∑ i : Fin k, ENNReal.ofReal (rhs i)) +
        (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
          ENNReal.ofReal (bubR c)) :=
        add_le_add (Finset.sum_le_sum fun i _ => (hrhs i).1)
          (Finset.sum_le_sum fun c hc => (hbubR c hc).1)
    _ = ENNReal.ofReal (∑ i : Fin k, rhs i) +
        ENNReal.ofReal (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)), bubR c) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hrhs i).2),
          ENNReal.ofReal_sum_of_nonneg (fun c hc => (hbubR c hc).2)]
    _ = ENNReal.ofReal ((∑ i : Fin k, rhs i) +
          ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)), bubR c) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => (hrhs i).2)
          (Finset.sum_nonneg fun c hc => (hbubR c hc).2)]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal htot_le

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.EnergyAssemble
end
