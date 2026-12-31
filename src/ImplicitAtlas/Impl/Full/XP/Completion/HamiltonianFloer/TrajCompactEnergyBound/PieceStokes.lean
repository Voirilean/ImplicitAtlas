import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv

/-!
# Per-Piece Compactified Cylinder Stokes Approximation

Proves `compactCylMap` and `ev_compactCyl_approx`: given `R₁ < 0 < R₂` and small collar
displacement `δ`, the evaluation `ev (valX M gX)` on `stdStripChain (compactCylMap a i) (-1) 1`
equals the finite-cylinder symplectic integral plus `loopBdVal` differences on the asymptotic
orbits, up to the areas of the two tubular collars.
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripHomology
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceStokes

/-- Continuous compactified cylinder map for piece `i` of a trajectory `a`. -/
def compactCylMap {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) : C(ℝ × ℝ, X) where
  toFun := AN.compactifiedCylinderMap (a.tree.mainCylinderMap a.building.map i)
    (a.building.orbit i.castSucc).angleLoop (a.building.orbit i.succ).angleLoop
  continuous_toFun := by
    haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    have hU : Continuous (a.tree.mainCylinderMap a.building.map i) := by
      have hq : Topology.IsQuotientMap (Prod.map (fun t : ℝ => (t : AN.AngleCircle)) (id : ℝ → ℝ)) :=
        (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).isQuotientMap
          (QuotientAddGroup.continuous_mk.prodMap continuous_id)
          (QuotientAddGroup.mk_surjective.prodMap Function.surjective_id)
      exact hq.continuous_iff.mpr (by simpa [Function.comp_def, mainCylR] using (mainCylR_smooth a i).continuous)
    exact continuous_compactifiedCylinderMap hU
      (orbit_angleLoop_continuous (a.building.orbit i.castSucc))
      (orbit_angleLoop_continuous (a.building.orbit i.succ))
      (a.building.asymptotic_neg i) (a.building.asymptotic_pos i)

theorem mainCylR_per {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    mainCylR a i (t + 2 * Real.pi, s) = mainCylR a i (t, s) := by
  dsimp only [mainCylR]; rw [AddCircle.coe_add_period (2 * Real.pi) t]

theorem orbit_per {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {H : X → AN.FloerTime → ℝ} (γ : AN.FloerCappedOrbit M.symp H) (t : ℝ) :
    γ.angleLoop ((t + 2 * Real.pi : ℝ) : AN.AngleCircle) = γ.angleLoop (t : AN.AngleCircle) := by
  rw [AddCircle.coe_add_period (2 * Real.pi) t]

theorem compactCylMap_per {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (t s : ℝ) :
    compactCylMap a i (t + 2 * Real.pi, s) = compactCylMap a i (t, s) := by
  change AN.compactifiedCylinderMap _ _ _ (t + 2 * Real.pi, s) = AN.compactifiedCylinderMap _ _ _ (t, s)
  unfold AN.compactifiedCylinderMap; dsimp only; rw [AddCircle.coe_add_period (2 * Real.pi) t]

/-- Exact Stokes decomposition of `stdStripChain (compactCylMap a i) (-1) 1` into the finite
cylinder `[R₁, R₂]`, the two tubular collars, and the asymptotic orbit `loopBdVal` difference. -/
theorem ev_compactCyl_eq_with_collars
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    (gX : GoodAtlas E X) (R : SmoothRetractData E X)
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (i : Fin k)
    {R₁ R₂ δ : ℝ} (hR₁ : R₁ < 0) (hR₂ : 0 < R₂) (hδlt : δ < R.eps)
    (hneg_dist : ∀ s ≤ R₁, ∀ t : ℝ,
      dist (R.embed (mainCylR a i (t, s)))
        (R.embed ((a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle))) < δ / 2)
    (hpos_dist : ∀ s ≥ R₂, ∀ t : ℝ,
      dist (R.embed (mainCylR a i (t, s)))
        (R.embed ((a.building.orbit i.succ).angleLoop (t : AN.AngleCircle))) < δ / 2) :
    let γ₀ : ℝ → X := fun t => (a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle)
    let γ₁ : ℝ → X := fun t => (a.building.orbit i.succ).angleLoop (t : AN.AngleCircle)
    let g₁_sl : ℝ → X := fun t => mainCylR a i (t, R₁)
    let g₂_sl : ℝ → X := fun t => mainCylR a i (t, R₂)
    ∀ᶠ m in atTop,
      ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1))) -
        ((∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
            diskDensity M (mainCylC a i) ⟨s, t⟩) +
          loopBdVal M gX m γ₁ - loopBdVal M gX m γ₀) =
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (fun z : ℂ => collarMap R γ₀ g₁_sl (z.im, z.re)) ⟨s, t⟩) +
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (fun z : ℂ => collarMap R g₂_sl γ₁ (z.im, z.re)) ⟨s, t⟩) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  intro γ₀ γ₁ g₁_sl g₂_sl
  have hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ₀ := orbit_angleLoop_smooth _
  have hγ₁_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ₁ := orbit_angleLoop_smooth _
  have hg₁_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₁_sl :=
    (mainCylR_smooth a i).comp (contDiff_id.prod contDiff_const).contMDiff
  have hg₂_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₂_sl :=
    (mainCylR_smooth a i).comp (contDiff_id.prod contDiff_const).contMDiff
  have hδpos : 0 < δ := by
    have h0 := hneg_dist R₁ le_rfl 0
    have hnn : 0 ≤ dist (R.embed (mainCylR a i (0, R₁))) (R.embed (γ₀ 0)) := dist_nonneg
    linarith
  have hd1' : ∀ t, dist (R.embed (γ₀ t)) (R.embed (g₁_sl t)) < R.eps := fun t => by
    rw [dist_comm]; exact lt_trans (hneg_dist R₁ le_rfl t) (by linarith)
  have hd2' : ∀ t, dist (R.embed (g₂_sl t)) (R.embed (γ₁ t)) < R.eps := fun t =>
    lt_trans (hpos_dist R₂ le_rfl t) (by linarith)
  set ρ₁ := invCompactCoord R₁
  set ρ₂ := invCompactCoord R₂
  have hρ₁_eq : ρ₁ / (1 - ρ₁ ^ 2) = R₁ := invCompactCoord_eq R₁ hR₁.ne
  have hρ₂_eq : ρ₂ / (1 - ρ₂ ^ 2) = R₂ := invCompactCoord_eq R₂ hR₂.ne'
  have ⟨hρ₁_gt, hρ₁_lt⟩ := invCompactCoord_neg hR₁
  have ⟨hρ₂_gt, hρ₂_lt⟩ := invCompactCoord_pos hR₂
  let U := compactCylMap a i
  have hUper := compactCylMap_per a i
  have hsub1 := strip_subdiv_relBoundaries U hUper (-1) ρ₁ 1
  have hsub2 := strip_subdiv_relBoundaries U hUper ρ₁ ρ₂ 1
  let ψ_mid : C(ℝ, ℝ) := ⟨fun ρ => (max ρ₁ (min ρ₂ ρ)) / (1 - (max ρ₁ (min ρ₂ ρ)) ^ 2), by
    have hc : Continuous (fun ρ : ℝ => max ρ₁ (min ρ₂ ρ)) :=
      continuous_const.max (continuous_const.min continuous_id)
    refine hc.div (continuous_const.sub (hc.pow 2)) fun ρ => ?_
    have hlo : -1 < max ρ₁ (min ρ₂ ρ) := lt_of_lt_of_le hρ₁_gt (le_max_left _ _)
    have hhi : max ρ₁ (min ρ₂ ρ) < 1 := max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) hρ₂_lt)
    nlinarith⟩
  let uCont : C(ℝ × ℝ, X) := ⟨mainCylR a i, (mainCylR_smooth a i).continuous⟩
  have hmid_eq : stdStripChain U ρ₁ ρ₂ =
      stdStripChain (uCont.comp (ContinuousMap.prodMap (ContinuousMap.id ℝ) ψ_mid)) ρ₁ ρ₂ :=
    stdStripChain_congr (by linarith) fun t ρ h1 h2 => by
      have hcl : max ρ₁ (min ρ₂ ρ) = ρ := by rw [min_eq_right h2, max_eq_right h1]
      have hgt : ¬ ρ ≤ -1 := by linarith
      have hlt : ¬ 1 ≤ ρ := by linarith
      simp [U, compactCylMap, AN.compactifiedCylinderMap, hgt, hlt, uCont, mainCylR, ψ_mid, hcl]
  have hmid_rep : stdStripChain U ρ₁ ρ₂ - stdStripChain uCont R₁ R₂ ∈ relBoundaries (∅ : Set X) 2 := by
    rw [hmid_eq]
    exact strip_reparam_relBoundaries uCont (mainCylR_per a i) ψ_mid
      (by simp [ψ_mid, min_eq_right (by linarith : ρ₁ ≤ ρ₂), hρ₁_eq])
      (by simp [ψ_mid, max_eq_right (by linarith : ρ₁ ≤ ρ₂), hρ₂_eq])
  let α₀ : C(ℝ, ℝ) := ⟨fun s => -1 + s * (ρ₁ + 1),
    continuous_const.add (continuous_id.mul continuous_const)⟩
  let V₀ : C(ℝ × ℝ, X) := U.comp (ContinuousMap.prodMap (ContinuousMap.id ℝ) α₀)
  have hbot_rep : stdStripChain V₀ 0 1 - stdStripChain U (-1) ρ₁ ∈ relBoundaries (∅ : Set X) 2 :=
    strip_reparam_relBoundaries U hUper α₀ (by simp [α₀]) (by simp [α₀])
  let C₀ : C(ℝ × ℝ, X) := ⟨collarMap R γ₀ g₁_sl, (collarMap_smooth R hγ₀_sm hg₁_sm hd1').continuous⟩
  have hbot_hom : stdStripChain C₀ 0 1 - stdStripChain V₀ 0 1 ∈ relBoundaries (∅ : Set X) 2 :=
    collar_homotopy_relBoundaries R V₀ γ₀ g₁_sl hγ₀_sm hg₁_sm
      (fun t s => hUper t (α₀ s)) (orbit_per _) (fun t => mainCylR_per a i t R₁)
      (fun t => by simp [V₀, α₀, U, compactCylMap, AN.compactifiedCylinderMap, γ₀])
      (fun t => by
        have h1 : ¬ ρ₁ ≤ -1 := by linarith
        have h2 : ¬ 1 ≤ ρ₁ := by linarith
        simp [V₀, α₀, U, compactCylMap, AN.compactifiedCylinderMap, h1, h2, hρ₁_eq, g₁_sl, mainCylR])
      hd1' fun t s hs0 hs1 => by
        rcases eq_or_lt_of_le hs0 with rfl | hspos
        · simp [V₀, α₀, U, compactCylMap, AN.compactifiedCylinderMap, γ₀, R.eps_pos]
        · have hρgt : -1 < α₀ s := by dsimp [α₀]; nlinarith
          have hρle : α₀ s ≤ ρ₁ := by dsimp [α₀]; nlinarith
          have h1 : ¬ α₀ s ≤ -1 := by linarith
          have h2 : ¬ 1 ≤ α₀ s := by linarith
          have hsle : α₀ s / (1 - (α₀ s) ^ 2) ≤ R₁ := by
            rw [← hρ₁_eq]; exact div_one_sub_sq_le_neg hρgt hρle hρ₁_lt
          have hVeq : V₀ (t, s) = mainCylR a i (t, α₀ s / (1 - (α₀ s) ^ 2)) := by
            simp [V₀, U, compactCylMap, AN.compactifiedCylinderMap, h1, h2, mainCylR]
          rw [hVeq]; exact lt_trans (hneg_dist _ hsle t) (by linarith)
  let α₁ : C(ℝ, ℝ) := ⟨fun s => ρ₂ + s * (1 - ρ₂),
    continuous_const.add (continuous_id.mul continuous_const)⟩
  let V₁ : C(ℝ × ℝ, X) := U.comp (ContinuousMap.prodMap (ContinuousMap.id ℝ) α₁)
  have htop_rep : stdStripChain V₁ 0 1 - stdStripChain U ρ₂ 1 ∈ relBoundaries (∅ : Set X) 2 :=
    strip_reparam_relBoundaries U hUper α₁ (by simp [α₁]) (by simp [α₁])
  let C₁ : C(ℝ × ℝ, X) := ⟨collarMap R g₂_sl γ₁, (collarMap_smooth R hg₂_sm hγ₁_sm hd2').continuous⟩
  have htop_hom : stdStripChain C₁ 0 1 - stdStripChain V₁ 0 1 ∈ relBoundaries (∅ : Set X) 2 :=
    collar_homotopy_relBoundaries R V₁ g₂_sl γ₁ hg₂_sm hγ₁_sm
      (fun t s => hUper t (α₁ s)) (fun t => mainCylR_per a i t R₂) (orbit_per _)
      (fun t => by
        have h1 : ¬ ρ₂ ≤ -1 := by linarith
        have h2 : ¬ 1 ≤ ρ₂ := by linarith
        simp [V₁, α₁, U, compactCylMap, AN.compactifiedCylinderMap, h1, h2, hρ₂_eq, g₂_sl, mainCylR])
      (fun t => by simp [V₁, α₁, U, compactCylMap, AN.compactifiedCylinderMap, γ₁])
      hd2' fun t s hs0 hs1 => by
        rcases eq_or_lt_of_le hs1 with rfl | hslt
        · have hVeq : V₁ (t, 1) = γ₁ t := by
            simp [V₁, α₁, U, compactCylMap, AN.compactifiedCylinderMap, γ₁]
          rw [hVeq, dist_comm]; exact hd2' t
        · have hρge : ρ₂ ≤ α₁ s := by dsimp [α₁]; nlinarith
          have hρlt : α₁ s < 1 := by dsimp [α₁]; nlinarith
          have h1 : ¬ α₁ s ≤ -1 := by linarith
          have h2 : ¬ 1 ≤ α₁ s := by linarith
          have hsge : R₂ ≤ α₁ s / (1 - (α₁ s) ^ 2) := by
            rw [← hρ₂_eq]; exact div_one_sub_sq_ge_pos hρ₂_gt hρge hρlt
          have hVeq : V₁ (t, s) = mainCylR a i (t, α₁ s / (1 - (α₁ s) ^ 2)) := by
            simp [V₁, U, compactCylMap, AN.compactifiedCylinderMap, h1, h2, mainCylR]
          rw [hVeq]
          have htri := dist_triangle_right (R.embed (mainCylR a i (t, α₁ s / (1 - (α₁ s) ^ 2))))
            (R.embed (g₂_sl t)) (R.embed (γ₁ t))
          have h_a := hpos_dist _ hsge t
          have h_b := hpos_dist R₂ le_rfl t
          linarith
  have hdiff_bd : stdStripChain U (-1) 1 -
      (stdStripChain C₀ 0 1 + stdStripChain uCont R₁ R₂ + stdStripChain C₁ 0 1) ∈
      relBoundaries (∅ : Set X) 2 := by
    have hcomb : stdStripChain U (-1) 1 -
        (stdStripChain C₀ 0 1 + stdStripChain uCont R₁ R₂ + stdStripChain C₁ 0 1) =
        (stdStripChain U (-1) 1 - (stdStripChain U (-1) ρ₁ + stdStripChain U ρ₁ 1)) +
        (stdStripChain U ρ₁ 1 - (stdStripChain U ρ₁ ρ₂ + stdStripChain U ρ₂ 1)) +
        (stdStripChain U ρ₁ ρ₂ - stdStripChain uCont R₁ R₂) -
        (stdStripChain V₀ 0 1 - stdStripChain U (-1) ρ₁) -
        (stdStripChain C₀ 0 1 - stdStripChain V₀ 0 1) -
        (stdStripChain V₁ 0 1 - stdStripChain U ρ₂ 1) -
        (stdStripChain C₁ 0 1 - stdStripChain V₁ 0 1) := by abel
    rw [hcomb]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ hsub1 hsub2) hmid_rep)
      hbot_rep) hbot_hom) htop_rep) htop_hom
  have hev_bd := ev_zero_of_mem_relBoundaries M gX hdiff_bd
  have hev_mid := ev_stdStripChain_eventually M gX (mainCylR_smooth a i)
    (mainCylR_per a i) (by linarith : R₁ ≤ R₂)
  have hev_bot := ev_stdStripChain_eventually M gX
    (collarMap_smooth R hγ₀_sm hg₁_sm hd1')
    (collarMap_periodic R (orbit_per _) (fun t => mainCylR_per a i t R₁)) zero_le_one
  have hev_top := ev_stdStripChain_eventually M gX
    (collarMap_smooth R hg₂_sm hγ₁_sm hd2')
    (collarMap_periodic R (fun t => mainCylR_per a i t R₂) (orbit_per _)) zero_le_one
  filter_upwards [hev_bd, hev_mid, hev_bot, hev_top] with m hbd hmid hbot htop
  simp only [map_sub, map_add] at hbd
  have hbot0 : (fun t => collarMap R γ₀ g₁_sl (t, 0)) = γ₀ := funext fun t => collarMap_zero R γ₀ g₁_sl t
  have hbot1 : (fun t => collarMap R γ₀ g₁_sl (t, 1)) = g₁_sl := funext fun t => collarMap_one R γ₀ g₁_sl t
  have htop0 : (fun t => collarMap R g₂_sl γ₁ (t, 0)) = g₂_sl := funext fun t => collarMap_zero R g₂_sl γ₁ t
  have htop1 : (fun t => collarMap R g₂_sl γ₁ (t, 1)) = γ₁ := funext fun t => collarMap_one R g₂_sl γ₁ t
  rw [hbot0, hbot1] at hbot; rw [htop0, htop1] at htop
  have hmainC : (fun z : ℂ => mainCylR a i (z.im, z.re)) = mainCylC a i := funext fun z => rfl
  rw [hmainC] at hmid
  change ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain U (-1) 1))) - _ = _
  linarith

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceStokes
end
