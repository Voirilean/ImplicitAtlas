import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceStokes
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.HamEndLimit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SliceSelect

/-!
# Per-Piece Compactified Cylinder Approximation

Combines `PieceStokes`, `HamEndLimit`, `CollarArea`, and `SliceSelect` to produce arbitrarily
far slices `R₁ ≤ -M₀`, `R₂ ≥ M₀` approximating `ev (valX M gX)` (up to asymptotic orbit
`loopBdVal`s), the Hamiltonian boundary integral difference, and the `coordSum` difference.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SliceSelect
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderCollar
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.HamEndLimit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceApprox

/-- For any `M₀` and `η > 0`, there exist slices `R₁ ≤ -M₀` and `R₂ ≥ M₀` (`R₁ < 0 < R₂`)
approximating the compactified strip evaluation `ev (valX M gX)` (up to asymptotic orbit
`loopBdVal`s), the Hamiltonian boundary integral difference, and the `coordSum` difference. -/
theorem exists_good_slice_pair
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    (gX : GoodAtlas E X) (R : SmoothRetractData E X)
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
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
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (M₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    let γ₀ : ℝ → X := fun t => (a.building.orbit i.castSucc).angleLoop (t : AN.AngleCircle)
    let γ₁ : ℝ → X := fun t => (a.building.orbit i.succ).angleLoop (t : AN.AngleCircle)
    ∃ R₁ R₂ : ℝ, R₁ ≤ -M₀ ∧ M₀ ≤ R₂ ∧ R₁ < 0 ∧ 0 < R₂ ∧
      (∀ᶠ m in atTop,
        |ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1))) -
          ((∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
              diskDensity M (mainCylC a i) ⟨s, t⟩) +
            loopBdVal M gX m γ₁ - loopBdVal M gX m γ₀)| ≤ η) ∧
      |(1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) -
        (hamOrbitInt σ (a.line.vertex i.succ) (a.building.orbit i.succ) -
         hamOrbitInt σ (a.line.vertex i.castSucc) (a.building.orbit i.castSucc))| ≤ η ∧
      coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁) ≤
        coordSum (AN.FloerSimplex.vertex (a.line.vertex i.succ)) -
        coordSum (AN.FloerSimplex.vertex (a.line.vertex i.castSucc)) + η := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  intro γ₀ γ₁
  have hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ₀ := orbit_angleLoop_smooth _
  have hγ₁_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ₁ := orbit_angleLoop_smooth _
  let L₀ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (R.embed ∘ γ₀) t‖
  let L₁ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (R.embed ∘ γ₁) t‖
  let L_sl : ℝ := max (2 * K_E + 2 * Real.pi + M_X) 0
  let B_len : ℝ := max L₀ 0 + max L₁ 0 + L_sl + 1
  have hBpos : 0 < B_len := by
    dsimp only [B_len]
    linarith [le_max_right L₀ 0, le_max_right L₁ 0, le_max_right (2 * K_E + 2 * Real.pi + M_X) 0]
  let δ : ℝ := min (R.eps / 2) (η / (2 * (C_col + 1) * B_len))
  have hδpos : 0 < δ := lt_min (by linarith [R.eps_pos]) (by positivity)
  have hδeps : δ ≤ R.eps / 2 := min_le_left _ _
  have hδlt : δ < R.eps := lt_of_le_of_lt hδeps (by linarith [R.eps_pos])
  have hdist_end : ∀ {v : Fin (n + 1)} (γ : σ.Orbit v) {l : Filter ℝ},
      AN.TendstoLoopUniformly (a.tree.mainCylinderMap a.building.map i) γ.angleLoop l →
      ∀ᶠ s in l, ∀ t : ℝ, dist (R.embed (mainCylR a i (t, s)))
        (R.embed (γ.angleLoop (t : AN.AngleCircle))) < δ / 2 := fun {_} γ {_} hlp => by
    let W : Set (X × AN.AngleCircle) :=
      {q | dist (R.embed q.1) (R.embed (γ.angleLoop q.2)) < δ / 2}
    have hWopen : IsOpen W := isOpen_lt
      ((R.smooth_embed.continuous.comp continuous_fst).dist
        (R.smooth_embed.continuous.comp ((orbit_angleLoop_continuous γ).comp continuous_snd)))
      continuous_const
    filter_upwards [hlp W hWopen (fun t => by simp [W, hδpos])] with s hs t
    exact hs (t : AN.AngleCircle)
  have hneg_ev := (((hdist_end (a.building.orbit i.castSucc) (a.building.asymptotic_neg i)).and
    (tendsto_ham_along_end a i (a.building.orbit i.castSucc) (a.line.leftLimit i)
      (a.building.asymptotic_neg i) (by linarith : 0 < η / 2))).and
    ((tendsto_coordSum_along_end a.line i (a.line.leftLimit i)).eventually
      (Metric.ball_mem_nhds _ (by linarith : 0 < η / 2))))
  have hpos_ev := (((hdist_end (a.building.orbit i.succ) (a.building.asymptotic_pos i)).and
    (tendsto_ham_along_end a i (a.building.orbit i.succ) (a.line.rightLimit i)
      (a.building.asymptotic_pos i) (by linarith : 0 < η / 2))).and
    ((tendsto_coordSum_along_end a.line i (a.line.rightLimit i)).eventually
      (Metric.ball_mem_nhds _ (by linarith : 0 < η / 2))))
  rw [Filter.eventually_atBot] at hneg_ev
  rw [Filter.eventually_atTop] at hpos_ev
  obtain ⟨S₁, hS₁⟩ := hneg_ev
  obtain ⟨S₂, hS₂⟩ := hpos_ev
  let M₁ : ℝ := max (max M₀ 1) (max (-S₁) S₂)
  have hM₁_M₀ : M₀ ≤ M₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₁_1 : 1 ≤ M₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM₁_S₁ : -M₁ ≤ S₁ := by linarith [le_trans (le_max_left (-S₁) S₂) (le_max_right (max M₀ 1) _)]
  have hM₁_S₂ : S₂ ≤ M₁ := le_trans (le_max_right (-S₁) S₂) (le_max_right _ _)
  obtain ⟨⟨R₁, hR₁_le, hlen₁⟩, ⟨R₂, hR₂_ge, hlen₂⟩⟩ :=
    exists_low_energy_slices R hKE htame hham a i M₁
  have hR₁_neg : R₁ < 0 := by linarith
  have hR₂_pos : 0 < R₂ := by linarith
  refine ⟨R₁, R₂, by linarith, by linarith, hR₁_neg, hR₂_pos, ?_, ?_, ?_⟩
  · let g₁_sl : ℝ → X := fun t => mainCylR a i (t, R₁)
    let g₂_sl : ℝ → X := fun t => mainCylR a i (t, R₂)
    have hg₁_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₁_sl :=
      (mainCylR_smooth a i).comp (contDiff_id.prod contDiff_const).contMDiff
    have hg₂_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g₂_sl :=
      (mainCylR_smooth a i).comp (contDiff_id.prod contDiff_const).contMDiff
    have hd1 : ∀ t, dist (R.embed (γ₀ t)) (R.embed (g₁_sl t)) ≤ δ := fun t => by
      rw [dist_comm]; exact le_of_lt (lt_trans ((hS₁ R₁ (by linarith)).1.1 t) (by linarith))
    have hd2 : ∀ t, dist (R.embed (g₂_sl t)) (R.embed (γ₁ t)) ≤ δ := fun t =>
      le_of_lt (lt_trans ((hS₂ R₂ (by linarith)).1.1 t) (by linarith))
    have heq_col := ev_compactCyl_eq_with_collars gX R a i hR₁_neg hR₂_pos hδlt
      (fun s hs t => (hS₁ s (by linarith)).1.1 t) (fun s hs t => (hS₂ s (by linarith)).1.1 t)
    have hδle : δ ≤ η / (2 * (C_col + 1) * B_len) := min_le_right _ _
    have hstep_bd : C_col * δ * B_len ≤ η / 2 := by
      have h1 : C_col * δ ≤ (C_col + 1) * (η / (2 * (C_col + 1) * B_len)) :=
        mul_le_mul (by linarith) hδle hδpos.le (by linarith)
      calc C_col * δ * B_len ≤ (C_col + 1) * (η / (2 * (C_col + 1) * B_len)) * B_len :=
            mul_le_mul_of_nonneg_right h1 hBpos.le
        _ = η / 2 := by field_simp [show C_col + 1 ≠ 0 by linarith, hBpos.ne']; ring
    have harea0 : |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
        diskDensity M (fun z : ℂ => collarMap R γ₀ g₁_sl (z.im, z.re)) ⟨s, t⟩| ≤ η / 2 := by
      have h1 := hcol γ₀ g₁_sl δ hγ₀_sm hg₁_sm hδpos.le hδeps hd1
      have hlen_sum : ∫ t in (0 : ℝ)..(2 * Real.pi),
          (‖deriv (R.embed ∘ γ₀) t‖ + ‖deriv (R.embed ∘ g₁_sl) t‖) ≤ B_len := by
        rw [intervalIntegral.integral_add
          (((contMDiff_iff_contDiff.mp (R.smooth_embed.comp hγ₀_sm)).continuous_deriv (by simp)).norm.intervalIntegrable _ _)
          (((contMDiff_iff_contDiff.mp (R.smooth_embed.comp hg₁_sm)).continuous_deriv (by simp)).norm.intervalIntegrable _ _)]
        have hL0 : L₀ ≤ max L₀ 0 := le_max_left _ _
        have hL1 : 0 ≤ max L₁ 0 := le_max_right _ _
        have hLs : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (R.embed ∘ g₁_sl) t‖ ≤ L_sl :=
          le_trans hlen₁ (le_max_left _ _)
        dsimp only [B_len, L₀] at hL0 ⊢; linarith
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hlen_sum (by positivity)) hstep_bd)
    have harea1 : |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * Real.pi),
        diskDensity M (fun z : ℂ => collarMap R g₂_sl γ₁ (z.im, z.re)) ⟨s, t⟩| ≤ η / 2 := by
      have h1 := hcol g₂_sl γ₁ δ hg₂_sm hγ₁_sm hδpos.le hδeps hd2
      have hlen_sum : ∫ t in (0 : ℝ)..(2 * Real.pi),
          (‖deriv (R.embed ∘ g₂_sl) t‖ + ‖deriv (R.embed ∘ γ₁) t‖) ≤ B_len := by
        rw [intervalIntegral.integral_add
          (((contMDiff_iff_contDiff.mp (R.smooth_embed.comp hg₂_sm)).continuous_deriv (by simp)).norm.intervalIntegrable _ _)
          (((contMDiff_iff_contDiff.mp (R.smooth_embed.comp hγ₁_sm)).continuous_deriv (by simp)).norm.intervalIntegrable _ _)]
        have hL0 : 0 ≤ max L₀ 0 := le_max_right _ _
        have hL1 : L₁ ≤ max L₁ 0 := le_max_left _ _
        have hLs : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (R.embed ∘ g₂_sl) t‖ ≤ L_sl :=
          le_trans hlen₂ (le_max_left _ _)
        dsimp only [B_len, L₁] at hL1 ⊢; linarith
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hlen_sum (by positivity)) hstep_bd)
    filter_upwards [heq_col] with m hm
    rw [hm]; exact le_trans (abs_add_le _ _) (by linarith)
  · have h1 := (hS₁ R₁ (by linarith)).1.2
    have h2 := (hS₂ R₂ (by linarith)).1.2
    have hsplit : (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
         σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) =
        (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) -
        (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
      obtain ⟨F, _, hF, hFeq, _, _⟩ := exists_hamiltonian_rep_and_bound (M := M) σ
      have hci : ∀ s : ℝ, IntervalIntegrable (fun t : ℝ =>
          σ.hamiltonian (a.line.line i s) (mainCylR a i (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          volume 0 (2 * Real.pi) := fun s => by
        have heq : (fun t : ℝ =>
            σ.hamiltonian (a.line.line i s) (mainCylR a i (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) =
            fun t => F ((a.line.line i s).val, mainCylR a i (t, s), t / (2 * Real.pi)) :=
          funext fun t => (hFeq _ _ _).symm
        rw [heq]
        exact (hF.continuousOn.comp_continuous (continuous_const.prod_mk
          (((mainCylR_smooth a i).continuous.comp (continuous_id.prod_mk continuous_const)).prod_mk
            (continuous_id.div_const _))) fun _ => ⟨(a.line.line i s).property, trivial⟩).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hci R₂) (hci R₁), mul_sub]
    rw [hsplit]
    have hre : ((1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) -
        (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) -
        (hamOrbitInt σ (a.line.vertex i.succ) (a.building.orbit i.succ) -
         hamOrbitInt σ (a.line.vertex i.castSucc) (a.building.orbit i.castSucc)) =
        ((1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) -
         hamOrbitInt σ (a.line.vertex i.succ) (a.building.orbit i.succ)) -
        ((1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) -
         hamOrbitInt σ (a.line.vertex i.castSucc) (a.building.orbit i.castSucc)) := by ring
    rw [hre]; exact le_trans (abs_sub _ _) (by linarith)
  · have h1 : |coordSum (a.line.line i R₁) - coordSum (AN.FloerSimplex.vertex (a.line.vertex i.castSucc))| < η / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using (hS₁ R₁ (by linarith)).2
    have h2 : |coordSum (a.line.line i R₂) - coordSum (AN.FloerSimplex.vertex (a.line.vertex i.succ))| < η / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using (hS₂ R₂ (by linarith)).2
    rw [abs_lt] at h1 h2; linarith

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceApprox
end
