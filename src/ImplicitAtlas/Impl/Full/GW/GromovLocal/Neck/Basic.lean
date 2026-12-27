import ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck.Decay

/-!
# Long cylinders of small energy have small image

McDuff–Salamon, Lemma 4.7.3 (diameter part).  The derivative decay gives a one-step estimate for
a fixed continuous injection `e` of the target; chaining it radially (with geometric steps) and
along a circle gives `‖e (u z) - e (u w)‖ ≤ C exp (-μ T / 2)` on the middle of the annulus, and
compactness turns this into membership in the given neighbourhood of the diagonal.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck

/-- A continuous injection of a compact space detects the neighbourhoods of the diagonal. -/
theorem exists_dist_of_diagonal {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {m : ℕ}
    (e : Y → EuclideanSpace ℝ (Fin m)) (he : Continuous e) (hi : Function.Injective e)
    (N : Set (Y × Y)) (hN : IsOpen N) (hd : Set.diagonal Y ⊆ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : Y, ‖e a - e b‖ < ε → (a, b) ∈ N := by
  have hK : IsCompact Nᶜ := hN.isClosed_compl.isCompact
  rcases Nᶜ.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun a b _ => ?_⟩
    by_contra hab
    exact Set.eq_empty_iff_forall_not_mem.1 h (a, b) hab
  · have hc : Continuous fun p : Y × Y => ‖e p.1 - e p.2‖ :=
      ((he.comp continuous_fst).sub (he.comp continuous_snd)).norm
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn h hc.continuousOn
    refine ⟨‖e p.1 - e p.2‖, ?_, fun a b hab => ?_⟩
    · rw [norm_pos_iff, sub_ne_zero]
      intro h'
      exact hp (hd (show p.1 = p.2 from hi h'))
    · by_contra hn
      exact absurd (hmin hn) (not_le.2 hab)

/-- Partial sums of a geometric series of ratio `x < 1`. -/
theorem sum_range_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k ≤ (1 - x)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact sum_le_tsum _ (fun k _ => pow_nonneg h0 k) (summable_geometric_of_lt_one h0 h1)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {m : ℕ}

set_option maxHeartbeats 1000000 in
/-- The estimate of one step: two points closer than a quarter of the distance to the origin. -/
theorem one_step (hI : GromovInteriorFacts J) (hD : GromovAnnulusDecay J)
    (e : X → EuclideanSpace ℝ (Fin m)) (L : ℝ) (hL : 0 < L)
    (hlip : ∀ (u : ℂ → X) (z : ℂ) (r B : ℝ), HolomorphicOn J u (Metric.ball z r) →
      (∀ w ∈ Metric.ball z r, energyDensity J u w ≤ B) →
      ∀ w ∈ Metric.ball z r, ‖e (u w) - e (u z)‖ ≤ L * Real.sqrt B * ‖w - z‖) :
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ (u : ℂ → X) (r R : ℝ), 0 < r →
      HolomorphicOn J u {z | r < ‖z‖ ∧ ‖z‖ < R} →
      localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≤ ENNReal.ofReal δ →
      ∀ z w : ℂ, Real.exp 2 * r ≤ ‖z‖ → ‖z‖ ≤ Real.exp (-2) * R → ‖w - z‖ < ‖z‖ / 4 →
        ‖e (u w) - e (u z)‖ ≤ C * (Real.exp (-(μ / 2 * (Real.log ‖z‖ - Real.log r))) +
          Real.exp (-(μ / 2 * (Real.log R - Real.log ‖z‖)))) := by
  obtain ⟨δ, K, μ, hδ, hK, hμ, hdec⟩ := density_decay hI hD
  set c : ℝ := 2 * K * δ * Real.exp μ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨δ, L * Real.sqrt c, μ, hδ, mul_pos hL (Real.sqrt_pos.2 hc0), hμ,
    fun u r R hr hu hE z w hz1 hz2 hw => ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr) hz1
  have hR : 0 < R := pos_of_mul_pos_right (lt_of_lt_of_le hz0 hz2) (Real.exp_pos _).le
  obtain ⟨s, hs⟩ : ∃ s, s = min (Real.log ‖z‖ - Real.log r) (Real.log R - Real.log ‖z‖) :=
    ⟨_, rfl⟩
  have h1 : 2 ≤ Real.log ‖z‖ - Real.log r := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hr) hz1
    rw [Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp] at h
    linarith
  have h2 : 2 ≤ Real.log R - Real.log ‖z‖ := by
    have h := Real.log_le_log hz0 hz2
    rw [Real.log_mul (Real.exp_pos _).ne' hR.ne', Real.log_exp] at h
    linarith
  have hs2 : 2 ≤ s := hs ▸ le_min h1 h2
  have hsr : Real.exp s * r ≤ ‖z‖ := by
    have h : s + Real.log r ≤ Real.log ‖z‖ := by
      have := min_le_left (Real.log ‖z‖ - Real.log r) (Real.log R - Real.log ‖z‖)
      linarith [hs]
    have h' := Real.exp_le_exp.2 h
    rwa [Real.exp_add, Real.exp_log hr, Real.exp_log hz0] at h'
  have hsR : ‖z‖ ≤ Real.exp (-s) * R := by
    have h : Real.log ‖z‖ ≤ -s + Real.log R := by
      have := min_le_right (Real.log ‖z‖ - Real.log r) (Real.log R - Real.log ‖z‖)
      linarith [hs]
    have h' := Real.exp_le_exp.2 h
    rwa [Real.exp_add, Real.exp_log hR, Real.exp_log hz0] at h'
  set t : ℝ := Real.sqrt c * Real.exp (-(μ / 2 * s)) / ‖z‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have hsq : t ^ 2 = c * Real.exp (-(μ * s)) / ‖z‖ ^ 2 := by
    have h : Real.exp (-(μ / 2 * s)) ^ 2 = Real.exp (-(μ * s)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [ht, div_pow, mul_pow, Real.sq_sqrt hc0.le, h]
  have hballA : Metric.ball z (‖z‖ / 4) ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} ∧
      ∀ v ∈ Metric.ball z (‖z‖ / 4), energyDensity J u v ≤ t ^ 2 := by
    have key : ∀ v ∈ Metric.ball z (‖z‖ / 4),
        Real.exp (s - 1) * r ≤ ‖v‖ ∧ ‖v‖ ≤ Real.exp (-(s - 1)) * R ∧ 3 / 4 * ‖z‖ ≤ ‖v‖ := by
      intro v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have h4 : ‖z‖ - ‖v‖ ≤ ‖v - z‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le z v
      have h5 : ‖v‖ - ‖z‖ ≤ ‖v - z‖ := norm_sub_norm_le v z
      have h34 : 3 / 4 * ‖z‖ ≤ ‖v‖ := by linarith
      have hem : Real.exp (-1) ≤ 3 / 4 := by
        have h := Real.exp_neg_one_lt_d9
        linarith
      have hep : (5 : ℝ) / 4 ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      refine ⟨?_, ?_, h34⟩
      · calc Real.exp (s - 1) * r = Real.exp (-1) * (Real.exp s * r) := by
              rw [← mul_assoc, ← Real.exp_add]
              ring_nf
          _ ≤ 3 / 4 * ‖z‖ := mul_le_mul hem hsr (by positivity) (by norm_num)
          _ ≤ ‖v‖ := h34
      · calc ‖v‖ ≤ 5 / 4 * ‖z‖ := by linarith
          _ ≤ Real.exp 1 * (Real.exp (-s) * R) := mul_le_mul hep hsR hz0.le (Real.exp_pos _).le
          _ = Real.exp (-(s - 1)) * R := by
              rw [← mul_assoc, ← Real.exp_add]
              ring_nf
    have hsub : Metric.ball z (‖z‖ / 4) ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} := by
      intro v hv
      obtain ⟨k1, k2, -⟩ := key v hv
      have hs1 : 0 < s - 1 := by linarith
      constructor
      · have h : r < Real.exp (s - 1) * r := by
          have h1' := Real.one_lt_exp_iff.2 hs1
          nlinarith
        linarith
      · have h : Real.exp (-(s - 1)) * R < R := by
          have h1' : Real.exp (-(s - 1)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
          nlinarith
        linarith
    refine ⟨hsub, fun v hv => ?_⟩
    obtain ⟨k1, k2, k3⟩ := key v hv
    have hlog : Real.log 2 ≤ s - 1 := by
      have h := Real.log_two_lt_d9
      linarith
    have hd := hdec u r R (s - 1) hr hlog hu hE v k1 k2
    have hEr : (localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R}).toReal ≤ δ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      rwa [ENNReal.toReal_ofReal hδ.le] at h
    have hv0 : 0 < ‖v‖ := by linarith
    have hexp : Real.exp (-(μ * (s - 1))) = Real.exp μ * Real.exp (-(μ * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hn : ‖z‖ ^ 2 / 2 ≤ ‖v‖ ^ 2 := by
      have h := mul_le_mul k3 k3 (by positivity) hv0.le
      nlinarith [sq_nonneg ‖z‖]
    calc energyDensity J u v
        ≤ K * (localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R}).toReal * Real.exp (-(μ * (s - 1))) /
            ‖v‖ ^ 2 := hd
      _ ≤ K * δ * (Real.exp μ * Real.exp (-(μ * s))) / (‖z‖ ^ 2 / 2) := by
          rw [hexp]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEr hK.le) (by positivity))
            (by positivity) hn
      _ = t ^ 2 := by
          rw [hsq, hc, div_div_eq_mul_div]
          ring
  have hwb : w ∈ Metric.ball z (‖z‖ / 4) := by
    rwa [Metric.mem_ball, dist_eq_norm]
  have h := hlip u z (‖z‖ / 4) (t ^ 2) (holomorphicOn_mono hu hballA.1) hballA.2 w hwb
  rw [Real.sqrt_sq ht0] at h
  have h3 : L * t * ‖w - z‖ ≤ L * Real.sqrt c * Real.exp (-(μ / 2 * s)) := by
    have h4 : t * ‖w - z‖ ≤ Real.sqrt c * Real.exp (-(μ / 2 * s)) := by
      have h5 : ‖w - z‖ ≤ ‖z‖ := by linarith
      calc t * ‖w - z‖ ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left h5 ht0
        _ = Real.sqrt c * Real.exp (-(μ / 2 * s)) := by
            rw [ht, div_mul_cancel₀ _ hz0.ne']
    calc L * t * ‖w - z‖ = L * (t * ‖w - z‖) := mul_assoc _ _ _
      _ ≤ L * (Real.sqrt c * Real.exp (-(μ / 2 * s))) := mul_le_mul_of_nonneg_left h4 hL.le
      _ = L * Real.sqrt c * Real.exp (-(μ / 2 * s)) := (mul_assoc _ _ _).symm
  have h6 : Real.exp (-(μ / 2 * s)) ≤
      Real.exp (-(μ / 2 * (Real.log ‖z‖ - Real.log r))) +
        Real.exp (-(μ / 2 * (Real.log R - Real.log ‖z‖))) := by
    rcases min_choice (Real.log ‖z‖ - Real.log r) (Real.log R - Real.log ‖z‖) with h | h
    · rw [hs, h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [hs, h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  exact h.trans (h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))

set_option maxHeartbeats 1000000 in
theorem proved : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
    GromovInteriorFacts J → GromovAnnulusDecay J → GromovNeck J := by
  intro E X _ _ _ _ M J hI hD
  haveI := M.compact
  obtain ⟨m, e, L, he, hi, hL, hlip⟩ := hI.embedding
  obtain ⟨δ, C, μ, hδ, hC, hμ, hstep⟩ := one_step hI hD e L hL hlip
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-(μ / 2 * (1 / 6))) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ (Real.exp_pos _).le
  have hx1 : x < 1 := by
    rw [hx]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hxi : 0 < (1 - x)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = 2 * C * (1 - x)⁻¹ + 128 * C := ⟨_, rfl⟩
  have hC'0 : 0 < C' := by
    rw [hC']
    positivity
  refine ⟨δ, hδ, fun N hN hd => ?_⟩
  obtain ⟨ε, hε, hmem⟩ := exists_dist_of_diagonal e he hi N hN hd
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 + 2 / μ * (C' / ε) := ⟨_, rfl⟩
  have hy : 0 < C' / ε := div_pos hC'0 hε
  have hT2 : 2 ≤ T := by
    have h : 0 ≤ 2 / μ * (C' / ε) := by positivity
    linarith
  have hsmall : C' * Real.exp (-(μ / 2 * T)) < ε := by
    have h1 : C' / ε ≤ μ / 2 * T := by
      have h : μ / 2 * T = μ + C' / ε := by
        rw [hT]
        field_simp
        ring
      linarith
    have h2 : Real.exp (-(μ / 2 * T)) ≤ (C' / ε + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) ((Real.add_one_le_exp (C' / ε)).trans (Real.exp_le_exp.2 h1))
    calc C' * Real.exp (-(μ / 2 * T)) ≤ C' * (C' / ε + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 hC'0.le
      _ < ε := by
          rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
          have h : ε * (C' / ε + 1) = C' + ε := by
            field_simp
          linarith
  refine ⟨T, by linarith, fun u r R hr hu hE z w hz1 hz2 hw1 hw2 => ?_⟩
  have hmid : ∀ v : ℂ, Real.exp T * r ≤ ‖v‖ → ‖v‖ ≤ Real.exp (-T) * R →
      0 < ‖v‖ ∧ 0 < R ∧ Real.exp 2 * r ≤ ‖v‖ ∧ ‖v‖ ≤ Real.exp (-2) * R ∧
        T ≤ Real.log ‖v‖ - Real.log r ∧ T ≤ Real.log R - Real.log ‖v‖ := by
    intro v h1 h2
    have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr) h1
    have hR : 0 < R := pos_of_mul_pos_right (lt_of_lt_of_le hv0 h2) (Real.exp_pos _).le
    refine ⟨hv0, hR, ?_, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hT2) hr.le).trans h1
    · exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hT2)) hR.le)
    · have h := Real.log_le_log (mul_pos (Real.exp_pos _) hr) h1
      rw [Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp] at h
      linarith
    · have h := Real.log_le_log hv0 h2
      rw [Real.log_mul (Real.exp_pos _).ne' hR.ne', Real.log_exp] at h
      linarith
  have hexpT : ∀ a : ℝ, T ≤ a → Real.exp (-(μ / 2 * a)) ≤ Real.exp (-(μ / 2 * T)) :=
    fun a ha => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ha (by linarith)))
  -- radial chain
  have radial : ∀ (ζ : ℂ), ‖ζ‖ = 1 → ∀ ρ₁ ρ₂ : ℝ, Real.exp T * r ≤ ρ₁ → ρ₁ ≤ ρ₂ →
      ρ₂ ≤ Real.exp (-T) * R →
      ‖e (u ((ρ₂ : ℂ) * ζ)) - e (u ((ρ₁ : ℂ) * ζ))‖ ≤
        2 * C * (1 - x)⁻¹ * Real.exp (-(μ / 2 * T)) := by
    intro ζ hζ ρ₁ ρ₂ h1 h12 h2
    have hρ1 : 0 < ρ₁ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr) h1
    have hρ2 : 0 < ρ₂ := lt_of_lt_of_le hρ1 h12
    obtain ⟨a, ha⟩ : ∃ a, a = Real.log ρ₁ := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = Real.log ρ₂ := ⟨_, rfl⟩
    have hab : a ≤ b := by
      rw [ha, hb]
      exact Real.log_le_log hρ1 h12
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(b - a) * 6⌋₊ := ⟨_, rfl⟩
    have hn1 : (n : ℝ) ≤ (b - a) * 6 := hn ▸ Nat.floor_le (by linarith)
    have hn2 : (b - a) * 6 < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one _
    obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ k, τ k = min (a + k * (1 / 6)) b := ⟨_, fun _ => rfl⟩
    have hτ0 : τ 0 = a := by
      rw [hτ, Nat.cast_zero, zero_mul, add_zero, min_eq_left hab]
    have hτn : τ (n + 1) = b := by
      rw [hτ, Nat.cast_add, Nat.cast_one, min_eq_right (by linarith)]
    have hτk : ∀ k, k ≤ n → τ k = a + k * (1 / 6) := by
      intro k hk
      have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hk
      rw [hτ, min_eq_left (by linarith)]
    have hτa : ∀ k, a ≤ τ k ∧ τ k ≤ b := by
      intro k
      have hk : (0 : ℝ) ≤ (k : ℝ) * (1 / 6) := by positivity
      rw [hτ]
      exact ⟨le_min (by linarith) hab, min_le_right _ _⟩
    have hτs : ∀ k, τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ τ k + 1 / 6 := by
      intro k
      have hc : a + ((k + 1 : ℕ) : ℝ) * (1 / 6) = a + (k : ℝ) * (1 / 6) + 1 / 6 := by
        push_cast
        ring
      rw [hτ, hτ, hc]
      refine ⟨min_le_min (by linarith) le_rfl, ?_⟩
      rw [← min_add_add_right]
      exact min_le_min le_rfl (by linarith)
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℂ, ∀ k, p k = (Real.exp (τ k) : ℂ) * ζ := ⟨_, fun _ => rfl⟩
    have hpn : ∀ k, ‖p k‖ = Real.exp (τ k) := by
      intro k
      rw [hp, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpm : ∀ k, Real.exp T * r ≤ ‖p k‖ ∧ ‖p k‖ ≤ Real.exp (-T) * R := by
      intro k
      rw [hpn]
      have h3 := Real.exp_le_exp.2 (hτa k).1
      have h4 := Real.exp_le_exp.2 (hτa k).2
      rw [ha, Real.exp_log hρ1] at h3
      rw [hb, Real.exp_log hρ2] at h4
      exact ⟨h1.trans h3, h4.trans h2⟩
    have hstepk : ∀ k, ‖e (u (p (k + 1))) - e (u (p k))‖ ≤
        C * (Real.exp (-(μ / 2 * (τ k - Real.log r))) +
          Real.exp (-(μ / 2 * (Real.log R - τ k)))) := by
      intro k
      obtain ⟨-, -, m1, m2, -, -⟩ := hmid _ (hpm k).1 (hpm k).2
      have hq : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        have h := Real.add_one_le_exp (-(1 / 6) : ℝ)
        rw [Real.exp_neg] at h
        have h' : (5 : ℝ) / 6 ≤ (Real.exp (1 / 6))⁻¹ := by linarith
        have h'' := inv_anti₀ (by norm_num) h'
        rw [inv_inv] at h''
        linarith
      have hdist : ‖p (k + 1) - p k‖ < ‖p k‖ / 4 := by
        have h5 : p (k + 1) - p k = ((Real.exp (τ (k + 1)) - Real.exp (τ k) : ℝ) : ℂ) * ζ := by
          rw [hp, hp, Complex.ofReal_sub, sub_mul]
        have h6 : Real.exp (τ k) ≤ Real.exp (τ (k + 1)) := Real.exp_le_exp.2 (hτs k).1
        have h7 : Real.exp (τ (k + 1)) ≤ Real.exp (τ k) * (6 / 5) := by
          calc Real.exp (τ (k + 1)) ≤ Real.exp (τ k + 1 / 6) := Real.exp_le_exp.2 (hτs k).2
            _ = Real.exp (τ k) * Real.exp (1 / 6) := Real.exp_add _ _
            _ ≤ Real.exp (τ k) * (6 / 5) := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
        rw [h5, norm_mul, hζ, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), hpn]
        have h8 := Real.exp_pos (τ k)
        linarith
      have h := hstep u r R hr hu hE (p k) (p (k + 1)) m1 m2 hdist
      rwa [hpn, Real.log_exp] at h
    have hterm : ∀ k ∈ Finset.range (n + 1), ‖e (u (p (k + 1))) - e (u (p k))‖ ≤
        C * Real.exp (-(μ / 2 * T)) * (x ^ k + x ^ (n + 1 - 1 - k)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hsub : n + 1 - 1 - k = n - k := by omega
      have hcast : (((n - k : ℕ)) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      have hpow : ∀ j : ℕ, x ^ j = Real.exp (-(μ / 2 * ((j : ℝ) * (1 / 6)))) := by
        intro j
        rw [hx, ← Real.exp_nat_mul]
        congr 1
        ring
      have hA : Real.exp (-(μ / 2 * (τ k - Real.log r))) ≤
          Real.exp (-(μ / 2 * T)) * x ^ k := by
        rw [hpow, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have hb1 : T ≤ a - Real.log r := by
          have h := (hmid _ (hpm 0).1 (hpm 0).2).2.2.2.2.1
          rwa [hpn, Real.log_exp, hτ0] at h
        have h := mul_le_mul_of_nonneg_left hb1 (by linarith : (0 : ℝ) ≤ μ / 2)
        rw [hτk k hkn]
        linarith
      have hB : Real.exp (-(μ / 2 * (Real.log R - τ k))) ≤
          Real.exp (-(μ / 2 * T)) * x ^ (n - k) := by
        rw [hpow, ← Real.exp_add, hcast]
        apply Real.exp_le_exp.2
        have hb2 : T ≤ Real.log R - b := by
          have h := (hmid _ (hpm (n + 1)).1 (hpm (n + 1)).2).2.2.2.2.2
          rwa [hpn, Real.log_exp, hτn] at h
        have h3 : T + ((n : ℝ) - k) * (1 / 6) ≤ Real.log R - τ k := by
          rw [hτk k hkn]
          linarith
        have h := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ μ / 2)
        linarith
      rw [hsub, mul_assoc, mul_add]
      exact (hstepk k).trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) hC.le)
    have hchain := dist_le_range_sum_dist (fun k => e (u (p k))) (n + 1)
    simp only [dist_eq_norm'] at hchain
    have hp0 : p 0 = (ρ₁ : ℂ) * ζ := by
      rw [hp, hτ0, ha, Real.exp_log hρ1]
    have hpN : p (n + 1) = (ρ₂ : ℂ) * ζ := by
      rw [hp, hτn, hb, Real.exp_log hρ2]
    rw [hp0, hpN] at hchain
    refine hchain.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_range_reflect (fun k => x ^ k) (n + 1)]
    have h := sum_range_pow_le hx0 hx1 (n + 1)
    have h0 : 0 ≤ C * Real.exp (-(μ / 2 * T)) := by positivity
    calc C * Real.exp (-(μ / 2 * T)) *
          (∑ k ∈ Finset.range (n + 1), x ^ k + ∑ k ∈ Finset.range (n + 1), x ^ k)
        ≤ C * Real.exp (-(μ / 2 * T)) * ((1 - x)⁻¹ + (1 - x)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add h h) h0
      _ = 2 * C * (1 - x)⁻¹ * Real.exp (-(μ / 2 * T)) := by ring
  -- angular chain
  have angular : ∀ (ρ θ₁ θ₂ : ℝ), Real.exp T * r ≤ ρ → ρ ≤ Real.exp (-T) * R →
      |θ₂ - θ₁| ≤ 2 * Real.pi →
      ‖e (u ((ρ : ℂ) * Complex.exp (θ₂ * Complex.I))) -
          e (u ((ρ : ℂ) * Complex.exp (θ₁ * Complex.I)))‖ ≤
        128 * C * Real.exp (-(μ / 2 * T)) := by
    intro ρ θ₁ θ₂ h1 h2 hθ
    have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr) h1
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = (θ₂ - θ₁) / 64 := ⟨_, rfl⟩
    have hΔs : |Δ| < 1 / 10 := by
      have h := Real.pi_lt_d2
      rw [hΔ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), div_lt_iff₀ (by norm_num)]
      linarith
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℂ, ∀ k : ℕ, p k =
        (ρ : ℂ) * Complex.exp (((θ₁ + k * Δ : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
    have hpn : ∀ k, ‖p k‖ = ρ := by
      intro k
      rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_eq_abs,
        Complex.abs_exp_ofReal_mul_I, mul_one]
    have hterm : ∀ k ∈ Finset.range 64, ‖e (u (p (k + 1))) - e (u (p k))‖ ≤
        2 * C * Real.exp (-(μ / 2 * T)) := by
      intro k _
      obtain ⟨-, -, m1, m2, m3, m4⟩ := hmid (p k) (by rw [hpn]; exact h1) (by rw [hpn]; exact h2)
      have hdist : ‖p (k + 1) - p k‖ < ‖p k‖ / 4 := by
        have h5 : p (k + 1) - p k = p k * (Complex.exp ((Δ : ℂ) * Complex.I) - 1) := by
          have h : (((θ₁ + ((k + 1 : ℕ) : ℝ) * Δ : ℝ)) : ℂ) * Complex.I =
              ((θ₁ + (k : ℝ) * Δ : ℝ) : ℂ) * Complex.I + (Δ : ℂ) * Complex.I := by
            push_cast
            ring
          rw [hp, hp, h, Complex.exp_add]
          ring
        have h6 : ‖Complex.exp ((Δ : ℂ) * Complex.I) - 1‖ ≤ 2 * |Δ| := by
          have hn : Complex.abs ((Δ : ℂ) * Complex.I) = |Δ| := by
            rw [map_mul, Complex.abs_I, mul_one, Complex.abs_ofReal]
          have h := Complex.abs_exp_sub_one_le (x := (Δ : ℂ) * Complex.I) (by rw [hn]; linarith)
          rw [hn] at h
          rwa [Complex.norm_eq_abs]
        rw [h5, norm_mul, hpn]
        have h7 : ‖Complex.exp ((Δ : ℂ) * Complex.I) - 1‖ < 1 / 4 := by linarith
        have h8 := mul_lt_mul_of_pos_left h7 hρ
        linarith
      have h := hstep u r R hr hu hE (p k) (p (k + 1)) m1 m2 hdist
      refine h.trans ?_
      have h9 := hexpT _ m3
      have h10 := hexpT _ m4
      have h11 := mul_le_mul_of_nonneg_left (add_le_add h9 h10) hC.le
      linarith
    have hchain := dist_le_range_sum_dist (fun k => e (u (p k))) 64
    simp only [dist_eq_norm'] at hchain
    have hp0 : p 0 = (ρ : ℂ) * Complex.exp (θ₁ * Complex.I) := by
      rw [hp, Nat.cast_zero, zero_mul, add_zero]
    have hpN : p 64 = (ρ : ℂ) * Complex.exp (θ₂ * Complex.I) := by
      have h : θ₁ + ((64 : ℕ) : ℝ) * Δ = θ₂ := by
        rw [hΔ, Nat.cast_ofNat]
        ring
      rw [hp, h]
    rw [hp0, hpN] at hchain
    refine hchain.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have main : ∀ z w : ℂ, Real.exp T * r ≤ ‖z‖ → ‖w‖ ≤ Real.exp (-T) * R → ‖z‖ ≤ ‖w‖ →
      ‖e (u w) - e (u z)‖ ≤ C' * Real.exp (-(μ / 2 * T)) := by
    intro z w h1 h2 h12
    have hz : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z := by
      rw [Complex.norm_eq_abs]
      exact Complex.abs_mul_exp_arg_mul_I z
    have hw : (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) = w := by
      rw [Complex.norm_eq_abs]
      exact Complex.abs_mul_exp_arg_mul_I w
    have hζ : ‖Complex.exp (Complex.arg z * Complex.I)‖ = 1 := by
      rw [Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]
    have hθ : |Complex.arg w - Complex.arg z| ≤ 2 * Real.pi := by
      have a1 := Complex.neg_pi_lt_arg z
      have a2 := Complex.arg_le_pi z
      have a3 := Complex.neg_pi_lt_arg w
      have a4 := Complex.arg_le_pi w
      rw [abs_le]
      constructor <;> linarith
    have hr1 := radial _ hζ ‖z‖ ‖w‖ h1 h12 h2
    have hr2 := angular ‖w‖ (Complex.arg z) (Complex.arg w) (h1.trans h12) h2 hθ
    rw [hz] at hr1
    rw [hw] at hr2
    have h := norm_sub_le_norm_sub_add_norm_sub (e (u w))
      (e (u ((‖w‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)))) (e (u z))
    refine h.trans ((add_le_add hr2 hr1).trans_eq ?_)
    rw [hC']
    ring
  apply hmem
  refine lt_of_le_of_lt ?_ hsmall
  rcases le_total ‖z‖ ‖w‖ with h | h
  · rw [norm_sub_rev]
    exact main z w hz1.le hw2.le h
  · exact main w z hw1.le hz2.le h

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck.Basic
end
