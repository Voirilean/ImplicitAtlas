import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# Shifting weak jets (general exponent `1 < p < ∞`)

For a weak jet `G` of `f` up to order `n + 1`, the family `ab ↦ G (ab + δ)` for a unit
multi-index `δ` is a weak jet of order `n` of `G δ`, and its chart norm is bounded by the chart
norm of order `n + 1` of `f`.  Iterating gives the same for every multi-index `e`.

This is the general-`p` version of `extShift_jet` and `extNorm_le` in
`...Elliptic.Normalization.Extension.Basic` (which treat `p = 2`).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 800000

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

/-- The unit multi-index of a coordinate direction. -/
def unitMultiIndex (d : Fin 2) : ℕ × ℕ := if d = 0 then (1, 0) else (0, 1)

theorem unitMultiIndex_sum (d : Fin 2) : (unitMultiIndex d).1 + (unitMultiIndex d).2 ≤ 1 := by
  unfold unitMultiIndex
  split <;> simp

theorem unitMultiIndex_mem {k : ℕ} (hk : 0 < k) (d : Fin 2) :
    unitMultiIndex d ∈ chartMultiIndices k := extMem_idx.mpr (by
  have := unitMultiIndex_sum d
  omega)


section Jets

variable {U : Set PlaneCoord} {p : ℝ≥0∞}

/-- The weak jet of order `n + 1` of `f`, shifted by a unit multi-index, is a weak jet of
order `n` of `G (unitMultiIndex d)`. -/
theorem jet_shift_jet (hU : IsOpen U) {n : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U (n + 1) p f G) (d : Fin 2) :
    HasChartWeakJet U n p (G (unitMultiIndex d)) (fun ab => G (ab + unitMultiIndex d)) := by
  have word : ∀ a b : ℕ, a + b ≤ n + 1 → chartWeakDerivWord U
    (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) f (G (a, b)) :=
    fun a b h => (hG (a, b) (extMem_idx.mpr h)).1
  have Lp : ∀ a b : ℕ, a + b ≤ n + 1 → Memℒp (G (a, b)) p (volume.restrict U) :=
    fun a b h => (hG (a, b) (extMem_idx.mpr h)).2
  intro ab hab
  obtain ⟨a, b⟩ := ab
  have h : a + b ≤ n := extMem_idx.mp hab
  unfold chartWeakDerivMulti chartDirectionWord
  fin_cases d
  · show chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1))
      (G (1, 0)) (G (a + 1, b)) ∧ Memℒp (G (a + 1, b)) p (volume.restrict U)
    refine ⟨?_, Lp _ _ (by omega)⟩
    have hP : ∀ b, b ≤ n + 1 → chartWeakDerivWord U (List.replicate b (planeDir 1)) f
        (G (0, b)) := fun b hb => by simpa using word 0 b (by omega)
    have hPQ : ∀ b, b ≤ n → chartWeakDeriv U (planeDir 0) (G (0, b)) (G (1, b)) := by
      intro b hb
      have h1 : chartWeakDerivWord U (planeDir 0 :: List.replicate b (planeDir 1)) f
          (G (1, b)) := word 1 b (by omega)
      obtain ⟨m, hm, hd⟩ := h1
      exact extWd_congr hd (extWord_unique hU _ f _ _ hm (hP b (by omega)))
        (EventuallyEq.refl _ _)
    have hPP : ∀ b, b ≤ n → chartWeakDeriv U (planeDir 1) (G (0, b)) (G (0, b + 1)) := by
      intro b hb
      have h1 := hP (b + 1) (by omega)
      rw [List.replicate_succ] at h1
      obtain ⟨m, hm, hd⟩ := h1
      exact extWd_congr hd (extWord_unique hU _ f _ _ hm (hP b (by omega)))
        (EventuallyEq.refl _ _)
    have hQ : ∀ b, b ≤ n → chartWeakDerivWord U (List.replicate b (planeDir 1)) (G (1, 0))
        (G (1, b)) := by
      intro b
      induction b with
      | zero => exact fun _ => EventuallyEq.refl _ _
      | succ b ih =>
        intro hb
        rw [List.replicate_succ]
        exact ⟨G (1, b), ih (by omega),
          extWd_comm (hPQ b (by omega)) (hPP b (by omega)) (hPQ (b + 1) hb)⟩
    have h1 := word (a + 1) b (by omega)
    rw [List.replicate_succ', List.append_assoc] at h1
    obtain ⟨m, hm, hd⟩ := (extWord_append _ _ _ _).mp h1
    have hm' : m =ᵐ[volume.restrict U] G (1, b) :=
      extWord_unique hU _ f _ _ hm (word 1 b (by omega))
    exact (extWord_append _ _ _ _).mpr
      ⟨G (1, b), hQ b (by omega), (chartWeakDerivWord_congr U _ hm' _).mp hd⟩
  · show chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1))
      (G (0, 1)) (G (a, b + 1)) ∧ Memℒp (G (a, b + 1)) p (volume.restrict U)
    refine ⟨?_, Lp _ _ (by omega)⟩
    have h1 := word a (b + 1) (by omega)
    rw [List.replicate_succ', ← List.append_assoc] at h1
    obtain ⟨m, hm, hd⟩ := (extWord_append _ _ _ _).mp h1
    have h01 : chartWeakDerivWord U [planeDir 1] f (G (0, 1)) := by
      simpa using word 0 1 (by omega)
    have hm' : m =ᵐ[volume.restrict U] G (0, 1) := extWord_unique hU _ f _ _ hm h01
    exact (chartWeakDerivWord_congr U _ hm' _).mp hd

/-- Shifting the index set of a jet by `e` only enlarges the family, so the `p`-th power of the
norm decreases. -/
theorem jetNormPow_shift_le (n : ℕ) (e : ℕ × ℕ) (he : e.1 + e.2 ≤ 1)
    (G : ℕ × ℕ → PlaneCoord → ℝ) :
    chartJetNormPow U n p (fun ab => G (ab + e)) ≤ chartJetNormPow U (n + 1) p G := by
  unfold chartJetNormPow
  rw [← Finset.sum_image (f := fun ab => ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal)
    (g := fun ab => ab + e) (s := chartMultiIndices n)
    (fun x _ y _ h => add_right_cancel h)]
  refine Finset.sum_le_sum_of_subset fun m hm => ?_
  obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hm
  have h := extMem_idx.mp hab
  obtain ⟨a, b⟩ := e
  have h2 : ab.1 + a + (ab.2 + b) ≤ n + 1 := by omega
  exact extMem_idx.mpr (by simpa [Prod.fst_add, Prod.snd_add] using h2)

/-- The power of the chart norm of a jet is finite. -/
theorem jetNormPow_ne_top {k : ℕ} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hp : IsSobolevExponent p) (hG : HasChartWeakJet U k p f G) :
    chartJetNormPow U k p G ≠ ⊤ := by
  unfold chartJetNormPow
  refine (ENNReal.sum_lt_top.mpr fun ab hab => ?_).ne
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp.1)
  exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp.2.ne (hG ab hab).2.2

/-- The power of the chart norm is bounded by the jet norm of every jet. -/
theorem sobolevNormPow_le_jetNormPow {k : ℕ} {g : PlaneCoord → ℝ} {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hH : HasChartWeakJet U k p g H) : chartSobolevNormPow U k p g ≤ chartJetNormPow U k p H := by
  unfold chartSobolevNormPow
  exact iInf₂_le H hH

/-- The `δ`-component of a jet is the weak derivative of `f` in direction `δ`. -/
theorem unit_weakDeriv {k : ℕ} (hk : 0 < k) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k p f G) (d : Fin 2) :
    chartWeakDeriv U (planeDir d) f (G (unitMultiIndex d)) := by
  have h := (hG (unitMultiIndex d) (unitMultiIndex_mem hk d)).1
  unfold chartWeakDerivMulti chartDirectionWord unitMultiIndex at h
  fin_cases d
  · change chartWeakDerivWord U [planeDir 0] f (G (1, 0)) at h
    obtain ⟨m, hm, hd⟩ := h
    exact extWd_congr hd (show m =ᵐ[volume.restrict U] f from hm.symm) (EventuallyEq.refl _ _)
  · change chartWeakDerivWord U [planeDir 1] f (G (0, 1)) at h
    obtain ⟨m, hm, hd⟩ := h
    exact extWd_congr hd (show m =ᵐ[volume.restrict U] f from hm.symm) (EventuallyEq.refl _ _)

/-- The jet only depends on the function up to almost everywhere equality. -/
theorem hasChartWeakJet_congr_fun {k : ℕ} {g g' : PlaneCoord → ℝ} (h : g =ᵐ[volume.restrict U] g')
    (H : ℕ × ℕ → PlaneCoord → ℝ) (hH : HasChartWeakJet U k p g H) :
    HasChartWeakJet U k p g' H := fun ab hab =>
  ⟨(chartWeakDerivWord_congr U (chartDirectionWord ab) h (H ab)).mp
      ((hH ab hab).1 : chartWeakDerivWord U (chartDirectionWord ab) g (H ab)), (hH ab hab).2⟩

/-- Comparing chart norms reduces to comparing their powers when the upper one is finite. -/
theorem norm_le_of_normPow_le (hp : IsSobolevExponent p) {k k' : ℕ} {g g' : PlaneCoord → ℝ}
    (hfin : chartSobolevNormPow U k' p g' ≠ ⊤)
    (h : chartSobolevNormPow U k p g ≤ chartSobolevNormPow U k' p g') :
    chartSobolevNorm U k p g ≤ chartSobolevNorm U k' p g' := by
  have hp0 : 0 ≤ 1 / p.toReal :=
    one_div_nonneg.mpr (ENNReal.toReal_pos (ne_of_gt (lt_trans zero_lt_one hp.1)) hp.2.ne).le
  have e1 : chartSobolevNorm U k p g = (chartSobolevNormPow U k p g ^ (1 / p.toReal)).toReal := rfl
  have e2 : chartSobolevNorm U k' p g' = (chartSobolevNormPow U k' p g' ^ (1 / p.toReal)).toReal := rfl
  rw [e1, e2]
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp0 hfin) (ENNReal.rpow_le_rpow h hp0)

end Jets

/-- One coordinate derivative of a weak jet separates off, with norm bound. -/
theorem jet_shift (hU : IsOpen U) {n : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U (n + 1) p f G)
    (d : Fin 2) : HasChartWeakJet U n p (G (unitMultiIndex d)) (fun ab => G (ab + unitMultiIndex d)) ∧
      chartSobolevNorm U n p (G (unitMultiIndex d)) ≤ chartSobolevNorm U (n + 1) p f := by
  have hjet := jet_shift_jet hU hG d
  have hfin := jetNormPow_ne_top hp hG
  have hpow : chartSobolevNormPow U n p (G (unitMultiIndex d)) ≤ chartSobolevNormPow U (n + 1) p f := by
    show chartSobolevNormPow U n p (G (unitMultiIndex d)) ≤
      ⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ), ⨅ (_ : HasChartWeakJet U (n + 1) p f G'),
        chartJetNormPow U (n + 1) p G'
    refine le_iInf₂ fun G' hG' => ?_
    have hae : G' (unitMultiIndex d) =ᵐ[volume.restrict U] G (unitMultiIndex d) :=
      extWd_unique hU (unit_weakDeriv (Nat.succ_pos _) hG' d) (unit_weakDeriv (Nat.succ_pos _) hG d)
    have hjt : HasChartWeakJet U n p (G' (unitMultiIndex d)) (fun ab => G' (ab + unitMultiIndex d)) :=
      jet_shift_jet hU hG' d
    have hj : HasChartWeakJet U n p (G (unitMultiIndex d)) (fun ab => G' (ab + unitMultiIndex d)) :=
      hasChartWeakJet_congr_fun hae _ hjt
    have h1 : chartSobolevNormPow U n p (G (unitMultiIndex d)) ≤
        chartJetNormPow U n p (fun ab => G' (ab + unitMultiIndex d)) := sobolevNormPow_le_jetNormPow hj
    have h2 : chartJetNormPow U n p (fun ab => G' (ab + unitMultiIndex d)) ≤
        chartJetNormPow U (n + 1) p G' := jetNormPow_shift_le n (unitMultiIndex d) (unitMultiIndex_sum d) G'
    exact h1.trans h2
  refine ⟨hjet, ?_⟩
  exact norm_le_of_normPow_le hp (ne_top_of_le_ne_top hfin (sobolevNormPow_le_jetNormPow hG)) hpow

/-- Iterated version of `jet_shift`, by induction on `e.1 + e.2`. -/
theorem jet_shift_iter_aux (hU : IsOpen U) {p : ℝ≥0∞} (hp : IsSobolevExponent p) :
    ∀ (m N : ℕ), m ≤ N → ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet U N p f G → ∀ e : ℕ × ℕ, e.1 + e.2 = m →
      HasChartWeakJet U (N - m) p (G e) (fun ab => G (ab + e)) ∧
        chartSobolevNorm U (N - m) p (G e) ≤ chartSobolevNorm U N p f := by
  intro m
  induction m with
  | zero =>
    intro N _ f G hG e he
    obtain ⟨a, b⟩ := e
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha
    subst hb
    have h0 : (0, 0) ∈ chartMultiIndices N := extMem_idx.mpr (by omega)
    have hae : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h0).1
    have hjet : HasChartWeakJet U N p (G (0, 0)) (fun ab => G (ab + (0, 0))) := by
      have h1 : HasChartWeakJet U N p (G (0, 0)) G :=
        (hasChartWeakJet_congr hae.symm G).mpr hG
      have h2 : (fun ab : ℕ × ℕ => G (ab + (0, 0))) = G := by
        funext ab
        simp
      rw [h2]
      exact h1
    have hfin := jetNormPow_ne_top hp hG
    have hpow : chartSobolevNormPow U N p (G (0, 0)) ≤ chartSobolevNormPow U N p f := by
      show chartSobolevNormPow U N p (G (0, 0)) ≤
        ⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ), ⨅ (_ : HasChartWeakJet U N p f G'),
          chartJetNormPow U N p G'
      refine le_iInf₂ fun G' hG' => ?_
      exact sobolevNormPow_le_jetNormPow ((hasChartWeakJet_congr hae G').mp hG')
    refine ⟨hjet, ?_⟩
    exact norm_le_of_normPow_le hp (ne_top_of_le_ne_top hfin (sobolevNormPow_le_jetNormPow hG)) hpow
  | succ m ih =>
    intro N hN f G hG e he
    obtain ⟨a, b⟩ := e
    rcases N with _ | N
    · omega
    have he' : (a, b).1 + (a, b).2 = m + 1 := by simpa using he
    rcases a with _ | a
    · -- e = (0, b) with b = m + 1 : shift in direction 1
      have hb : b = m + 1 := by omega
      subst hb
      have hs := jet_shift hU hp hG 1
      have key := ih N (by omega) _ _ hs.1 (0, m) (by simp)
      have hG1 : (fun ab : ℕ × ℕ => G (ab + unitMultiIndex 1)) (0, m) = G (0, m + 1) := by
        simp [unitMultiIndex]
      have hG2 : (fun ab => (fun ab => G (ab + unitMultiIndex 1)) (ab + (0, m))) =
          fun ab => G (ab + (0, m + 1)) := by
        funext ab
        congr 1
      simp only [hG1, hG2] at key
      rw [show N + 1 - (m + 1) = N - m from by omega]
      exact ⟨key.1, key.2.trans hs.2⟩
    · -- e = (a + 1, b) : shift in direction 0
      have hs := jet_shift hU hp hG 0
      have key := ih N (by omega) _ _ hs.1 (a, b) (by
        simp only [Prod.fst_add, Prod.snd_add] at he'
        simp only [Prod.fst_add, Prod.snd_add]
        omega)
      have hG1 : (fun ab : ℕ × ℕ => G (ab + unitMultiIndex 0)) (a, b) = G (a + 1, b) := by
        simp [unitMultiIndex]
      have hG2 : (fun ab => (fun ab => G (ab + unitMultiIndex 0)) (ab + (a, b))) =
          fun ab => G (ab + (a + 1, b)) := by
        funext ab
        congr 1
      simp only [hG1, hG2] at key
      rw [show N + 1 - (m + 1) = N - m from by omega]
      exact ⟨key.1, key.2.trans hs.2⟩

/-- Iterated jet shift: for every multi-index `e` with `e.1 + e.2 ≤ N`, the shifted family
`ab ↦ G (ab + e)` is a weak jet of order `N - (e.1 + e.2)` of `G e`, with norm bound. -/
theorem jet_shift_iter (hU : IsOpen U) {N : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U N p f G)
    (e : ℕ × ℕ) (he : e.1 + e.2 ≤ N) :
    HasChartWeakJet U (N - (e.1 + e.2)) p (G e) (fun ab => G (ab + e)) ∧
      chartSobolevNorm U (N - (e.1 + e.2)) p (G e) ≤ chartSobolevNorm U N p f :=
  jet_shift_iter_aux hU hp (e.1 + e.2) N he f G hG e rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

end
