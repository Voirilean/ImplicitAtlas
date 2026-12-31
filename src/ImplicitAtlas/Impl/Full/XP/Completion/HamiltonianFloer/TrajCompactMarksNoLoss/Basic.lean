import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Quantization
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleSingle
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleNode
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleCore
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius

/-!
# Hamiltonian Floer Trajectory Compactness: Auxiliary Marking and No-Concentration

Assembles the modular proof of
`ImplicitAtlas.Full.HF.TrajCompactSplit.TrajCompactMarksNoLossStep`:
1. Extract an initial genus-0 marked subsequence `S_init : FloerMarkedSeq D x` from
   `Genus0DM.exists_initial_floerMarkedSeq` using `TreePresentationAll`, `Genus0DMData`, and
   `FloerEnergyFacts.combinatorialBound`.
2. Obtain the uniform activity quantum `h > 0` (`ActivityQuantized D σ γm γp x h`) from
   `Quantization.exists_activity_quantum`.
3. For any `S : FloerMarkedSeq D x` violating `NoConcentration`, extract a potential-maximizing
   subsequence and concentration set `(Q, q₀)` (`ActivityMeasure.exists_maximizer`), stabilize
   `concentration q₀` (`ActivityMeasure.exists_concentration_stable_subseq`), lift to a rigid
   genus-0 `CurvePatch` (`PatchLift.exists_rigid_patch_lift`), and split into smooth point
   (`BubbleSingle.exists_bubble_smooth`), smoothing node (`BubbleSingle.exists_bubble_smoothing_node`),
   and persistent node (`BubbleNode.exists_bubble_persistent_node`) regimes to produce a refined
   marked sequence `S'` with strictly smaller concentration potential
   (`ActivityMeasure.potential_lt_of_bubble_data`).
4. Conclude by well-founded induction on `potential S h : ℕ∞`.
-/

noncomputable section

open scoped ENNReal NNReal Topology
open Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Quantization
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleSingle
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.BubbleNode

/-- Single bubbling step strictly dropping the combined Floer-energy + Morse-variation
concentration potential of a genus-0 marked subsequence. -/
theorem single_step
    {A : DM.CurveCharts}
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)}
    (hData : Genus0DMData D.curves A)
    (hCF : GW.ContinuousFibres D.curves)
    {Emax : ℝ≥0}
    (hEmax : ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k), floerTotalEnergy σ a.toData ≤ Emax)
    {x : ℕ → FloerModuli σ γm γp}
    {h : ℝ} (hh : 0 < h) (hQ : ActivityQuantized D σ γm γp x h)
    (S : FloerMarkedSeq D x) (hconc : ¬ S.NoConcentration) :
    ∃ S' : FloerMarkedSeq D x, potential S' h < potential S h := by
  classical
  -- Step 1: Extract a maximizer `(φ, Q, q₀)` for `S`, then stabilize `concentration q₀` on `S₀`.
  obtain ⟨φ, hφ, Q, q₀, hq₀, hQ_eq, hQ_ge, hmax⟩ :=
    exists_maximizer hData rfl hCF hEmax hh hQ S hconc
  obtain ⟨φ_s, hφ_s, hstab_q₀⟩ :=
    exists_concentration_stable_subseq hEmax (subSeq S φ hφ) q₀
  let S₀ : FloerMarkedSeq D x := subSeq (subSeq S φ hφ) φ_s hφ_s
  have hfl_s : ∀ q ∈ Q,
      Nat.floor (2 * (concentration S₀ q).toReal / h) =
        Nat.floor (2 * (concentration (subSeq S φ hφ) q).toReal / h) :=
    (hmax φ_s hφ_s).2
  have hQ_eq₀ : potential S h =
      ∑ q ∈ Q, ((2 * Nat.floor (2 * (concentration S₀ q).toReal / h) - 1 : ℕ) : ℕ∞) := by
    rw [hQ_eq]
    exact Finset.sum_congr rfl fun q hq => by rw [hfl_s q hq]
  have hQ_ge₀ : ∀ q ∈ Q, ENNReal.ofReal h ≤ concentration S₀ q := fun q hq =>
    (hQ_ge q hq).trans (concentration_mono_sub (subSeq S φ hφ) φ_s hφ_s q)
  have hmax₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (∀ q ∉ Q, concentration (subSeq S₀ ψ hψ) q = 0) ∧
      (∀ q ∈ Q,
        Nat.floor (2 * (concentration (subSeq S₀ ψ hψ) q).toReal / h) =
          Nat.floor (2 * (concentration S₀ q).toReal / h)) := fun ψ hψ =>
    ⟨(hmax (φ_s ∘ ψ) (hφ_s.comp hψ)).1,
      fun q hq => ((hmax (φ_s ∘ ψ) (hφ_s.comp hψ)).2 q hq).trans (hfl_s q hq).symm⟩
  have hq₀_S₀ : ENNReal.ofReal h ≤ concentration S₀ q₀ := hQ_ge₀ q₀ hq₀
  have hq₀_lt_top : concentration S₀ q₀ ≠ ⊤ := (concentration_lt_top S₀ hEmax q₀).ne
  have hq₀_pos : 0 < concentration S₀ q₀ := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hh) hq₀_S₀
  -- Step 2: Lift `S₀` to a rigid genus-0 `CurvePatch P` around `y0` over `q₀`.
  obtain ⟨P, hP, hP_top, b0, y0, φ_p, hφ_p, b, _, hy0_fib, hy0_tot, hstab0, hb, hstab_b, ⟨e⟩⟩ :=
    exists_rigid_patch_lift hData S₀ hq₀_pos
  -- Step 3: Split into smooth point, smoothing node, and persistent node regimes.
  have hbubble :
      ∃ (S' : FloerMarkedSeq D x)
        (π : DM.PointedClasses 0 (2 + S'.r) → DM.PointedClasses 0 (2 + S₀.r))
        (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub)
        (hrep : ∀ m, S'.rep m = S₀.rep (φ_sub m)),
        (letI := D.curves.points 0 (2 + S'.r); letI := D.curves.points 0 (2 + S₀.r);
          Continuous π) ∧
        (∀ m (p : (S'.rep m).1.2.tree.Preimage),
          π ((S'.L m).point p) =
            (S₀.L (φ_sub m)).point (cast (congrArg (fun a => a.1.2.tree.Preimage) (hrep m)) p)) ∧
        (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses 0 (2 + S'.r)),
          π p = q₀ →
          concentration (subSeq S' ψ hψ) p ≤
            ENNReal.ofReal ((concentration S₀ q₀).toReal / 2 + h / 8)) := by
    by_cases hy0_sm : y0 ∈ NodalSmooth P
    · exact exists_bubble_smooth hData hh S₀ hq₀_S₀ hq₀_lt_top hstab_q₀
        P hP hP_top hφ_p hy0_fib hy0_tot hstab0 hb hstab_b e hy0_sm
    · have hsr : stableRange 0 (2 + S₀.r) := by
        unfold stableRange; have := S₀.r_pos; omega
      obtain ⟨md, A_nd, B_nd, R₀_init, hR₀_init, hy0_A, hA0, hAB, hA_hol, hAs_hol, hB_hol,
        hBs_hol, hAid, hAball, _⟩ := BubbleCore.node_chart_setup hsr P hP y0 hy0_sm
      by_cases hfreq_nz : ∃ᶠ k in atTop, (B_nd (b k)).1 ≠ 0
      · exact exists_bubble_smoothing_node hData hh S₀ hq₀_S₀ hq₀_lt_top
          hstab_q₀ P hP hP_top hφ_p hy0_fib hy0_tot hstab0 hb hstab_b e
          A_nd B_nd hR₀_init hy0_A hA0 hAB hA_hol hAs_hol hB_hol hBs_hol hAid hfreq_nz
      · have hev_zero : ∀ᶠ k in atTop, (B_nd (b k)).1 = 0 := by
          simpa only [Filter.not_frequently, not_not] using hfreq_nz
        exact exists_bubble_persistent_node hData hh S₀ hq₀_S₀ hq₀_lt_top
          hstab_q₀ P hP hP_top hφ_p hy0_fib hy0_tot hstab0 hb hstab_b e
          A_nd B_nd hR₀_init hy0_A hA0 hAB hA_hol hAs_hol hB_hol hBs_hol hAid hAball hev_zero
  obtain ⟨S', π, φ_sub, hφ_sub, hrep, hπ_cont, hπ_eq, hdrop_q₀⟩ := hbubble
  -- Step 4: Conclude `potential S' h < potential S h`.
  refine ⟨S', potential_lt_of_bubble_data (S := S) (S₀ := S₀) (S' := S') hh hQ hEmax
    Q q₀ hq₀ hQ_eq₀ hQ_ge₀ hmax₀ π ?_⟩
  intro ψ hψ
  refine ⟨φ_sub ∘ ψ, hφ_sub.comp hψ, fun Q' hQ'_ge => ?_⟩
  let ψ₀ : ℕ → ℕ := φ_sub ∘ ψ
  have hψ₀ : StrictMono ψ₀ := hφ_sub.comp hψ
  have hfib_le : ∀ (q : DM.PointedClasses 0 (2 + S₀.r))
      (F : Finset (DM.PointedClasses 0 (2 + S'.r))),
      (∀ p ∈ F, π p = q) →
      ∑ p ∈ F, (concentration (subSeq S' ψ hψ) p).toReal ≤
        (concentration (subSeq S₀ ψ₀ hψ₀) q).toReal := by
    intro q F hF
    have hsum_enn : ∑ p ∈ F, concentration (subSeq S' ψ hψ) p ≤
        concentration (subSeq S₀ ψ₀ hψ₀) q :=
      forget_fiber_concentration_le hCF φ_sub hφ_sub hrep π hπ_cont hπ_eq ψ hψ q F hF
    have hfin_lhs : ∀ p ∈ F, concentration (subSeq S' ψ hψ) p ≠ ⊤ := fun p _ =>
      (concentration_lt_top (subSeq S' ψ hψ) hEmax p).ne
    have hfin_rhs : concentration (subSeq S₀ ψ₀ hψ₀) q ≠ ⊤ :=
      (concentration_lt_top (subSeq S₀ ψ₀ hψ₀) hEmax q).ne
    rw [← ENNReal.toReal_sum hfin_lhs]
    exact ENNReal.toReal_mono hfin_rhs hsum_enn
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    by_contra hnot
    have hzero : concentration (subSeq S₀ ψ₀ hψ₀) (π p) = 0 := (hmax₀ ψ₀ hψ₀).1 (π p) hnot
    have hle : concentration (subSeq S' ψ hψ) p ≤ concentration (subSeq S₀ ψ₀ hψ₀) (π p) := by
      simpa using forget_fiber_concentration_le hCF φ_sub hφ_sub hrep π hπ_cont hπ_eq ψ hψ (π p)
        {p} (by simp)
    rw [hzero] at hle
    exact not_lt.mpr ((hQ'_ge p hp).trans hle) (ENNReal.ofReal_pos.mpr hh)
  · intro q _ _
    exact hfib_le q (Q'.filter (fun p => π p = q)) (fun p hp => (Finset.mem_filter.mp hp).2)
  · set F₀ : Finset (DM.PointedClasses 0 (2 + S'.r)) := Q'.filter (fun p => π p = q₀)
    by_cases hcard : 2 ≤ F₀.card
    · exact Or.inl ⟨hcard, hfib_le q₀ F₀ (fun p hp => (Finset.mem_filter.mp hp).2)⟩
    · right
      have hle1 : F₀.card ≤ 1 := by omega
      have hm₀_ge : h ≤ (concentration S₀ q₀).toReal := by
        have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀_S₀
        rwa [ENNReal.toReal_ofReal hh.le] at h1
      rw [hstab_q₀ ψ₀ hψ₀]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        linarith only [hm₀_ge, hh]
      · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ F₀ := by rw [hp_set]; exact Finset.mem_singleton_self p
        have hp_π : π p = q₀ := (Finset.mem_filter.mp hp_mem).2
        rw [hp_set, Finset.sum_singleton]
        exact MinRadius.toReal_le_sub_half_of_le_half_add_eighth hh hm₀_ge
          (hQ (subSeq S' ψ hψ) p) (hdrop_q₀ ψ hψ p hp_π)

/-- Proof of `TrajCompactMarksNoLossStep`: iterative auxiliary marking eliminates combined
Floer-energy and Morse-variation concentration along a genus-0 marked subsequence. -/
theorem proved : TrajCompactMarksNoLossStep := by
  intro _hCont hTP C A hData hCF E _ _ _ X _ _ M n σ γm γp D hD_eq _hBalls hEF hLF x
  subst hD_eq
  obtain ⟨S_init⟩ := exists_initial_floerMarkedSeq hTP hData rfl hEF x
  obtain ⟨Emax, hEmax⟩ := hEF.energyBound
  obtain ⟨h, hh, hQ⟩ := exists_activity_quantum D hData hCF hLF x
  have wf : WellFounded ((· < ·) : ℕ∞ → ℕ∞ → Prop) := wellFounded_lt
  have key : ∀ m : ℕ∞, ∀ S : FloerMarkedSeq D x, potential S h = m →
      ∃ S' : FloerMarkedSeq D x, S'.NoConcentration := by
    intro m
    induction m using wf.induction with
    | h m ih =>
      intro S hS
      by_cases hN : S.NoConcentration
      · exact ⟨S, hN⟩
      · obtain ⟨S', hlt⟩ := single_step hData hCF hEmax hh hQ S hN
        exact ih _ (hS ▸ hlt) S' rfl
  exact key _ S_init rfl

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Basic
