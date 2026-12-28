import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.BubbleNode
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PotentialDrop
import Batteries.Tactic.OpenPrivate

/-!
# Gromov Compactness: Single Bubbling Step at a Concentration Point

Assembles the single-step bubbling potential-drop theorem
`XT3_GROMOV_WITTEN_COMPACT_BUBBLE_NOLOSS_STEP`:
1. Rigidify `S` without increasing its potential (`Forget.exists_rigid_le_potential`).
2. If the rigidified sequence `S₁` already has `NoConcentration`, its potential is `0 < S.potential h`.
3. Otherwise extract a potential-maximizing subsequence and finite concentration set `Q` with
   `q₀ ∈ Q` (`Maximizer.exists_maximizer`), and stabilize `concentration q₀` on a further
   subsequence `S₀` (`PatchLoc.exists_concentration_stable_subseq`).
4. Lift `S₀` to a rigid `CurvePatch P` around the unique preimage `y0` of `q₀`
   (`PatchLoc.exists_rigid_patch_lift`).
5. Split into the three local geometric regimes around `y0`:
   - smooth point (`BubbleSingle.exists_bubble_smooth`),
   - smoothing node (`BubbleSingle.exists_bubble_smoothing_node`),
   - persistent node (`BubbleNode.exists_bubble_persistent_node`).
6. Feed the resulting refined marked sequence `S'`, continuous forgetful map `π`, and
   concentration bound `≤ m₀ / 2 + h / 8` into `PotentialDrop.potential_lt_of_bubble_data`
   via `Forget.forget_fiber_concentration_le` and
   `MinRadius.toReal_le_sub_half_of_le_half_add_eighth`.
-/

noncomputable section
open scoped ENNReal Topology
open Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step

open private stableRange_of_isStable from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M), EnergyFacts J → LocalFacts J →
      ∀ h : ℝ, 0 < h → Bubbling.Quantized D J h →
      ∀ (β : H₂ X) (g n : ℕ) (a : ℕ → StableMap J β g n) (S : Bubbling.Marked D a),
        ¬ S.NoConcentration → ∃ S' : Bubbling.Marked D a, S'.potential h < S.potential h := by
  classical
  intro E X _ _ _ _ M D hDM hReord J hE _hL h hh hQ β g n a S hconc
  -- Step 1: Rigidify `S` without increasing its potential.
  obtain ⟨S₁, hrig₁, hpot₁⟩ := Forget.exists_rigid_le_potential hDM hReord hE hh hQ S
  -- Step 2: If `S₁` already has `NoConcentration`, its potential is `0 < S.potential h`.
  by_cases hconc₁ : S₁.NoConcentration
  · refine ⟨S₁, ?_⟩
    have hS₁_conc_zero : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
        (q : DM.PointedClasses g (n + S₁.ℓ)),
        (S₁.sub ψ hψ).concentration q = 0 := by
      intro ψ hψ q
      letI : MetricSpace (DM.PointedClasses g (n + S₁.ℓ)) := D.curves.points g (n + S₁.ℓ)
      have hη_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (h / 2) := ENNReal.ofReal_pos.mpr (half_pos hh)
      obtain ⟨δ, hδ, hev⟩ := hconc₁ (ENNReal.ofReal (h / 2)) hη_pos
      have hev_sub : ∀ᶠ k in atTop,
          (S₁.sub ψ hψ).ballEnergy q (δ / 2) k ≤ ENNReal.ofReal (h / 2) := by
        filter_upwards [hψ.tendsto_atTop.eventually hev] with k hk
        set E_set : Set (a (S₁.idx (ψ k))).domain.curve.N :=
          {w | dist (intoUniversal (S₁.L (ψ k)).curve ((a (S₁.idx (ψ k))).domain.curve.ν w)) q <
            δ / 2}
        by_cases hne : E_set.Nonempty
        · obtain ⟨w₀, hw₀⟩ := hne
          refine (Maximizer.surfaceEnergy_mono _ _ fun w hw => ?_).trans
            (hk ((a (S₁.idx (ψ k))).domain.curve.ν w₀))
          change dist (intoUniversal (S₁.L (ψ k)).curve ((a (S₁.idx (ψ k))).domain.curve.ν w))
            (intoUniversal (S₁.L (ψ k)).curve ((a (S₁.idx (ψ k))).domain.curve.ν w₀)) < δ
          have hw' : dist (intoUniversal (S₁.L (ψ k)).curve ((a (S₁.idx (ψ k))).domain.curve.ν w)) q <
              δ / 2 := hw
          have hw₀' : dist (intoUniversal (S₁.L (ψ k)).curve ((a (S₁.idx (ψ k))).domain.curve.ν w₀)) q <
              δ / 2 := hw₀
          calc dist _ _
              ≤ dist _ q + dist q _ := dist_triangle _ q _
            _ = dist _ q + dist _ q := by rw [dist_comm q]
            _ < δ / 2 + δ / 2 := add_lt_add hw' hw₀'
            _ = δ := add_halves δ
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have hzero : (S₁.sub ψ hψ).ballEnergy q (δ / 2) k = 0 := by
            unfold Bubbling.Marked.ballEnergy
            change surfaceEnergy J (a (S₁.idx (ψ k))).domain.curve.surface
              ((a (S₁.idx (ψ k))).u ∘ (a (S₁.idx (ψ k))).domain.curve.ν) E_set = 0
            rw [hne]
            unfold surfaceEnergy
            refine le_antisymm
              (iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun _ => ?_) (zero_le _)
            refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
            have hVe : V z = ∅ := by
              by_contra hVne
              obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hVne
              exact (h1 z hz).2.2 ⟨u, hu, rfl⟩
            simp [localEnergy, hVe]
          rw [hzero]
          exact zero_le _
      have hle_half : (S₁.sub ψ hψ).concentration q ≤ ENNReal.ofReal (h / 2) :=
        (iInf_le_of_le (δ / 2) (iInf_le_of_le (half_pos hδ) le_rfl)).trans
          (Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => by
            obtain ⟨k, hk1, hk2⟩ := (hb.and hev_sub).exists
            exact hk1.trans hk2))
      rcases hQ β g n a (S₁.sub ψ hψ) q with h0 | hge
      · exact h0
      · exfalso
        have hlt : ENNReal.ofReal (h / 2) < ENNReal.ofReal h :=
          (ENNReal.ofReal_lt_ofReal_iff hh).mpr (half_lt_self hh)
        exact not_lt.mpr (hge.trans hle_half) hlt
    have hS₁_zero : S₁.potential h = 0 := by
      unfold Bubbling.Marked.potential
      refine le_antisymm (iSup_le fun ψ => iSup_le fun hψ => iSup_le fun Q => ?_) (zero_le _)
      refine le_of_eq (Finset.sum_eq_zero fun q _ => ?_)
      simp [hS₁_conc_zero ψ hψ q]
    have hS_pos : 0 < S.potential h := by
      obtain ⟨φ, hφ, q₁, hq₁⟩ :=
        Maximizer.exists_concentration_of_not_noConcentration hDM hh hQ S hconc
      have hq₁_real : h ≤ ((S.sub φ hφ).concentration q₁).toReal := by
        have h1 := ENNReal.toReal_mono (Maximizer.concentration_lt_top hE (S.sub φ hφ) q₁).ne hq₁
        rwa [ENNReal.toReal_ofReal hh.le] at h1
      have hfl : 2 ≤ Nat.floor (2 * ((S.sub φ hφ).concentration q₁).toReal / h) := by
        apply Nat.le_floor; push_cast; rw [le_div_iff₀ hh]; linarith
      have hle : ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q₁).toReal / h) - 1 : ℕ) : ℕ∞) ≤
          S.potential h := by
        have h1 : ∑ q ∈ ({q₁} : Finset _),
            ((2 * Nat.floor (2 * ((S.sub φ hφ).concentration q).toReal / h) - 1 : ℕ) : ℕ∞) ≤
            S.potential h :=
          le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le {q₁} le_rfl))
        simpa using h1
      exact lt_of_lt_of_le
        (by exact_mod_cast (by omega : 0 < 2 * Nat.floor (2 * ((S.sub φ hφ).concentration q₁).toReal / h) - 1))
        hle
    rwa [hS₁_zero]
  -- Step 3: Extract a maximizer `(φ, Q, q₀)` for `S₁`, then stabilize `concentration q₀` on `S₀`.
  obtain ⟨φ, hφ, Q, q₀, hq₀, _hpot_lt, hQ_eq, hQ_ge, hmax⟩ :=
    Maximizer.exists_maximizer hDM hE hh hQ S₁ hconc₁
  obtain ⟨φ_s, hφ_s, hstab_q₀⟩ :=
    PatchLoc.exists_concentration_stable_subseq hE (S₁.sub φ hφ) q₀
  let S₀ : Bubbling.Marked D a := (S₁.sub φ hφ).sub φ_s hφ_s
  have hrig₀ : S₀.Rigid := hrig₁
  have hfl_s : ∀ q ∈ Q,
      Nat.floor (2 * (S₀.concentration q).toReal / h) =
        Nat.floor (2 * ((S₁.sub φ hφ).concentration q).toReal / h) :=
    (hmax φ_s hφ_s).2
  have hQ_eq₀ : S₁.potential h =
      ∑ q ∈ Q, ((2 * Nat.floor (2 * (S₀.concentration q).toReal / h) - 1 : ℕ) : ℕ∞) := by
    rw [hQ_eq]
    exact Finset.sum_congr rfl fun q hq => by rw [hfl_s q hq]
  have hQ_ge₀ : ∀ q ∈ Q, ENNReal.ofReal h ≤ S₀.concentration q := fun q hq =>
    (hQ_ge q hq).trans (Maximizer.concentration_mono_sub (S₁.sub φ hφ) φ_s hφ_s q)
  have hmax₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      (∀ q ∉ Q, (S₀.sub ψ hψ).concentration q = 0) ∧
      (∀ q ∈ Q,
        Nat.floor (2 * ((S₀.sub ψ hψ).concentration q).toReal / h) =
          Nat.floor (2 * (S₀.concentration q).toReal / h)) := fun ψ hψ =>
    ⟨(hmax (φ_s ∘ ψ) (hφ_s.comp hψ)).1,
      fun q hq => ((hmax (φ_s ∘ ψ) (hφ_s.comp hψ)).2 q hq).trans (hfl_s q hq).symm⟩
  have hq₀_S₀ : ENNReal.ofReal h ≤ S₀.concentration q₀ := hQ_ge₀ q₀ hq₀
  have hq₀_lt_top : S₀.concentration q₀ ≠ ⊤ := (Maximizer.concentration_lt_top hE S₀ q₀).ne
  have hq₀_pos : 0 < S₀.concentration q₀ := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hh) hq₀_S₀
  -- Step 4: Lift `S₀` to a rigid `CurvePatch P` around `y0` over `q₀`.
  obtain ⟨P, hP, hP_top, b0, y0, φ_p, hφ_p, b, _, hy0_fib, hy0_tot, hstab0, hb, hstab_b, ⟨e⟩⟩ :=
    PatchLoc.exists_rigid_patch_lift hDM S₀ hrig₀ hq₀_pos
  -- Step 5: Split into smooth point, smoothing node, and persistent node regimes.
  have hbubble :
      ∃ (S' : Bubbling.Marked D a)
        (π : DM.PointedClasses g (n + S'.ℓ) → DM.PointedClasses g (n + S₀.ℓ))
        (φ_sub : ℕ → ℕ) (_ : StrictMono φ_sub),
        ∃ (hidx : S'.idx = S₀.idx ∘ φ_sub),
        (letI := D.curves.points g (n + S'.ℓ); letI := D.curves.points g (n + S₀.ℓ);
          Continuous π) ∧
        (∀ k (x : (a (S'.idx k)).domain.curve.C),
          π (intoUniversal (S'.L k).curve x) =
            intoUniversal (S₀.L (φ_sub k)).curve
              (congrArg (fun i => (a i).domain.curve.C) (congrFun hidx k) ▸ x)) ∧
        (∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (p : DM.PointedClasses g (n + S'.ℓ)),
          π p = q₀ →
          (S'.sub ψ hψ).concentration p ≤
            ENNReal.ofReal ((S₀.concentration q₀).toReal / 2 + h / 8)) := by
    by_cases hy0_sm : y0 ∈ NodalSmooth P
    · exact BubbleSingle.exists_bubble_smooth hDM hReord hh S₀ hq₀_S₀ hq₀_lt_top hstab_q₀
        P hP hP_top hφ_p hy0_fib hy0_tot hstab0 hb hstab_b e hy0_sm
    · have hsr : stableRange g (n + S₀.ℓ) := stableRange_of_isStable S₀.C.val S₀.C.property
      obtain ⟨md, A, B, R₀_init, hR₀_init, hy0_A, hA0, hAB, hA_hol, hAs_hol, hB_hol, hBs_hol,
        hAid, hAball, _⟩ := BubbleCore.node_chart_setup hsr P hP y0 hy0_sm
      by_cases hfreq_nz : ∃ᶠ k in atTop, (B (b k)).1 ≠ 0
      · exact BubbleSingle.exists_bubble_smoothing_node hDM hReord hh S₀ hq₀_S₀ hq₀_lt_top
          hstab_q₀ P hP hP_top hφ_p hy0_fib hy0_tot hstab0 hb hstab_b e
          A B hR₀_init hy0_A hA0 hAB hA_hol hAs_hol hB_hol hBs_hol hAid hAball hfreq_nz
      · have hev_zero : ∀ᶠ k in atTop, (B (b k)).1 = 0 := by
          simpa only [Filter.not_frequently, not_not] using hfreq_nz
        exact BubbleNode.exists_bubble_persistent_node hDM hReord hh S₀ hq₀_S₀ hq₀_lt_top
          hstab_q₀ P hP hP_top hφ_p hy0_fib hy0_tot hstab0 hb hstab_b e
          A B hR₀_init hy0_A hA0 hAB hA_hol hAs_hol hB_hol hBs_hol hAid hAball hev_zero
  obtain ⟨S', π, φ_sub, hφ_sub, hidx, hπ_cont, hπ_eq, hdrop_q₀⟩ := hbubble
  -- Step 6: Conclude `S'.potential h < S₁.potential h ≤ S.potential h`.
  have hS'_lt_S₁ : S'.potential h < S₁.potential h := by
    refine PotentialDrop.potential_lt_of_bubble_data (S := S₁) (S₀ := S₀) (S' := S') hh hQ
      (fun S_x p => Maximizer.concentration_lt_top hE S_x p)
      Q q₀ hq₀ hQ_eq₀ hQ_ge₀ hmax₀ π ?_
    intro ψ hψ
    refine ⟨φ_sub ∘ ψ, hφ_sub.comp hψ, fun Q' hQ'_ge => ?_⟩
    let ψ₀ : ℕ → ℕ := φ_sub ∘ ψ
    have hψ₀ : StrictMono ψ₀ := hφ_sub.comp hψ
    have hπ_eq_cast : ∀ k (x : (a (S'.idx k)).domain.curve.C),
        π (intoUniversal (S'.L k).curve x) =
          intoUniversal (S₀.L (φ_sub k)).curve
            (cast (congrArg (fun m => (a m).domain.curve.C) (congrFun hidx k)) x) := fun k x => by
      simpa only [eqRec_eq_cast] using hπ_eq k x
    have hfib_le : ∀ (q : DM.PointedClasses g (n + S₀.ℓ))
        (F : Finset (DM.PointedClasses g (n + S'.ℓ))),
        (∀ p ∈ F, π p = q) →
        ∑ p ∈ F, ((S'.sub ψ hψ).concentration p).toReal ≤
          ((S₀.sub ψ₀ hψ₀).concentration q).toReal := by
      intro q F hF
      have hsum_enn : ∑ p ∈ F, (S'.sub ψ hψ).concentration p ≤
          (S₀.sub ψ₀ hψ₀).concentration q :=
        Forget.forget_fiber_concentration_le φ_sub hφ_sub (fun k => congrFun hidx k)
          π hπ_cont hπ_eq_cast ψ hψ q F hF
      have hfin_lhs : ∀ p ∈ F, (S'.sub ψ hψ).concentration p ≠ ⊤ := fun p _ =>
        (Maximizer.concentration_lt_top hE (S'.sub ψ hψ) p).ne
      have hfin_rhs : (S₀.sub ψ₀ hψ₀).concentration q ≠ ⊤ :=
        (Maximizer.concentration_lt_top hE (S₀.sub ψ₀ hψ₀) q).ne
      rw [← ENNReal.toReal_sum hfin_lhs]
      exact ENNReal.toReal_mono hfin_rhs hsum_enn
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      by_contra hnot
      have hzero : (S₀.sub ψ₀ hψ₀).concentration (π p) = 0 := (hmax₀ ψ₀ hψ₀).1 (π p) hnot
      have hle : (S'.sub ψ hψ).concentration p ≤ (S₀.sub ψ₀ hψ₀).concentration (π p) := by
        simpa using Forget.forget_fiber_concentration_le φ_sub hφ_sub (fun k => congrFun hidx k)
          π hπ_cont hπ_eq_cast ψ hψ (π p) {p} (by simp)
      rw [hzero] at hle
      exact not_lt.mpr ((hQ'_ge p hp).trans hle) (ENNReal.ofReal_pos.mpr hh)
    · intro q _ _
      exact hfib_le q (Q'.filter (fun p => π p = q)) (fun p hp => (Finset.mem_filter.mp hp).2)
    · set F₀ : Finset (DM.PointedClasses g (n + S'.ℓ)) := Q'.filter (fun p => π p = q₀)
      by_cases hcard : 2 ≤ F₀.card
      · exact Or.inl ⟨hcard, hfib_le q₀ F₀ (fun p hp => (Finset.mem_filter.mp hp).2)⟩
      · right
        have hle1 : F₀.card ≤ 1 := by omega
        have hm₀_ge : h ≤ (S₀.concentration q₀).toReal := by
          have h1 := ENNReal.toReal_mono hq₀_lt_top hq₀_S₀
          rwa [ENNReal.toReal_ofReal hh.le] at h1
        rw [hstab_q₀ ψ₀ hψ₀]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
          linarith
        · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp h1
          have hp_mem : p ∈ F₀ := by rw [hp_set]; exact Finset.mem_singleton_self p
          have hp_π : π p = q₀ := (Finset.mem_filter.mp hp_mem).2
          rw [hp_set, Finset.sum_singleton]
          exact MinRadius.toReal_le_sub_half_of_le_half_add_eighth hh hm₀_ge
            (hQ β g n a (S'.sub ψ hψ) p) (hdrop_q₀ ψ hψ p hp_π)
  exact ⟨S', lt_of_lt_of_le hS'_lt_S₁ hpot₁⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Basic
end
