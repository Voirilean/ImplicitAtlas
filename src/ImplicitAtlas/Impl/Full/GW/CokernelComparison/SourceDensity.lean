import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SourceBump

/-!
# Density of smooth node-matched directions in `SobolevDirection H k p`

For `AdmissibleExponents k p` (`1 ≤ k, 1 < p, 2 < k * p`), mollifies a `W^{k,p}` section on the
normalization `N` and corrects the finitely many node discrepancies using fixed smooth bumps,
obtaining smooth directions arbitrarily close in `directionNorm H k p`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Smooth node-matched directions are dense in `SobolevDirection H k p` for all admissible `(k, p)`. -/
theorem smooth_dense_direction (H : Cover a) (k : ℕ) {p : ℝ} (hadm : AdmissibleExponents k p)
    {v : Directions a} (hv : SobolevDirection H k p v) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Directions a, SmoothDirection a w ∧ directionNorm H k p (w - v) < ε := by
  classical
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := admissible_isSobolevExponent hadm
  have hS_fin : a.domain.curve.branchPoints.Finite := finite_branchPoints a.domain.curve
  let F : Finset a.domain.curve.C := a.domain.curve.nodes_finite.toFinset
  have hpair : ∀ q : F, ∃ z₁ z₂ : a.domain.curve.N,
      z₁ ≠ z₂ ∧ a.domain.curve.ν z₁ = q.1 ∧ a.domain.curve.ν z₂ = q.1 := fun q => by
    have hq : q.1 ∈ a.domain.curve.nodes := (Set.Finite.mem_toFinset _).1 q.2
    obtain ⟨z₁, z₂, hne, h1, h2⟩ := hq
    exact ⟨z₁, z₂, hne, h1, h2⟩
  choose z₁ z₂ hne hz₁ hz₂ using hpair
  choose Cpt1 hCpt1 hpt1 using fun q : F => pointwise_bound_of_norm H k hadm (z₁ q)
  choose Cpt2 hCpt2 hpt2 using fun q : F => pointwise_bound_of_norm H k hadm (z₂ q)
  choose bump Cbmp hCbmp hbmp_cd hbmp_sob hbmp_at hbmp_out hbmp_bd using
    fun q : F => node_bump_section H k hadm.2.1 hS_fin (z₁ := z₁ q)
  let M_tot : ℝ := 1 + ∑ q : F, Cbmp q * (Cpt1 q + Cpt2 q)
  have hM_pos : 0 < M_tot := by
    have : 0 ≤ ∑ q : F, Cbmp q * (Cpt1 q + Cpt2 q) :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hCbmp q).le (add_nonneg (hCpt1 q).le (hCpt2 q).le)
    dsimp only [M_tot]; linarith
  obtain ⟨s, hs_cd, hs_sob_diff, hs_bd⟩ := approx_sec_on_N H k hadm.2.1 hv (div_pos hε hM_pos)
  let diff_q : F → V := fun q => (show V from s (z₂ q)) - (show V from s (z₁ q))
  let s' : NormSec a := fun z => s z + ∑ q : F, bump q (diff_q q) z
  -- Check that `s'` is matched at all nodes.
  have hmatch : ∀ a₁ a₂ : a.domain.curve.N, a.domain.curve.ν a₁ = a.domain.curve.ν a₂ → s' a₁ = s' a₂ := by
    intro a₁ a₂ heq
    by_cases h12 : a₁ = a₂
    · rw [h12]
    · have hnode : a.domain.curve.ν a₁ ∈ a.domain.curve.nodes := ⟨a₁, a₂, h12, rfl, heq.symm⟩
      let q : F := ⟨a.domain.curve.ν a₁, (Set.Finite.mem_toFinset _).2 hnode⟩
      have hsum_z1 : ∑ r : F, bump r (diff_q r) (z₁ q) = diff_q q := by
        rw [Finset.sum_eq_single q]
        · exact hbmp_at q (diff_q q)
        · intro r _ hrq
          refine hbmp_out r (diff_q r) (z₁ q) ⟨z₂ q, hne q, (hz₁ q).trans (hz₂ q).symm⟩ fun heq' => hrq ?_
          exact Subtype.ext ((hz₁ r).symm.trans ((congrArg a.domain.curve.ν heq').symm.trans (hz₁ q)))
        · intro h; exact (h (Finset.mem_univ q)).elim
      have hsum_z2 : ∑ r : F, bump r (diff_q r) (z₂ q) = 0 :=
        Finset.sum_eq_zero fun r _ => hbmp_out r (diff_q r) (z₂ q)
          ⟨z₁ q, Ne.symm (hne q), (hz₂ q).trans (hz₁ q).symm⟩ fun heq' => by
            by_cases hrq : r = q
            · subst hrq; exact (hne q).symm heq'
            · exact hrq (Subtype.ext ((hz₁ r).symm.trans ((congrArg a.domain.curve.ν heq').symm.trans (hz₂ q))))
      have hsz12 : (show V from s' (z₁ q)) = (show V from s' (z₂ q)) := by
        change (show V from s (z₁ q)) + (show V from ∑ r : F, bump r (diff_q r) (z₁ q)) =
          (show V from s (z₂ q)) + (show V from ∑ r : F, bump r (diff_q r) (z₂ q))
        rw [hsum_z1, hsum_z2, add_zero]
        dsimp only [diff_q]
        rw [add_comm, sub_add_cancel]
      have hν12 : a.domain.curve.ν (z₁ q) = a.domain.curve.ν (z₂ q) := (hz₁ q).trans (hz₂ q).symm
      rcases a.domain.curve.fibre_le_two (z₁ q) (z₂ q) a₁ hν12 (hz₁ q) with h | h | h
      · exact absurd h (hne q)
      · rcases a.domain.curve.fibre_le_two (z₁ q) (z₂ q) a₂ hν12 ((hz₁ q).trans heq) with h' | h' | h'
        · exact absurd h' (hne q)
        · exact absurd (h.symm.trans h') h12
        · change (show V from s' a₁) = (show V from s' a₂); rw [← h, ← h']; exact hsz12
      · rcases a.domain.curve.fibre_le_two (z₁ q) (z₂ q) a₂ hν12 ((hz₁ q).trans heq) with h' | h' | h'
        · exact absurd h' (hne q)
        · change (show V from s' a₁) = (show V from s' a₂); rw [← h, ← h']; exact hsz12.symm
        · exact absurd (h.symm.trans h') h12
  let w : Directions a := fun c => s' (Classical.choose (a.domain.curve.ν_surjective c))
  have hw_eq : ∀ z : a.domain.curve.N, w (a.domain.curve.ν z) = s' z := fun z =>
    hmatch _ z (Classical.choose_spec (a.domain.curve.ν_surjective (a.domain.curve.ν z)))
  have hw_sm : SmoothDirection a w := ⟨H, fun i j => by
    have heq : H.source w i j = fun y => H.components s i j y + ∑ q : F, H.components (bump q (diff_q q)) i j y :=
      funext fun y => by
        simp only [Cover.source, Cover.components, hw_eq, s', map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    rw [heq]; exact (hs_cd i j).add (ContDiffOn.sum fun q _ => hbmp_cd q (diff_q q) i j)⟩
  refine ⟨w, hw_sm, ?_⟩
  -- Bound `‖diff_q q‖` via pointwise evaluation on `t := s - v ∘ ν`.
  let t : NormSec a := fun z => s z - v (a.domain.curve.ν z)
  have ht_sob : ∀ i j, IsChartSobolev (H.core i) k p' (H.components t i j) ∧ ContinuousOn (H.components t i j) (H.core i) := fun i j => by
    refine ⟨hs_sob_diff i j, ?_⟩
    have heq : H.components t i j = fun y => H.components s i j y - H.source v i j y :=
      funext fun y => by simp only [Cover.source, Cover.components, t, map_sub, Pi.sub_apply]
    rw [heq]; exact (hs_cd i j).continuousOn.sub (hv i j).2
  have hdiff_le : ∀ q : F, ‖diff_q q‖ ≤ (Cpt1 q + Cpt2 q) * H.norm k p (H.components t) := fun q => by
    have hv_eq : (show V from v (a.domain.curve.ν (z₂ q))) = (show V from v (a.domain.curve.ν (z₁ q))) := by
      rw [hz₁ q, hz₂ q]
    have hsub : diff_q q = (show V from t (z₂ q)) - (show V from t (z₁ q)) := by
      change (show V from s (z₂ q)) - (show V from s (z₁ q)) =
        ((show V from s (z₂ q)) - (show V from v (a.domain.curve.ν (z₂ q)))) -
        ((show V from s (z₁ q)) - (show V from v (a.domain.curve.ν (z₁ q))))
      rw [hv_eq]; abel
    rw [hsub]
    calc ‖(show V from t (z₂ q)) - (show V from t (z₁ q))‖
        ≤ ‖(show V from t (z₂ q))‖ + ‖(show V from t (z₁ q))‖ := norm_sub_le _ _
      _ ≤ Cpt2 q * H.norm k p (H.components t) + Cpt1 q * H.norm k p (H.components t) :=
          add_le_add (hpt2 q t ht_sob) (hpt1 q t ht_sob)
      _ = (Cpt1 q + Cpt2 q) * H.norm k p (H.components t) := by ring
  have hsum_bump : ∀ u : Finset F,
      (∀ i j, IsChartSobolev (H.core i) k p' (H.components (fun z => ∑ q ∈ u, bump q (diff_q q) z) i j)) ∧
      H.norm k p (H.components (fun z => ∑ q ∈ u, bump q (diff_q q) z)) ≤
        ∑ q ∈ u, H.norm k p (H.components (bump q (diff_q q))) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨fun i j => by
          have h0 : H.components (fun _ => (0 : V)) i j = fun _ => 0 := funext (components_zero H i j)
          simp only [Finset.sum_empty]
          rw [show H.components (fun z => (0 : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))) i j =
            fun _ => 0 from h0]
          exact ⟨_, zeroJet _ _ _⟩,
        le_of_eq (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          have h0 : H.components (fun _ => (0 : V)) i j = fun _ => 0 := funext (components_zero H i j)
          simp only [Finset.sum_empty]
          rw [show H.components (fun z => (0 : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))) i j =
            fun _ => 0 from h0]
          exact norm_zero_chart (H.isOpen i) k hp)⟩
    | @insert q₀ u hq₀ ih =>
      have hsp : ∀ i j, H.components (fun z => ∑ q ∈ insert q₀ u, bump q (diff_q q) z) i j =
          fun y => H.components (bump q₀ (diff_q q₀)) i j y + H.components (fun z => ∑ q ∈ u, bump q (diff_q q) z) i j y :=
        fun i j => funext fun y => by simp only [Cover.components, Finset.sum_insert hq₀, map_add, Pi.add_apply]
      refine ⟨fun i j => by
          rw [hsp i j]
          obtain ⟨G₁, hG₁⟩ := hbmp_sob q₀ (diff_q q₀) i j; obtain ⟨G₂, hG₂⟩ := ih.1 i j
          exact ⟨_, addJet (H.core i) (H.isOpen i) k p' hp _ _ G₁ G₂ hG₁ hG₂⟩, ?_⟩
      rw [Finset.sum_insert hq₀]
      have hle : H.norm k p (H.components (fun z => ∑ q ∈ insert q₀ u, bump q (diff_q q) z)) ≤
          H.norm k p (H.components (bump q₀ (diff_q q₀))) +
          H.norm k p (H.components (fun z => ∑ q ∈ u, bump q (diff_q q) z)) := by
        unfold Cover.norm; simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [hsp i j]
        exact chartNorm_add_le (H.core i) (H.isOpen i) k p' hp _ _ (hbmp_sob q₀ (diff_q q₀) i j) (ih.1 i j)
      exact hle.trans (add_le_add_left ih.2 _)
  have hdiff_split : ∀ i j, H.source (w - v) i j = fun y =>
      H.components t i j y + H.components (fun z => ∑ q : F, bump q (diff_q q) z) i j y := fun i j =>
    funext fun y => by
      simp only [Cover.source, Cover.components, Pi.sub_apply, hw_eq, s', t]
      have h1 : (s ((H.coord i).symm y) + ∑ q : F, bump q (diff_q q) ((H.coord i).symm y)) -
          v (a.domain.curve.ν ((H.coord i).symm y)) =
          (s ((H.coord i).symm y) - v (a.domain.curve.ν ((H.coord i).symm y))) +
          ∑ q : F, bump q (diff_q q) ((H.coord i).symm y) := by abel
      rw [h1, map_add, map_add, Pi.add_apply]
  have htot : directionNorm H k p (w - v) ≤ M_tot * H.norm k p (H.components t) := by
    have h1 : directionNorm H k p (w - v) ≤
        H.norm k p (H.components t) + H.norm k p (H.components (fun z => ∑ q : F, bump q (diff_q q) z)) := by
      unfold directionNorm Cover.norm; simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [hdiff_split i j]
      exact chartNorm_add_le (H.core i) (H.isOpen i) k p' hp _ _ (ht_sob i j).1 ((hsum_bump Finset.univ).1 i j)
    have h2 : H.norm k p (H.components (fun z => ∑ q : F, bump q (diff_q q) z)) ≤
        (∑ q : F, Cbmp q * (Cpt1 q + Cpt2 q)) * H.norm k p (H.components t) := by
      refine (hsum_bump Finset.univ).2.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q _ => (hbmp_bd q (diff_q q)).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdiff_le q) (hCbmp q).le
    dsimp only [M_tot]; linarith
  calc directionNorm H k p (w - v) ≤ M_tot * H.norm k p (H.components t) := htot
    _ < M_tot * (ε / M_tot) := mul_lt_mul_of_pos_left hs_bd hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end

