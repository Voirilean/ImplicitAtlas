import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Closeness
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.PathHomotopy

/-!
# Local constant-weight Floer transport and square commutation inside a geometric trivialization

Given an open set `V` in `FloerOperatorTopology` carrying a `FloerGeometricTrivialization` centred
at `a_stage.includeData`, we construct:
1. `TrivOpData`: a continuous family of pulled-back Fredholm linearized operators on `V`.
2. `VertexInTriv`: canonical comparison isomorphisms `(entry, exit, conj)` at any modelled datum
   `m` with `m.stage.includeData ∈ V`, depending only on the vertex `(m, V, g, td)`.
3. `localEdgeTransport` and `localEdgeTransport_realizes`: for any continuous stage path
   `γ : unitInterval → FloerStage T p q k δ R` contained in `V`, a constant-weight
   `FloerTransport m m'` realizing `γ` exactly and using the vertex comparison data at its endpoints.
4. `localSquare_comm`: for any continuous square `S : unitInterval × unitInterval → FloerStage`
   inside `V`, the four edge transports satisfy
   `(tBot.orientation h).trans (tRight.orientation h) = (tLeft.orientation h).trans (tTop.orientation h)`.
5. `localConstEdge_orientation`: when `γ` has constant `(path, map)` equal to `m.stage` and uses
   the same `VertexInTriv` at both ends, `t.orientation h = LinearEquiv.refl ℤ m.orientation`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy

open Filter Topology MeasureTheory Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff

/-! ### 1. Basic helpers -/

theorem includeData_eq_of_path_map {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} (s₁ : FloerStage T p q k δ R₁) (s₂ : FloerStage T p q k δ R₂)
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) :
    s₁.includeData = s₂.includeData := by
  apply Subtype.ext
  cases s₁; cases s₂; dsimp only at hp hm; subst hp; subst hm; rfl

private theorem triv_src_rel_congr {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ : FloerParameterFiber T p q k δ} {V : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x₀ V)
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T p q k δ R₂}
    (hs₁ : s₁.includeData ∈ V) (hs₂ : s₂.includeData ∈ V)
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map)
    {w : g.W} {ξ : PlaneCoord → T.E}
    (hrel : (g.toTrivialization.srcModel ⟨s₁.includeData, hs₁⟩).rel
      (g.toTrivialization.srcIso ⟨s₁.includeData, hs₁⟩ w) ξ) :
    (g.toTrivialization.srcModel ⟨s₂.includeData, hs₂⟩).rel
      (g.toTrivialization.srcIso ⟨s₂.includeData, hs₂⟩ w) ξ := by
  cases s₁; cases s₂; dsimp only at hp hm; subst hp; subst hm; exact hrel

private theorem triv_tgt_rel_congr {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ : FloerParameterFiber T p q k δ} {V : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x₀ V)
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T p q k δ R₂}
    (hs₁ : s₁.includeData ∈ V) (hs₂ : s₂.includeData ∈ V)
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map)
    {w : g.Y} {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hrel : (g.toTrivialization.tgtModel ⟨s₁.includeData, hs₁⟩).rel
      (g.toTrivialization.tgtIso ⟨s₁.includeData, hs₁⟩ w) η) :
    (g.toTrivialization.tgtModel ⟨s₂.includeData, hs₂⟩).rel
      (g.toTrivialization.tgtIso ⟨s₂.includeData, hs₂⟩ w) η := by
  cases s₁; cases s₂; dsimp only at hp hm; subst hp; subst hm; exact hrel

private def metric_t2Space (α : Type*) [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
      mem_ball_self (half_pos hpos), mem_ball_self (half_pos hpos), ?_⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 := dist_triangle x z y
    rw [mem_ball, dist_comm] at hzx
    rw [mem_ball] at hzy
    linarith⟩

private def real_locallyCompactSpace : LocallyCompactSpace ℝ :=
  LocallyCompactSpace.of_hasBasis (fun x => Metric.nhds_basis_closedBall (x := x))
    (fun x r _ => by rw [Real.closedBall_eq_Icc]; exact isCompact_Icc)

private theorem continuousAt_clm_comp {α : Type*} [TopologicalSpace α]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : α → (F →L[ℝ] G)} {g : α → (E →L[ℝ] F)} {a : α}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => (f x).comp (g x)) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := max (‖f a‖ + 1) (‖g a‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hf' : ∀ᶠ x in 𝓝 a, ‖f x - f a‖ < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hf δ hδ] with x hx
    rwa [dist_eq_norm] at hx
  have hg' : ∀ᶠ x in 𝓝 a, ‖g x - g a‖ < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hg δ hδ] with x hx
    rwa [dist_eq_norm] at hx
  filter_upwards [hf', hg'] with x hfx hgx
  rw [dist_eq_norm]
  have hsplit : (f x).comp (g x) - (f a).comp (g a) =
      (f x - f a).comp (g x) + (f a).comp (g x - g a) := by
    ext v; simp [map_sub]
  rw [hsplit]
  have hgx_le : ‖g x‖ ≤ M := by
    have h1 : ‖g x‖ ≤ ‖g a‖ + ‖g x - g a‖ := norm_le_insert' (g x) (g a)
    have h2 : δ ≤ 1 := min_le_left _ _
    exact le_trans (by linarith) (le_max_right _ _)
  have hfa_le : ‖f a‖ ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hδ_le : δ ≤ ε / (2 * M) := min_le_right _ _
  have h1 : ‖(f x - f a).comp (g x)‖ ≤ ‖f x - f a‖ * ‖g x‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h2 : ‖(f a).comp (g x - g a)‖ ≤ ‖f a‖ * ‖g x - g a‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h3 : ‖f x - f a‖ * ‖g x‖ < δ * M := by
    calc ‖f x - f a‖ * ‖g x‖ ≤ ‖f x - f a‖ * M :=
          mul_le_mul_of_nonneg_left hgx_le (norm_nonneg _)
      _ < δ * M := mul_lt_mul_of_pos_right hfx hM
  have h4 : ‖f a‖ * ‖g x - g a‖ < M * δ := by
    calc ‖f a‖ * ‖g x - g a‖ ≤ M * ‖g x - g a‖ :=
          mul_le_mul_of_nonneg_right hfa_le (norm_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_left hgx hM
  have h5 : δ * M ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hδ_le hM.le
    have hEq : ε / (2 * M) * M = ε / 2 := by field_simp; ring
    linarith
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

private theorem continuousAt_ring_inverse_clm {α : Type*} [TopologicalSpace α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : α → (E →L[ℝ] E)} {a : α} (hB : ContinuousAt B a) (hu : IsUnit (B a)) :
    ContinuousAt (fun z => Ring.inverse (B z)) a := by
  obtain ⟨u, hu'⟩ := hu
  have hcd : ContDiffAt ℝ ∞ Ring.inverse (B a) := by
    rw [← hu']
    exact contDiffAt_ring_inverse ℝ u
  exact hcd.continuousAt.comp hB

/-! ### 2. Joint continuity of evaluation and `J` along a continuous stage path -/

private theorem continuous_stage_eval {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) :
    Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ z.1).map z.2) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := ((γ 0).path.J 0).finite
  haveI : LocallyCompactSpace ℝ := real_locallyCompactSpace
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, y₀⟩
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro N hN hm₀
  set m₀ : T.M := floerPoint (γ τ₀).map y₀
  set c := extChartAt T.I m₀
  have hm₀_src : m₀ ∈ c.source := mem_extChartAt_source m₀
  set w₀ : T.E := c m₀
  have hw₀_tgt : w₀ ∈ c.target := c.map_source hm₀_src
  have hN'_open : IsOpen (c.target ∩ c.symm ⁻¹' N) :=
    (continuousOn_extChartAt_symm (I := T.I) m₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := T.I) m₀) hN
  have hw₀_mem : w₀ ∈ c.target ∩ c.symm ⁻¹' N := by
    refine ⟨hw₀_tgt, ?_⟩
    change c.symm (c m₀) ∈ N
    rwa [c.left_inv hm₀_src]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hN'_open w₀ hw₀_mem
  set K : Set T.M := c.symm '' closedBall w₀ (r / 2)
  have hK_sub_tgt : closedBall w₀ (r / 2) ⊆ c.target := fun w hw =>
    (hball (closedBall_subset_ball (half_lt_self hr) hw)).1
  have hK_sub_N : K ⊆ N := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hball (closedBall_subset_ball (half_lt_self hr) hw)).2
  have hK_compact : IsCompact K :=
    (isCompact_closedBall w₀ (r / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := T.I) m₀).mono hK_sub_tgt)
  have hK_closed : IsClosed K := hK_compact.isClosed
  set W : Set (T.M × T.M) := (N ×ˢ N) ∪ (Kᶜ ×ˢ univ)
  have hW_open : IsOpen W := (hN.prod hN).union (hK_closed.isOpen_compl.prod isOpen_univ)
  have hW_diag : ∀ m : T.M, (m, m) ∈ W := fun m => by
    by_cases hm : m ∈ K
    · exact Or.inl ⟨hK_sub_N hm, hK_sub_N hm⟩
    · exact Or.inr ⟨hm, mem_univ _⟩
  have hunif := Open.unif (γ τ₀) W hW_open hW_diag
  have hγ_view : @Continuous unitInterval (FloerPair T p q) inferInstance
      (tau T p q k δ) (fun τ => (γ τ).view) := by
    letI := FloerStage.standard T p q k δ R
    letI := tau T p q k δ
    exact continuous_induced_dom.comp hγ
  have hτ_ev : ∀ᶠ τ in 𝓝 τ₀, ∀ y : PlaneCoord,
      (floerPoint (γ τ₀).map y, floerPoint (γ τ).map y) ∈ W := by
    have h1 := (@Continuous.tendsto _ _ _ (tau T p q k δ) _ hγ_view τ₀).eventually hunif
    filter_upwards [h1] with τ hτ y
    exact hτ true y
  set A : Set T.M := c.source ∩ c ⁻¹' ball w₀ (r / 2)
  have hA_open : IsOpen A :=
    (continuousOn_extChartAt (I := T.I) m₀).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := T.I) m₀) isOpen_ball
  have hA_sub_K : A ⊆ K := fun m hm =>
    ⟨c m, ball_subset_closedBall hm.2, c.left_inv hm.1⟩
  have hy_cont : Continuous (fun y : PlaneCoord => floerPoint (γ τ₀).map y) :=
    Tube.outward_cont (γ τ₀).map true
  have hy_ev : ∀ᶠ y in 𝓝 y₀, floerPoint (γ τ₀).map y ∈ K := by
    have hmemA : m₀ ∈ A := ⟨hm₀_src, mem_ball_self (half_pos hr)⟩
    filter_upwards [(hy_cont.tendsto y₀).eventually (hA_open.mem_nhds hmemA)] with y hy
    exact hA_sub_K hy
  rw [nhds_prod_eq]
  filter_upwards [hτ_ev.prod_mk hy_ev] with ⟨τ, y⟩ ⟨hτ, hyK⟩
  rcases hτ y with ⟨_, hmemN⟩ | ⟨hnotK, _⟩
  · exact hmemN
  · exact absurd hyK hnotK

attribute [local irreducible] cJ

private theorem continuousOn_stage_cJ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (b : T.M) :
    ContinuousOn (fun r : unitInterval × ℝ × T.E => cJ (γ r.1).path b r.2.1 r.2.2)
      (univ ×ˢ (univ ×ˢ (extChartAt T.I b).target)) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := ((γ 0).path.J 0).finite
  haveI : T2Space T.E := metric_t2Space T.E
  haveI : LocallyCompactSpace ℝ := real_locallyCompactSpace
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  set c := extChartAt T.I b
  have hγ_view : @Continuous unitInterval (FloerPair T p q) inferInstance
      (tau T p q k δ) (fun τ => (γ τ).view) := by
    letI := FloerStage.standard T p q k δ R
    letI := tau T p q k δ
    exact continuous_induced_dom.comp hγ
  intro ⟨τ₀, s₀, w₀⟩ hr₀
  have hw₀ : w₀ ∈ c.target := hr₀.2.2
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨rt, hrt, htb⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := T.I) b) w₀ hw₀
  have hcJ0 : ContinuousAt (fun p : ℝ × T.E => cJ (γ τ₀).path b p.1 p.2) (s₀, w₀) :=
    (cJ_contOn (γ τ₀) b).continuousAt
      ((isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) b)).mem_nhds ⟨mem_univ _, hw₀⟩)
  obtain ⟨d, hd0, hdd⟩ := Metric.continuousAt_iff.1 hcJ0 (ε / 2) (half_pos hε)
  set r' : ℝ := min (d / 2) (rt / 2)
  have hr'0 : 0 < r' := lt_min (half_pos hd0) (half_pos hrt)
  have hr'd : r' < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hd0)
  have hr't : r' < rt := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrt)
  set bE := Module.finBasis ℝ T.E
  obtain ⟨C, hC, hop⟩ := bE.exists_opNorm_le (F := T.E)
  set η : ℝ := ε / (4 * C)
  have hη0 : 0 < η := by positivity
  set Kj : Set (ℝ × T.E) := Icc (s₀ - r') (s₀ + r') ×ˢ closedBall w₀ r'
  have hKjc : IsCompact Kj := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKjt : ∀ z ∈ Kj, z.2 ∈ c.target := fun z hz => htb (closedBall_subset_ball hr't hz.2)
  have hj_ev : ∀ i, ∀ᶠ τ in 𝓝 τ₀, ∀ z ∈ Kj,
      ‖cJ (γ τ).path b z.1 z.2 (bE i) - cJ (γ τ₀).path b z.1 z.2 (bE i)‖ < η := by
    intro i
    have hbas : FloerBasic k δ (fun _ => Set.univ) 0
        {z : FloerPair T p q | ∀ y ∈ Kj,
          ‖iteratedFDeriv ℝ 0 (z.1.jCoord b (bE i)) y -
            iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y‖ < η} :=
      FloerBasic.j (γ τ₀).path b (bE i) 0 Kj hKjc hKjt η hη0
    have hmem : (γ τ₀).view ∈ {z : FloerPair T p q | ∀ y ∈ Kj,
        ‖iteratedFDeriv ℝ 0 (z.1.jCoord b (bE i)) y -
          iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y‖ < η} := by
      intro y _
      show ‖iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y -
        iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) y‖ < η
      rw [sub_self, norm_zero]
      exact hη0
    have hnb := (@Continuous.tendsto _ _ _ (tau T p q k δ) _ hγ_view τ₀).eventually
      (basic_mem_nb hbas hmem)
    filter_upwards [hnb] with τ hτ z hz
    have h0 := hτ z hz
    have hle := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 0 ((γ τ).path.jCoord b (bE i)) z -
        iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord b (bE i)) z) Fin.elim0
    simp only [Fintype.prod_empty, mul_one] at hle
    have hlt := hle.trans_lt h0
    rw [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply,
      iteratedFDeriv_zero_apply] at hlt
    change ‖(γ τ).path.jCoord b (bE i) (z.1, z.2) -
      (γ τ₀).path.jCoord b (bE i) (z.1, z.2)‖ < η at hlt
    rwa [jCoord_cJ, jCoord_cJ] at hlt
  have hj_all : ∀ᶠ τ in 𝓝 τ₀, ∀ z ∈ Kj,
      ‖cJ (γ τ).path b z.1 z.2 - cJ (γ τ₀).path b z.1 z.2‖ ≤ C * η := by
    filter_upwards [Filter.eventually_all.2 hj_ev] with τ hτ z hz
    exact hop (u := cJ (γ τ).path b z.1 z.2 - cJ (γ τ₀).path b z.1 z.2) hη0.le fun i =>
      (hτ i z hz).le
  have hsw_ev : ∀ᶠ p : ℝ × T.E in 𝓝 (s₀, w₀), p ∈ Kj ∧ dist p (s₀, w₀) < d := by
    have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo (s₀ - r') (s₀ + r') :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have h2 : ∀ᶠ w in 𝓝 w₀, w ∈ ball w₀ r' := isOpen_ball.mem_nhds (mem_ball_self hr'0)
    rw [nhds_prod_eq]
    filter_upwards [h1.prod_mk h2] with ⟨s, w⟩ ⟨hs, hw⟩
    refine ⟨⟨⟨hs.1.le, hs.2.le⟩, ball_subset_closedBall hw⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ (lt_trans (mem_ball.1 hw) hr'd)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [nhds_prod_eq]
  filter_upwards [hj_all.prod_mk hsw_ev] with ⟨τ, s, w⟩ ⟨hτ, hmemKj, hdist⟩
  have h1 : dist (cJ (γ τ).path b s w) (cJ (γ τ₀).path b s w) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (hτ (s, w) hmemKj).trans ?_
    have hCne : C ≠ 0 := hC.ne'
    have hEq : C * η = ε / 4 := by
      dsimp only [η]
      field_simp
      ring
    linarith
  have h2 : dist (cJ (γ τ₀).path b s w) (cJ (γ τ₀).path b s₀ w₀) < ε / 2 := hdd hdist
  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)

/-! ### 3. Operator family and vertex comparison data inside a trivialization -/

/-- Chosen linearized operators over an open trivialization domain `V`, together with
operator-norm continuity of their pullbacks to `(g.W, g.Y)`. -/
structure TrivOpData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (a_stage : FloerStage T p q k δ R)
    (V : Set (FloerParameterFiber T p q k δ))
    (g : FloerGeometricTrivialization a_stage.includeData V) : Type 1 where
  D : ∀ x : V, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x
  models : ∀ x : V, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
    (g.toTrivialization.tgtModel x) (D x)
  fredholm : ∀ x : V, fredholmCondition (D x)
  pull_cont :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    Continuous (fun x : V => g.toTrivialization.pull D x)

def mkTrivOpData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (a_stage : FloerStage T p q k δ R)
    (V : Set (FloerParameterFiber T p q k δ))
    (hVopen : @IsOpen (FloerParameterFiber T p q k δ) (FloerOperatorTopology T p q k δ) V)
    (hx₀V : a_stage.includeData ∈ V)
    (g : FloerGeometricTrivialization a_stage.includeData V) :
    TrivOpData a_stage V g := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  have hEx : ∀ x : V, ∃ A : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x,
      IsFloerLinearizationOn (g.toTrivialization.srcModel x)
        (g.toTrivialization.tgtModel x) A ∧ fredholmCondition A := by
    intro x
    obtain ⟨_, _, A, hA, hFred⟩ :=
      FloerDerivative.onModels x.1.1 (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
    exact ⟨A, hA, hFred⟩
  let D := fun x => Classical.choose (hEx x)
  have hD : ∀ x : V, IsFloerLinearizationOn (g.toTrivialization.srcModel x)
      (g.toTrivialization.tgtModel x) (D x) := fun x => (Classical.choose_spec (hEx x)).1
  have hFred : ∀ x : V, fredholmCondition (D x) := fun x => (Classical.choose_spec (hEx x)).2
  exact
    { D := D
      models := hD
      fredholm := hFred
      pull_cont := Operator.proved T p q k δ a_stage.includeData V hVopen hx₀V g D hD }

def TrivOpData.pullLocus {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g) (x : V) : FamilyDet.Locus g.W g.Y :=
  ⟨g.toTrivialization.pull td.D x,
    fredholmCondition_conj (g.toTrivialization.srcIso x) (g.toTrivialization.tgtIso x)
      (td.D x) (td.fredholm x)⟩

theorem TrivOpData.continuous_pullLocus {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    Continuous td.pullLocus := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  exact td.pull_cont.subtype_mk _

/-- Comparison data embedding a modelled datum `m` into the fixed model spaces `(g.W, g.Y)` of
a geometric trivialization `g` at `m.stage.includeData ∈ V`. -/
structure VertexInTriv {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g)
    (m : FloerModelledDatum T p q k δ)
    (hmV : m.stage.includeData ∈ V) : Type 1 where
  entry : m.W ≃L[ℝ] g.W
  exit : m.Y ≃L[ℝ] g.Y
  conj : Conjugation m.op entry exit
  pull_eq : g.toTrivialization.pull td.D ⟨m.stage.includeData, hmV⟩ = conjugated m.op entry exit
  entry_rep : ∀ (w : m.W) (ξ : PlaneCoord → T.E), m.src.rel w ξ →
    (g.toTrivialization.srcModel ⟨m.stage.includeData, hmV⟩).rel
      (g.toTrivialization.srcIso ⟨m.stage.includeData, hmV⟩ (entry w)) ξ
  exit_rep : ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel w η →
    (g.toTrivialization.tgtModel ⟨m.stage.includeData, hmV⟩).rel
      (g.toTrivialization.tgtIso ⟨m.stage.includeData, hmV⟩ (exit w)) η

def mkVertexInTriv {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g)
    (m : FloerModelledDatum T p q k δ)
    (hmV : m.stage.includeData ∈ V) :
    VertexInTriv td m hmV := by
  let xm : V := ⟨m.stage.includeData, hmV⟩
  have hcomp := FloerDerivative.comparison m.stage.includeData.1 m.W m.Y
    (g.toTrivialization.Ws xm) (g.toTrivialization.Ys xm)
    m.src m.tgt (g.toTrivialization.srcModel xm) (g.toTrivialization.tgtModel xm)
    m.op (td.D xm) m.models (td.models xm)
  let e₀ : m.W ≃L[ℝ] g.toTrivialization.Ws xm := Classical.choose hcomp
  have hcomp1 := Classical.choose_spec hcomp
  let f₀ : m.Y ≃L[ℝ] g.toTrivialization.Ys xm := Classical.choose hcomp1
  have hcomp2 := Classical.choose_spec hcomp1
  have he₀ : ∀ w ξ, m.src.rel w ξ → (g.toTrivialization.srcModel xm).rel (e₀ w) ξ := hcomp2.1
  have hf₀ : ∀ w η, m.tgt.rel w η → (g.toTrivialization.tgtModel xm).rel (f₀ w) η := hcomp2.2.1
  have hc₀ : ∀ w, f₀ (m.op w) = td.D xm (e₀ w) := hcomp2.2.2
  let entry : m.W ≃L[ℝ] g.W := e₀.trans (g.toTrivialization.srcIso xm).symm
  let exit : m.Y ≃L[ℝ] g.Y := f₀.trans (g.toTrivialization.tgtIso xm).symm
  exact
    { entry := entry
      exit := exit
      conj := conjOfEquiv m.op entry exit m.fredholm
      pull_eq := by
        ext w
        change (g.toTrivialization.tgtIso xm).symm (td.D xm (g.toTrivialization.srcIso xm w)) =
          (g.toTrivialization.tgtIso xm).symm
            (f₀ (m.op (e₀.symm (g.toTrivialization.srcIso xm w))))
        rw [hc₀, e₀.apply_symm_apply]
      entry_rep := fun w ξ hξ => by
        have h := he₀ w ξ hξ
        have hΦ : g.toTrivialization.srcIso xm (entry w) = e₀ w :=
          (g.toTrivialization.srcIso xm).apply_symm_apply (e₀ w)
        rwa [hΦ]
      exit_rep := fun w η hη => by
        have h := hf₀ w η hη
        have hΨ : g.toTrivialization.tgtIso xm (exit w) = f₀ w :=
          (g.toTrivialization.tgtIso xm).apply_symm_apply (f₀ w)
        rwa [hΨ] }

/-! ### 4. Local constant-weight `FloerTransport` along any stage path in `V` -/

private theorem local_fibre_continuous {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization a_stage.includeData V)
    {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (hγV : ∀ τ : unitInterval, (γ τ).includeData ∈ V) :
    let β : unitInterval → V := fun τ => ⟨(γ τ).includeData, hγV τ⟩
    let σs : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
      g.toTrivialization.srcTransport (β τ) y
    let σt : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
      g.toTrivialization.tgtTransport (β τ) y
    FloerFibreContinuous (fun τ => (γ τ).map) (fun τ y => (σs 0 y).symm.trans (σs τ y)) ∧
    FloerFibreContinuous (fun τ => (γ τ).map) (fun τ y => (σt 0 y).symm.trans (σt τ y)) := by
  intro β σs σt
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := (a_stage.path.J 0).finite
  haveI : T2Space T.E := metric_t2Space T.E
  haveI : LocallyCompactSpace ℝ := real_locallyCompactSpace
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  let srcTr : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    (σs 0 y).symm.trans (σs τ y)
  let tgtTr : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    (σt 0 y).symm.trans (σt τ y)
  have hu_cont : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ z.1).map z.2) :=
    continuous_stage_eval hγ
  have hua_cont : Continuous (fun y : PlaneCoord => floerPoint a_stage.map y) :=
    Tube.outward_cont a_stage.map true
  have hu0_cont : Continuous (fun y : PlaneCoord => floerPoint (γ 0).map y) :=
    Tube.outward_cont (γ 0).map true
  have hσs_eq : ∀ τ y, (σs τ y : T.E →L[ℝ] T.E) =
      g.transport.map (floerPoint a_stage.map y) (floerPoint (γ τ).map y) := fun τ y => by
    ext v
    exact g.srcTransport_eq (β τ) y v
  have hσt_eq : ∀ τ y, (σt τ y : T.E →L[ℝ] T.E) =
      g.transport.complexMap (a_stage.path.J (y 1)) ((γ τ).path.J (y 1))
        (floerPoint a_stage.map y) (floerPoint (γ τ).map y) := fun τ y => by
    ext v
    exact g.tgtTransport_eq (β τ) y v
  let X₀ : FloerCylinderInput := ⟨T, p, q, a_stage.path, a_stage.map, k, δ, a_stage.small⟩
  constructor
  · intro x₁ x₂ ⟨τ₀, y₀⟩ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    set x₀' : T.M := floerPoint a_stage.map y₀
    set c₁ := extChartAt T.I x₁
    set c₂ := extChartAt T.I x₂
    set c₀ := extChartAt T.I x₀'
    have h0_src : floerPoint (γ 0).map y₀ ∈ c₁.source := hz₀.1
    have hτ_src : floerPoint (γ τ₀).map y₀ ∈ c₂.source := hz₀.2
    have ha_src : floerPoint a_stage.map y₀ ∈ c₀.source := mem_extChartAt_source x₀'
    obtain ⟨V₀, V₂, hV₀, hV₂, hmem₀, hmem₂, hP₂⟩ :=
      g.transport.smooth_in_charts (floerPoint a_stage.map y₀) (floerPoint (γ τ₀).map y₀)
        (g.inDiagNbhd (β τ₀) y₀) x₀' x₂ ha_src hτ_src
    obtain ⟨W₀, W₁, hW₀, hW₁, hmemW₀, hmemW₁, hP₁⟩ :=
      g.transport.smooth_in_charts (floerPoint a_stage.map y₀) (floerPoint (γ 0).map y₀)
        (g.inDiagNbhd (β 0) y₀) x₀' x₁ ha_src h0_src
    let A : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₂ (c₀ (floerPoint a_stage.map z.2), c₂ (floerPoint (γ z.1).map z.2))
    let B : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₁ (c₀ (floerPoint a_stage.map z.2), c₁ (floerPoint (γ 0).map z.2))
    have hc₀_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₀ (floerPoint a_stage.map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint a_stage.map z.2)
        ((continuousOn_extChartAt (I := T.I) x₀').continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src))
        (hua_cont.comp continuous_snd).continuousAt
    have hc₂_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₂ (floerPoint (γ z.1).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ z.1).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₂).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src))
        hu_cont.continuousAt
    have hc₁_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₁ (floerPoint (γ 0).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₁).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src))
        (hu0_cont.comp continuous_snd).continuousAt
    have hA_at : ContinuousAt A (τ₀, y₀) :=
      (hP₂.continuousOn.continuousAt ((hV₀.prod hV₂).mem_nhds ⟨hmem₀, hmem₂⟩)).comp
        (hc₀_at.prod hc₂_at)
    have hB_at : ContinuousAt B (τ₀, y₀) :=
      (hP₁.continuousOn.continuousAt ((hW₀.prod hW₁).mem_nhds ⟨hmemW₀, hmemW₁⟩)).comp
        (hc₀_at.prod hc₁_at)
    have hB_unit : IsUnit (B (τ₀, y₀)) := by
      have hB_eq : B (τ₀, y₀) =
          (chartIso X₀ x₁ (floerPoint (γ 0).map y₀) h0_src : T.E →L[ℝ] T.E).comp
            ((σs 0 y₀ : T.E →L[ℝ] T.E).comp
              ((chartIso X₀ x₀' (floerPoint a_stage.map y₀) ha_src).symm : T.E →L[ℝ] T.E)) := by
        dsimp only [B]
        rw [cP_point g.transport x₀' x₁ ha_src h0_src, ← hσs_eq 0 y₀]
        rfl
      rw [hB_eq]
      exact isUnit_coe (((chartIso X₀ x₀' _ ha_src).symm.trans (σs 0 y₀)).trans
        (chartIso X₀ x₁ _ h0_src))
    have hAB_at : ContinuousAt (fun z => (A z).comp (Ring.inverse (B z))) (τ₀, y₀) :=
      continuousAt_clm_comp hA_at (continuousAt_ring_inverse_clm hB_at hB_unit)
    have hev : (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint (γ 0).map z.2) (floerPoint (γ z.1).map z.2)
          (srcTr z.1 z.2 : T.E →L[ℝ] T.E)) =ᶠ[𝓝 (τ₀, y₀)]
        fun z => (A z).comp (Ring.inverse (B z)) := by
      have hO₁ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ 0).map z.2 ∈ c₁.source :=
        ((hu0_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src)
      have hO₂ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ z.1).map z.2 ∈ c₂.source :=
        (hu_cont.tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src)
      have hO₀ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint a_stage.map z.2 ∈ c₀.source :=
        ((hua_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src)
      filter_upwards [hO₁, hO₂, hO₀] with ⟨τ, y⟩ h1 h2 h0
      let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ 0).map y) h1
      let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ τ).map y) h2
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint a_stage.map y) h0
      have hA_eq : A (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((σs τ y : T.E →L[ℝ] T.E).comp (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [A]
        rw [cP_point g.transport x₀' x₂ h0 h2, ← hσs_eq τ y]
        rfl
      have hB_eq : B (τ, y) = ((F₀.symm.trans (σs 0 y)).trans F₁ : T.E ≃L[ℝ] T.E) := by
        dsimp only [B]
        rw [cP_point g.transport x₀' x₁ h0 h1, ← hσs_eq 0 y]
        rfl
      rw [hA_eq, hB_eq, inverse_coe]
      ext v
      simp only [floerFibreCoord, srcTr, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_trans_apply,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_symm,
        F₀.symm_apply_apply]
      rfl
    exact hAB_at.congr hev.symm
  · intro x₁ x₂ ⟨τ₀, y₀⟩ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    set x₀' : T.M := floerPoint a_stage.map y₀
    set c₁ := extChartAt T.I x₁
    set c₂ := extChartAt T.I x₂
    set c₀ := extChartAt T.I x₀'
    have h0_src : floerPoint (γ 0).map y₀ ∈ c₁.source := hz₀.1
    have hτ_src : floerPoint (γ τ₀).map y₀ ∈ c₂.source := hz₀.2
    have ha_src : floerPoint a_stage.map y₀ ∈ c₀.source := mem_extChartAt_source x₀'
    obtain ⟨V₀, V₂, hV₀, hV₂, hmem₀, hmem₂, hP₂⟩ :=
      g.transport.smooth_in_charts (floerPoint a_stage.map y₀) (floerPoint (γ τ₀).map y₀)
        (g.inDiagNbhd (β τ₀) y₀) x₀' x₂ ha_src hτ_src
    obtain ⟨W₀, W₁, hW₀, hW₁, hmemW₀, hmemW₁, hP₁⟩ :=
      g.transport.smooth_in_charts (floerPoint a_stage.map y₀) (floerPoint (γ 0).map y₀)
        (g.inDiagNbhd (β 0) y₀) x₀' x₁ ha_src h0_src
    let P₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₂ (c₀ (floerPoint a_stage.map z.2), c₂ (floerPoint (γ z.1).map z.2))
    let P₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cP g.transport x₀' x₁ (c₀ (floerPoint a_stage.map z.2), c₁ (floerPoint (γ 0).map z.2))
    let J₀ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cJ a_stage.path x₀' (z.2 1) (c₀ (floerPoint a_stage.map z.2))
    let J₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cJ (γ z.1).path x₂ (z.2 1) (c₂ (floerPoint (γ z.1).map z.2))
    let J₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      cJ (γ 0).path x₁ (z.2 1) (c₁ (floerPoint (γ 0).map z.2))
    let A : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      (1 / 2 : ℝ) • (P₂ z - (J₂ z).comp ((P₂ z).comp (J₀ z)))
    let B : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      (1 / 2 : ℝ) • (P₁ z - (J₁ z).comp ((P₁ z).comp (J₀ z)))
    have hc₀_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₀ (floerPoint a_stage.map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint a_stage.map z.2)
        ((continuousOn_extChartAt (I := T.I) x₀').continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src))
        (hua_cont.comp continuous_snd).continuousAt
    have hc₂_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₂ (floerPoint (γ z.1).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ z.1).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₂).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src))
        hu_cont.continuousAt
    have hc₁_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        c₁ (floerPoint (γ 0).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2)
        ((continuousOn_extChartAt (I := T.I) x₁).continuousAt
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src))
        (hu0_cont.comp continuous_snd).continuousAt
    have hs1_at : ContinuousAt (fun z : unitInterval × PlaneCoord => z.2 1) (τ₀, y₀) :=
      ((continuous_apply (1 : Fin 2)).comp continuous_snd).continuousAt
    have hP₂_at : ContinuousAt P₂ (τ₀, y₀) :=
      (hP₂.continuousOn.continuousAt ((hV₀.prod hV₂).mem_nhds ⟨hmem₀, hmem₂⟩)).comp
        (hc₀_at.prod hc₂_at)
    have hP₁_at : ContinuousAt P₁ (τ₀, y₀) :=
      (hP₁.continuousOn.continuousAt ((hW₀.prod hW₁).mem_nhds ⟨hmemW₀, hmemW₁⟩)).comp
        (hc₀_at.prod hc₁_at)
    have hJ₀_at : ContinuousAt J₀ (τ₀, y₀) :=
      ContinuousAt.comp
        (f := fun z : unitInterval × PlaneCoord => (z.2 1, c₀ (floerPoint a_stage.map z.2)))
        ((cJ_contOn a_stage x₀').continuousAt
          ((isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) x₀')).mem_nhds
            ⟨mem_univ _, c₀.map_source ha_src⟩))
        (hs1_at.prod hc₀_at)
    have hJ₁_at : ContinuousAt J₁ (τ₀, y₀) :=
      ContinuousAt.comp
        (f := fun z : unitInterval × PlaneCoord => (z.2 1, c₁ (floerPoint (γ 0).map z.2)))
        ((cJ_contOn (γ 0) x₁).continuousAt
          ((isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) x₁)).mem_nhds
            ⟨mem_univ _, c₁.map_source h0_src⟩))
        (hs1_at.prod hc₁_at)
    have hJ₂_at : ContinuousAt J₂ (τ₀, y₀) :=
      ContinuousAt.comp
        (f := fun z : unitInterval × PlaneCoord => (z.1, z.2 1, c₂ (floerPoint (γ z.1).map z.2)))
        ((continuousOn_stage_cJ hγ x₂).continuousAt
          ((isOpen_univ.prod (isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) x₂))).mem_nhds
            ⟨mem_univ _, mem_univ _, c₂.map_source hτ_src⟩))
        (continuous_fst.continuousAt.prod (hs1_at.prod hc₂_at))
    have hA_at : ContinuousAt A (τ₀, y₀) :=
      (hP₂_at.sub (continuousAt_clm_comp hJ₂_at (continuousAt_clm_comp hP₂_at hJ₀_at))).const_smul _
    have hB_at : ContinuousAt B (τ₀, y₀) :=
      (hP₁_at.sub (continuousAt_clm_comp hJ₁_at (continuousAt_clm_comp hP₁_at hJ₀_at))).const_smul _
    have hB_eq_pt : ∀ (τ : unitInterval) (y : PlaneCoord)
        (h1 : floerPoint (γ 0).map y ∈ c₁.source)
        (h0 : floerPoint a_stage.map y ∈ c₀.source),
        let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ 0).map y) h1
        let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint a_stage.map y) h0
        B (τ, y) = ((F₀.symm.trans (σt 0 y)).trans F₁ : T.E ≃L[ℝ] T.E) := by
      intro τ y h1 h0
      let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ 0).map y) h1
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint a_stage.map y) h0
      have hP1e : P₁ (τ, y) = (F₁ : T.E →L[ℝ] T.E).comp
          ((g.transport.map (floerPoint a_stage.map y) (floerPoint (γ 0).map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [P₁]
        rw [cP_point g.transport x₀' x₁ h0 h1]; rfl
      have hJ1e : J₁ (τ, y) = (F₁ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from ((γ 0).path.J (y 1)).endo (floerPoint (γ 0).map y)).comp
            (F₁.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₁]
        rw [cJ_point (γ 0).path x₁ (y 1) h1]; rfl
      have hJ0e : J₀ (τ, y) = (F₀ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from (a_stage.path.J (y 1)).endo (floerPoint a_stage.map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₀]
        rw [cJ_point a_stage.path x₀' (y 1) h0]; rfl
      ext v
      have hst : (σt 0 y) (F₀.symm v) =
          g.transport.complexMap (a_stage.path.J (y 1)) ((γ 0).path.J (y 1))
            (floerPoint a_stage.map y) (floerPoint (γ 0).map y) (F₀.symm v) :=
        congrArg (fun L : T.E →L[ℝ] T.E => L (F₀.symm v)) (hσt_eq 0 y)
      change ((1 / 2 : ℝ) • (P₁ (τ, y) - (J₁ (τ, y)).comp ((P₁ (τ, y)).comp (J₀ (τ, y))))) v =
        F₁ ((σt 0 y) (F₀.symm v))
      rw [hP1e, hJ1e, hJ0e, hst]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, _root_.map_smul, map_sub,
        FloerRealTransport.complexMap]
    have hA_eq_pt : ∀ (τ : unitInterval) (y : PlaneCoord)
        (h2 : floerPoint (γ τ).map y ∈ c₂.source)
        (h0 : floerPoint a_stage.map y ∈ c₀.source),
        let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ τ).map y) h2
        let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint a_stage.map y) h0
        A (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((σt τ y : T.E →L[ℝ] T.E).comp (F₀.symm : T.E →L[ℝ] T.E)) := by
      intro τ y h2 h0
      let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ τ).map y) h2
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint a_stage.map y) h0
      have hP2e : P₂ (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((g.transport.map (floerPoint a_stage.map y) (floerPoint (γ τ).map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [P₂]
        rw [cP_point g.transport x₀' x₂ h0 h2]; rfl
      have hJ2e : J₂ (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from ((γ τ).path.J (y 1)).endo (floerPoint (γ τ).map y)).comp
            (F₂.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₂]
        rw [cJ_point (γ τ).path x₂ (y 1) h2]; rfl
      have hJ0e : J₀ (τ, y) = (F₀ : T.E →L[ℝ] T.E).comp
          ((show T.E →L[ℝ] T.E from (a_stage.path.J (y 1)).endo (floerPoint a_stage.map y)).comp
            (F₀.symm : T.E →L[ℝ] T.E)) := by
        dsimp only [J₀]
        rw [cJ_point a_stage.path x₀' (y 1) h0]; rfl
      ext v
      have hst : (σt τ y) (F₀.symm v) =
          g.transport.complexMap (a_stage.path.J (y 1)) ((γ τ).path.J (y 1))
            (floerPoint a_stage.map y) (floerPoint (γ τ).map y) (F₀.symm v) :=
        congrArg (fun L : T.E →L[ℝ] T.E => L (F₀.symm v)) (hσt_eq τ y)
      change ((1 / 2 : ℝ) • (P₂ (τ, y) - (J₂ (τ, y)).comp ((P₂ (τ, y)).comp (J₀ (τ, y))))) v =
        F₂ ((σt τ y) (F₀.symm v))
      rw [hP2e, hJ2e, hJ0e, hst]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, _root_.map_smul, map_sub,
        FloerRealTransport.complexMap]
    have hB_unit : IsUnit (B (τ₀, y₀)) := by
      rw [hB_eq_pt τ₀ y₀ h0_src ha_src]
      exact isUnit_coe _
    have hAB_at : ContinuousAt (fun z => (A z).comp (Ring.inverse (B z))) (τ₀, y₀) :=
      continuousAt_clm_comp hA_at (continuousAt_ring_inverse_clm hB_at hB_unit)
    have hev : (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint (γ 0).map z.2) (floerPoint (γ z.1).map z.2)
          (tgtTr z.1 z.2 : T.E →L[ℝ] T.E)) =ᶠ[𝓝 (τ₀, y₀)]
        fun z => (A z).comp (Ring.inverse (B z)) := by
      have hO₁ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ 0).map z.2 ∈ c₁.source :=
        ((hu0_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₁).mem_nhds h0_src)
      have hO₂ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint (γ z.1).map z.2 ∈ c₂.source :=
        (hu_cont.tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₂).mem_nhds hτ_src)
      have hO₀ : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
          floerPoint a_stage.map z.2 ∈ c₀.source :=
        ((hua_cont.comp continuous_snd).tendsto (τ₀, y₀)).eventually
          ((isOpen_extChartAt_source (I := T.I) x₀').mem_nhds ha_src)
      filter_upwards [hO₁, hO₂, hO₀] with ⟨τ, y⟩ h1 h2 h0
      let F₁ : T.E ≃L[ℝ] T.E := chartIso X₀ x₁ (floerPoint (γ 0).map y) h1
      let F₂ : T.E ≃L[ℝ] T.E := chartIso X₀ x₂ (floerPoint (γ τ).map y) h2
      let F₀ : T.E ≃L[ℝ] T.E := chartIso X₀ x₀' (floerPoint a_stage.map y) h0
      have hAe : A (τ, y) = (F₂ : T.E →L[ℝ] T.E).comp
          ((σt τ y : T.E →L[ℝ] T.E).comp (F₀.symm : T.E →L[ℝ] T.E)) := hA_eq_pt τ y h2 h0
      have hBe : B (τ, y) = ((F₀.symm.trans (σt 0 y)).trans F₁ : T.E ≃L[ℝ] T.E) :=
        hB_eq_pt τ y h1 h0
      rw [hAe, hBe, inverse_coe]
      ext v
      simp only [floerFibreCoord, tgtTr, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_trans_apply,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_symm,
        F₀.symm_apply_apply]
      rfl
    exact hAB_at.congr hev.symm

/-- Constant-weight `FloerDataFamily` realizing a continuous stage path `γ` inside `V`,
using fixed `VertexInTriv` comparisons at both endpoints. -/
def localEdgeFamily {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g)
    {m m' : FloerModelledDatum T p q k δ}
    {hmV : m.stage.includeData ∈ V} {hm'V : m'.stage.includeData ∈ V}
    (vm : VertexInTriv td m hmV) (vm' : VertexInTriv td m' hm'V)
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (hγV : ∀ τ : unitInterval, (γ τ).includeData ∈ V)
    (h0p : (γ 0).path = m.stage.path) (h0m : (γ 0).map = m.stage.map)
    (h1p : (γ 1).path = m'.stage.path) (h1m : (γ 1).map = m'.stage.map) :
    FloerDataFamily m m' g.W g.Y vm.entry vm.exit vm'.entry vm'.exit
      (fun τ => (td.pullLocus ⟨(γ τ).includeData, hγV τ⟩).val) := by
  let β : unitInterval → V := fun τ => ⟨(γ τ).includeData, hγV τ⟩
  let σs : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    g.toTrivialization.srcTransport (β τ) y
  let σt : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun τ y =>
    g.toTrivialization.tgtTransport (β τ) y
  have hcont := local_fibre_continuous g hγ hγV
  exact
    { weight := fun _ => δ
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := R
      stage := γ
      path_zero := h0p
      map_zero := h0m
      path_one := h1p
      map_one := h1m
      minWeight := δ
      minWeight_pos := a_stage.small.2.1
      minWeight_le := fun _ => le_rfl
      continuous_data := by
        letI := FloerStage.standard T p q k δ R
        letI := tau T p q k δ
        exact continuous_induced_dom.comp hγ
      Ws := fun τ => g.toTrivialization.Ws (β τ)
      normedWs := fun τ => g.toTrivialization.normedWs (β τ)
      spaceWs := fun τ => g.toTrivialization.spaceWs (β τ)
      Ys := fun τ => g.toTrivialization.Ys (β τ)
      normedYs := fun τ => g.toTrivialization.normedYs (β τ)
      spaceYs := fun τ => g.toTrivialization.spaceYs (β τ)
      src := fun τ => g.toTrivialization.srcModel (β τ)
      tgt := fun τ => g.toTrivialization.tgtModel (β τ)
      op := fun τ => td.D (β τ)
      models := fun τ => td.models (β τ)
      Φ := fun τ => g.toTrivialization.srcIso (β τ)
      Ψ := fun τ => g.toTrivialization.tgtIso (β τ)
      srcTransport := fun τ y => (σs 0 y).symm.trans (σs τ y)
      tgtTransport := fun τ y => (σt 0 y).symm.trans (σt τ y)
      srcTransport_zero := fun y => by ext v; exact (σs 0 y).apply_symm_apply v
      tgtTransport_zero := fun y => by ext v; exact (σt 0 y).apply_symm_apply v
      continuous_srcTransport := hcont.1
      continuous_tgtTransport := hcont.2
      src_rep := fun τ w ξ hξ => by
        obtain ⟨ξ_ref, hξ_ref⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.src_rep (β 0) w ξ_ref hξ_ref
        have hτ := g.toTrivialization.src_rep (β τ) w ξ_ref hξ_ref
        have hae := sourceModel_rel_ae_eq (g.toTrivialization.srcModel (β 0)) h0 hξ
        refine sourceModel_rel_of_ae (g.toTrivialization.srcModel (β τ)) hτ ?_
        filter_upwards [hae] with y hy
        change σs τ y (ξ_ref y) = σs τ y ((σs 0 y).symm (ξ y))
        rw [← hy]
        exact congrArg (σs τ y) ((σs 0 y).symm_apply_apply (ξ_ref y)).symm
      tgt_rep := fun τ w η hη => by
        obtain ⟨η_ref, hη_ref⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.tgt_rep (β 0) w η_ref hη_ref
        have hτ := g.toTrivialization.tgt_rep (β τ) w η_ref hη_ref
        have hae := targetModel_rel_ae_eq (g.toTrivialization.tgtModel (β 0)) h0 hη
        refine targetModel_rel_of_ae (g.toTrivialization.tgtModel (β τ)) hτ ?_
        filter_upwards [hae] with y hy
        ext v
        change σt τ y (η_ref y v) = σt τ y ((σt 0 y).symm (η y v))
        have hyv : σt 0 y (η_ref y v) = η y v := congrArg (fun L : PlaneCoord →L[ℝ] T.E => L v) hy
        rw [← hyv, (σt 0 y).symm_apply_apply]
      entry_rep := fun w ξ hξ =>
        triv_src_rel_congr g hmV (hγV 0) h0p.symm h0m.symm (vm.entry_rep w ξ hξ)
      exit_rep := fun w η hη =>
        triv_tgt_rel_congr g hmV (hγV 0) h0p.symm h0m.symm (vm.exit_rep w η hη)
      entry_rep' := fun w ξ hξ =>
        triv_src_rel_congr g hm'V (hγV 1) h1p.symm h1m.symm (vm'.entry_rep w ξ hξ)
      exit_rep' := fun w η hη =>
        triv_tgt_rel_congr g hm'V (hγV 1) h1p.symm h1m.symm (vm'.exit_rep w η hη)
      path_eq := fun τ => by
        ext w
        rfl }

/-- Local `FloerTransport` along `γ` inside `V` using the fixed vertex data `vm, vm'`. -/
def localEdgeTransport {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g)
    {m m' : FloerModelledDatum T p q k δ}
    {hmV : m.stage.includeData ∈ V} {hm'V : m'.stage.includeData ∈ V}
    (vm : VertexInTriv td m hmV) (vm' : VertexInTriv td m' hm'V)
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (hγV : ∀ τ : unitInterval, (γ τ).includeData ∈ V)
    (h0p : (γ 0).path = m.stage.path) (h0m : (γ 0).map = m.stage.map)
    (h1p : (γ 1).path = m'.stage.path) (h1m : (γ 1).map = m'.stage.map) :
    FloerTransport m m' := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  have hβ_cont : Continuous (fun τ : unitInterval => (⟨(γ τ).includeData, hγV τ⟩ : V)) := by
    refine Continuous.subtype_mk ?_ _
    letI := FloerStage.standard T p q k δ R
    exact FloerStage.continuous_includeData.comp hγ
  have hβ0 : (⟨(γ 0).includeData, hγV 0⟩ : V) = ⟨m.stage.includeData, hmV⟩ :=
    Subtype.ext (includeData_eq_of_path_map (γ 0) m.stage h0p h0m)
  have hβ1 : (⟨(γ 1).includeData, hγV 1⟩ : V) = ⟨m'.stage.includeData, hm'V⟩ :=
    Subtype.ext (includeData_eq_of_path_map (γ 1) m'.stage h1p h1m)
  let pathOp : Path (⟨conjugated m.op vm.entry vm.exit, vm.conj.fredholm⟩ : Locus g.W g.Y)
      (⟨conjugated m'.op vm'.entry vm'.exit, vm'.conj.fredholm⟩ : Locus g.W g.Y) :=
    { toFun := fun τ => td.pullLocus ⟨(γ τ).includeData, hγV τ⟩
      continuous_toFun := td.continuous_pullLocus.comp hβ_cont
      source' := Subtype.ext (by
        change g.toTrivialization.pull td.D ⟨(γ 0).includeData, hγV 0⟩ = _
        rw [hβ0, vm.pull_eq])
      target' := Subtype.ext (by
        change g.toTrivialization.pull td.D ⟨(γ 1).includeData, hγV 1⟩ = _
        rw [hβ1, vm'.pull_eq]) }
  exact
    { W := g.W
      Y := g.Y
      entry := vm.entry
      exit := vm.exit
      entry' := vm'.entry
      exit' := vm'.exit
      conj := vm.conj
      conj' := vm'.conj
      path := pathOp
      geometric := ⟨localEdgeFamily td vm vm' γ hγ hγV h0p h0m h1p h1m⟩ }

theorem localEdgeTransport_realizes {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g)
    {m m' : FloerModelledDatum T p q k δ}
    {hmV : m.stage.includeData ∈ V} {hm'V : m'.stage.includeData ∈ V}
    (vm : VertexInTriv td m hmV) (vm' : VertexInTriv td m' hm'V)
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (hγV : ∀ τ : unitInterval, (γ τ).includeData ∈ V)
    (h0p : (γ 0).path = m.stage.path) (h0m : (γ 0).map = m.stage.map)
    (h1p : (γ 1).path = m'.stage.path) (h1m : (γ 1).map = m'.stage.map) :
    FloerTransportRealizesStagePath
      (localEdgeTransport td vm vm' γ hγ hγV h0p h0m h1p h1m) γ :=
  ⟨localEdgeFamily td vm vm' γ hγ hγV h0p h0m h1p h1m, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-! ### 5. Commutation on a small square and triviality on constant edges -/

/-- On a continuous square inside `V`, the orientations of the four `localEdgeTransport`s satisfy
`bot ∘ right = left ∘ top`. -/
theorem localSquare_comm (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g)
    (S : unitInterval × unitInterval → FloerStage T p q k δ R)
    (hS : @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) S)
    (hSV : ∀ z : unitInterval × unitInterval, (S z).includeData ∈ V)
    {m₀₀ m₀₁ m₁₀ m₁₁ : FloerModelledDatum T p q k δ}
    {h00 : m₀₀.stage.includeData ∈ V} {h01 : m₀₁.stage.includeData ∈ V}
    {h10 : m₁₀.stage.includeData ∈ V} {h11 : m₁₁.stage.includeData ∈ V}
    (v₀₀ : VertexInTriv td m₀₀ h00) (v₀₁ : VertexInTriv td m₀₁ h01)
    (v₁₀ : VertexInTriv td m₁₀ h10) (v₁₁ : VertexInTriv td m₁₁ h11)
    (hp00 : (S (0, 0)).path = m₀₀.stage.path) (hm00 : (S (0, 0)).map = m₀₀.stage.map)
    (hp01 : (S (0, 1)).path = m₀₁.stage.path) (hm01 : (S (0, 1)).map = m₀₁.stage.map)
    (hp10 : (S (1, 0)).path = m₁₀.stage.path) (hm10 : (S (1, 0)).map = m₁₀.stage.map)
    (hp11 : (S (1, 1)).path = m₁₁.stage.path) (hm11 : (S (1, 1)).map = m₁₁.stage.map) :
    let hBot : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) (fun τ => S (0, τ)) := by
      letI := FloerStage.standard T p q k δ R
      exact hS.comp (continuous_const.prod_mk continuous_id)
    let hTop : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) (fun τ => S (1, τ)) := by
      letI := FloerStage.standard T p q k δ R
      exact hS.comp (continuous_const.prod_mk continuous_id)
    let hLeft : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) (fun τ => S (τ, 0)) := by
      letI := FloerStage.standard T p q k δ R
      exact hS.comp (continuous_id.prod_mk continuous_const)
    let hRight : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) (fun τ => S (τ, 1)) := by
      letI := FloerStage.standard T p q k δ R
      exact hS.comp (continuous_id.prod_mk continuous_const)
    let tBot := localEdgeTransport td v₀₀ v₀₁ (fun τ => S (0, τ)) hBot (fun τ => hSV (0, τ))
      hp00 hm00 hp01 hm01
    let tRight := localEdgeTransport td v₀₁ v₁₁ (fun τ => S (τ, 1)) hRight (fun τ => hSV (τ, 1))
      hp01 hm01 hp11 hm11
    let tLeft := localEdgeTransport td v₀₀ v₁₀ (fun τ => S (τ, 0)) hLeft (fun τ => hSV (τ, 0))
      hp00 hm00 hp10 hm10
    let tTop := localEdgeTransport td v₁₀ v₁₁ (fun τ => S (1, τ)) hTop (fun τ => hSV (1, τ))
      hp10 hm10 hp11 hm11
    (tBot.orientation h).trans (tRight.orientation h) =
      (tLeft.orientation h).trans (tTop.orientation h) := by
  intro hBot hTop hLeft hRight tBot tRight tLeft tTop
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  have hSV_cont : Continuous (fun z : unitInterval × unitInterval => (⟨(S z).includeData, hSV z⟩ : V)) := by
    refine Continuous.subtype_mk ?_ _
    letI := FloerStage.standard T p q k δ R
    exact FloerStage.continuous_includeData.comp hS
  let F : C(unitInterval × unitInterval, Locus g.W g.Y) :=
    ⟨fun z => td.pullLocus ⟨(S z).includeData, hSV z⟩, td.continuous_pullLocus.comp hSV_cont⟩
  have hhom := square_paths_homotopic F
  have hF00 : F (0, 0) = ⟨conjugated m₀₀.op v₀₀.entry v₀₀.exit, v₀₀.conj.fredholm⟩ := by
    apply Subtype.ext
    change g.toTrivialization.pull td.D ⟨(S (0, 0)).includeData, hSV (0, 0)⟩ = _
    have hx : (⟨(S (0, 0)).includeData, hSV (0, 0)⟩ : V) = ⟨m₀₀.stage.includeData, h00⟩ :=
      Subtype.ext (includeData_eq_of_path_map (S (0, 0)) m₀₀.stage hp00 hm00)
    rw [hx, v₀₀.pull_eq]
  have hF11 : F (1, 1) = ⟨conjugated m₁₁.op v₁₁.entry v₁₁.exit, v₁₁.conj.fredholm⟩ := by
    apply Subtype.ext
    change g.toTrivialization.pull td.D ⟨(S (1, 1)).includeData, hSV (1, 1)⟩ = _
    have hx : (⟨(S (1, 1)).includeData, hSV (1, 1)⟩ : V) = ⟨m₁₁.stage.includeData, h11⟩ :=
      Subtype.ext (includeData_eq_of_path_map (S (1, 1)) m₁₁.stage hp11 hm11)
    rw [hx, v₁₁.pull_eq]
  have hBR_eq : tBot.path.trans tRight.path =
      ((sqBotPath.map F.continuous).trans (sqRightPath.map F.continuous)).cast hF00.symm hF11.symm := by
    apply Path.ext
    funext τ
    change (tBot.path.trans tRight.path) τ =
      ((sqBotPath.map F.continuous).trans (sqRightPath.map F.continuous)) τ
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  have hLT_eq : tLeft.path.trans tTop.path =
      ((sqLeftPath.map F.continuous).trans (sqTopPath.map F.continuous)).cast hF00.symm hF11.symm := by
    apply Path.ext
    funext τ
    change (tLeft.path.trans tTop.path) τ =
      ((sqLeftPath.map F.continuous).trans (sqTopPath.map F.continuous)) τ
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  have hhom' : (tBot.path.trans tRight.path).Homotopic (tLeft.path.trans tTop.path) := by
    rw [hBR_eq, hLT_eq]
    obtain ⟨H⟩ := hhom
    refine ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun τ => H.map_zero_left τ
      map_one_left := fun τ => H.map_one_left τ
      prop' := fun t τ hτ => H.prop' t τ hτ }⟩
  have hpt : pathTransport h (tBot.path.trans tRight.path) =
      pathTransport h (tLeft.path.trans tTop.path) :=
    pathTransport_homotopic h hhom'
  rw [pathTransport_trans, pathTransport_trans] at hpt
  -- Cancel intermediate corner conjugations at `v₀₁` and `v₁₀`.
  unfold FloerTransport.orientation
  apply LinearEquiv.ext
  intro x
  dsimp only [tBot, tRight, tLeft, tTop, localEdgeTransport]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hfun := LinearEquiv.congr_fun hpt (v₀₀.conj.orientation m₀₀.op v₀₀.entry v₀₀.exit m₀₀.fredholm x)
  simp only [LinearEquiv.trans_apply] at hfun
  exact congrArg (v₁₁.conj.orientation m₁₁.op v₁₁.entry v₁₁.exit m₁₁.fredholm).symm hfun

/-- Along a constant-`(path, map)` stage path with identical vertex data at both endpoints,
`localEdgeTransport` carries the identity orientation isomorphism. -/
theorem localConstEdge_orientation (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {a_stage : FloerStage T p q k δ R} {V : Set (FloerParameterFiber T p q k δ)}
    {g : FloerGeometricTrivialization a_stage.includeData V}
    (td : TrivOpData a_stage V g)
    {m : FloerModelledDatum T p q k δ} {hmV : m.stage.includeData ∈ V}
    (vm : VertexInTriv td m hmV)
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (hγV : ∀ τ : unitInterval, (γ τ).includeData ∈ V)
    (hconst : ∀ τ : unitInterval, (γ τ).path = m.stage.path ∧ (γ τ).map = m.stage.map) :
    (localEdgeTransport td vm vm γ hγ hγV (hconst 0).1 (hconst 0).2
      (hconst 1).1 (hconst 1).2).orientation h = LinearEquiv.refl ℤ m.orientation := by
  let t := localEdgeTransport td vm vm γ hγ hγV (hconst 0).1 (hconst 0).2 (hconst 1).1 (hconst 1).2
  let a0 : Locus g.W g.Y := ⟨conjugated m.op vm.entry vm.exit, vm.conj.fredholm⟩
  have hpath : t.path = Path.refl a0 := by
    apply Path.ext
    funext τ
    apply Subtype.ext
    change g.toTrivialization.pull td.D ⟨(γ τ).includeData, hγV τ⟩ = conjugated m.op vm.entry vm.exit
    have hx : (⟨(γ τ).includeData, hγV τ⟩ : V) = ⟨m.stage.includeData, hmV⟩ :=
      Subtype.ext (includeData_eq_of_path_map (γ τ) m.stage (hconst τ).1 (hconst τ).2)
    rw [hx, vm.pull_eq]
  unfold FloerTransport.orientation
  change (vm.conj.orientation m.op vm.entry vm.exit m.fredholm).trans
      ((pathTransport h t.path).trans
        (vm.conj.orientation m.op vm.entry vm.exit m.fredholm).symm) =
    LinearEquiv.refl ℤ m.orientation
  rw [hpath]
  have htr : pathTransport h (Path.refl a0) = LinearEquiv.refl ℤ (fredholmOrientation a0.val) :=
    transport_constant h a0
  rw [htr]
  apply LinearEquiv.ext
  intro x
  exact (vm.conj.orientation m.op vm.entry vm.exit m.fredholm).symm_apply_apply x

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
end
