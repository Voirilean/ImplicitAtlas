import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedLocal

/-!
Proof of `LinearizedEstimate`:
1. `local_interior_estimate_on_relCompact`: glues `holo_chart_local_estimate` over a finite subcover
   of `closure V'` via `localPieces_uniform`.
2. `linearizedEstimate`: combines `cover_source_reduction_k`, `local_interior_estimate_on_relCompact`,
   and `M.snorm`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

section LinearizedEstimate

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Interior `W^{k,p}` a priori estimate on a single relatively compact open subset
`V' ⊂⊂ M.H.core ic` of a cover chart. -/
theorem local_interior_estimate_on_relCompact
    (hatlas : atlas.Holomorphic) (M : Model a k p) (f : Chart M) (ic : Fin M.H.count)
    {V' : Set PlaneCoord} (hV'o : IsOpen V') (hV'c : IsChartRelCompact V' (M.H.core ic)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : M.U,
      chartSobolevNormVec V' k (ENNReal.ofReal p)
          (fun x j => M.H.source (M.ξ u) ic j x) ≤
        C * (M.H.norm (k - 1) p (M.H.source (M.ξ u)) +
          ‖fderiv ℝ f.F f.center (u, 0)‖) := by
  classical
  let H := M.H
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := Coords.sobolevExponent M
  choose Ω B V_x Ψ Φ C_loc hΩo hBo hyB hBΩ hVxo hCloc hΨsm hΨinv hΨmaps hVsob hae hVest using
    fun y : closure V' => holo_chart_local_estimate hatlas M f ic (hV'c.2 y.2)
  obtain ⟨t, ht⟩ := hV'c.1.elim_finite_subcover (fun y : closure V' => B y) hBo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyB ⟨y, hy⟩⟩)
  have hcov_V' : V' ⊆ ⋃ l : t, B l.1 := fun y hy => by
    obtain ⟨x, hx, hyB'⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyB'⟩
  obtain ⟨C_glue, hCglue, hglue⟩ := localPieces_uniform (κ := t) (ι := Fin H.dim) k p' hp
    V' hV'o (fun l => Ω l.1) (fun l => hΩo l.1)
    (fun l => Ψ l.1) (fun l => hΨsm l.1) (fun l => hΨinv l.1)
    (fun l => V_x l.1) (fun l => hVxo l.1) (fun l => hΨmaps l.1)
    (fun l => B l.1) (fun l => ⟨hBo l.1, hBΩ l.1⟩)
    (fun _ _ => (1 : Matrix (Fin H.dim) (Fin H.dim) ℝ))
    (fun _ _ => contDiffOn_const) hcov_V'
  let C_tot : ℝ := C_glue * (∑ l : t, C_loc l.1) + 1
  have hCtot : 0 < C_tot := add_pos_of_nonneg_of_pos
    (mul_nonneg hCglue.le (Finset.sum_nonneg fun l _ => (hCloc l.1).le)) zero_lt_one
  refine ⟨C_tot, hCtot, fun u => ?_⟩
  have h1 := hglue (fun l x j => H.source (M.ξ u) ic j (Φ l.1 x)) (fun l => hVsob l.1 u)
    (fun y j => H.source (M.ξ u) ic j y) (fun l j => hae l.1 u j)
  have h2 : ∑ l : t, chartSobolevNormVec (V_x l.1) k p'
        (fun x j => H.source (M.ξ u) ic j (Φ l.1 x)) ≤
      (∑ l : t, C_loc l.1) *
        (H.norm (k - 1) p (H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
    calc _ ≤ ∑ l : t, C_loc l.1 *
            (H.norm (k - 1) p (H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) :=
          Finset.sum_le_sum fun l _ => hVest l.1 u
      _ = _ := by rw [← Finset.sum_mul]
  have hN_nn : 0 ≤ H.norm (k - 1) p (H.source (M.ξ u)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hF_nn : 0 ≤ ‖fderiv ℝ f.F f.center (u, 0)‖ := norm_nonneg _
  calc chartSobolevNormVec V' k p' (fun y j => H.source (M.ξ u) ic j y)
      ≤ C_glue * ((∑ l : t, C_loc l.1) *
          (H.norm (k - 1) p (H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hCglue.le)
    _ ≤ C_tot * (H.norm (k - 1) p (H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
        dsimp only [C_tot]; nlinarith

/-- Proof of `LinearizedEstimate` for all models and charts. -/
theorem linearizedEstimate : LinearizedEstimate := by
  intro E X _ _ _ _ M_symp atlas J β D_met g n _ hatlas Idx _ data _ A a k p M f
  classical
  have h_i : ∀ i : Fin M.H.count, ∃ C_i : ℝ, 0 < C_i ∧ ∀ u : M.U,
      chartSobolevNormVec (M.H.core i) k (ENNReal.ofReal p)
          (fun x j => M.H.source (M.ξ u) i j x) ≤
        C_i * (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
    intro i
    obtain ⟨κ, hκ, C_cov, hCcov, m, V', hV', hcov_bd⟩ := cover_source_reduction_k M i
    letI : Fintype κ := hκ
    have h_l : ∀ l : κ, ∃ C_l : ℝ, 0 < C_l ∧ ∀ u : M.U,
        chartSobolevNormVec (V' l) k (ENNReal.ofReal p)
            (fun x j => M.H.source (M.ξ u) (m l) j x) ≤
          C_l * (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) :=
      fun l => local_interior_estimate_on_relCompact hatlas M f (m l) (hV' l).1 (hV' l).2
    choose C_l hCl hbd_l using h_l
    let C_i : ℝ := C_cov * (∑ l : κ, C_l l) + 1
    have hCi : 0 < C_i := add_pos_of_nonneg_of_pos
      (mul_nonneg hCcov.le (Finset.sum_nonneg fun l _ => (hCl l).le)) zero_lt_one
    refine ⟨C_i, hCi, fun u => ?_⟩
    have hsum : ∑ l : κ, chartSobolevNormVec (V' l) k (ENNReal.ofReal p)
          (fun x j => M.H.source (M.ξ u) (m l) j x) ≤
        (∑ l : κ, C_l l) *
          (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
      calc _ ≤ ∑ l : κ, C_l l *
              (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) :=
            Finset.sum_le_sum fun l _ => hbd_l l u
        _ = _ := by rw [← Finset.sum_mul]
    have hN_nn : 0 ≤ M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hF_nn : 0 ≤ ‖fderiv ℝ f.F f.center (u, 0)‖ := norm_nonneg _
    calc chartSobolevNormVec (M.H.core i) k (ENNReal.ofReal p)
            (fun x j => M.H.source (M.ξ u) i j x)
        ≤ C_cov * ((∑ l : κ, C_l l) *
            (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖)) :=
          (hcov_bd u).trans (mul_le_mul_of_nonneg_left hsum hCcov.le)
      _ ≤ C_i * (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
          dsimp only [C_i]; nlinarith
  choose C_i hCi hbd_i using h_i
  let C : ℝ := (∑ i : Fin M.H.count, C_i i) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (hCi i).le) zero_lt_one
  refine ⟨C, hC, fun u => ?_⟩
  rw [M.snorm u]
  have hN_nn : 0 ≤ M.H.norm (k - 1) p (M.H.source (M.ξ u)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hF_nn : 0 ≤ ‖fderiv ℝ f.F f.center (u, 0)‖ := norm_nonneg _
  calc M.H.norm k p (M.H.source (M.ξ u))
      = ∑ i : Fin M.H.count, chartSobolevNormVec (M.H.core i) k (ENNReal.ofReal p)
          (fun x j => M.H.source (M.ξ u) i j x) := rfl
    _ ≤ ∑ i : Fin M.H.count, C_i i *
          (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) :=
        Finset.sum_le_sum fun i _ => hbd_i i u
    _ = (∑ i : Fin M.H.count, C_i i) *
          (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
        rw [← Finset.sum_mul]
    _ ≤ C * (M.H.norm (k - 1) p (M.H.source (M.ξ u)) + ‖fderiv ℝ f.F f.center (u, 0)‖) := by
        dsimp only [C]; nlinarith

end LinearizedEstimate

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
