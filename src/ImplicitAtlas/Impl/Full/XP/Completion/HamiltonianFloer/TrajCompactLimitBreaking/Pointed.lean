import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Hausdorff
import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {Dom : FloerDomainLimit S} {ML : FloerMorseLimit S Dom}


variable {A : DM.CurveCharts}

def atMark (Dom : FloerDomainLimit S) (j : Fin (Dom.k + 1)) :=
  GW.intoUniversal Dom.L_lim.markedCurve (Dom.L_lim.presentation.curve.symm (Dom.tree.markPoint j))

theorem negPoint_eq (Dom : FloerDomainLimit S) (i : Fin Dom.k) :
    Dom.L_lim.point (Dom.tree.negPoint i) = atMark Dom i.castSucc := by
  simp [atMark, FloerAuxMarks.point, AN.FloerCylinderTree.markPoint, i.isLt]

theorem posPoint_eq (Dom : FloerDomainLimit S) (i : Fin Dom.k) :
    Dom.L_lim.point (Dom.tree.posPoint i) = atMark Dom i.succ := by
  unfold atMark FloerAuxMarks.point AN.FloerCylinderTree.markPoint
  split
  · rename_i h
    exact congrArg _ (congrArg _ (Dom.tree.curveMk_posPoint_eq_negPoint i h))
  · rename_i h
    have hi : i = (⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩ : Fin Dom.k) :=
      Fin.ext (by change i.val = Dom.k - 1; change ¬i.val + 1 < Dom.k at h; omega)
    exact congrArg _ (congrArg _ (congrArg _ (congrArg Dom.tree.posPoint hi)))

/-- Compactness in the universal curve, with the lift to the fixed normalisation.
Surjectivity suffices, even over a node with two lifts. -/
theorem point_cluster (dm : Genus0DMData D.curves A) (Dom : FloerDomainLimit S)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (q : ∀ m, (S.rep (φ m)).1.2.tree.Preimage) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ (q₀ : Dom.tree.Preimage) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun m => (S.L (φ (ψ m))).point (q (ψ m))) atTop (𝓝 (Dom.L_lim.point q₀)) := by
  letI := D.curves.points 0 (2 + S.r)
  letI := D.curves.curves 0 (2 + S.r)
  have atlas := dm.atlas S.r (by unfold DM.stableRange; have := S.r_pos; omega)
  letI : CompactSpace (DM.PointedClasses 0 (2 + S.r)) := atlas.2.2.1
  letI : FirstCountableTopology (DM.PointedClasses 0 (2 + S.r)) :=
    ⟨fun z => Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated⟩
  obtain ⟨z, -, ψ, hψ, hz⟩ := isCompact_univ.tendsto_subseq
    (fun m => Set.mem_univ ((S.L (φ m)).point (q m)))
  have hb : DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + S.r)) z =
      DM.DMcoarsePoint _ Dom.L_lim.markedCurve := by
    rw [Dom.base_eq]
    exact tendsto_nhds_unique ((atlas.2.2.2.2.1.tendsto z).comp hz)
      (S.conv.comp (hφ.comp hψ.tendsto_atTop))
  obtain ⟨p, hp⟩ := (atlas.2.2.2.2.2.2.2 Dom.L_lim.markedCurve).2.1 ⟨z, hb⟩
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep (Dom.L_lim.presentation.curve p)
  refine ⟨q₀, ψ, hψ, ?_⟩
  have he : Dom.L_lim.point q₀ = z := by
    change Dom.tree.curveMk q₀ = _ at hq₀
    unfold FloerAuxMarks.point
    rw [hq₀, Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val hp
  rw [he]
  exact hz

theorem point_cases (Dom : FloerDomainLimit S) (q : Dom.tree.Preimage) :
    (∃ i, q ∈ Dom.tree.puncturedNorm i) ∨
      (∃ j, Dom.L_lim.point q = atMark Dom j) := by
  let i := Dom.tree.pieceOf q.1
  by_cases hn : q = Dom.tree.negPoint i
  · exact Or.inr ⟨_, congrArg Dom.L_lim.point hn |>.trans (negPoint_eq Dom i)⟩
  by_cases hp : q = Dom.tree.posPoint i
  · exact Or.inr ⟨_, congrArg Dom.L_lim.point hp |>.trans (posPoint_eq Dom i)⟩
  exact Or.inl ⟨i, rfl, by simp [hn, hp]⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

