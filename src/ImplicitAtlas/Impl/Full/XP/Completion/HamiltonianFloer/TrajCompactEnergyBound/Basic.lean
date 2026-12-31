import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.EnergyAssemble
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.MetricHelper

/-!
# Uniform Total Energy Bound for Floer Trajectories (Pardon §C.1)

Assembles `TrajCompactEnergyBoundStep` by comparing any Floer trajectory `a` against a fixed
reference trajectory `a₀` with the same capped endpoints `γm`, `γp`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.BubbleArea
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SmoothRetract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CollarArea
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TameBounds
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.HamEndLimit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceApprox
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TrajHomology
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.EnergyAssemble

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.Basic

private lemma total_energy_le_of_rect_bound {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (B : ℝ)
    (hN_bound : ∀ N : ℕ,
      (∑ i : Fin k, ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ),
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2)) +
      (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
        bubbleBranchEnergyOn σ a.toData c Set.univ) ≤ ENNReal.ofReal B) :
    floerTotalEnergy σ a.toData ≤ ENNReal.ofReal B := by
  change (∑ i : Fin k, mainPieceFloerEnergyOn σ a.toData i Set.univ) +
    (∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      bubbleBranchEnergyOn σ a.toData c Set.univ) ≤ ENNReal.ofReal B
  have hmain_eq : ∀ i : Fin k, mainPieceFloerEnergyOn σ a.toData i Set.univ =
      ⨆ N : ℕ, ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ),
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) := fun i => by
    apply le_antisymm
    · exact mainPieceFloerEnergyOn_univ_le_of_seq a i (fun N => -(N : ℝ)) (fun N => (N : ℝ))
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
        (Eventually.of_forall fun N => le_iSup (fun N : ℕ =>
          ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ),
            ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2)) N)
    · refine iSup_le fun N => ?_
      have hsub : Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ) ⊆
          {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
            (a.toData.tree.main i, ((a.toData.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈
              (Set.univ : Set a.toData.tree.Preimage)} := fun q hq => ⟨hq.1, Set.mem_univ _⟩
      exact MeasureTheory.lintegral_mono_set hsub
  simp_rw [hmain_eq]
  let f : Fin k → ℕ → ℝ≥0∞ := fun i N =>
    ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ),
      ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2)
  have hf : ∀ i, Monotone (f i) := fun i a₁ a₂ h12 =>
    MeasureTheory.lintegral_mono_set (Set.prod_mono Subset.rfl
      (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h12)) (Nat.cast_le.mpr h12)))
  have hsum_iSup : ∀ s : Finset (Fin k),
      (∑ i ∈ s, ⨆ N : ℕ, f i N) ≤ ⨆ N : ℕ, ∑ i ∈ s, f i N := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (add_le_add_left ih _) ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun N₁ => ?_
      rw [ENNReal.add_iSup]; refine iSup_le fun N₂ => ?_
      refine le_trans ?_ (le_iSup (fun N => ∑ i ∈ insert a s, f i N) (max N₁ N₂))
      rw [Finset.sum_insert ha]
      exact add_le_add (hf a (le_max_left N₁ N₂)) (Finset.sum_le_sum fun i _ => hf i (le_max_right N₁ N₂))
  refine le_trans (add_le_add_right (hsum_iSup Finset.univ) _) ?_
  rw [ENNReal.iSup_add]; exact iSup_le hN_bound

private lemma proved_metric {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [CompactSpace X] [SecondCountableTopology X]
    (M : GW.ClosedSymplectic E X) (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) {k₀ : ℕ} (a₀ : FloerTrajectory σ γm γp k₀) :
    ∃ Emax : ℝ≥0, ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k),
      floerTotalEnergy σ a.toData ≤ Emax := by
  haveI : Nonempty X := ⟨γm.loop 0⟩
  obtain ⟨gX, _⟩ := Mesh.exists_good (V := E) (M := X) 1 one_pos
  obtain ⟨R⟩ := exists_smoothRetract E X M
  obtain ⟨F, C_H, hF, hFeq, hCH, hFbd⟩ := exists_hamiltonian_rep_and_bound (M := M) σ
  obtain ⟨K_E, M_X, hKE, hMX, htame, hham⟩ := exists_embed_tame_and_ham_bounds M R σ
  obtain ⟨C_col, hCcol, hcol⟩ := exists_collar_area_const M R
  have h0_ex : ∀ j : Fin k₀, ∃ R₁ R₂ : ℝ, R₁ ≤ -1 ∧ 1 ≤ R₂ ∧ R₁ < 0 ∧ 0 < R₂ ∧
      (∀ᶠ m in atTop,
        |ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a₀ j) (-1) 1))) -
          ((∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
              diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
            loopBdVal M gX m (fun t => (a₀.building.orbit j.succ).angleLoop (t : AN.AngleCircle)) -
            loopBdVal M gX m (fun t => (a₀.building.orbit j.castSucc).angleLoop (t : AN.AngleCircle)))| ≤
          1 / ((k₀ : ℝ) + 1)) := fun j => by
    obtain ⟨R₁, R₂, h1, h2, h3, h4, h5, _, _⟩ :=
      exists_good_slice_pair gX R hKE hCcol htame hham hcol a₀ j 1 (η := 1 / ((k₀ : ℝ) + 1)) (by positivity)
    exact ⟨R₁, R₂, h1, h2, h3, h4, h5⟩
  choose R₁₀ R₂₀ _ _ _ _ h0_ev using h0_ex
  let A₀ : ℝ :=
    (∑ j : Fin k₀, ∫ s in R₁₀ j..R₂₀ j, ∫ t in (0 : ℝ)..(2 * Real.pi),
      diskDensity M (mainCylC a₀ j) ⟨s, t⟩) +
    ∑ c ∈ Finset.univ.filter (fun c : a₀.tree.Branch => c ≠ a₀.tree.main (a₀.tree.pieceOf c)),
      if h : c ≠ a₀.tree.main (a₀.tree.pieceOf c) then
        omegaVal M gX (relClass
          (pushChain ⟨a₀.building.map (a₀.tree.pieceOf c) c,
            (bubble_smooth_and_cr a₀ c h).1.continuous⟩ 2 sphereParamCycle)
          (pushChain_relCycles _ (fun _ h0 => h0.elim) 2 sphereParamCycle_mem_cycles))
      else 0
  let Hdiff : ℝ := hamOrbitInt σ (Fin.last n) γp - hamOrbitInt σ 0 γm
  let Cdiff : ℝ := coordSum (AN.FloerSimplex.vertex (Fin.last n)) -
    coordSum (AN.FloerSimplex.vertex (0 : Fin (n + 1)))
  let B : ℝ := max (A₀ + 2 + (Hdiff + 1) + C_H * (Cdiff + 1)) 0
  refine ⟨Real.toNNReal B, fun k a => ?_⟩
  change floerTotalEnergy σ a.toData ≤ ENNReal.ofReal B
  have hN := rect_energy_le_bound gX R hF hFeq hCH hFbd hKE hCcol htame hham hcol a a₀ R₁₀ R₂₀ h0_ev
  exact total_energy_le_of_rect_bound a B hN

private lemma proved_top (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [tX : TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) :
    ∃ Emax : ℝ≥0, ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k),
      floerTotalEnergy σ a.toData ≤ Emax := by
  rcases Classical.em (∃ (k : ℕ), Nonempty (FloerTrajectory σ γm γp k)) with ⟨k₀, ⟨a₀⟩⟩ | hex
  · obtain ⟨m, hm, hsc⟩ :=
      MetricHelper.exists_metric_of_compact_manifold E X M.hausdorff M.compact
    cases hm
    exact @proved_metric E X _ _ _ m _ M.symp.manifold M.compact hsc M n σ γm γp k₀ a₀
  · exact ⟨0, fun k a => (hex ⟨k, ⟨a⟩⟩).elim⟩

/-- Main theorem proving `TrajCompactEnergyBoundStep`. -/
theorem proved : ImplicitAtlas.Full.HF.TrajCompactEnergySplit.TrajCompactEnergyBoundStep :=
  fun _ _ _ E _ _ _ X _ _ M n σ γm γp => proved_top E X M n σ γm γp

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.Basic
end
