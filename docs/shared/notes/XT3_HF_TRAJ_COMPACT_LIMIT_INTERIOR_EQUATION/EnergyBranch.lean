import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.Setup

/-!
# Energy Monotonicity/Superadditivity and Branch-Point Validity

Helper lemmas for `floerEnergyOn` on pairwise disjoint closed subsets and for certifying that
non-branch, non-endpoint preimages lie in `AN.cylinderDomain`.
-/

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking

section EnergyHelpers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

theorem floerEnergyOn_mono {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    {A B : Set a.tree.Preimage} (hAB : A ⊆ B) :
    floerEnergyOn σ a A ≤ floerEnergyOn σ a B := by
  unfold floerEnergyOn
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun c _ => ?_)
  · exact lintegral_mono_set fun q hq => ⟨hq.1, hAB hq.2⟩
  · exact GW.GromovBubbling.Limit.surfaceEnergy_mono _ _ fun x hx => hAB hx

theorem floerEnergyOn_le_activity {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (A : Set a.tree.Preimage) :
    floerEnergyOn σ a A ≤ floerActivityOn σ a A :=
  le_self_add

theorem floerEnergyOn_le_total {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (A : Set a.tree.Preimage) :
    floerEnergyOn σ a A ≤ floerTotalEnergy σ a :=
  floerEnergyOn_mono a (subset_univ A)

private lemma sum_lintegral_disj_le {ι : Type*} (s : Finset ι)
    (dom : ι → Set (ℝ × ℝ)) (B : Set (ℝ × ℝ))
    (hdisj : (s : Set ι).PairwiseDisjoint dom)
    (hmeas : ∀ j ∈ s, MeasurableSet (dom j))
    (hsub : ∀ j ∈ s, dom j ⊆ B) (g : ℝ × ℝ → ℝ≥0∞) :
    ∑ j ∈ s, ∫⁻ q in dom j, g q ≤ ∫⁻ q in B, g q := by
  rw [← lintegral_biUnion_finset hdisj hmeas g]
  exact lintegral_mono_set (iUnion₂_subset hsub)

theorem sum_floerEnergyOn_le {ι : Type*} {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (s : Finset ι) (A : ι → Set a.tree.Preimage)
    (hA : (s : Set ι).PairwiseDisjoint A)
    (hA_closed : ∀ j ∈ s, IsClosed (A j)) :
    ∑ j ∈ s, floerEnergyOn σ a (A j) ≤ floerTotalEnergy σ a := by
  unfold floerTotalEnergy floerEnergyOn
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := s), Finset.sum_comm (s := s)]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun c _ => ?_)
  · unfold mainPieceFloerEnergyOn
    let f : ℝ × ℝ → a.tree.Preimage := fun q =>
      (a.tree.main i, liftC a.tree i ⟨q.2, q.1⟩)
    have hf_cont : Continuous f := by
      refine continuous_const.prod_mk ?_
      have harg : Continuous (fun q : ℝ × ℝ => (⟨q.2, q.1⟩ : ℂ)) := by
        have h1 : (fun q : ℝ × ℝ => (⟨q.2, q.1⟩ : ℂ)) =
            fun q => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I := by
          funext q; apply Complex.ext <;> simp
        rw [h1]
        exact (Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      exact (liftC_contMDiff a.tree i).continuous.comp harg
    let dom : ι → Set (ℝ × ℝ) := fun j =>
      {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ A j}
    have hdisj : (s : Set ι).PairwiseDisjoint dom := by
      intro x hx y hy hxy
      show Disjoint (dom x) (dom y)
      rw [Set.disjoint_left]
      intro q hqx hqy
      exact Set.disjoint_left.1 (hA hx hy hxy) hqx.2 hqy.2
    have hmeas : ∀ j ∈ s, MeasurableSet (dom j) := by
      intro j hj
      have hdom_eq : dom j = (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.univ) ∩ f ⁻¹' A j := by
        ext q
        simp [dom, f, liftC]
      rw [hdom_eq]
      exact (measurableSet_Ico.prod MeasurableSet.univ).inter
        ((hA_closed j hj).preimage hf_cont).measurableSet
    let B : Set (ℝ × ℝ) :=
      {q | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
        (a.tree.main i, ((a.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈ Set.univ}
    exact sum_lintegral_disj_le s dom B hdisj hmeas (fun j _ q hq => ⟨hq.1, mem_univ _⟩) _
  · unfold bubbleBranchEnergyOn
    refine GW.GromovBubbling.Limit.sum_surfaceEnergy_le
      (S := AN.riemannSphereSurface)
      (tameJAt σ (a.line.line (a.tree.pieceOf c) (a.tree.cylinder (a.tree.pieceOf c) c default).2))
      (a.building.map (a.tree.pieceOf c) c) s
      (fun j => {x : AN.RiemannSphere | (c, x) ∈ A j}) ?_
      {x : AN.RiemannSphere | (c, x) ∈ Set.univ} (fun _ _ _ _ => mem_univ _)
    intro x hx y hy hxy
    show Disjoint {z : AN.RiemannSphere | (c, z) ∈ A x} {z : AN.RiemannSphere | (c, z) ∈ A y}
    rw [Set.disjoint_left]
    intro z hzx hzy
    exact Set.disjoint_left.1 (hA hx hy hxy) hzx hzy

end EnergyHelpers

section BranchHelpers

theorem mem_cylinderDomain_of_not_branch_of_ne_ends
    {k r : ℕ} {T : AN.FloerCylinderTree k} (L : FloerAuxMarks T r)
    {P : DM.CurvePatch 0 (2 + r)} {b : P.B}
    (e : GW.MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    {p : (P.obj b).val.curve.N} (hp : p ∉ (P.obj b).val.curve.branchPoints)
    (h0 : GW.GromovBubbling.Limit.pt P b p ≠ P.F.mark ⟨0, by omega⟩ b)
    (h1 : GW.GromovBubbling.Limit.pt P b p ≠ P.F.mark ⟨1, by omega⟩ b) :
    let q := L.presentation.normal (e.lift p)
    q.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1 := by
  intro q
  by_contra hnot
  set i := T.pieceOf q.1
  have hmain : q.1 = T.main i ∧ (q.2 = T.negEnd i ∨ q.2 = T.posEnd i) := by
    unfold AN.cylinderDomain at hnot
    split_ifs at hnot with hc
    · exact ⟨hc, or_iff_not_imp_left.mpr (by simpa [Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hnot)⟩
    · exact absurd (mem_univ _) hnot
  have hmark_eq : ∀ (j : Fin 2) (hjn : j.val < 2 + r),
      L.markedCurve.val.mark ⟨j.val, hjn⟩ = L.presentation.marked.mark j := by
    intro j hjn
    change (Sum.elim L.presentation.marked.mark L.y (finSumFinEquiv.symm ⟨j.val, hjn⟩)) = _
    have hs : finSumFinEquiv.symm ⟨j.val, hjn⟩ = Sum.inl j := by
      apply finSumFinEquiv.injective
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.castAdd]
      exact Fin.ext rfl
    rw [hs]
    rfl
  have hpt_of_curveMk : ∀ (j : Fin 2) (hjn : j.val < 2 + r),
      T.curveMk q = L.presentation.curve (L.presentation.marked.mark j) →
      GW.GromovBubbling.Limit.pt P b p = P.F.mark ⟨j.val, hjn⟩ b := by
    intro j hjn hq_eq
    have hν : L.markedCurve.val.curve.ν (e.lift p) = L.markedCurve.val.mark ⟨j.val, hjn⟩ := by
      rw [hmark_eq j hjn]
      apply L.presentation.curve.injective
      exact (L.presentation.commute (e.lift p)).trans hq_eq
    have heν : e.hom ((P.obj b).val.curve.ν p) = e.hom ((P.obj b).val.mark ⟨j.val, hjn⟩) := by
      rw [e.hom_ν, e.hom_mark]
      exact hν
    have hνp : (P.obj b).val.curve.ν p = (P.obj b).val.mark ⟨j.val, hjn⟩ :=
      e.hom.injective heν
    unfold GW.GromovBubbling.Limit.pt
    rw [hνp, P.mark]
  have hbranch_of_other : ∀ q' : T.Preimage, q' ≠ q → T.curveMk q' = T.curveMk q → False := by
    intro q' hne hck
    let p' := e.lift.symm (L.presentation.normal.symm q')
    refine hp ⟨p', fun hpp => hne ?_, ?_⟩
    · have : e.lift p' = e.lift p := congrArg e.lift hpp.symm
      rw [Diffeomorph.apply_symm_apply] at this
      have := congrArg L.presentation.normal this
      rw [Homeomorph.apply_symm_apply] at this
      exact this
    · apply e.hom.injective
      rw [e.hom_ν, e.hom_ν]
      apply L.presentation.curve.injective
      change L.presentation.curve (L.presentation.marked.curve.ν (e.lift p)) =
        L.presentation.curve (L.presentation.marked.curve.ν (e.lift p'))
      rw [L.presentation.commute, L.presentation.commute]
      have hp' : L.presentation.normal (e.lift p') = q' := by
        simp [p']
      rw [hp']
      exact hck.symm
  rcases hmain.2 with hneg | hpos
  · have hq : q = T.negPoint i := Prod.ext hmain.1 hneg
    by_cases hi0 : i.val = 0
    · have hk0 : 0 < k := by have := T.one_le; omega
      have hi : i = ⟨0, hk0⟩ := Fin.ext hi0
      apply h0
      refine hpt_of_curveMk 0 (by omega) ?_
      rw [L.presentation.minus, hq, hi]
      simp [AN.FloerCylinderTree.markPoint, hk0]
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      let i' : Fin k := ⟨i.val - 1, by omega⟩
      have hi'_lt : i'.val + 1 < k := by show i.val - 1 + 1 < k; omega
      have hi'_succ : (⟨i'.val + 1, hi'_lt⟩ : Fin k) = i :=
        Fin.ext (by show i.val - 1 + 1 = i.val; omega)
      refine hbranch_of_other (T.posPoint i') ?_ ?_
      · intro h
        rw [hq] at h
        have hval : i'.val = i.val := congrArg Fin.val (T.main_injective (congrArg Prod.fst h))
        dsimp only [i'] at hval
        omega
      · rw [hq, ← hi'_succ]
        exact T.curveMk_posPoint_eq_negPoint i' hi'_lt
  · have hq : q = T.posPoint i := Prod.ext hmain.1 hpos
    by_cases hilast : i.val + 1 < k
    · let i' : Fin k := ⟨i.val + 1, hilast⟩
      refine hbranch_of_other (T.negPoint i') ?_ ?_
      · intro h
        rw [hq] at h
        have hval : i'.val = i.val := congrArg Fin.val (T.main_injective (congrArg Prod.fst h))
        dsimp only [i'] at hval
        omega
      · rw [hq]
        exact (T.curveMk_posPoint_eq_negPoint i hilast).symm
    · have hi : i = ⟨k - 1, by have := T.one_le; omega⟩ :=
        Fin.ext (by show i.val = k - 1; omega)
      apply h1
      refine hpt_of_curveMk 1 (by omega) ?_
      rw [L.presentation.plus, hq, hi]
      simp [AN.FloerCylinderTree.markPoint]

end BranchHelpers

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
