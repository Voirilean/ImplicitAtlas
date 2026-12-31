import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Homology
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Genus0Universal
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov

/-!
# Pulling Back Additional Auxiliary Marks Along `wholeGraph` Convergence

Given a rigid auxiliary marking `L₀ : FloerAuxMarks b₀.tree r`, an extension
`L₀_ext : FloerAuxMarks b₀.tree (r + r')` on the same presentation agreeing with `L₀` on the first
`r` marks, and a sequence `(a m, L_seq m)` whose `wholeGraph` converges in Hausdorff distance to
`b₀.toData.wholeGraph D L₀`:
1. `addOneMark_converge`: adding one smooth unmarked point `y₀` of `L₀.markedCurve` pulls back to
   eventually legal smooth unmarked points `z m` on `(L_seq m).markedCurve`, preserving
   `wholeGraph` Hausdorff convergence at level `r + 1` (via `Genus0Universal.addMark_genus0`).
2. `pullback_aux_marks_converge`: induction on `r'` yields eventually legal extended markings
   `L_ext m : FloerAuxMarks (a m).1.2.tree (r + r')` whose `wholeGraph` converges in Hausdorff
   distance to `b₀.toData.wholeGraph D L₀_ext`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

section AddMarksConverge

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Adding one smooth unmarked point `x` to a `FloerAuxMarks T r` yields `FloerAuxMarks T (r + 1)`
with `y = Fin.snoc L.y x`. -/
def snocAuxMark {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (x : L.presentation.marked.curve.C)
    (hx_node : x ∉ L.markedCurve.val.curve.nodes)
    (hx_mark : x ∉ Set.range L.markedCurve.val.mark) :
    FloerAuxMarks T (r + 1) :=
  let y1 : Fin (r + 1) → L.presentation.marked.curve.C := Fin.snoc (α := fun _ => _) L.y x
  have hmarks_eq : ∀ i : Fin ((2 + r) + 1),
      (Sum.elim L.presentation.marked.mark y1 ∘ finSumFinEquiv.symm) i =
        (addMark L.markedCurve x hx_node hx_mark).mark i := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      have harg : finSumFinEquiv (Sum.inr (Fin.last r) : Fin 2 ⊕ Fin (r + 1)) = Fin.last (2 + r) := by
        apply Fin.ext; simp [Fin.last]
      rw [← harg, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      simp [y1, addMark]
    | cast j =>
      obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
      simp only [addMark, Fin.snoc_castSucc]
      cases sj with
      | inl m =>
        have harg : finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin (r + 1)) =
            (finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin r)).castSucc := by
          apply Fin.ext; simp
        rw [← harg, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        simp [FloerAuxMarks.markedCurve, DM.addMarks]
      | inr t =>
        have harg : finSumFinEquiv (Sum.inr t.castSucc : Fin 2 ⊕ Fin (r + 1)) =
            (finSumFinEquiv (Sum.inr t : Fin 2 ⊕ Fin r)).castSucc := by
          apply Fin.ext; simp
        rw [← harg, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        simp [y1, FloerAuxMarks.markedCurve, DM.addMarks]
  have hlegal1 : GW.legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.presentation.marked.mark y1 ∘ finSumFinEquiv.symm) := by
    have hfun : (Sum.elim L.presentation.marked.mark y1 ∘ finSumFinEquiv.symm) =
        (addMark L.markedCurve x hx_node hx_mark).mark := funext hmarks_eq
    rw [hfun]
    exact (addMark L.markedCurve x hx_node hx_mark).legal
  have hstab1 : DM.IsStable (DM.markedRelation 0 (2 + (r + 1)))
      (DM.addMarks L.presentation.marked (r + 1) y1 hlegal1) := by
    have hfin : Finite (DM.automorphismGroup (DM.markedRelation 0 ((2 + r) + 1))
        (addMark L.markedCurve x hx_node hx_mark)) :=
      stable_addMark L.markedCurve x hx_node hx_mark
    let f : DM.automorphismGroup (DM.markedRelation 0 (2 + (r + 1)))
          (DM.addMarks L.presentation.marked (r + 1) y1 hlegal1) →
        DM.automorphismGroup (DM.markedRelation 0 ((2 + r) + 1))
          (addMark L.markedCurve x hx_node hx_mark) := fun σ =>
      ⟨σ.1, by
        obtain ⟨e, he⟩ := Set.mem_range.mp σ.2.1
        let e' : GW.MarkedCurve.Iso
            (addMark L.markedCurve x hx_node hx_mark)
            (addMark L.markedCurve x hx_node hx_mark) :=
          { lift := e.lift
            hom := e.hom
            hom_ν := e.hom_ν
            hom_mark := fun i => by
              rw [← hmarks_eq i]
              exact e.hom_mark i }
        refine ⟨Set.mem_range.mpr ⟨e', he⟩, fun i => ?_⟩
        change σ.1 ((addMark L.markedCurve x hx_node hx_mark).mark i) =
            (addMark L.markedCurve x hx_node hx_mark).mark i
        have hσm : σ.1 ((Sum.elim L.presentation.marked.mark y1 ∘ finSumFinEquiv.symm) i) =
            (Sum.elim L.presentation.marked.mark y1 ∘ finSumFinEquiv.symm) i := σ.2.2 i
        rw [← hmarks_eq i]
        exact hσm⟩
    exact Finite.of_injective f (fun a b hab => Subtype.ext (by
      have h := congrArg Subtype.val hab
      exact h))
  { positive := Nat.succ_pos r
    presentation := L.presentation
    y := y1
    legal := hlegal1
    stable := hstab1 }

private lemma snocAuxMark_intoUniversal {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (x : L.presentation.marked.curve.C)
    (hx_node : x ∉ L.markedCurve.val.curve.nodes)
    (hx_mark : x ∉ Set.range L.markedCurve.val.mark)
    (w : L.presentation.marked.curve.C) :
    GW.intoUniversal (snocAuxMark L x hx_node hx_mark).markedCurve w =
      GW.intoUniversal ⟨addMark L.markedCurve x hx_node hx_mark,
        stable_addMark L.markedCurve x hx_node hx_mark⟩ w := by
  have hmarks_eq : ∀ i : Fin ((2 + r) + 1),
      (snocAuxMark L x hx_node hx_mark).markedCurve.val.mark i =
        (addMark L.markedCurve x hx_node hx_mark).mark i := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      have harg : finSumFinEquiv (Sum.inr (Fin.last r) : Fin 2 ⊕ Fin (r + 1)) = Fin.last (2 + r) := by
        apply Fin.ext; simp [Fin.last]
      show (Sum.elim L.presentation.marked.mark (Fin.snoc L.y x) ∘ finSumFinEquiv.symm)
          (Fin.last (2 + r)) = _
      rw [← harg, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      simp [addMark]
    | cast j =>
      obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
      show (Sum.elim L.presentation.marked.mark (Fin.snoc L.y x) ∘ finSumFinEquiv.symm)
          (finSumFinEquiv sj).castSucc = _
      simp only [addMark, Fin.snoc_castSucc]
      cases sj with
      | inl m =>
        have harg : finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin (r + 1)) =
            (finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin r)).castSucc := by
          apply Fin.ext; simp
        rw [← harg, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        simp [FloerAuxMarks.markedCurve, DM.addMarks]
      | inr t =>
        have harg : finSumFinEquiv (Sum.inr t.castSucc : Fin 2 ⊕ Fin (r + 1)) =
            (finSumFinEquiv (Sum.inr t : Fin 2 ⊕ Fin r)).castSucc := by
          apply Fin.ext; simp
        rw [← harg, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        simp [FloerAuxMarks.markedCurve, DM.addMarks]
  let hiso : GW.MarkedCurve.Iso
      (snocAuxMark L x hx_node hx_mark).markedCurve.val
      (addMark L.markedCurve x hx_node hx_mark) :=
    { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) L.presentation.marked.curve.N ω
      hom := Equiv.refl L.presentation.marked.curve.C
      hom_ν := fun _ => rfl
      hom_mark := fun i => hmarks_eq i }
  exact Quotient.sound ⟨hiso.hom, Set.mem_range.mpr ⟨hiso, rfl⟩, hiso.hom_mark, rfl⟩

private lemma snocAuxMark_rigid {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (hRig : L.Rigid) (x : L.presentation.marked.curve.C)
    (hx_node : x ∉ L.markedCurve.val.curve.nodes)
    (hx_mark : x ∉ Set.range L.markedCurve.val.mark) :
    (snocAuxMark L x hx_node hx_mark).Rigid := by
  refine ⟨fun σ₁ σ₂ => ?_⟩
  have hres : ∀ σ : DM.automorphismGroup (DM.markedRelation 0 (2 + (r + 1)))
      (snocAuxMark L x hx_node hx_mark).markedCurve.val,
      ∃ τ : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) L.markedCurve.val, τ.1 = σ.1 := by
    intro σ
    obtain ⟨e, he⟩ := Set.mem_range.mp σ.2.1
    let e₀ : GW.MarkedCurve.Iso L.markedCurve.val L.markedCurve.val :=
      { lift := e.lift
        hom := e.hom
        hom_ν := e.hom_ν
        hom_mark := fun u => by
          obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
          have hu := e.hom_mark (finSumFinEquiv su).castSucc
          cases su with
          | inl m =>
            have harg : finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin (r + 1)) =
                (finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin r)).castSucc := by apply Fin.ext; simp
            rw [← harg] at hu
            simpa [snocAuxMark, FloerAuxMarks.markedCurve, DM.addMarks] using hu
          | inr t =>
            have harg : finSumFinEquiv (Sum.inr t.castSucc : Fin 2 ⊕ Fin (r + 1)) =
                (finSumFinEquiv (Sum.inr t : Fin 2 ⊕ Fin r)).castSucc := by apply Fin.ext; simp
            rw [← harg] at hu
            simpa [snocAuxMark, FloerAuxMarks.markedCurve, DM.addMarks] using hu }
    exact ⟨DM.autToMarkedAut 0 (2 + r) L.markedCurve.val e₀, he⟩
  obtain ⟨τ₁, hτ₁⟩ := hres σ₁
  obtain ⟨τ₂, hτ₂⟩ := hres σ₂
  exact Subtype.ext (hτ₁.symm.trans ((congrArg Subtype.val (@Subsingleton.elim _ hRig τ₁ τ₂)).trans hτ₂))

/-- Every point of `a.wholeGraph D L` has a preimage witness in `L.presentation.marked.curve.C`
that carries the same observation coordinate to `snocAuxMark L x`. -/
private lemma wholeGraph_mem_correspondence {k r : ℕ}
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    (x : L.presentation.marked.curve.C)
    (hx_node : x ∉ L.markedCurve.val.curve.nodes)
    (hx_mark : x ∉ Set.range L.markedCurve.val.mark)
    {g : GraphSpace X n} {u : DM.PointedClasses 0 (2 + r)}
    (hmem : (g, u) ∈ a.wholeGraph D L) :
    ∃ w : L.presentation.marked.curve.C,
      u = GW.intoUniversal L.markedCurve w ∧
      (g, GW.intoUniversal (snocAuxMark L x hx_node hx_mark).markedCurve w) ∈
        a.wholeGraph D (snocAuxMark L x hx_node hx_mark) := by
  rw [wholeGraph_eq_union D hCF a L] at hmem
  rcases hmem with ⟨q, hqp, hpair⟩ | hmem_end
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨L.presentation.curve.symm (a.tree.curveMk q), rfl, ?_⟩
    rw [wholeGraph_eq_union D hCF a (snocAuxMark L x hx_node hx_mark)]
    exact Or.inl ⟨q, hqp, rfl⟩
  · rw [Set.mem_iUnion] at hmem_end
    obtain ⟨j, t, hpair⟩ := hmem_end
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨L.presentation.curve.symm (a.tree.markPoint j), rfl, ?_⟩
    rw [wholeGraph_eq_union D hCF a (snocAuxMark L x hx_node hx_mark)]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, t, rfl⟩)

/-- Reverse correspondence: every point of `a.wholeGraph D (snocAuxMark L x ...)` projects to
`a.wholeGraph D L` via the same underlying curve point `w`. -/
private lemma wholeGraph_snoc_mem_correspondence {k r : ℕ}
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    (x : L.presentation.marked.curve.C)
    (hx_node : x ∉ L.markedCurve.val.curve.nodes)
    (hx_mark : x ∉ Set.range L.markedCurve.val.mark)
    {g : GraphSpace X n} {u : DM.PointedClasses 0 (2 + (r + 1))}
    (hmem : (g, u) ∈ a.wholeGraph D (snocAuxMark L x hx_node hx_mark)) :
    ∃ w : L.presentation.marked.curve.C,
      u = GW.intoUniversal (snocAuxMark L x hx_node hx_mark).markedCurve w ∧
      (g, GW.intoUniversal L.markedCurve w) ∈ a.wholeGraph D L := by
  rw [wholeGraph_eq_union D hCF a (snocAuxMark L x hx_node hx_mark)] at hmem
  rcases hmem with ⟨q, hqp, hpair⟩ | hmem_end
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨L.presentation.curve.symm (a.tree.curveMk q), rfl, ?_⟩
    rw [wholeGraph_eq_union D hCF a L]
    exact Or.inl ⟨q, hqp, rfl⟩
  · rw [Set.mem_iUnion] at hmem_end
    obtain ⟨j, t, hpair⟩ := hmem_end
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    refine ⟨L.presentation.curve.symm (a.tree.markPoint j), rfl, ?_⟩
    rw [wholeGraph_eq_union D hCF a L]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, t, rfl⟩)

/-- Every smooth point of `L.presentation.marked.curve.C` avoiding the two Floer ends appears as
the universal-curve coordinate of some point in `b.toData.wholeGraph D L`. -/
private lemma exists_obs_of_smooth_unmarked {k r : ℕ}
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (b : FloerTrajectory σ γm γp k) (L : FloerAuxMarks b.tree r)
    (y : L.presentation.marked.curve.C)
    (hy_node : y ∉ L.markedCurve.val.curve.nodes)
    (hy_mark : y ∉ Set.range L.markedCurve.val.mark) :
    ∃ g : GraphSpace X n, (g, GW.intoUniversal L.markedCurve y) ∈ b.toData.wholeGraph D L := by
  obtain ⟨x, hx⟩ := L.presentation.marked.curve.ν_surjective y
  let q : b.tree.Preimage := L.presentation.normal x
  have hq_curve : L.presentation.curve.symm (b.tree.curveMk q) = y := by
    apply L.presentation.curve.injective
    rw [L.presentation.curve.apply_symm_apply, ← L.presentation.commute x, hx]
  have hpunc : trajPunctured b.toData q := by
    unfold trajPunctured AN.cylinderDomain
    dsimp only [FloerTrajectory.toData]
    split_ifs with hmain
    · rintro (hneg | hpos)
      · let i := b.tree.pieceOf q.1
        have hq_eq : q = b.tree.negPoint i := Prod.ext hmain hneg
        have hmk : b.tree.curveMk q = b.tree.markPoint i.castSucc := by
          rw [hq_eq]; exact curveMk_negPoint_eq_markPoint b.tree i
        by_cases hi0 : i.val = 0
        · have hi_eq : i.castSucc = 0 := Fin.ext hi0
          apply hy_mark
          refine ⟨finSumFinEquiv (Sum.inl (0 : Fin 2)), ?_⟩
          simp only [FloerAuxMarks.markedCurve, DM.addMarks, Function.comp_apply,
            Equiv.symm_apply_apply, Sum.elim_inl]
          apply L.presentation.curve.injective
          rw [L.presentation.minus, ← hi_eq, ← hmk, ← hq_curve, L.presentation.curve.apply_symm_apply]
        · let i' : Fin k := ⟨i.val - 1, by omega⟩
          have hi'_succ : i'.succ = i.castSucc := Fin.ext (by dsimp [i']; omega)
          have hpos : b.tree.curveMk (b.tree.posPoint i') = b.tree.curveMk q := by
            rw [curveMk_posPoint_eq_markPoint b.tree i', hi'_succ, hmk]
          have hne_q : b.tree.posPoint i' ≠ q := by
            intro h
            have h1 := b.tree.main_injective (congrArg Prod.fst (h.trans hq_eq))
            have h2 := congrArg Fin.val h1; dsimp [i'] at h2; omega
          apply hy_node
          refine ⟨L.presentation.normal.symm (b.tree.posPoint i'), x, fun h => hne_q ?_, ?_, hx⟩
          · have h1 := congrArg L.presentation.normal h
            rw [L.presentation.normal.apply_symm_apply] at h1
            exact h1
          · apply L.presentation.curve.injective
            change L.presentation.curve (L.presentation.marked.curve.ν (L.presentation.normal.symm (b.tree.posPoint i'))) =
              L.presentation.curve y
            rw [L.presentation.commute, L.presentation.normal.apply_symm_apply, hpos,
                ← L.presentation.commute x, hx]
      · let i := b.tree.pieceOf q.1
        have hq_eq : q = b.tree.posPoint i := Prod.ext hmain hpos
        have hmk : b.tree.curveMk q = b.tree.markPoint i.succ := by
          rw [hq_eq]; exact curveMk_posPoint_eq_markPoint b.tree i
        by_cases hil : i.val + 1 = k
        · have hi_eq : i.succ = Fin.last k := Fin.ext hil
          apply hy_mark
          refine ⟨finSumFinEquiv (Sum.inl (1 : Fin 2)), ?_⟩
          simp only [FloerAuxMarks.markedCurve, DM.addMarks, Function.comp_apply,
            Equiv.symm_apply_apply, Sum.elim_inl]
          apply L.presentation.curve.injective
          rw [L.presentation.plus, ← hi_eq, ← hmk, ← hq_curve]
          exact (L.presentation.curve.apply_symm_apply _).symm
        · let i' : Fin k := ⟨i.val + 1, by omega⟩
          have hi'_cast : i'.castSucc = i.succ := Fin.ext rfl
          have hneg : b.tree.curveMk (b.tree.negPoint i') = b.tree.curveMk q := by
            rw [curveMk_negPoint_eq_markPoint b.tree i', hi'_cast, hmk]
          have hne_q : b.tree.negPoint i' ≠ q := by
            intro h
            have h1 := b.tree.main_injective (congrArg Prod.fst (h.trans hq_eq))
            have h2 := congrArg Fin.val h1; dsimp [i'] at h2; omega
          apply hy_node
          refine ⟨L.presentation.normal.symm (b.tree.negPoint i'), x, fun h => hne_q ?_, ?_, hx⟩
          · have h1 := congrArg L.presentation.normal h
            rw [L.presentation.normal.apply_symm_apply] at h1
            exact h1
          · apply L.presentation.curve.injective
            change L.presentation.curve (L.presentation.marked.curve.ν (L.presentation.normal.symm (b.tree.negPoint i'))) =
              L.presentation.curve y
            rw [L.presentation.commute, L.presentation.normal.apply_symm_apply, hneg,
                ← L.presentation.commute x, hx]
    · trivial
  refine ⟨trajObs b.toData q, ?_⟩
  rw [wholeGraph_eq_union D hCF b.toData L]
  left
  refine ⟨q, hpunc, Prod.ext rfl ?_⟩
  show GW.intoUniversal L.markedCurve y = L.point q
  unfold FloerAuxMarks.point
  exact congrArg (GW.intoUniversal L.markedCurve) hq_curve.symm

/-- Single-step pullback: adding one smooth unmarked point `y₀` to rigid `L₀` pulls back to
eventually legal marks on `a m`, preserving `wholeGraph` Hausdorff convergence at level `r + 1`. -/
theorem addOneMark_converge
    {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (hCF : GW.ContinuousFibres C)
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    {k₀ r : ℕ} (b₀ : FloerTrajectory σ γm γp k₀) (L₀ : FloerAuxMarks b₀.tree r) (hL₀_rig : L₀.Rigid)
    (y₀ : L₀.presentation.marked.curve.C)
    (hy_node : y₀ ∉ L₀.markedCurve.val.curve.nodes)
    (hy_mark : y₀ ∉ Set.range L₀.markedCurve.val.mark)
    (a : ℕ → StableTrajectory σ γm γp)
    (L_seq : ∀ m, FloerAuxMarks (a m).1.2.tree r)
    (hClose : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
        ((a m).1.2.toData.wholeGraph D (L_seq m)) (b₀.toData.wholeGraph D L₀) ε) :
    ∃ (N : ℕ) (z : ∀ m, (L_seq m).presentation.marked.curve.C)
      (hz : ∀ m, N ≤ m → z m ∉ (L_seq m).markedCurve.val.curve.nodes ∧
        z m ∉ Set.range (L_seq m).markedCurve.val.mark),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ hm : N ≤ m,
        metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves (r + 1))
          ((a m).1.2.toData.wholeGraph D (snocAuxMark (L_seq m) (z m) (hz m hm).1 (hz m hm).2))
          (b₀.toData.wholeGraph D (snocAuxMark L₀ y₀ hy_node hy_mark)) ε := by
  subst hD
  have hr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; have := L₀.positive; omega
  have hr1 : DM.stableRange 0 (2 + (r + 1)) := by unfold DM.stableRange; omega
  letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := D.curves.points 0 (2 + r)
  letI : MetricSpace (DM.PointedClasses 0 (2 + (r + 1))) := D.curves.points 0 (2 + (r + 1))
  haveI : CompactSpace (DM.PointedClasses 0 (2 + r)) := (hData.atlas r hr).2.2.1
  haveI : CompactSpace (DM.PointedClasses 0 (2 + (r + 1))) := (hData.atlas (r + 1) hr1).2.2.1
  have hComp_GS_prod : CompactSpace (GraphSpace X n) := by
    letI : CompactSpace X := M.compact
    haveI : CompactSpace AN.AngleCircle := angleCircleHomeoCircle.symm.compactSpace
    haveI : CompactSpace (AN.FloerSimplex n) := by
      rw [← isCompact_iff_compactSpace]
      have h1 : AN.floerSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
        fun x hx i _ => hx.2 i
      have hclosed : IsClosed (AN.floerSimplex n) := by
        have hmono : IsClosed {x : Fin n → ℝ | Monotone x} := by
          have heq : {x : Fin n → ℝ | Monotone x} =
              ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j} := by
            ext x; simp [Monotone]
          rw [heq]
          exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le (continuous_apply i) (continuous_apply j)
        have hbd : IsClosed {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := by
          have heq : {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} =
              ⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j} ∩ {x : Fin n → ℝ | x j ≤ 1} := by
            ext x; simp
          rw [heq]
          exact isClosed_iInter fun j =>
            (isClosed_le continuous_const (continuous_apply j)).inter
              (isClosed_le (continuous_apply j) continuous_const)
        exact hmono.inter hbd
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed h1
    infer_instance
  have hFC_GS_prod : FirstCountableTopology (GraphSpace X n) := by
    have h1 : @FirstCountableTopology (GraphSpace X n)
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      letI : MetricSpace (GraphSpace X n) := D.metric
      exact @UniformSpace.firstCountableTopology _ D.metric.toPseudoMetricSpace.toUniformSpace inferInstance
    rwa [D.compatible] at h1
  have htop_prod : ∀ s,
      (FloerAuxMarks.productMetric D.metric D.curves s).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + s))
          inferInstance (D.curves.points 0 (2 + s)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    fun s => congrArg (fun τ => @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + s)) τ
      (D.curves.points 0 (2 + s)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) D.compatible
  -- Step 1: Pick `z m : (L_seq m).presentation.marked.curve.C` minimizing distance to `intoUniversal L₀ y₀`.
  obtain ⟨g₀, hg₀_mem⟩ := exists_obs_of_smooth_unmarked D hCF b₀ L₀ y₀ hy_node hy_mark
  have hex_min : ∀ m : ℕ, ∃ z : (L_seq m).presentation.marked.curve.C,
      ∀ w : (L_seq m).presentation.marked.curve.C,
        dist (GW.intoUniversal (L_seq m).markedCurve z) (GW.intoUniversal L₀.markedCurve y₀) ≤
          dist (GW.intoUniversal (L_seq m).markedCurve w) (GW.intoUniversal L₀.markedCurve y₀) := by
    intro m
    have hcomp_C : IsCompact (Set.univ : Set (L_seq m).presentation.marked.curve.C) := by
      letI : Fintype (a m).1.2.tree.Branch := Fintype.ofFinite _
      have hsurj : Function.Surjective (fun q : (a m).1.2.tree.Preimage =>
          (L_seq m).presentation.curve.symm ((a m).1.2.tree.curveMk q)) :=
        (L_seq m).presentation.curve.symm.surjective.comp Quot.exists_rep
      have hcont_q : Continuous (fun q : (a m).1.2.tree.Preimage =>
          (L_seq m).presentation.curve.symm ((a m).1.2.tree.curveMk q)) :=
        (L_seq m).presentation.curve.symm.continuous.comp continuous_quot_mk
      rw [← hsurj.range_eq]
      exact isCompact_range hcont_q
    have hcont : Continuous (fun w : (L_seq m).presentation.marked.curve.C =>
        dist (GW.intoUniversal (L_seq m).markedCurve w) (GW.intoUniversal L₀.markedCurve y₀)) :=
      (hCF 0 (2 + r) (L_seq m).markedCurve).dist continuous_const
    have hne : (Set.univ : Set (L_seq m).presentation.marked.curve.C).Nonempty :=
      ⟨(L_seq m).presentation.marked.mark 0, Set.mem_univ _⟩
    obtain ⟨z, _, hz_min⟩ := hcomp_C.exists_isMinOn hne hcont.continuousOn
    exact ⟨z, fun w => isMinOn_iff.mp hz_min w (Set.mem_univ w)⟩
  choose z hz_min using hex_min
  have hz_tend : Tendsto (fun m => GW.intoUniversal (L_seq m).markedCurve (z m))
      atTop (𝓝 (GW.intoUniversal L₀.markedCurve y₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hClose ε hε] with m hm
    obtain ⟨⟨g', u'⟩, hmem', hdist'⟩ := hm.2 (g₀, GW.intoUniversal L₀.markedCurve y₀) hg₀_mem
    have hu'_eq : ∃ w : (L_seq m).presentation.marked.curve.C,
        u' = GW.intoUniversal (L_seq m).markedCurve w := by
      rw [wholeGraph_eq_union D hCF (a m).1.2.toData (L_seq m)] at hmem'
      rcases hmem' with ⟨q, _, hpair⟩ | hmem_end
      · obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
        exact ⟨(L_seq m).presentation.curve.symm ((a m).1.2.tree.curveMk q), rfl⟩
      · rw [Set.mem_iUnion] at hmem_end
        obtain ⟨j, _, hpair⟩ := hmem_end
        obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
        exact ⟨(L_seq m).presentation.curve.symm ((a m).1.2.tree.markPoint j), rfl⟩
    obtain ⟨w, rfl⟩ := hu'_eq
    have hd_u : dist (GW.intoUniversal (L_seq m).markedCurve w)
        (GW.intoUniversal L₀.markedCurve y₀) < ε := by
      letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        FloerAuxMarks.productMetric D.metric D.curves r
      rw [dist_comm]
      exact lt_of_le_of_lt (le_max_right _ _) hdist'
    exact lt_of_le_of_lt (hz_min m w) hd_u
  -- Step 2: By `addMark_genus0`, `z m` is eventually smooth and unmarked on `(L_seq m).markedCurve`.
  have hev_legal : ∀ᶠ m in atTop,
      z m ∉ (L_seq m).markedCurve.val.curve.nodes ∧
      z m ∉ Set.range (L_seq m).markedCurve.val.mark :=
    eventually_smooth_unmarked_genus0 hData r hr L₀.markedCurve y₀ hy_node hy_mark
      (fun m => (L_seq m).markedCurve) z hz_tend
  rw [Filter.eventually_atTop] at hev_legal
  obtain ⟨N, hzN⟩ := hev_legal
  -- Step 3: Prove `wholeGraph` Hausdorff convergence at level `r + 1` by contradiction + subsequence!
  let L₁ := snocAuxMark L₀ y₀ hy_node hy_mark
  refine ⟨N, z, hzN, ?_⟩
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ m in atTop, ∃ hm : N ≤ m,
      ¬ metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves (r + 1))
        ((a m).1.2.toData.wholeGraph D (snocAuxMark (L_seq m) (z m) (hzN m hm).1 (hzN m hm).2))
        (b₀.toData.wholeGraph D L₁) ε := by
    simpa only [Filter.not_eventually, not_forall] using hnot
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hφ_N : ∀ j, N ≤ φ j := fun j => (hφ_bad j).choose
  have hφ_fail : ∀ j, ¬ metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves (r + 1))
      ((a (φ j)).1.2.toData.wholeGraph D
        (snocAuxMark (L_seq (φ j)) (z (φ j)) (hzN (φ j) (hφ_N j)).1 (hzN (φ j) (hφ_N j)).2))
      (b₀.toData.wholeGraph D L₁) ε := fun j => (hφ_bad j).choose_spec
  let L1_sub : ∀ j, FloerAuxMarks (a (φ j)).1.2.tree (r + 1) := fun j =>
    snocAuxMark (L_seq (φ j)) (z (φ j)) (hzN (φ j) (hφ_N j)).1 (hzN (φ j) (hφ_N j)).2
  haveI : CompactSpace (GraphSpace X n) := hComp_GS_prod
  haveI : FirstCountableTopology (GraphSpace X n) := hFC_GS_prod
  -- Either Half A or Half B fails infinitely often!
  have hor : ∀ j,
      (∃ p ∈ (a (φ j)).1.2.toData.wholeGraph D (L1_sub j),
        ∀ q ∈ b₀.toData.wholeGraph D L₁,
          @dist _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toDist p q ≥ ε) ∨
      (∃ q ∈ b₀.toData.wholeGraph D L₁,
        ∀ p ∈ (a (φ j)).1.2.toData.wholeGraph D (L1_sub j),
          @dist _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toDist p q ≥ ε) := by
    intro j
    have hf := hφ_fail j
    unfold metricGraphClose at hf
    push_neg at hf
    rcases Classical.em (∀ p ∈ (a (φ j)).1.2.toData.wholeGraph D (L1_sub j),
        ∃ q ∈ b₀.toData.wholeGraph D L₁,
          @dist _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toDist p q < ε) with h1 | h1
    · right
      obtain ⟨q, hq, hmin⟩ := hf h1
      exact ⟨q, hq, fun p hp => by
        letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + (r + 1))) :=
          FloerAuxMarks.productMetric D.metric D.curves (r + 1)
        rw [dist_comm]; exact hmin p hp⟩
    · left
      push_neg at h1
      exact h1
  have hfreq_or :
      (∃ᶠ j in atTop, ∃ p ∈ (a (φ j)).1.2.toData.wholeGraph D (L1_sub j),
        ∀ q ∈ b₀.toData.wholeGraph D L₁,
          @dist _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toDist p q ≥ ε) ∨
      (∃ᶠ j in atTop, ∃ q ∈ b₀.toData.wholeGraph D L₁,
        ∀ p ∈ (a (φ j)).1.2.toData.wholeGraph D (L1_sub j),
          @dist _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toDist p q ≥ ε) := by
    by_contra hboth
    push_neg at hboth
    obtain ⟨j, hj1, hj2⟩ :=
      ((Filter.not_frequently.mp hboth.1).and (Filter.not_frequently.mp hboth.2)).exists
    rcases hor j with hA | hB
    · exact hj1 hA
    · exact hj2 hB
  rcases hfreq_or with hfreqA | hfreqB
  · -- Half A: extract subsequence `ψ` with bad `p_j = (g_j, intoUniversal (L1_sub (ψ j)) w_j)`.
    obtain ⟨ψ, hψ_mono, hψ_A⟩ := Filter.extraction_of_frequently_atTop hfreqA
    let ρ := φ ∘ ψ
    have hρ_tend : Tendsto ρ atTop atTop := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    choose p hp_mem hp_far using hψ_A
    have hw_ex : ∀ j, ∃ w : (L_seq (ρ j)).presentation.marked.curve.C,
        (p j).2 = GW.intoUniversal (L1_sub (ψ j)).markedCurve w ∧
        ((p j).1, GW.intoUniversal (L_seq (ρ j)).markedCurve w) ∈
          (a (ρ j)).1.2.toData.wholeGraph D (L_seq (ρ j)) := fun j =>
      wholeGraph_snoc_mem_correspondence D hCF (a (ρ j)).1.2.toData (L_seq (ρ j))
        (z (ρ j)) (hzN (ρ j) (hφ_N (ψ j))).1 (hzN (ρ j) (hφ_N (ψ j))).2 (hp_mem j)
    choose w hw_eq hw_mem_r using hw_ex
    -- By compactness of `GraphSpace X n × PointedClasses 0 (2 + r)`, extract convergent subsequence of `((p j).1, intoUniversal (L_seq (ρ j)) (w j))`.
    let xSeq : ℕ → GraphSpace X n × DM.PointedClasses 0 (2 + r) := fun j =>
      ((p j).1, GW.intoUniversal (L_seq (ρ j)).markedCurve (w j))
    obtain ⟨⟨g_star, u_star⟩, _, τ, hτ_mono, hx_tend⟩ :=
      isCompact_univ.tendsto_subseq (x := xSeq) (fun _ => Set.mem_univ _)
    have hstar_mem : (g_star, u_star) ∈ b₀.toData.wholeGraph D L₀ := by
      have hx_tend_m : Tendsto (xSeq ∘ τ) atTop
          (@nhds _ (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (g_star, u_star)) := by
        rw [htop_prod r]; exact hx_tend
      letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        FloerAuxMarks.productMetric D.metric D.curves r
      letI : TopologicalSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      have hcl : IsClosed (b₀.toData.wholeGraph D L₀) := isClosed_closure
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro δ hδ
      have h1 : ∀ᶠ j in atTop, dist (xSeq (τ j)) (g_star, u_star) < δ / 2 :=
        (Metric.tendsto_nhds.mp hx_tend_m) (δ / 2) (half_pos hδ)
      have h2 : ∀ᶠ j in atTop,
          metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
            ((a (ρ (τ j))).1.2.toData.wholeGraph D (L_seq (ρ (τ j))))
            (b₀.toData.wholeGraph D L₀) (δ / 2) :=
        (hρ_tend.comp hτ_mono.tendsto_atTop).eventually (hClose (δ / 2) (half_pos hδ))
      obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
      obtain ⟨q, hq_mem, hq_dist⟩ := hj2.1 (xSeq (τ j)) (hw_mem_r (τ j))
      refine ⟨q, hq_mem, ?_⟩
      have hq_dist' : dist (xSeq (τ j)) q < δ / 2 := hq_dist
      calc dist (g_star, u_star) q
          ≤ dist (g_star, u_star) (xSeq (τ j)) + dist (xSeq (τ j)) q := dist_triangle _ _ _
        _ = dist (xSeq (τ j)) (g_star, u_star) + dist (xSeq (τ j)) q := by rw [dist_comm (g_star, u_star)]
        _ < δ / 2 + δ / 2 := add_lt_add hj1 hq_dist'
        _ = δ := add_halves δ
    obtain ⟨v_star, hv_eq, hv_mem1⟩ :=
      wholeGraph_mem_correspondence D hCF b₀.toData L₀ y₀ hy_node hy_mark hstar_mem
    -- Apply `addMark_genus0` along `ρ ∘ τ`!
    have hg_tend : Tendsto (fun j => (p (τ j)).1) atTop (𝓝 g_star) :=
      (continuous_fst.tendsto _).comp hx_tend
    have hu_tend : Tendsto (fun j => GW.intoUniversal (L_seq (ρ (τ j))).markedCurve (w (τ j)))
        atTop (𝓝 (GW.intoUniversal L₀.markedCurve v_star)) := by
      rw [← hv_eq]; exact (continuous_snd.tendsto _).comp hx_tend
    have hadd := (addMark_genus0 hData r hr L₀.markedCurve hL₀_rig y₀ v_star hy_node hy_mark
      (fun j => (L_seq (ρ (τ j))).markedCurve) (fun j => z (ρ (τ j))) (fun j => w (τ j))
      (hz_tend.comp (hρ_tend.comp hτ_mono.tendsto_atTop)) hu_tend).2
      (fun j => hzN (ρ (τ j)) (hφ_N (ψ (τ j))))
    have hu1_tend : Tendsto (fun j => (p (τ j)).2) atTop (𝓝 (GW.intoUniversal L₁.markedCurve v_star)) := by
      have h1 : (fun j => (p (τ j)).2) = fun j =>
          GW.intoUniversal ⟨addMark (L_seq (ρ (τ j))).markedCurve (z (ρ (τ j)))
            (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).1 (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).2,
            stable_addMark _ _ _ _⟩ (w (τ j)) := by
        funext j
        rw [hw_eq (τ j)]
        exact snocAuxMark_intoUniversal (L_seq (ρ (τ j))) _ _ _ (w (τ j))
      rw [h1, snocAuxMark_intoUniversal L₀ y₀ hy_node hy_mark v_star]
      exact hadd
    have hp_tend : Tendsto (fun j => p (τ j)) atTop
        (@nhds _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (g_star, GW.intoUniversal L₁.markedCurve v_star)) := by
      rw [htop_prod (r + 1)]
      exact hg_tend.prod_mk_nhds hu1_tend
    letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + (r + 1))) :=
      FloerAuxMarks.productMetric D.metric D.curves (r + 1)
    obtain ⟨j, hj⟩ := ((Metric.tendsto_nhds.mp hp_tend) ε hε).exists
    exact not_lt_of_ge (hp_far (τ j) _ hv_mem1) hj
  · -- Half B: extract subsequence `ψ` with bad `q_j ∈ wholeGraph(b₀, L₁)`.
    obtain ⟨ψ, hψ_mono, hψ_B⟩ := Filter.extraction_of_frequently_atTop hfreqB
    let ρ := φ ∘ ψ
    have hρ_tend : Tendsto ρ atTop atTop := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    choose q hq_mem hq_far using hψ_B
    have hcl1 : IsClosed (b₀.toData.wholeGraph D L₁) := by
      rw [← htop_prod (r + 1)]
      letI : TopologicalSpace (GraphSpace X n × DM.PointedClasses 0 (2 + (r + 1))) :=
        (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      exact isClosed_closure
    obtain ⟨⟨g_star, u_star⟩, hstar_mem1, τ, hτ_mono, hq_tend⟩ :=
      hcl1.isCompact.tendsto_subseq hq_mem
    obtain ⟨v_star, hv_eq1, hv_mem0⟩ :=
      wholeGraph_snoc_mem_correspondence D hCF b₀.toData L₀ y₀ hy_node hy_mark hstar_mem1
    -- For each `j`, pick `p_j ∈ wholeGraph(a (ρ (τ j)), L_seq (ρ (τ j)))` closest to `(g_star, intoUniversal L₀ v_star)`!
    have hex_p : ∀ j : ℕ, ∃ p0 ∈ (a (ρ (τ j))).1.2.toData.wholeGraph D (L_seq (ρ (τ j))),
        ∀ p' ∈ (a (ρ (τ j))).1.2.toData.wholeGraph D (L_seq (ρ (τ j))),
          @dist _ (FloerAuxMarks.productMetric D.metric D.curves r).toDist
            p0 (g_star, GW.intoUniversal L₀.markedCurve v_star) ≤
          @dist _ (FloerAuxMarks.productMetric D.metric D.curves r).toDist
            p' (g_star, GW.intoUniversal L₀.markedCurve v_star) := by
      intro j
      have hne : ((a (ρ (τ j))).1.2.toData.wholeGraph D (L_seq (ρ (τ j)))).Nonempty := by
        obtain ⟨g1, hg1⟩ := exists_obs_of_smooth_unmarked D hCF (a (ρ (τ j))).1.2 (L_seq (ρ (τ j)))
          (z (ρ (τ j))) (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).1 (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).2
        exact ⟨_, hg1⟩
      have hcl_j : IsClosed ((a (ρ (τ j))).1.2.toData.wholeGraph D (L_seq (ρ (τ j)))) := by
        rw [← htop_prod r]
        letI : TopologicalSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
          (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        exact isClosed_closure
      have hcomp_j : @IsCompact _
          (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          ((a (ρ (τ j))).1.2.toData.wholeGraph D (L_seq (ρ (τ j)))) := by
        rw [htop_prod r]; exact hcl_j.isCompact
      letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        FloerAuxMarks.productMetric D.metric D.curves r
      letI : TopologicalSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      obtain ⟨p0, hp0, hmin⟩ := hcomp_j.exists_isMinOn hne
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨p0, hp0, fun p' hp' => isMinOn_iff.mp hmin p' hp'⟩
    choose p0 hp0_mem hp0_min using hex_p
    have hp0_tend : Tendsto p0 atTop (𝓝 (g_star, GW.intoUniversal L₀.markedCurve v_star)) := by
      rw [← htop_prod r]
      letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
        FloerAuxMarks.productMetric D.metric D.curves r
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [(hρ_tend.comp hτ_mono.tendsto_atTop).eventually (hClose δ hδ)] with j hj
      obtain ⟨p', hp', hdist'⟩ := hj.2 _ hv_mem0
      rw [dist_comm] at hdist'
      exact lt_of_le_of_lt (hp0_min j p' hp') hdist'
    have hw_ex : ∀ j, ∃ w : (L_seq (ρ (τ j))).presentation.marked.curve.C,
        (p0 j).2 = GW.intoUniversal (L_seq (ρ (τ j))).markedCurve w ∧
        ((p0 j).1, GW.intoUniversal (L1_sub (ψ (τ j))).markedCurve w) ∈
          (a (ρ (τ j))).1.2.toData.wholeGraph D (L1_sub (ψ (τ j))) := fun j =>
      wholeGraph_mem_correspondence D hCF (a (ρ (τ j))).1.2.toData (L_seq (ρ (τ j)))
        (z (ρ (τ j))) (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).1 (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).2 (hp0_mem j)
    choose w hw_eq hw_mem1 using hw_ex
    have hg_tend : Tendsto (fun j => (p0 j).1) atTop (𝓝 g_star) :=
      (continuous_fst.tendsto _).comp hp0_tend
    have hu_tend : Tendsto (fun j => GW.intoUniversal (L_seq (ρ (τ j))).markedCurve (w j))
        atTop (𝓝 (GW.intoUniversal L₀.markedCurve v_star)) := by
      have h1 : (fun j => GW.intoUniversal (L_seq (ρ (τ j))).markedCurve (w j)) = fun j => (p0 j).2 := by
        funext j; exact (hw_eq j).symm
      rw [h1]; exact (continuous_snd.tendsto _).comp hp0_tend
    have hadd := (addMark_genus0 hData r hr L₀.markedCurve hL₀_rig y₀ v_star hy_node hy_mark
      (fun j => (L_seq (ρ (τ j))).markedCurve) (fun j => z (ρ (τ j))) w
      (hz_tend.comp (hρ_tend.comp hτ_mono.tendsto_atTop)) hu_tend).2
      (fun j => hzN (ρ (τ j)) (hφ_N (ψ (τ j))))
    have hp1_tend : Tendsto (fun j => ((p0 j).1, GW.intoUniversal (L1_sub (ψ (τ j))).markedCurve (w j)))
        atTop (𝓝 (g_star, u_star)) := by
      rw [hv_eq1]
      refine hg_tend.prod_mk_nhds ?_
      have h1 : (fun j => GW.intoUniversal (L1_sub (ψ (τ j))).markedCurve (w j)) = fun j =>
          GW.intoUniversal ⟨addMark (L_seq (ρ (τ j))).markedCurve (z (ρ (τ j)))
            (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).1 (hzN (ρ (τ j)) (hφ_N (ψ (τ j)))).2,
            stable_addMark _ _ _ _⟩ (w j) := by
        funext j
        exact snocAuxMark_intoUniversal (L_seq (ρ (τ j))) _ _ _ (w j)
      rw [h1, snocAuxMark_intoUniversal L₀ y₀ hy_node hy_mark v_star]
      exact hadd
    have hdist_tend : Tendsto (fun j =>
        @dist _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toDist
          ((p0 j).1, GW.intoUniversal (L1_sub (ψ (τ j))).markedCurve (w j)) (q (τ j)))
        atTop (𝓝 0) := by
      have hp1_m : Tendsto (fun j => ((p0 j).1, GW.intoUniversal (L1_sub (ψ (τ j))).markedCurve (w j)))
          atTop (@nhds _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (g_star, u_star)) := by rw [htop_prod (r + 1)]; exact hp1_tend
      have hq_m : Tendsto (fun j => q (τ j))
          atTop (@nhds _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (g_star, u_star)) := by rw [htop_prod (r + 1)]; exact hq_tend
      letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + (r + 1))) :=
        FloerAuxMarks.productMetric D.metric D.curves (r + 1)
      simpa only [dist_self] using hp1_m.dist hq_m
    obtain ⟨j, hj⟩ := ((Metric.tendsto_nhds.mp hdist_tend) ε hε).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (@dist_nonneg _ (FloerAuxMarks.productMetric D.metric D.curves (r + 1)).toPseudoMetricSpace _ _)] at hj
    exact not_lt_of_ge (hq_far (τ j) _ (hw_mem1 j)) hj

/-- Inductive pullback of `r'` additional marks from a rigid extension `L₀_ext` of `L₀` along
`wholeGraph` Hausdorff convergence. -/
theorem pullback_aux_marks_converge
    {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (hCF : GW.ContinuousFibres C)
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    {k₀ r : ℕ} (b₀ : FloerTrajectory σ γm γp k₀) (L₀ : FloerAuxMarks b₀.tree r) (hL₀_rig : L₀.Rigid)
    (r' : ℕ) (L₀_ext : FloerAuxMarks b₀.tree (r + r'))
    (hPres : L₀_ext.presentation = L₀.presentation)
    (hAgree : ∀ i : Fin r,
      cast (congrArg (fun P => P.marked.curve.C) hPres) (L₀_ext.y (Fin.castAdd r' i)) = L₀.y i)
    (a : ℕ → StableTrajectory σ γm γp)
    (L_seq : ∀ m, FloerAuxMarks (a m).1.2.tree r)
    (hClose : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
        ((a m).1.2.toData.wholeGraph D (L_seq m)) (b₀.toData.wholeGraph D L₀) ε) :
    ∃ (N : ℕ) (L_ext : ∀ m, N ≤ m → FloerAuxMarks (a m).1.2.tree (r + r')),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ hm : N ≤ m,
        metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves (r + r'))
          ((a m).1.2.toData.wholeGraph D (L_ext m hm))
          (b₀.toData.wholeGraph D L₀_ext) ε := by
  induction r' with
  | zero =>
    refine ⟨0, fun m _ => L_seq m, ?_⟩
    have hEq_wg : b₀.toData.wholeGraph D L₀_ext = b₀.toData.wholeGraph D L₀ := by
      cases L₀_ext with | mk pos pres y leg stab =>
      dsimp only at hPres hAgree
      subst hPres
      have hy_eq : y = L₀.y := funext fun i => by simpa using hAgree i
      subst hy_eq
      rfl
    rw [hEq_wg]
    intro ε hε
    filter_upwards [hClose ε hε] with m hm _
    exact hm
  | succ s ih =>
    -- Split `L₀_ext : FloerAuxMarks b₀.tree (r + (s + 1))` as `snocAuxMark L₀_mid y_last`!
    let yExt_cast : Fin (r + (s + 1)) → L₀.presentation.marked.curve.C := fun j =>
      cast (congrArg (fun P => P.marked.curve.C) hPres) (L₀_ext.y j)
    let yMid : Fin (r + s) → L₀.presentation.marked.curve.C := fun j => yExt_cast j.castSucc
    let yLast : L₀.presentation.marked.curve.C := yExt_cast (Fin.last (r + s))
    have hyExt_legal : GW.legalMarks L₀.presentation.marked.curve.ν
        (Sum.elim L₀.presentation.marked.mark yExt_cast ∘ finSumFinEquiv.symm) := by
      cases L₀_ext with | mk _ _ _ leg _ =>
      dsimp only at hPres; subst hPres; exact leg
    have hyMid_legal : GW.legalMarks L₀.presentation.marked.curve.ν
        (Sum.elim L₀.presentation.marked.mark yMid ∘ finSumFinEquiv.symm) := by
      have harg_l : ∀ t : Fin 2, finSumFinEquiv (Sum.inl t : Fin 2 ⊕ Fin (r + (s + 1))) =
          (finSumFinEquiv (Sum.inl t : Fin 2 ⊕ Fin (r + s))).castSucc := fun _ => Fin.ext (by simp)
      have harg_r : ∀ t : Fin (r + s), finSumFinEquiv (Sum.inr t.castSucc : Fin 2 ⊕ Fin (r + (s + 1))) =
          (finSumFinEquiv (Sum.inr t : Fin 2 ⊕ Fin (r + s))).castSucc := fun _ => Fin.ext (by simp)
      have heval : ∀ u : Fin (2 + (r + s)),
          (Sum.elim L₀.presentation.marked.mark yExt_cast ∘ finSumFinEquiv.symm) u.castSucc =
            (Sum.elim L₀.presentation.marked.mark yMid ∘ finSumFinEquiv.symm) u := by
        intro u
        obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        cases su with
        | inl t =>
          rw [← harg_l t, Function.comp_apply, Function.comp_apply,
              Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inl]
        | inr t =>
          rw [← harg_r t, Function.comp_apply, Function.comp_apply,
              Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inr]
      refine ⟨?_, ?_⟩
      · intro u v huv
        have hinj := hyExt_legal.1 (a₁ := u.castSucc) (a₂ := v.castSucc) (by
          rw [heval u, heval v]; exact huv)
        exact Fin.castSucc_injective _ hinj
      · intro u
        rw [← heval u]
        exact hyExt_legal.2 u.castSucc
    have hRig_mid : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + (r + s)))
        (DM.addMarks L₀.presentation.marked (r + s) yMid hyMid_legal)) := by
      refine ⟨fun σ₁ σ₂ => ?_⟩
      have hres : ∀ σ : DM.automorphismGroup (DM.markedRelation 0 (2 + (r + s)))
          (DM.addMarks L₀.presentation.marked (r + s) yMid hyMid_legal),
          ∃ τ : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) L₀.markedCurve.val, τ.1 = σ.1 := by
        intro σ
        obtain ⟨e, he⟩ := Set.mem_range.mp σ.2.1
        let e₀ : GW.MarkedCurve.Iso L₀.markedCurve.val L₀.markedCurve.val :=
          { lift := e.lift
            hom := e.hom
            hom_ν := e.hom_ν
            hom_mark := fun u => by
              obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
              cases su with
              | inl m =>
                have hm := e.hom_mark (finSumFinEquiv (Sum.inl m))
                simpa [FloerAuxMarks.markedCurve, DM.addMarks] using hm
              | inr i =>
                have hm := e.hom_mark (finSumFinEquiv (Sum.inr (Fin.castAdd s i)))
                have harg : yMid (Fin.castAdd s i) = L₀.y i := by
                  show yExt_cast (Fin.castAdd s i).castSucc = L₀.y i
                  have hidx : (Fin.castAdd s i).castSucc = Fin.castAdd (s + 1) i := Fin.ext rfl
                  rw [hidx]; exact hAgree i
                simpa [FloerAuxMarks.markedCurve, DM.addMarks, harg] using hm }
        exact ⟨DM.autToMarkedAut 0 (2 + r) L₀.markedCurve.val e₀, he⟩
      obtain ⟨τ₁, hτ₁⟩ := hres σ₁
      obtain ⟨τ₂, hτ₂⟩ := hres σ₂
      exact Subtype.ext (hτ₁.symm.trans ((congrArg Subtype.val (@Subsingleton.elim _ hL₀_rig τ₁ τ₂)).trans hτ₂))
    let L₀_mid : FloerAuxMarks b₀.tree (r + s) :=
      { positive := Nat.add_pos_left L₀.positive s
        presentation := L₀.presentation
        y := yMid
        legal := hyMid_legal
        stable := @Finite.of_subsingleton _ hRig_mid }
    have hAgree_mid : ∀ i : Fin r,
        cast (congrArg (fun P => P.marked.curve.C) (rfl : L₀_mid.presentation = L₀.presentation))
          (L₀_mid.y (Fin.castAdd s i)) = L₀.y i := fun i => by
      show yExt_cast (Fin.castAdd s i).castSucc = L₀.y i
      have hidx : (Fin.castAdd s i).castSucc = Fin.castAdd (s + 1) i := Fin.ext rfl
      rw [hidx]; exact hAgree i
    obtain ⟨N₁, L_mid_seq, hClose_mid⟩ := ih L₀_mid rfl hAgree_mid
    -- Shift `a` and `L_mid_seq` by `N₁` so `L_mid_seq` is defined for all `m : ℕ`!
    let a_sh : ℕ → StableTrajectory σ γm γp := fun m => a (m + N₁)
    let L_sh : ∀ m, FloerAuxMarks (a_sh m).1.2.tree (r + s) := fun m => L_mid_seq (m + N₁) (Nat.le_add_left N₁ m)
    have hClose_sh : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves (r + s))
          ((a_sh m).1.2.toData.wholeGraph D (L_sh m)) (b₀.toData.wholeGraph D L₀_mid) ε := by
      intro ε hε
      have h1 := (tendsto_add_atTop_nat N₁).eventually (hClose_mid ε hε)
      filter_upwards [h1] with m hm
      exact hm (Nat.le_add_left N₁ m)
    have hyLast_node : yLast ∉ L₀_mid.markedCurve.val.curve.nodes := by
      rintro ⟨x₁, x₂, hne, hx1, hx2⟩
      have h1 : finSumFinEquiv (Sum.inr (Fin.last (r + s)) : Fin 2 ⊕ Fin (r + (s + 1))) =
          Fin.last (2 + (r + s)) := Fin.ext (by simp [Fin.last])
      have h := hyExt_legal.2 (Fin.last (2 + (r + s)))
      rw [← h1, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] at h
      exact h ⟨x₁, x₂, hne, hx1, hx2⟩
    have hyLast_mark : yLast ∉ Set.range L₀_mid.markedCurve.val.mark := by
      rintro ⟨u, hu⟩
      have h1 : finSumFinEquiv (Sum.inr (Fin.last (r + s)) : Fin 2 ⊕ Fin (r + (s + 1))) =
          Fin.last (2 + (r + s)) := Fin.ext (by simp [Fin.last])
      have h2 : (Sum.elim L₀.presentation.marked.mark yExt_cast ∘ finSumFinEquiv.symm) u.castSucc =
          L₀_mid.markedCurve.val.mark u := by
        obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        cases su with
        | inl m =>
          have harg : finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin (r + (s + 1))) =
              (finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin (r + s))).castSucc := Fin.ext (by simp)
          rw [← harg]; simp [L₀_mid, FloerAuxMarks.markedCurve, DM.addMarks]
        | inr t =>
          have harg : finSumFinEquiv (Sum.inr t.castSucc : Fin 2 ⊕ Fin (r + (s + 1))) =
              (finSumFinEquiv (Sum.inr t : Fin 2 ⊕ Fin (r + s))).castSucc := Fin.ext (by simp)
          rw [← harg]; simp [L₀_mid, FloerAuxMarks.markedCurve, DM.addMarks, yMid]
      have hinj := hyExt_legal.1 (a₁ := u.castSucc) (a₂ := Fin.last (2 + (r + s))) (by
        rw [h2, ← h1, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        exact hu)
      exact Fin.ne_of_lt (Fin.castSucc_lt_last u) hinj
    obtain ⟨N₂, z_sh, hz_sh, hClose_snoc⟩ :=
      addOneMark_converge hData hCF D hD b₀ L₀_mid hRig_mid yLast hyLast_node hyLast_mark
        a_sh L_sh hClose_sh
    -- Identify `snocAuxMark L₀_mid yLast` with `L₀_ext`!
    have hEq_wg : b₀.toData.wholeGraph D (snocAuxMark L₀_mid yLast hyLast_node hyLast_mark) =
        b₀.toData.wholeGraph D L₀_ext := by
      rw [wholeGraph_eq_union D (hD ▸ hCF) b₀.toData _,
          wholeGraph_eq_union D (hD ▸ hCF) b₀.toData _]
      have hpt_eq : ∀ q : b₀.tree.Curve,
          auxPointCurve (snocAuxMark L₀_mid yLast hyLast_node hyLast_mark) q =
            auxPointCurve L₀_ext q := by
        intro q
        cases L₀_ext with | mk pos pres y leg stab =>
        dsimp only at hPres
        subst hPres
        have hy_eq : Fin.snoc (α := fun _ => _) yMid yLast = y := by
          funext j
          induction j using Fin.lastCases with
          | last => simp [yLast, yExt_cast]
          | cast t => simp [yMid, yExt_cast]
        let hiso : GW.MarkedCurve.Iso
            (snocAuxMark L₀_mid yLast hyLast_node hyLast_mark).markedCurve.val
            (FloerAuxMarks.mk pos L₀.presentation y leg stab).markedCurve.val :=
          { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) L₀.presentation.marked.curve.N ω
            hom := Equiv.refl L₀.presentation.marked.curve.C
            hom_ν := fun _ => rfl
            hom_mark := fun i =>
              congrArg (fun f => (Sum.elim L₀.presentation.marked.mark f ∘ finSumFinEquiv.symm) i) hy_eq }
        exact Quotient.sound ⟨hiso.hom, Set.mem_range.mpr ⟨hiso, rfl⟩, hiso.hom_mark, rfl⟩
      ext ⟨g, u⟩
      constructor
      · rintro (⟨q, hqp, hpair⟩ | hu_end)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact Or.inl ⟨q, hqp, Prod.ext rfl (hpt_eq (b₀.tree.curveMk q))⟩
        · rw [Set.mem_iUnion] at hu_end
          obtain ⟨j, t, hpair⟩ := hu_end
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, t, Prod.ext rfl (hpt_eq (b₀.tree.markPoint j))⟩)
      · rintro (⟨q, hqp, hpair⟩ | hu_end)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact Or.inl ⟨q, hqp, Prod.ext rfl (hpt_eq (b₀.tree.curveMk q)).symm⟩
        · rw [Set.mem_iUnion] at hu_end
          obtain ⟨j, t, hpair⟩ := hu_end
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, t, Prod.ext rfl (hpt_eq (b₀.tree.markPoint j)).symm⟩)
    rw [hEq_wg] at hClose_snoc
    refine ⟨N₁ + N₂, fun m hm => ?_, ?_⟩
    · have hm1 : N₁ ≤ m := le_trans (Nat.le_add_right N₁ N₂) hm
      have hm2 : N₂ ≤ m - N₁ := Nat.le_sub_of_add_le' hm
      have hcast_eq : (m - N₁) + N₁ = m := Nat.sub_add_cancel hm1
      exact hcast_eq ▸ snocAuxMark (L_sh (m - N₁)) (z_sh (m - N₁))
        (hz_sh (m - N₁) hm2).1 (hz_sh (m - N₁) hm2).2
    · intro ε hε
      have h1 := hClose_snoc ε hε
      rw [Filter.eventually_atTop] at h1 ⊢
      obtain ⟨M, hM⟩ := h1
      have htr : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (L₁ : FloerAuxMarks (a m₁).1.2.tree (r + (s + 1))),
          metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves (r + (s + 1)))
            ((a m₁).1.2.toData.wholeGraph D L₁) (b₀.toData.wholeGraph D L₀_ext) ε →
          metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves (r + (s + 1)))
            ((a m₂).1.2.toData.wholeGraph D (h ▸ L₁)) (b₀.toData.wholeGraph D L₀_ext) ε := by
        rintro m₁ _ rfl _ h; exact h
      refine ⟨max (N₁ + N₂) (N₁ + M), fun m hm hmN => ?_⟩
      have hm1 : N₁ ≤ m := le_trans (Nat.le_add_right N₁ N₂) hmN
      have hm2 : N₂ ≤ m - N₁ := Nat.le_sub_of_add_le' hmN
      have hmM : M ≤ m - N₁ := Nat.le_sub_of_add_le' (le_trans (le_max_right _ _) hm)
      exact htr ((m - N₁) + N₁) m (Nat.sub_add_cancel hm1) _ (hM (m - N₁) hmM hm2)

end AddMarksConverge

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
