import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.ContractCylinder
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Genus0Universal
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov

/-!
# Rigid Auxiliary Markings and Lifting Across Contractions

Given a `ContractionState` from a solved trajectory `b₀` (with rigid auxiliary marks `L₀`) to a
contracted trajectory `st.traj` (with presentation `st.pres`):
1. `contraction_addMarks_avoid_exc`: for any `DM.Contraction A B p`, there is a finite exceptional
   set `Exc ⊆ B.curve.C` such that any legal extra marks `yB` on `B` avoiding `Exc` lift uniquely
   to legal extra marks `yA` on `A` with `p ∘ yA = yB`, and `p` remains a `DM.Contraction` between
   the augmented marked curves.
2. `exists_rigid_marks_avoiding`: on any `FloerCurvePresentation T`, choosing 3 distinct smooth
   unmarked points on each branch avoiding any finite set `Exc` yields a rigid `FloerAuxMarks T r'`
   (via `SphereRigidity.riemannSphere_aut_fix_three`).
3. `build_lifted_marks_and_graph_eq`: assembles `L' : FloerAuxMarks st.traj.tree r'` (rigid) and
   `L₀_ext : FloerAuxMarks b₀.tree (r + r')` (rigid, extending `L₀`), and proves
   `(Prod.map id F') '' (b₀.toData.wholeGraph D L₀_ext) = st.traj.toData.wholeGraph D L'`
   for any `F` realizing `keepSecondAuxEmb r r'`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

/-! ### 1. Lifting extra marks across a `DM.Contraction` -/

private lemma iso_mem_nodes_iff {g n : ℕ} {A B : GW.MarkedCurve g n}
    (e : GW.MarkedCurve.Iso A B) (a : A.curve.C) :
    e.hom a ∈ B.curve.nodes ↔ a ∈ A.curve.nodes := by
  constructor
  · rintro ⟨x₁, x₂, hne, h1, h2⟩
    refine ⟨e.lift.symm x₁, e.lift.symm x₂, fun h => hne (e.lift.symm.injective h), ?_, ?_⟩
    · apply e.hom.injective
      rw [e.hom_ν, e.lift.apply_symm_apply]; exact h1
    · apply e.hom.injective
      rw [e.hom_ν, e.lift.apply_symm_apply]; exact h2
  · rintro ⟨x₁, x₂, hne, h1, h2⟩
    refine ⟨e.lift x₁, e.lift x₂, fun h => hne (e.lift.injective h), ?_, ?_⟩
    · rw [← e.hom_ν, h1]
    · rw [← e.hom_ν, h2]

private lemma contractsOne_lift_one {g n : ℕ} {A B : GW.MarkedCurve g n}
    {p : A.curve.C → B.curve.C} (hp : DM.ContractsOne A B p) :
    ∃ Exc : Set B.curve.C, Exc.Finite ∧
      ∀ {r' : ℕ} (yB : Fin r' → B.curve.C)
        (hyB : GW.legalMarks B.curve.ν (Sum.elim B.mark yB ∘ finSumFinEquiv.symm)),
        (∀ j, yB j ∉ Exc) →
        ∃ (yA : Fin r' → A.curve.C)
          (hyA : GW.legalMarks A.curve.ν (Sum.elim A.mark yA ∘ finSumFinEquiv.symm)),
          (∀ j, p (yA j) = yB j) ∧
          DM.ContractsOne (DM.addMarks A r' yA hyA) (DM.addMarks B r' yB hyB) p := by
  obtain ⟨hquot, hmarks, K, hK, hfib, f, j, hf, hj, hfj, hjf⟩ := hp
  let E : Set A.curve.N := {x | ConnectedComponents.mk x = K}
  let Exc : Set B.curve.C := p '' (A.curve.ν '' E)
  have hExc_sub : Exc.Subsingleton := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact (hfib a a').mpr (Or.inr ⟨ha, ha'⟩)
  refine ⟨Exc, hExc_sub.finite, fun {r'} yB hyB hAvoid => ?_⟩
  have hex : ∀ i : Fin r', ∃ a : A.curve.C, p a = yB i := fun i => hquot.surjective (yB i)
  choose yA hyA_p using hex
  have hyA_notE : ∀ i : Fin r', yA i ∉ A.curve.ν '' E := fun i hmem =>
    hAvoid i ⟨yA i, hmem, hyA_p i⟩
  have hyB_not_node : ∀ i : Fin r', yB i ∉ B.curve.nodes := by
    intro i hnd
    exact hyB.2 (finSumFinEquiv (Sum.inr i)) (by simpa using hnd)
  have hyB_ne_mark : ∀ (i : Fin r') (m : Fin n), yB i ≠ B.mark m := by
    intro i m heq
    have hinj := hyB.1 (a₁ := finSumFinEquiv (Sum.inr i)) (a₂ := finSumFinEquiv (Sum.inl m))
      (by simpa using heq)
    have : (Sum.inr i : Fin n ⊕ Fin r') = Sum.inl m := finSumFinEquiv.injective hinj
    cases this
  have hyB_inj : Function.Injective yB := by
    intro i₁ i₂ heq
    have hinj := hyB.1 (a₁ := finSumFinEquiv (Sum.inr i₁)) (a₂ := finSumFinEquiv (Sum.inr i₂))
      (by simpa using heq)
    have hsum : (Sum.inr i₁ : Fin n ⊕ Fin r') = Sum.inr i₂ := finSumFinEquiv.injective hinj
    exact Sum.inr.inj hsum
  have hyA_not_node : ∀ i : Fin r', yA i ∉ A.curve.nodes := by
    rintro i ⟨x₁, x₂, hne, hx₁, hx₂⟩
    have hx₁E : x₁ ∈ Eᶜ := fun h => hyA_notE i ⟨x₁, h, hx₁⟩
    have hx₂E : x₂ ∈ Eᶜ := fun h => hyA_notE i ⟨x₂, h, hx₂⟩
    apply hyB_not_node i
    refine ⟨f x₁, f x₂, fun h => hne (by rw [← (hjf x₁ hx₁E).1, ← (hjf x₂ hx₂E).1, h]), ?_, ?_⟩
    · rw [(hjf x₁ hx₁E).2, hx₁, hyA_p i]
    · rw [(hjf x₂ hx₂E).2, hx₂, hyA_p i]
  have hyA_legal : GW.legalMarks A.curve.ν (Sum.elim A.mark yA ∘ finSumFinEquiv.symm) := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at huv
      cases su with
      | inl m₁ =>
        cases sv with
        | inl m₂ =>
          simp only [Sum.elim_inl] at huv
          exact congrArg finSumFinEquiv (congrArg Sum.inl (A.legal.1 huv))
        | inr i₂ =>
          simp only [Sum.elim_inl, Sum.elim_inr] at huv
          exfalso
          apply hyB_ne_mark i₂ m₁
          rw [← hyA_p i₂, ← huv, hmarks m₁]
      | inr i₁ =>
        cases sv with
        | inl m₂ =>
          simp only [Sum.elim_inl, Sum.elim_inr] at huv
          exfalso
          apply hyB_ne_mark i₁ m₂
          rw [← hyA_p i₁, huv, hmarks m₂]
        | inr i₂ =>
          simp only [Sum.elim_inr] at huv
          have hp_eq : yB i₁ = yB i₂ := by rw [← hyA_p i₁, ← hyA_p i₂, huv]
          exact congrArg finSumFinEquiv (congrArg Sum.inr (hyB_inj hp_eq))
    · intro u
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      cases su with
      | inl m => simpa using A.legal.2 m
      | inr i =>
        rintro ⟨x₁, x₂, hne, hx₁, hx₂⟩
        exact hyA_not_node i ⟨x₁, x₂, hne, by simpa using hx₁, by simpa using hx₂⟩
  refine ⟨yA, hyA_legal, hyA_p, ?_⟩
  refine ⟨hquot, ?_, K, ?_, hfib, f, j, hf, hj, hfj, hjf⟩
  · intro u
    obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
    cases su with
    | inl m => simp [DM.addMarks, hmarks m]
    | inr i => simp [DM.addMarks, hyA_p i]
  · have hsp_eq : DM.specialOn (DM.addMarks A r' yA hyA_legal) K = DM.specialOn A K := by
      ext x
      simp only [DM.specialOn, Set.mem_setOf_eq, DM.addMarks]
      refine and_congr_right fun hxK => or_congr_right ?_
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        cases su with
        | inl m => exact ⟨m, by simpa using hu⟩
        | inr i =>
          exfalso
          have hmem : yA i ∈ A.curve.ν '' E := ⟨x, hxK, (by simpa using hu : yA i = A.curve.ν x).symm⟩
          exact hyA_notE i hmem
      · rintro ⟨m, hm⟩
        exact ⟨finSumFinEquiv (Sum.inl m), by simpa using hm⟩
    exact ⟨hK.1, by rw [hsp_eq]; exact hK.2.1, by rw [hsp_eq]; exact hK.2.2⟩

/-- Across any `DM.Contraction A B p`, there is a finite exceptional set `Exc ⊆ B.curve.C` such
that any legal extra marks `yB` on `B` avoiding `Exc` lift to legal extra marks `yA` on `A` with
`p ∘ yA = yB`, and `p` remains a `DM.Contraction` between the augmented marked curves. -/
theorem contraction_addMarks_avoid_exc {g n : ℕ} {A B : GW.MarkedCurve g n}
    {p : A.curve.C → B.curve.C} (hp : DM.Contraction A B p) :
    ∃ Exc : Set B.curve.C, Exc.Finite ∧
      ∀ {r' : ℕ} (yB : Fin r' → B.curve.C)
        (hyB : GW.legalMarks B.curve.ν (Sum.elim B.mark yB ∘ finSumFinEquiv.symm)),
        (∀ j, yB j ∉ Exc) →
        ∃ (yA : Fin r' → A.curve.C)
          (hyA : GW.legalMarks A.curve.ν (Sum.elim A.mark yA ∘ finSumFinEquiv.symm)),
          (∀ j, p (yA j) = yB j) ∧
          DM.Contraction (DM.addMarks A r' yA hyA) (DM.addMarks B r' yB hyB) p := by
  induction hp with
  | @iso A B e =>
    refine ⟨∅, Set.finite_empty, fun {r'} yB hyB _ => ?_⟩
    let yA : Fin r' → A.curve.C := fun i => e.hom.symm (yB i)
    have hyA_p : ∀ i, e.hom (yA i) = yB i := fun i => e.hom.apply_symm_apply (yB i)
    have hyA_legal : GW.legalMarks A.curve.ν (Sum.elim A.mark yA ∘ finSumFinEquiv.symm) := by
      refine ⟨?_, ?_⟩
      · intro u v huv
        apply hyB.1
        obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at huv ⊢
        have h := congrArg e.hom huv
        cases su <;> cases sv <;> simp [e.hom_mark, hyA_p] at h ⊢ <;> exact h
      · intro u hnd
        have hndB : e.hom ((Sum.elim A.mark yA ∘ finSumFinEquiv.symm) u) ∈ B.curve.nodes :=
          (iso_mem_nodes_iff e _).mpr hnd
        obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        cases su with
        | inl m =>
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, e.hom_mark] at hndB
          exact hyB.2 (finSumFinEquiv (Sum.inl m)) (by simpa using hndB)
        | inr i =>
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, hyA_p] at hndB
          exact hyB.2 (finSumFinEquiv (Sum.inr i)) (by simpa using hndB)
    let eExt : GW.MarkedCurve.Iso (DM.addMarks A r' yA hyA_legal) (DM.addMarks B r' yB hyB) :=
      { lift := e.lift
        hom := e.hom
        hom_ν := e.hom_ν
        hom_mark := fun u => by
          obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
          cases su with
          | inl m => simp [DM.addMarks, e.hom_mark]
          | inr i => simp [DM.addMarks, hyA_p] }
    exact ⟨yA, hyA_legal, hyA_p, DM.Contraction.iso eExt⟩
  | @step A B D p q hp₁ hq ih =>
    obtain ⟨Exc_p, hExc_p_fin, hLift_p⟩ := contractsOne_lift_one hp₁
    obtain ⟨Exc_q, hExc_q_fin, hLift_q⟩ := ih
    refine ⟨Exc_q ∪ q '' Exc_p, hExc_q_fin.union (hExc_p_fin.image q), fun {r'} yD hyD hAvoid => ?_⟩
    obtain ⟨yB, hyB, hyB_q, hq_ext⟩ := hLift_q yD hyD (fun j h => hAvoid j (Or.inl h))
    have hyB_avoid : ∀ j, yB j ∉ Exc_p := fun j h =>
      hAvoid j (Or.inr ⟨yB j, h, hyB_q j⟩)
    obtain ⟨yA, hyA, hyA_p, hp_ext⟩ := hLift_p yB hyB hyB_avoid
    exact ⟨yA, hyA, fun j => by rw [Function.comp_apply, hyA_p j, hyB_q j],
      DM.Contraction.step hp_ext hq_ext⟩

/-! ### 2. Rigid auxiliary marks on any `FloerCurvePresentation` avoiding a finite set -/

private lemma exists_three_avoiding (Bad : Set AN.RiemannSphere) (hBad : Bad.Finite) :
    ∃ z : Fin 3 → AN.RiemannSphere, Function.Injective z ∧ ∀ j, z j ∉ Bad := by
  haveI : Infinite AN.RiemannSphere :=
    Infinite.of_injective (OnePoint.some : ℂ → AN.RiemannSphere) OnePoint.coe_injective
  have hInf0 : (Set.univ \ Bad).Infinite := Set.infinite_univ.diff hBad
  obtain ⟨z0, hz0⟩ := hInf0.nonempty
  have hInf1 : ((Set.univ \ Bad) \ {z0}).Infinite := hInf0.diff (Set.finite_singleton z0)
  obtain ⟨z1, hz1⟩ := hInf1.nonempty
  have hInf2 : ((Set.univ \ Bad) \ {z0, z1}).Infinite :=
    hInf0.diff ((Set.finite_singleton z1).insert z0)
  obtain ⟨z2, hz2⟩ := hInf2.nonempty
  let z : Fin 3 → AN.RiemannSphere := ![z0, z1, z2]
  have h01 : z0 ≠ z1 := fun h => hz1.2 h.symm
  have h02 : z0 ≠ z2 := fun h => hz2.2 (Or.inl h.symm)
  have h12 : z1 ≠ z2 := fun h => hz2.2 (Or.inr h.symm)
  refine ⟨z, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [z] at hab ⊢
    all_goals first | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12 |
      exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
  · intro j
    fin_cases j
    · exact hz0.2
    · exact hz1.1.2
    · exact hz2.1.2

/-- On any `FloerCurvePresentation T`, choosing 3 distinct smooth unmarked points on every branch
avoiding any finite set `Exc` yields a rigid `FloerAuxMarks T r'` with `L'.presentation = P`. -/
theorem exists_rigid_marks_avoiding {k : ℕ} (T : AN.FloerCylinderTree k)
    (P : FloerCurvePresentation T) (Exc : Set P.marked.curve.C) (hExc : Exc.Finite) :
    ∃ (r' : ℕ) (y : Fin r' → P.marked.curve.C)
      (hy : GW.legalMarks P.marked.curve.ν (Sum.elim P.marked.mark y ∘ finSumFinEquiv.symm)),
      0 < r' ∧
      Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + r')) (DM.addMarks P.marked r' y hy)) ∧
      ∀ j : Fin r', y j ∉ Exc := by
  haveI : Nonempty T.Branch := by
    obtain ⟨x, _⟩ := P.marked.curve.ν_surjective (P.marked.mark 0)
    exact ⟨(P.normal x).1⟩
  have hNodes_fin : P.marked.curve.nodes.Finite := by
    have hsub : P.marked.curve.nodes ⊆ P.marked.curve.ν '' P.marked.curve.branchPoints := by
      rintro c ⟨a, b, hne, ha, hb⟩
      exact ⟨a, ⟨b, hne, ha.trans hb.symm⟩, ha⟩
    exact (P.marked.curve.branchPoints_finite.image P.marked.curve.ν).subset hsub
  let BadC : Set P.marked.curve.C := P.marked.curve.nodes ∪ Set.range P.marked.mark ∪ Exc
  have hBadC_fin : BadC.Finite :=
    (hNodes_fin.union (Set.finite_range P.marked.mark)).union hExc
  have hpick : ∀ c : T.Branch, ∃ z : Fin 3 → AN.RiemannSphere, Function.Injective z ∧
      ∀ j, P.marked.curve.ν (P.normal.symm (c, z j)) ∉ BadC := by
    intro c
    let emb : AN.RiemannSphere → P.marked.curve.C := fun w => P.marked.curve.ν (P.normal.symm (c, w))
    let BadS : Set AN.RiemannSphere := emb ⁻¹' BadC
    have hBadS_fin : BadS.Finite := by
      have hpre_fin : ∀ p ∈ BadC, (emb ⁻¹' {p}).Finite := by
        intro p _
        have hfib : (P.marked.curve.ν ⁻¹' {p}).Finite := P.marked.curve.fibre_finite p
        have hinj : Function.Injective (fun w : AN.RiemannSphere => P.normal.symm (c, w)) :=
          fun w₁ w₂ h => congrArg Prod.snd (P.normal.symm.injective h)
        exact hfib.preimage (f := fun w : AN.RiemannSphere => P.normal.symm (c, w)) hinj.injOn
      exact hBadC_fin.preimage' hpre_fin
    obtain ⟨z, hz_inj, hz_avoid⟩ := exists_three_avoiding BadS hBadS_fin
    exact ⟨z, hz_inj, fun j => hz_avoid j⟩
  choose z hz_inj hz_avoid using hpick
  let r' : ℕ := Fintype.card (T.Branch × Fin 3)
  have hr'_pos : 0 < r' := Fintype.card_pos
  let eIdx : T.Branch × Fin 3 ≃ Fin r' := Fintype.equivFin (T.Branch × Fin 3)
  let y : Fin r' → P.marked.curve.C := fun j =>
    P.marked.curve.ν (P.normal.symm ((eIdx.symm j).1, z (eIdx.symm j).1 (eIdx.symm j).2))
  have hy_not_bad : ∀ j, y j ∉ BadC := fun j => hz_avoid (eIdx.symm j).1 (eIdx.symm j).2
  have hy_not_node : ∀ j, y j ∉ P.marked.curve.nodes := fun j h => hy_not_bad j (Or.inl (Or.inl h))
  have hy_not_mark : ∀ j, y j ∉ Set.range P.marked.mark := fun j h => hy_not_bad j (Or.inl (Or.inr h))
  have hy_not_exc : ∀ j, y j ∉ Exc := fun j h => hy_not_bad j (Or.inr h)
  have hy_inj : Function.Injective y := by
    intro j₁ j₂ heq
    have hnorm : P.normal.symm ((eIdx.symm j₁).1, z (eIdx.symm j₁).1 (eIdx.symm j₁).2) =
        P.normal.symm ((eIdx.symm j₂).1, z (eIdx.symm j₂).1 (eIdx.symm j₂).2) := by
      by_contra hne
      exact hy_not_node j₁ ⟨_, _, hne, rfl, heq.symm⟩
    have hpair : ((eIdx.symm j₁).1, z (eIdx.symm j₁).1 (eIdx.symm j₁).2) =
        ((eIdx.symm j₂).1, z (eIdx.symm j₂).1 (eIdx.symm j₂).2) := P.normal.symm.injective hnorm
    obtain ⟨hc, hsnd⟩ := Prod.mk.inj hpair
    have h2 : z (eIdx.symm j₁).1 (eIdx.symm j₁).2 = z (eIdx.symm j₁).1 (eIdx.symm j₂).2 := by
      rw [hsnd, hc]
    have hj : (eIdx.symm j₁).2 = (eIdx.symm j₂).2 := hz_inj _ h2
    exact eIdx.symm.injective (Prod.ext hc hj)
  have hy_legal : GW.legalMarks P.marked.curve.ν (Sum.elim P.marked.mark y ∘ finSumFinEquiv.symm) := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at huv
      cases su with
      | inl m₁ =>
        cases sv with
        | inl m₂ => exact congrArg finSumFinEquiv (congrArg Sum.inl (P.marked.legal.1 huv))
        | inr j₂ => exact absurd ⟨m₁, huv⟩ (hy_not_mark j₂)
      | inr j₁ =>
        cases sv with
        | inl m₂ => exact absurd ⟨m₂, huv.symm⟩ (hy_not_mark j₁)
        | inr j₂ => exact congrArg finSumFinEquiv (congrArg Sum.inr (hy_inj huv))
    · intro u
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      cases su with
      | inl m => simpa using P.marked.legal.2 m
      | inr j =>
        rintro ⟨x₁, x₂, hne, hx₁, hx₂⟩
        exact hy_not_node j ⟨x₁, x₂, hne, by simpa using hx₁, by simpa using hx₂⟩
  let Γ := DM.addMarks P.marked r' y hy_legal
  have hRig : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + r')) Γ) := by
    refine ⟨fun σ₁ σ₂ => ?_⟩
    have hEqOne : ∀ σ : DM.automorphismGroup (DM.markedRelation 0 (2 + r')) Γ, σ = 1 := by
      intro σ
      obtain ⟨e, he⟩ := Set.mem_range.mp σ.2.1
      have hfix_pt : ∀ (c : T.Branch) (t : Fin 3),
          e.lift (P.normal.symm (c, z c t)) = P.normal.symm (c, z c t) := by
        intro c t
        let j : Fin r' := eIdx (c, t)
        have hmark_eq : Γ.mark (finSumFinEquiv (Sum.inr j)) =
            P.marked.curve.ν (P.normal.symm (c, z c t)) := by
          simp [Γ, DM.addMarks, y, j]
        have hν_eq : P.marked.curve.ν (e.lift (P.normal.symm (c, z c t))) =
            P.marked.curve.ν (P.normal.symm (c, z c t)) := by
          have h1 : P.marked.curve.ν (e.lift (P.normal.symm (c, z c t))) =
              e.hom (P.marked.curve.ν (P.normal.symm (c, z c t))) := (e.hom_ν _).symm
          rw [h1, ← hmark_eq, e.hom_mark]
        by_contra hne
        exact hy_not_node j (by
          rw [show y j = P.marked.curve.ν (P.normal.symm (c, z c t)) by simp [y, j]]
          exact ⟨e.lift (P.normal.symm (c, z c t)), P.normal.symm (c, z c t), hne, hν_eq, rfl⟩)
      have hkeep_branch : ∀ (c : T.Branch) (w : AN.RiemannSphere),
          (P.normal (e.lift (P.normal.symm (c, w)))).1 = c := by
        intro c w
        have hcont : Continuous (fun u : AN.RiemannSphere =>
            (P.normal (e.lift (P.normal.symm (c, u)))).1) :=
          continuous_fst.comp (P.normal.continuous.comp
            (e.lift.continuous.comp (P.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id))))
        have hlc : IsLocallyConstant (fun u : AN.RiemannSphere =>
            (P.normal (e.lift (P.normal.symm (c, u)))).1) :=
          (IsLocallyConstant.iff_continuous _).mpr hcont
        have h0 : (P.normal (e.lift (P.normal.symm (c, z c 0)))).1 = c := by
          rw [hfix_pt c 0, P.normal.apply_symm_apply]
        rw [hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ w) (Set.mem_univ (z c 0)), h0]
      have hkeep_symm : ∀ (c : T.Branch) (w : AN.RiemannSphere),
          (P.normal (e.lift.symm (P.normal.symm (c, w)))).1 = c := by
        intro c w
        have hcont : Continuous (fun u : AN.RiemannSphere =>
            (P.normal (e.lift.symm (P.normal.symm (c, u)))).1) :=
          continuous_fst.comp (P.normal.continuous.comp
            (e.lift.symm.continuous.comp (P.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id))))
        have hlc := (IsLocallyConstant.iff_continuous _).mpr hcont
        have h0 : (P.normal (e.lift.symm (P.normal.symm (c, z c 0)))).1 = c := by
          have : e.lift.symm (P.normal.symm (c, z c 0)) = P.normal.symm (c, z c 0) :=
            e.lift.injective ((e.lift.right_inv _).trans (hfix_pt c 0).symm)
          rw [this, P.normal.apply_symm_apply]
        rw [hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ w) (Set.mem_univ (z c 0)), h0]
      have hlift_id : ∀ x : P.marked.curve.N, e.lift x = x := by
        intro x
        obtain ⟨⟨c, w⟩, rfl⟩ := P.normal.symm.surjective x
        let φ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
          { toFun := fun u => (P.normal (e.lift (P.normal.symm (c, u)))).2
            invFun := fun u => (P.normal (e.lift.symm (P.normal.symm (c, u)))).2
            left_inv := fun u => by
              show (P.normal (e.lift.symm (P.normal.symm (c, (P.normal (e.lift (P.normal.symm (c, u)))).2)))).2 = u
              have hpair : (c, (P.normal (e.lift (P.normal.symm (c, u)))).2) =
                  P.normal (e.lift (P.normal.symm (c, u))) :=
                Prod.ext (hkeep_branch c u).symm rfl
              rw [hpair, P.normal.symm_apply_apply, e.lift.symm_apply_apply, P.normal.apply_symm_apply]
            right_inv := fun u => by
              show (P.normal (e.lift (P.normal.symm (c, (P.normal (e.lift.symm (P.normal.symm (c, u)))).2)))).2 = u
              have hpair : (c, (P.normal (e.lift.symm (P.normal.symm (c, u)))).2) =
                  P.normal (e.lift.symm (P.normal.symm (c, u))) :=
                Prod.ext (hkeep_symm c u).symm rfl
              rw [hpair, P.normal.symm_apply_apply, e.lift.apply_symm_apply, P.normal.apply_symm_apply]
            contMDiff_toFun :=
              (P.forwardHolomorphic c).comp_contMDiff
                (e.lift.contMDiff.comp (P.inverseHolomorphic c)) (fun u => hkeep_branch c u)
            contMDiff_invFun :=
              (P.forwardHolomorphic c).comp_contMDiff
                (e.lift.symm.contMDiff.comp (P.inverseHolomorphic c)) (fun u => hkeep_symm c u) }
        have hfix : ∀ t : Fin 3, φ (z c t) = z c t := fun t => by
          show (P.normal (e.lift (P.normal.symm (c, z c t)))).2 = z c t
          rw [hfix_pt c t, P.normal.apply_symm_apply]
        have hφ_w : φ w = w := riemannSphere_aut_fix_three φ (z c 0) (z c 1) (z c 2)
          (fun h => by have := hz_inj c h; omega)
          (fun h => by have := hz_inj c h; omega)
          (fun h => by have := hz_inj c h; omega)
          (hfix 0) (hfix 1) (hfix 2) w
        apply P.normal.injective
        rw [P.normal.apply_symm_apply]
        exact Prod.ext (hkeep_branch c w) hφ_w
      apply Subtype.ext
      rw [← he]
      apply Equiv.ext
      intro p
      obtain ⟨x, rfl⟩ := P.marked.curve.ν_surjective p
      have h1 : e.hom (P.marked.curve.ν x) = P.marked.curve.ν (e.lift x) := e.hom_ν x
      rw [h1, hlift_id x]
      rfl
    rw [hEqOne σ₁, hEqOne σ₂]
  exact ⟨r', y, hy_legal, hr'_pos, hRig, hy_not_exc⟩

/-! ### 3. Assembling `L'`, `L₀_ext`, and exact `wholeGraph` pushforward -/

/-- Given a `ContractionState` from `(b₀, L₀)` to `st.traj` and `Genus0DMData`, constructs a rigid
auxiliary marking `L'` on `st.traj` (with `r' > 0`), a rigid extended marking `L₀_ext` on `b₀`
with `r + r'` auxiliary marks agreeing with `L₀` on the first `r` marks, and proves that any
continuous `F` realizing `keepSecondAuxEmb r r'` sends `b₀.toData.wholeGraph D L₀_ext` identically
onto `st.traj.toData.wholeGraph D L'`. -/
theorem build_lifted_marks_and_graph_eq
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {C : DM.CurveMetrics} (hCF : GW.ContinuousFibres C)
    (D : GraphMetric (GraphSpace X n)) (hD : D.curves = C)
    {k₀ r : ℕ} {b₀ : FloerTrajectory σ γm γp k₀} (L₀ : FloerAuxMarks b₀.tree r) (hL₀_rig : L₀.Rigid)
    (st : ContractionState b₀ L₀.presentation)
    (hComp_pts : ∀ s : ℕ, DM.stableRange 0 (2 + s) →
      letI := C.points 0 (2 + s); CompactSpace (DM.PointedClasses 0 (2 + s))) :
    ∃ (r' : ℕ) (L' : FloerAuxMarks st.traj.tree r') (L₀_ext : FloerAuxMarks b₀.tree (r + r')),
      L'.presentation = st.pres ∧
      L'.Rigid ∧
      ∃ (hP : L₀_ext.presentation = L₀.presentation),
        L₀_ext.Rigid ∧
        (∀ i : Fin r, cast (congrArg (fun P => P.marked.curve.C) hP) (L₀_ext.y (Fin.castAdd r' i)) = L₀.y i) ∧
        ∀ (F : DM.PointedClasses 0 ((2 + r) + r') → DM.PointedClasses 0 (2 + r')),
          Realizes C (keepSecondAuxEmb r r') F →
          let F' : DM.PointedClasses 0 (2 + (r + r')) → DM.PointedClasses 0 (2 + r') :=
            fun q => F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) q)
          (Prod.map id F') '' (b₀.toData.wholeGraph D L₀_ext) =
            st.traj.toData.wholeGraph D L' := by
  obtain ⟨Exc_c, hExc_c_fin, hLift⟩ := contraction_addMarks_avoid_exc st.isContraction
  let Exc : Set st.pres.marked.curve.C := Exc_c ∪ st.contract '' Set.range L₀.y
  have hExc_fin : Exc.Finite := hExc_c_fin.union ((Set.finite_range L₀.y).image st.contract)
  obtain ⟨r', yB, hyB_legal, hr'_pos, hL'_rig, hyB_avoid_all⟩ :=
    exists_rigid_marks_avoiding st.traj.tree st.pres Exc hExc_fin
  let L' : FloerAuxMarks st.traj.tree r' :=
    { positive := hr'_pos
      presentation := st.pres
      y := yB
      legal := hyB_legal
      stable := @Finite.of_subsingleton _ hL'_rig }
  have hyB_avoid : ∀ j, yB j ∉ Exc_c := fun j h => hyB_avoid_all j (Or.inl h)
  have hyB_avoid_L₀ : ∀ j, yB j ∉ st.contract '' Set.range L₀.y := fun j h => hyB_avoid_all j (Or.inr h)
  obtain ⟨yA, hyA_legal, hyA_p, hContr_ext⟩ := hLift yB hyB_legal hyB_avoid
  -- Concatenate `L₀.y` and `yA` on `L₀.presentation`.
  let yExt : Fin (r + r') → L₀.presentation.marked.curve.C :=
    Sum.elim L₀.y yA ∘ finSumFinEquiv.symm
  have hyA_disj_L₀ : ∀ (i : Fin r) (j : Fin r'), L₀.y i ≠ yA j := fun i j heq =>
    hyB_avoid_L₀ j ⟨L₀.y i, ⟨i, rfl⟩, by rw [heq, hyA_p j]⟩
  have hyExt_legal : GW.legalMarks L₀.presentation.marked.curve.ν
      (Sum.elim L₀.presentation.marked.mark yExt ∘ finSumFinEquiv.symm) := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      obtain ⟨sv, rfl⟩ := finSumFinEquiv.surjective v
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at huv
      cases su with
      | inl m₁ =>
        cases sv with
        | inl m₂ => exact congrArg finSumFinEquiv (congrArg Sum.inl (L₀.presentation.marked.legal.1 huv))
        | inr k₂ =>
          obtain ⟨sk₂, rfl⟩ := finSumFinEquiv.surjective k₂
          cases sk₂ with
          | inl i₂ =>
            have h := L₀.legal.1 (a₁ := finSumFinEquiv (Sum.inl m₁))
              (a₂ := finSumFinEquiv (Sum.inr i₂)) (by simpa [yExt] using huv)
            cases finSumFinEquiv.injective h
          | inr j₂ =>
            have h := hyA_legal.1 (a₁ := finSumFinEquiv (Sum.inl m₁))
              (a₂ := finSumFinEquiv (Sum.inr j₂)) (by simpa [yExt] using huv)
            cases finSumFinEquiv.injective h
      | inr k₁ =>
        obtain ⟨sk₁, rfl⟩ := finSumFinEquiv.surjective k₁
        cases sv with
        | inl m₂ =>
          cases sk₁ with
          | inl i₁ =>
            have h := L₀.legal.1 (a₁ := finSumFinEquiv (Sum.inr i₁))
              (a₂ := finSumFinEquiv (Sum.inl m₂)) (by simpa [yExt] using huv)
            cases finSumFinEquiv.injective h
          | inr j₁ =>
            have h := hyA_legal.1 (a₁ := finSumFinEquiv (Sum.inr j₁))
              (a₂ := finSumFinEquiv (Sum.inl m₂)) (by simpa [yExt] using huv)
            cases finSumFinEquiv.injective h
        | inr k₂ =>
          obtain ⟨sk₂, rfl⟩ := finSumFinEquiv.surjective k₂
          cases sk₁ with
          | inl i₁ =>
            cases sk₂ with
            | inl i₂ =>
              have h := L₀.legal.1 (a₁ := finSumFinEquiv (Sum.inr i₁))
                (a₂ := finSumFinEquiv (Sum.inr i₂)) (by simpa [yExt] using huv)
              exact congrArg finSumFinEquiv (congrArg Sum.inr
                (congrArg finSumFinEquiv (congrArg Sum.inl (Sum.inr.inj (finSumFinEquiv.injective h)))))
            | inr j₂ =>
              exact absurd (show L₀.y i₁ = yA j₂ by simpa [yExt] using huv) (hyA_disj_L₀ i₁ j₂)
          | inr j₁ =>
            cases sk₂ with
            | inl i₂ =>
              exact absurd (show L₀.y i₂ = yA j₁ by simpa [yExt] using huv.symm) (hyA_disj_L₀ i₂ j₁)
            | inr j₂ =>
              have h := hyA_legal.1 (a₁ := finSumFinEquiv (Sum.inr j₁))
                (a₂ := finSumFinEquiv (Sum.inr j₂)) (by simpa [yExt] using huv)
              exact congrArg finSumFinEquiv (congrArg Sum.inr
                (congrArg finSumFinEquiv (congrArg Sum.inr (Sum.inr.inj (finSumFinEquiv.injective h)))))
    · intro u
      obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
      cases su with
      | inl m => simpa using L₀.presentation.marked.legal.2 m
      | inr k =>
        obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
        cases sk with
        | inl i =>
          have h := L₀.legal.2 (finSumFinEquiv (Sum.inr i))
          simpa [yExt] using h
        | inr j =>
          have h := hyA_legal.2 (finSumFinEquiv (Sum.inr j))
          simpa [yExt] using h
  -- Rigidity of `L₀_ext` follows immediately from `hL₀_rig`.
  let Γext := DM.addMarks L₀.presentation.marked (r + r') yExt hyExt_legal
  have hRig_ext : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + (r + r'))) Γext) := by
    refine ⟨fun σ₁ σ₂ => ?_⟩
    have hrestrict : ∀ σ : DM.automorphismGroup (DM.markedRelation 0 (2 + (r + r'))) Γext,
        ∃ τ : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) L₀.markedCurve.val,
          τ.1 = σ.1 := by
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
              have h := e.hom_mark (finSumFinEquiv (Sum.inl m))
              simpa [Γext, FloerAuxMarks.markedCurve, DM.addMarks] using h
            | inr i =>
              have h := e.hom_mark (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl i))))
              simpa [Γext, FloerAuxMarks.markedCurve, DM.addMarks, yExt] using h }
      exact ⟨DM.autToMarkedAut 0 (2 + r) L₀.markedCurve.val e₀, he⟩
    obtain ⟨τ₁, hτ₁⟩ := hrestrict σ₁
    obtain ⟨τ₂, hτ₂⟩ := hrestrict σ₂
    have hτeq : τ₁ = τ₂ := @Subsingleton.elim _ hL₀_rig τ₁ τ₂
    exact Subtype.ext (hτ₁.symm.trans ((congrArg Subtype.val hτeq).trans hτ₂))
  let L₀_ext : FloerAuxMarks b₀.tree (r + r') :=
    { positive := Nat.add_pos_left L₀.positive r'
      presentation := L₀.presentation
      y := yExt
      legal := hyExt_legal
      stable := @Finite.of_subsingleton _ hRig_ext }
  have hcast_y : ∀ i : Fin r, L₀_ext.y (Fin.castAdd r' i) = L₀.y i := by
    intro i
    show (Sum.elim L₀.y yA ∘ finSumFinEquiv.symm) (Fin.castAdd r' i) = L₀.y i
    have harg : finSumFinEquiv (Sum.inl i : Fin r ⊕ Fin r') = Fin.castAdd r' i := by
      apply Fin.ext; simp [Fin.castAdd]
    rw [← harg, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  refine ⟨r', L', L₀_ext, rfl, hL'_rig, rfl, hRig_ext, hcast_y, ?_⟩
  intro F hF
  dsimp only
  let F' : DM.PointedClasses 0 (2 + (r + r')) → DM.PointedClasses 0 (2 + r') :=
    fun q => F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) q)
  -- Identify `F' (GW.intoUniversal L₀_ext.markedCurve z) = GW.intoUniversal L'.markedCurve (st.contract z)`.
  have hF'_eq : ∀ z : L₀.presentation.marked.curve.C,
      F' (GW.intoUniversal L₀_ext.markedCurve z) =
        GW.intoUniversal L'.markedCurve (st.contract z) := by
    let hEq : 2 + (r + r') = (2 + r) + r' := (Nat.add_assoc 2 r r').symm
    let B : DM.StableMarked 0 ((2 + r) + r') := cast (congrArg (DM.StableMarked 0) hEq) L₀_ext.markedCurve
    have hC_eq : B.val.curve.C = L₀.presentation.marked.curve.C := by
      have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (M : DM.StableMarked 0 m₁),
          (cast (congrArg (DM.StableMarked 0) he) M).val.curve.C = M.val.curve.C := by
        rintro m₁ _ rfl _; rfl
      exact h _ _ hEq L₀_ext.markedCurve
    have hcast_pt : ∀ z : L₀.presentation.marked.curve.C,
        cast (congrArg (DM.PointedClasses 0) hEq) (GW.intoUniversal L₀_ext.markedCurve z) =
          GW.intoUniversal B (cast hC_eq.symm z) := by
      have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (M : DM.StableMarked 0 m₁)
          (hc : (cast (congrArg (DM.StableMarked 0) he) M).val.curve.C = M.val.curve.C)
          (z : M.val.curve.C),
          cast (congrArg (DM.PointedClasses 0) he) (GW.intoUniversal M z) =
            GW.intoUniversal (cast (congrArg (DM.StableMarked 0) he) M) (cast hc.symm z) := by
        rintro m₁ _ rfl _ _ _; rfl
      exact fun z => h _ _ hEq L₀_ext.markedCurve hC_eq z
    obtain ⟨T, t, ht_contr, ht_eq⟩ := hF.2 B
    -- Show `restrictMarks B.val (keepSecondAuxEmb r r')` is canonically isomorphic to `DM.addMarks L₀.presentation.marked r' yA hyA_legal`.
    have hB_restr_contr : DM.Contraction (restrictMarks B.val (keepSecondAuxEmb r r'))
        L'.markedCurve.val (fun z => st.contract (cast hC_eq z)) := by
      have hB_mark : ∀ u : Fin ((2 + r) + r'),
          B.val.mark u = cast hC_eq.symm (L₀_ext.markedCurve.val.mark (finCongr hEq.symm u)) := by
        have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (M : DM.StableMarked 0 m₁)
            (hc : (cast (congrArg (DM.StableMarked 0) he) M).val.curve.C = M.val.curve.C)
            (u : Fin m₂),
            (cast (congrArg (DM.StableMarked 0) he) M).val.mark u =
              cast hc.symm (M.val.mark (finCongr he.symm u)) := by
          rintro m₁ _ rfl _ _ _; rfl
        exact fun u => h _ _ hEq L₀_ext.markedCurve hC_eq u
      have hmarks_eq : ∀ i : Fin (2 + r'),
          (restrictMarks B.val (keepSecondAuxEmb r r')).mark i =
            cast hC_eq.symm ((DM.addMarks L₀.presentation.marked r' yA hyA_legal).mark i) := by
        intro i
        obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
        rw [show (restrictMarks B.val (keepSecondAuxEmb r r')).mark (finSumFinEquiv si) =
            B.val.mark (keepSecondAuxEmb r r' (finSumFinEquiv si)) from rfl, hB_mark]
        cases si with
        | inl m =>
          have hidx : finCongr hEq.symm (keepSecondAuxEmb r r' (finSumFinEquiv (Sum.inl m))) =
              finSumFinEquiv (Sum.inl m : Fin 2 ⊕ Fin (r + r')) := by
            apply Fin.ext; simp [keepSecondAuxEmb, Function.Embedding.sumMap]
          rw [hidx]; simp [FloerAuxMarks.markedCurve, DM.addMarks, L₀_ext]
        | inr j =>
          have hidx : finCongr hEq.symm (keepSecondAuxEmb r r' (finSumFinEquiv (Sum.inr j))) =
              finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr j)) : Fin 2 ⊕ Fin (r + r')) := by
            apply Fin.ext; simp [keepSecondAuxEmb, Function.Embedding.sumMap]; omega
          rw [hidx]; simp [FloerAuxMarks.markedCurve, DM.addMarks, L₀_ext, yExt]
      -- Transport `hContr_ext` across `Homeomorph.refl` iso and `hEq`.
      have hA_eq : ∀ (m₂ : ℕ) (h : 2 + (r + r') = m₂) (emb : Fin (2 + r') ↪ Fin m₂)
          (hc : (cast (congrArg (DM.StableMarked 0) h) L₀_ext.markedCurve).val.curve.C =
            L₀.presentation.marked.curve.C),
          (∀ i, (restrictMarks (cast (congrArg (DM.StableMarked 0) h) L₀_ext.markedCurve).val emb).mark i =
            cast hc.symm ((DM.addMarks L₀.presentation.marked r' yA hyA_legal).mark i)) →
          DM.Contraction (restrictMarks (cast (congrArg (DM.StableMarked 0) h) L₀_ext.markedCurve).val emb)
            L'.markedCurve.val (fun z => st.contract (cast hc z)) := by
        rintro _ rfl emb _ hm
        dsimp only [cast_eq] at hm ⊢
        let hiso : GW.MarkedCurve.Iso
            (restrictMarks L₀_ext.markedCurve.val emb)
            (DM.addMarks L₀.presentation.marked r' yA hyA_legal) :=
          { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) L₀.presentation.marked.curve.N ω
            hom := Equiv.refl L₀.presentation.marked.curve.C
            hom_ν := fun _ => rfl
            hom_mark := fun i => hm i }
        exact contraction_trans (DM.Contraction.iso hiso) hContr_ext
      exact hA_eq ((2 + r) + r') hEq (keepSecondAuxEmb r r') hC_eq hmarks_eq
    have hNC_T : NoConst T.val (fun _ => ()) := fun K hK _ =>
      noUnstableRational_of_isStable 0 (2 + r') T.val T.2 K hK
    have hNC_L' : NoConst L'.markedCurve.val (fun _ => ()) := fun K hK _ =>
      noUnstableRational_of_isStable 0 (2 + r') L'.markedCurve.val L'.markedCurve.2 K hK
    obtain ⟨eIso, heIso⟩ := iso_of_contractions ht_contr hB_restr_contr
      (fun _ => ()) (fun _ => ()) hNC_T hNC_L' (fun _ => rfl)
    intro z
    dsimp only [F']
    rw [hcast_pt z, ht_eq]
    have h1 := heIso (cast hC_eq.symm z)
    have h2 : GW.intoUniversal T (t (cast hC_eq.symm z)) =
        GW.intoUniversal L'.markedCurve (eIso.hom (t (cast hC_eq.symm z))) :=
      Quotient.sound ⟨eIso.hom, Set.mem_range.mpr ⟨eIso, rfl⟩, eIso.hom_mark, rfl⟩
    rw [h2, h1, cast_cast, cast_eq]
  -- Deduce exact `wholeGraph` image equality using `wholeGraph_eq_union` (for `⊆`) and
  -- compactness + `closure_minimal` (for `⊇`)!
  have hF'_point : ∀ q : b₀.tree.Preimage,
      F' (L₀_ext.point q) =
        GW.intoUniversal L'.markedCurve
          (st.contract (L₀.presentation.curve.symm (b₀.tree.curveMk q))) :=
    fun q => hF'_eq (L₀.presentation.curve.symm (b₀.tree.curveMk q))
  have hF'_aux : ∀ j : Fin (k₀ + 1),
      F' (auxPointCurve L₀_ext (b₀.tree.markPoint j)) =
        GW.intoUniversal L'.markedCurve
          (st.contract (L₀.presentation.curve.symm (b₀.tree.markPoint j))) :=
    fun j => hF'_eq (L₀.presentation.curve.symm (b₀.tree.markPoint j))
  apply Set.Subset.antisymm
  · rw [wholeGraph_eq_union D (hD ▸ hCF) b₀.toData L₀_ext,
        wholeGraph_eq_union D (hD ▸ hCF) st.traj.toData L']
    rintro ⟨g, u⟩ ⟨⟨g₀, u₀⟩, hu₀, hmap⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap
    rcases hu₀ with ⟨q, hqp, hpair⟩ | hu₀_end
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      change (trajObs b₀.toData q, F' (L₀_ext.point q)) ∈ _
      rw [hF'_point q]
      rcases st.graph_fwd q hqp with ⟨q', hq'p, hobs', hpt'⟩ | ⟨j', t', hobs', hpt'⟩
      · left
        refine ⟨q', hq'p, Prod.ext hobs'.symm ?_⟩
        show GW.intoUniversal L'.markedCurve (st.contract (L₀.presentation.curve.symm (b₀.tree.curveMk q))) =
          L'.point q'
        unfold FloerAuxMarks.point
        congr 1
        apply L'.presentation.curve.injective
        rw [L'.presentation.curve.apply_symm_apply]
        exact hpt'
      · right
        rw [Set.mem_iUnion]
        refine ⟨j', t', Prod.ext hobs' ?_⟩
        show GW.intoUniversal L'.markedCurve (st.contract (L₀.presentation.curve.symm (b₀.tree.curveMk q))) =
          auxPointCurve L' (st.traj.tree.markPoint j')
        unfold auxPointCurve
        congr 1
        apply L'.presentation.curve.injective
        rw [L'.presentation.curve.apply_symm_apply]
        exact hpt'
    · rw [Set.mem_iUnion] at hu₀_end
      rcases hu₀_end with ⟨j, t, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      change (((b₀.toData.building.orbit j).angleLoop t, t,
          AN.FloerSimplex.vertex (b₀.toData.line.vertex j)),
          F' (auxPointCurve L₀_ext (b₀.tree.markPoint j))) ∈ _
      rw [hF'_aux j]
      obtain ⟨j', hpt, hv, horb⟩ := st.marks_fwd j
      have hloop_eq : ∀ {v₁ v₂ : Fin (n + 1)} (o₁ : σ.Orbit v₁) (o₂ : σ.Orbit v₂),
          v₁ = v₂ → HEq o₁ o₂ → o₂.angleLoop t = o₁.angleLoop t := by
        rintro v _ o₁ _ rfl h; cases eq_of_heq h; rfl
      right
      rw [Set.mem_iUnion]
      refine ⟨j', t, Prod.ext ?_ ?_⟩
      · exact Prod.ext (hloop_eq _ _ hv horb) (Prod.ext rfl (congrArg AN.FloerSimplex.vertex hv.symm))
      · show GW.intoUniversal L'.markedCurve (st.contract (L₀.presentation.curve.symm (b₀.tree.markPoint j))) =
          auxPointCurve L' (st.traj.tree.markPoint j')
        unfold auxPointCurve
        congr 1
        apply L'.presentation.curve.injective
        rw [L'.presentation.curve.apply_symm_apply]
        exact hpt
  · -- Reverse inclusion: `st.traj.toData.wholeGraph D L'` is the closure of punctured points,
    -- while `(Prod.map id F') '' (b₀.toData.wholeGraph D L₀_ext)` is compact hence closed!
    have hF'_cont :
        letI := D.curves.points 0 (2 + (r + r'))
        letI := D.curves.points 0 (2 + r')
        Continuous F' := by
      subst hD
      letI := D.curves.points 0 (2 + (r + r'))
      letI := D.curves.points 0 ((2 + r) + r')
      letI := D.curves.points 0 (2 + r')
      have hcast_cont : Continuous (fun q : DM.PointedClasses 0 (2 + (r + r')) =>
          cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) q) := by
        have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂),
            @Continuous (DM.PointedClasses 0 m₁) (DM.PointedClasses 0 m₂)
              (D.curves.points 0 m₁).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
              (D.curves.points 0 m₂).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
              (fun q => cast (congrArg (DM.PointedClasses 0) he) q) := by
          rintro m₁ _ rfl
          exact @continuous_id _ (D.curves.points 0 m₁).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        exact h _ _ (Nat.add_assoc 2 r r').symm
      exact hF.1.comp hcast_cont
    have htop_prod : ∀ s,
        (FloerAuxMarks.productMetric D.metric D.curves s).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + s))
            inferInstance (D.curves.points 0 (2 + s)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
      fun s => congrArg (fun τ => @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + s)) τ
        (D.curves.points 0 (2 + s)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) D.compatible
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
    have hT2_GS_prod : T2Space (GraphSpace X n) := by
      have h1 : @T2Space (GraphSpace X n) D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
        letI : MetricSpace (GraphSpace X n) := D.metric
        letI : TopologicalSpace (GraphSpace X n) :=
          D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        refine ⟨fun {a b} hab => ?_⟩
        have hpos : 0 < dist a b := dist_pos.mpr hab
        refine ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2),
          Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
          Metric.mem_ball_self (half_pos hpos), Set.disjoint_left.mpr fun z hza hzb => ?_⟩
        rw [Metric.mem_ball, dist_comm] at hza
        rw [Metric.mem_ball] at hzb
        have htri := dist_triangle a z b
        have hsum := add_lt_add hza hzb
        rw [add_halves] at hsum
        exact not_lt.mpr htri hsum
      rwa [D.compatible] at h1
    have hclosed_img :
        @IsClosed _ (FloerAuxMarks.productMetric D.metric D.curves r').toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          ((Prod.map id F') '' (b₀.toData.wholeGraph D L₀_ext)) := by
      rw [htop_prod r']
      letI : MetricSpace (DM.PointedClasses 0 (2 + (r + r'))) := D.curves.points 0 (2 + (r + r'))
      letI : MetricSpace (DM.PointedClasses 0 (2 + r')) := D.curves.points 0 (2 + r')
      haveI : CompactSpace (DM.PointedClasses 0 (2 + (r + r'))) := by
        subst hD
        exact hComp_pts (r + r') (by unfold DM.stableRange; have := L₀.positive; omega)
      haveI : CompactSpace (GraphSpace X n) := hComp_GS_prod
      haveI : T2Space (GraphSpace X n) := hT2_GS_prod
      have hcl_wg : IsClosed (b₀.toData.wholeGraph D L₀_ext) := by
        rw [← htop_prod (r + r')]
        letI : TopologicalSpace (GraphSpace X n × DM.PointedClasses 0 (2 + (r + r'))) :=
          (FloerAuxMarks.productMetric D.metric D.curves (r + r')).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        exact isClosed_closure
      exact (hcl_wg.isCompact.image (continuous_id.prodMap hF'_cont)).isClosed
    letI : TopologicalSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r')) :=
      (FloerAuxMarks.productMetric D.metric D.curves r').toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact closure_minimal (fun z hz => by
      obtain ⟨q', hq'p, rfl⟩ := hz
      obtain ⟨q, hqp, hobs, hpt⟩ := st.graph_bwd q' hq'p
      refine ⟨(trajObs b₀.toData q, L₀_ext.point q), ?_, ?_⟩
      · letI : TopologicalSpace (GraphSpace X n × DM.PointedClasses 0 (2 + (r + r'))) :=
          (FloerAuxMarks.productMetric D.metric D.curves (r + r')).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        exact subset_closure ⟨q, hqp, rfl⟩
      · apply Prod.ext
        · exact hobs
        · show F' (L₀_ext.point q) = L'.point q'
          rw [hF'_point q]
          unfold FloerAuxMarks.point
          congr 1
          apply L'.presentation.curve.injective
          rw [L'.presentation.curve.apply_symm_apply]
          exact hpt)
      hclosed_img

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
