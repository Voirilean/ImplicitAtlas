import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitDomainSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.DualTree
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Dom
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.Chartwise

/-!
# Combinatorial stability and cylinder-coordinate uniqueness on `FloerAuxMarks`

Proves Part B of `TrajCompactLimitDomainTreeStep`:
1. Every auxiliary mark lifts to `T.puncturedNorm`.
2. Every piece `i : Fin k` contains at least one auxiliary mark in `T.puncturedNorm i`.
3. Every bubble branch point `q` (`q.1 ≠ T.main (T.pieceOf q.1)`) shares its constant cylinder
   coordinate with at least two distinct auxiliary marks in `T.puncturedNorm (T.pieceOf q.1)`.
4. A non-nodal main-branch point `(T.main i, x₀)` is uniquely determined in `T.puncturedNorm i`
   by its cylinder coordinate `T.cylinder i (T.main i) x₀`.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.DualTree

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Combinatorics

/-! ### Constancy of holomorphic functions on `RiemannSphere` -/

theorem riemannSphere_mdifferentiable_const {f : AN.RiemannSphere → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    ∀ x y : AN.RiemannSphere, f x = f y := by
  have hcont : Continuous f := hf.continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hg_diff : Differentiable ℂ (fun z : ℂ => f (OnePoint.some z)) := by
    intro z
    have hfz := hf (OnePoint.some z)
    rw [mdifferentiableAt_iff] at hfz
    have h2 := hfz.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, id_eq,
      Chartwise.chartAt_coe, AN.RiemannSphere.chart0_apply,
      AN.RiemannSphere.chart0_symm_apply, AN.RiemannSphere.toC_coe,
      Set.range_id, differentiableWithinAt_univ,
      chartAt_self_eq, PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply] at h2
    exact h2
  have hg_const : ∀ z w : ℂ, f (OnePoint.some z) = f (OnePoint.some w) := by
    intro z w
    exact hg_diff.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
      ⟨C, by rintro _ ⟨u, rfl⟩; exact hC (OnePoint.some u) (mem_univ _)⟩) z w
  have hinf : f OnePoint.infty = f (OnePoint.some 0) := by
    by_contra hne
    have hopen : IsOpen (f ⁻¹' {f (OnePoint.some 0)}ᶜ) :=
      isOpen_compl_singleton.preimage hcont
    have hmem : (OnePoint.infty : AN.RiemannSphere) ∈ f ⁻¹' {f (OnePoint.some 0)}ᶜ := hne
    have hcomp := (OnePoint.isOpen_iff_of_mem hmem).mp hopen |>.2
    have hpre : (OnePoint.some : ℂ → AN.RiemannSphere) ⁻¹' (f ⁻¹' {f (OnePoint.some 0)}ᶜ) = ∅ := by
      ext z
      simp [hg_const z 0]
    rw [hpre, Set.compl_empty] at hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
    have hmemR : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at hmemR
    linarith [le_max_left R 0]
  intro x y
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => rw [hinf, hg_const 0 w]
  | coe z =>
    induction y using OnePoint.rec with
    | infty => rw [hinf, hg_const z 0]
    | coe w => exact hg_const z w

theorem cylinder_const_of_bubble {k : ℕ} (T : AN.FloerCylinderTree k) (c : T.Branch)
    (hc : c ≠ T.main (T.pieceOf c)) (x y : AN.RiemannSphere) :
    T.cylinder (T.pieceOf c) c x = T.cylinder (T.pieceOf c) c y := by
  have hhol := T.cylinder_holomorphic (T.pieceOf c) c rfl
  have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf c) c = Set.univ := by
    unfold AN.cylinderDomain
    rw [if_neg hc]
  rw [hdom, mdifferentiableOn_univ] at hhol
  exact AN.Cylinder.coord_injective (riemannSphere_mdifferentiable_const hhol x y)

/-! ### Exact characterization of `T.glueSetoid` -/

theorem glueRel_unique {k : ℕ} (T : AN.FloerCylinderTree k) {p q r : T.Preimage}
    (h1 : T.GlueRel p q ∨ T.GlueRel q p) (h2 : T.GlueRel p r ∨ T.GlueRel r p) :
    q = r := by
  have hne_end_bub : ∀ (i : Fin k) (n : Fin T.nBubble) (s : Fin 2),
      T.negPoint i ≠ T.bubbleNode n s ∧ T.posPoint i ≠ T.bubbleNode n s :=
    fun i n s => T.ends_ne_bubbleNode i n s
  have hpos_ne_neg : ∀ i j : Fin k, T.posPoint i ≠ T.negPoint j := by
    intro i j h
    have hm : T.main i = T.main j := congrArg Prod.fst h
    have hij : i = j := T.main_injective hm
    subst hij
    exact (T.negEnd_ne_posEnd i).symm (congrArg Prod.snd h)
  have hpos_inj : Function.Injective T.posPoint := fun i j h => T.main_injective (congrArg Prod.fst h)
  have hneg_inj : Function.Injective T.negPoint := fun i j h => T.main_injective (congrArg Prod.fst h)
  rcases h1 with (⟨n1, hp1, hq1⟩ | ⟨i1, hi1, hp1, hq1⟩) | (⟨n1, hq1, hp1⟩ | ⟨i1, hi1, hq1, hp1⟩) <;>
  rcases h2 with (⟨n2, hp2, hr2⟩ | ⟨i2, hi2, hp2, hr2⟩) | (⟨n2, hr2, hp2⟩ | ⟨i2, hi2, hr2, hp2⟩)
  · have h := @T.bubbleNode_injective (n1, 0) (n2, 0) (hp1.symm.trans hp2)
    have hn : n1 = n2 := congrArg Prod.fst h
    subst hn; exact hq1.trans hr2.symm
  · exact absurd (hp2.symm.trans hp1) (hne_end_bub i2 n1 0).2
  · have h := @T.bubbleNode_injective (n1, 0) (n2, 1) (hp1.symm.trans hp2)
    have h2 : (0 : Fin 2) = 1 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · exact absurd (hp2.symm.trans hp1) (hne_end_bub _ n1 0).1
  · exact absurd (hp1.symm.trans hp2) (hne_end_bub i1 n2 0).2
  · have hi : i1 = i2 := hpos_inj (hp1.symm.trans hp2)
    subst hi; exact hq1.trans hr2.symm
  · exact absurd (hp1.symm.trans hp2) (hne_end_bub i1 n2 1).2
  · exact absurd (hp1.symm.trans hp2) (hpos_ne_neg i1 _)
  · have h := @T.bubbleNode_injective (n1, 1) (n2, 0) (hp1.symm.trans hp2)
    have h2 : (1 : Fin 2) = 0 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · exact absurd (hp2.symm.trans hp1) (hne_end_bub i2 n1 1).2
  · have h := @T.bubbleNode_injective (n1, 1) (n2, 1) (hp1.symm.trans hp2)
    have hn : n1 = n2 := congrArg Prod.fst h
    subst hn; exact hq1.trans hr2.symm
  · exact absurd (hp2.symm.trans hp1) (hne_end_bub _ n1 1).1
  · exact absurd (hp1.symm.trans hp2) (hne_end_bub _ n2 0).1
  · exact absurd (hp2.symm.trans hp1) (hpos_ne_neg i2 _)
  · exact absurd (hp1.symm.trans hp2) (hne_end_bub _ n2 1).1
  · have hfin : (⟨i1.val + 1, hi1⟩ : Fin k) = ⟨i2.val + 1, hi2⟩ := hneg_inj (hp1.symm.trans hp2)
    have hi : i1 = i2 := Fin.ext (by have := congrArg Fin.val hfin; simp at this; omega)
    subst hi; exact hq1.trans hr2.symm

theorem glueRel_ne {k : ℕ} (T : AN.FloerCylinderTree k) {p q : T.Preimage} (h : T.GlueRel p q) :
    p ≠ q := by
  intro heq
  subst heq
  rcases h with ⟨n, hp0, hp1⟩ | ⟨i, hi, hp, hq⟩
  · have h := @T.bubbleNode_injective (n, 0) (n, 1) (hp0.symm.trans hp1)
    have h2 : (0 : Fin 2) = 1 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · have hm : T.main i = T.main ⟨i.val + 1, hi⟩ := congrArg Prod.fst (hp.symm.trans hq)
    have hi' := T.main_injective hm
    have := congrArg Fin.val hi'
    simp at this

theorem curveMk_eq_iff {k : ℕ} (T : AN.FloerCylinderTree k) (p q : T.Preimage) :
    T.curveMk p = T.curveMk q ↔ p = q ∨ T.GlueRel p q ∨ T.GlueRel q p := by
  constructor
  · intro h
    have hrel : Relation.EqvGen T.GlueRel p q := Quotient.exact h
    clear h
    induction hrel with
    | rel a b hab => exact Or.inr (Or.inl hab)
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | h1 | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | h1
      · exact ih2
      · rcases ih2 with rfl | h2
        · exact Or.inr h1
        · have hac : a = c := glueRel_unique T h1.symm h2
          exact Or.inl hac
  · rintro (rfl | h | h)
    · rfl
    · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
    · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))

/-! ### Part (B4): Non-nodal main-branch point uniqueness -/

theorem eq_main_of_cylinder_eq {k : ℕ} (T : AN.FloerCylinderTree k)
    (i : Fin k) (x₀ : AN.RiemannSphere)
    (hxneg : x₀ ≠ T.negEnd i) (hxpos : x₀ ≠ T.posEnd i)
    (hnbub : ∀ (nd : Fin T.nBubble) (s : Fin 2), (T.main i, x₀) ≠ T.bubbleNode nd s)
    (q : T.Preimage) (hq : q ∈ T.puncturedNorm i)
    (hcyl : T.cylinder i q.1 q.2 = T.cylinder i (T.main i) x₀) :
    q = (T.main i, x₀) := by
  by_cases hmain : q.1 = T.main i
  · have hqneg : q.2 ≠ T.negEnd i := by
      intro h
      apply hq.2
      left
      exact Prod.ext hmain h
    have hqpos : q.2 ≠ T.posEnd i := by
      intro h
      apply hq.2
      right
      exact Prod.ext hmain h
    have hcyl' : T.cylinder i (T.main i) q.2 = T.cylinder i (T.main i) x₀ := hmain ▸ hcyl
    have heq := (T.cylinder_main_bijective i).1
      (a₁ := ⟨q.2, hqneg, hqpos⟩) (a₂ := ⟨x₀, hxneg, hxpos⟩) hcyl'
    exact Prod.ext hmain (congrArg Subtype.val heq)
  · exfalso
    have hpi : T.pieceOf q.1 = i := hq.1
    let G := (AN.nodeAdjacency T.bubbleNode).induce {c | T.pieceOf c = i}
    have hreach := (T.piece_connected i) ⟨q.1, hpi⟩ ⟨T.main i, T.main_piece i⟩
    obtain ⟨w⟩ := hreach
    -- Walk induction: from any bubble branch `u` with `T.cylinder i u _ = T.cylinder i (T.main i) x₀`
    -- to `T.main i`, there must be an edge from a bubble branch to `T.main i`.
    suffices ∀ {u v : {c | T.pieceOf c = i}} (p : G.Walk u v),
        u.1 ≠ T.main i → v.1 = T.main i →
        (∃ y : AN.RiemannSphere, T.cylinder i u.1 y = T.cylinder i (T.main i) x₀) → False by
      exact this w hmain rfl ⟨q.2, hcyl⟩
    intro u v p
    induction p with
    | nil => intro hu hv _; exact hu hv
    | @cons a b c hab p ih =>
      intro ha hc ⟨y, hy⟩
      have hadj : ∃ n : Fin T.nBubble,
          ((T.bubbleNode n 0).1 = a.1 ∧ (T.bubbleNode n 1).1 = b.1) ∨
          ((T.bubbleNode n 0).1 = b.1 ∧ (T.bubbleNode n 1).1 = a.1) := by
        rcases hab with ⟨_, hrel⟩
        rcases hrel with ⟨n, h0, h1⟩ | ⟨n, h0, h1⟩
        · exact ⟨n, Or.inl ⟨h0, h1⟩⟩
        · exact ⟨n, Or.inr ⟨h0, h1⟩⟩
      obtain ⟨nd, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hadj
      · have hpi0 : T.pieceOf (T.bubbleNode nd 0).1 = i := h0.symm ▸ a.2
        have hcyl_a : T.cylinder i a.1 (T.bubbleNode nd 0).2 = T.cylinder i (T.main i) x₀ := by
          have hconst := cylinder_const_of_bubble T a.1 (by rwa [a.2]) (T.bubbleNode nd 0).2 y
          rw [a.2] at hconst
          exact hconst.trans hy
        have hcyl_b : T.cylinder i b.1 (T.bubbleNode nd 1).2 = T.cylinder i (T.main i) x₀ := by
          have hnd := T.cylinder_node nd
          rw [hpi0, h0, h1] at hnd
          exact hnd.symm.trans hcyl_a
        by_cases hb : b.1 = T.main i
        · have hxnd : (T.bubbleNode nd 1).2 = x₀ := by
            have hne := T.ends_ne_bubbleNode i nd 1
            have hne0 : (T.bubbleNode nd 1).2 ≠ T.negEnd i := fun h =>
              hne.1 (Prod.ext (h1.trans hb).symm h.symm)
            have hne1 : (T.bubbleNode nd 1).2 ≠ T.posEnd i := fun h =>
              hne.2 (Prod.ext (h1.trans hb).symm h.symm)
            exact congrArg Subtype.val ((T.cylinder_main_bijective i).1
              (a₁ := ⟨(T.bubbleNode nd 1).2, hne0, hne1⟩) (a₂ := ⟨x₀, hxneg, hxpos⟩)
              (hb ▸ hcyl_b))
          exact hnbub nd 1 (Prod.ext (h1.trans hb).symm hxnd.symm)
        · exact ih hb hc ⟨(T.bubbleNode nd 1).2, hcyl_b⟩
      · have hpi0 : T.pieceOf (T.bubbleNode nd 0).1 = i := h0.symm ▸ b.2
        have hcyl_a : T.cylinder i a.1 (T.bubbleNode nd 1).2 = T.cylinder i (T.main i) x₀ := by
          have hconst := cylinder_const_of_bubble T a.1 (by rwa [a.2]) (T.bubbleNode nd 1).2 y
          rw [a.2] at hconst
          exact hconst.trans hy
        have hcyl_b : T.cylinder i b.1 (T.bubbleNode nd 0).2 = T.cylinder i (T.main i) x₀ := by
          have hnd := T.cylinder_node nd
          rw [hpi0, h0, h1] at hnd
          exact hnd.trans hcyl_a
        by_cases hb : b.1 = T.main i
        · have hxnd : (T.bubbleNode nd 0).2 = x₀ := by
            have hne := T.ends_ne_bubbleNode i nd 0
            have hne0 : (T.bubbleNode nd 0).2 ≠ T.negEnd i := fun h =>
              hne.1 (Prod.ext (h0.trans hb).symm h.symm)
            have hne1 : (T.bubbleNode nd 0).2 ≠ T.posEnd i := fun h =>
              hne.2 (Prod.ext (h0.trans hb).symm h.symm)
            exact congrArg Subtype.val ((T.cylinder_main_bijective i).1
              (a₁ := ⟨(T.bubbleNode nd 0).2, hne0, hne1⟩) (a₂ := ⟨x₀, hxneg, hxpos⟩)
              (hb ▸ hcyl_b))
          exact hnbub nd 0 (Prod.ext (h0.trans hb).symm hxnd.symm)
        · exact ih hb hc ⟨(T.bubbleNode nd 0).2, hcyl_b⟩

/-! ### Component correspondence between `L.markedCurve` and `T.Branch` -/

section AuxMarks

variable {k r : ℕ} {T : AN.FloerCylinderTree k} (L : FloerAuxMarks T r)

theorem mk_eq_mk_iff_branch (x y : L.markedCurve.val.curve.N) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      (L.presentation.normal x).1 = (L.presentation.normal y).1 := by
  constructor
  · intro h
    have hf : Continuous (fun z : L.markedCurve.val.curve.N => (L.presentation.normal z).1) :=
      continuous_fst.comp L.presentation.normal.continuous
    have hcomp : y ∈ connectedComponent x := by
      rw [← ConnectedComponents.coe_eq_coe.mp h.symm]
      exact mem_connectedComponent
    exact (isConnected_connectedComponent.image _ hf.continuousOn).isPreconnected.subsingleton
      ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hcomp, rfl⟩
  · intro h
    apply ConnectedComponents.coe_eq_coe.mpr
    let S : Set T.Preimage := {p | p.1 = (L.presentation.normal x).1}
    have hS_conn : IsPreconnected S := by
      have hS_eq : S = (fun z : AN.RiemannSphere => ((L.presentation.normal x).1, z)) '' univ := by
        ext ⟨c, z⟩
        simp [S, eq_comm]
      rw [hS_eq]
      exact isPreconnected_univ.image _ (continuous_const.prod_mk continuous_id).continuousOn
    have hpre_conn : IsPreconnected (L.presentation.normal.symm '' S) :=
      hS_conn.image _ L.presentation.normal.symm.continuous.continuousOn
    have hx_mem : x ∈ L.presentation.normal.symm '' S :=
      ⟨L.presentation.normal x, rfl, L.presentation.normal.symm_apply_apply x⟩
    have hy_mem : y ∈ L.presentation.normal.symm '' S :=
      ⟨L.presentation.normal y, h.symm, L.presentation.normal.symm_apply_apply y⟩
    exact connectedComponent_eq (hpre_conn.subset_connectedComponent hx_mem hy_mem)

/-- The branch of `T` corresponding to a normalization component of `L.markedCurve`. -/
def compBranch (K : Comp L.markedCurve) : T.Branch :=
  (L.presentation.normal (Quotient.exists_rep K).choose).1

theorem compBranch_mk (x : L.markedCurve.val.curve.N) :
    compBranch L (ConnectedComponents.mk x) = (L.presentation.normal x).1 := by
  unfold compBranch
  exact (mk_eq_mk_iff_branch L _ x).mp (Quotient.exists_rep (ConnectedComponents.mk x)).choose_spec

theorem compBranch_injective : Function.Injective (compBranch L) := by
  intro K₁ K₂ h
  obtain ⟨x₁, hx₁⟩ : ∃ x, ConnectedComponents.mk x = K₁ := Quotient.exists_rep K₁
  obtain ⟨x₂, hx₂⟩ : ∃ x, ConnectedComponents.mk x = K₂ := Quotient.exists_rep K₂
  rw [← hx₁, ← hx₂] at h ⊢
  rw [compBranch_mk, compBranch_mk] at h
  exact (mk_eq_mk_iff_branch L x₁ x₂).mpr h

/-- The component of `L.markedCurve` corresponding to a branch `c : T.Branch`. -/
def branchComp (c : T.Branch) : Comp L.markedCurve :=
  ConnectedComponents.mk (L.presentation.normal.symm (c, OnePoint.some 0))

theorem compBranch_branchComp (c : T.Branch) : compBranch L (branchComp L c) = c := by
  unfold branchComp
  rw [compBranch_mk, L.presentation.normal.apply_symm_apply]

theorem paired_glueRel {x y : L.markedCurve.val.curve.N}
    (h : L.markedCurve.val.curve.Paired x y) :
    T.GlueRel (L.presentation.normal x) (L.presentation.normal y) ∨
    T.GlueRel (L.presentation.normal y) (L.presentation.normal x) := by
  have hne : L.presentation.normal x ≠ L.presentation.normal y :=
    fun heq => h.1 (L.presentation.normal.injective heq)
  have hmk : T.curveMk (L.presentation.normal x) = T.curveMk (L.presentation.normal y) := by
    rw [← L.presentation.commute, ← L.presentation.commute]
    exact congrArg L.presentation.curve h.2
  exact (curveMk_eq_iff T _ _).mp hmk |>.resolve_left hne

/-- Any mark of `L.markedCurve` that does not lie on `T.main 0` (at `negEnd 0`) or `T.main (k-1)`
(at `posEnd (k-1)`) is an auxiliary mark `L.y j`. -/
theorem mark_aux_of_not_main {m : Fin (2 + r)} {x : L.markedCurve.val.curve.N}
    (hx : L.markedCurve.val.curve.ν x = L.markedCurve.val.mark m)
    (hnot0 : L.presentation.normal x ≠ T.negPoint ⟨0, T.one_le⟩)
    (hnot1 : L.presentation.normal x ≠ T.posPoint ⟨k - 1, by have := T.one_le; omega⟩) :
    ∃ j : Fin r, L.presentation.curve.symm (T.curveMk (L.presentation.normal x)) = L.y j ∧
      m = finSumFinEquiv (Sum.inr j) := by
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := 2) (n := r)).surjective m
  cases z with
  | inl a =>
    exfalso
    have hx' : L.presentation.marked.curve.ν x =
        (DM.addMarks L.presentation.marked r L.y L.legal).mark (finSumFinEquiv (Sum.inl a)) := hx
    rw [addMarks_old] at hx'
    have hmk : T.curveMk (L.presentation.normal x) = L.presentation.curve (L.presentation.marked.mark a) := by
      rw [← L.presentation.commute, hx']
    fin_cases a
    · change T.curveMk (L.presentation.normal x) =
        L.presentation.curve (L.presentation.marked.mark 0) at hmk
      rw [L.presentation.minus] at hmk
      have h0 : T.markPoint 0 = T.curveMk (T.negPoint ⟨0, T.one_le⟩) := by
        simp [AN.FloerCylinderTree.markPoint, show 0 < k by have := T.one_le; omega]
      rw [h0] at hmk
      rcases (curveMk_eq_iff T _ _).mp hmk with heq | hrel | hrel
      · exact hnot0 heq
      · rcases hrel with ⟨nd, -, h1⟩ | ⟨i, hi, -, h1⟩
        · exact (T.ends_ne_bubbleNode ⟨0, T.one_le⟩ nd 1).1 h1
        · have hi0 : (⟨i.val + 1, hi⟩ : Fin k) = ⟨0, T.one_le⟩ :=
            T.main_injective (congrArg Prod.fst h1.symm)
          have := congrArg Fin.val hi0; simp at this
      · rcases hrel with ⟨nd, h0', -⟩ | ⟨i, hi, h0', -⟩
        · exact (T.ends_ne_bubbleNode ⟨0, T.one_le⟩ nd 0).1 h0'
        · have hm : T.main i = T.main ⟨0, T.one_le⟩ := congrArg Prod.fst h0'.symm
          have hi0 : i = ⟨0, T.one_le⟩ := T.main_injective hm
          subst hi0
          exact T.negEnd_ne_posEnd ⟨0, T.one_le⟩ (congrArg Prod.snd h0')
    · change T.curveMk (L.presentation.normal x) =
        L.presentation.curve (L.presentation.marked.mark 1) at hmk
      rw [L.presentation.plus] at hmk
      have hl : T.markPoint (Fin.last k) = T.curveMk (T.posPoint ⟨k - 1, by have := T.one_le; omega⟩) := by
        simp [AN.FloerCylinderTree.markPoint]
      rw [hl] at hmk
      rcases (curveMk_eq_iff T _ _).mp hmk with heq | hrel | hrel
      · exact hnot1 heq
      · rcases hrel with ⟨nd, -, h1⟩ | ⟨i, hi, -, h1⟩
        · exact (T.ends_ne_bubbleNode ⟨k - 1, by have := T.one_le; omega⟩ nd 1).2 h1
        · have hm : T.main ⟨i.val + 1, hi⟩ = T.main ⟨k - 1, by have := T.one_le; omega⟩ :=
            congrArg Prod.fst h1.symm
          have heq := T.main_injective hm
          exact T.negEnd_ne_posEnd ⟨k - 1, by have := T.one_le; omega⟩
            ((congrArg T.negEnd heq).symm.trans (congrArg Prod.snd h1.symm))
      · rcases hrel with ⟨nd, h0', -⟩ | ⟨i, hi, h0', -⟩
        · exact (T.ends_ne_bubbleNode ⟨k - 1, by have := T.one_le; omega⟩ nd 0).2 h0'
        · have hm : T.main i = T.main ⟨k - 1, by have := T.one_le; omega⟩ :=
            congrArg Prod.fst h0'.symm
          have hi' := congrArg Fin.val (T.main_injective hm)
          dsimp at hi'; omega
  | inr j =>
    have hx' : L.presentation.marked.curve.ν x =
        (DM.addMarks L.presentation.marked r L.y L.legal).mark (finSumFinEquiv (Sum.inr j)) := hx
    rw [addMarks_new] at hx'
    refine ⟨j, ?_, rfl⟩
    rw [← L.presentation.commute, hx', L.presentation.curve.symm_apply_apply]

/-- For a branch point `a` on `T.main i` that is neither `T.negPoint i` nor `T.posPoint i`,
every component `K ∈ side L.markedCurve a ha` belongs to piece `i`, is not `T.main i`,
and has constant cylinder coordinate equal to `T.cylinder i (T.main i) (L.presentation.normal a).2`. -/
theorem bubble_side_properties {i : Fin k} {a : L.markedCurve.val.curve.N}
    (ha : a ∈ L.markedCurve.val.curve.branchPoints)
    (ham : (L.presentation.normal a).1 = T.main i)
    (hneg : L.presentation.normal a ≠ T.negPoint i)
    (hpos : L.presentation.normal a ≠ T.posPoint i) :
    ∀ K ∈ side L.markedCurve a ha,
      T.pieceOf (compBranch L K) = i ∧
      compBranch L K ≠ T.main i ∧
      ∀ x : AN.RiemannSphere,
        T.cylinder i (compBranch L K) x = T.cylinder i (T.main i) (L.presentation.normal a).2 := by
  let b := L.markedCurve.val.curve.partner a
  have hpa := L.markedCurve.val.curve.paired_partner ha
  have hgl := paired_glueRel L hpa
  have hba_bub : ∃ nd : Fin T.nBubble,
      (L.presentation.normal a = T.bubbleNode nd 0 ∧ L.presentation.normal b = T.bubbleNode nd 1) ∨
      (L.presentation.normal a = T.bubbleNode nd 1 ∧ L.presentation.normal b = T.bubbleNode nd 0) := by
    rcases hgl with (⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩) | (⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩)
    · exact ⟨nd, Or.inl ⟨h0, h1⟩⟩
    · have hj' : j = i := T.main_injective ((congrArg Prod.fst h0).symm.trans ham)
      subst hj'; exact absurd h0 hpos
    · exact ⟨nd, Or.inr ⟨h1, h0⟩⟩
    · have hj' : (⟨j.val + 1, hj⟩ : Fin k) = i :=
        T.main_injective ((congrArg Prod.fst h1).symm.trans ham)
      rw [hj'] at h1; exact absurd h1 hneg
  obtain ⟨nd₀, hnd₀⟩ := hba_bub
  have hb_ne : (L.presentation.normal b).1 ≠ T.main i := by
    intro heq
    exact paired_ne_comp L.markedCurve hpa ((mk_eq_mk_iff_branch L a b).mpr (ham.trans heq.symm))
  have hb_piece : T.pieceOf (L.presentation.normal b).1 = i := by
    rcases hnd₀ with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h1, ← T.bubbleNode_piece nd₀, ← h0, ham, T.main_piece]
    · rw [h0, T.bubbleNode_piece nd₀, ← h1, ham, T.main_piece]
  have hb_cyl : ∀ x : AN.RiemannSphere,
      T.cylinder i (L.presentation.normal b).1 x = T.cylinder i (T.main i) (L.presentation.normal a).2 := by
    intro x
    have hconst := cylinder_const_of_bubble T (L.presentation.normal b).1 (by rwa [hb_piece])
      x (L.presentation.normal b).2
    rw [hb_piece] at hconst
    rw [hconst]
    have hnd := T.cylinder_node nd₀
    rcases hnd₀ with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hpi0 : T.pieceOf (T.bubbleNode nd₀ 0).1 = i := by rw [← h0, ham, T.main_piece]
      rw [hpi0, ← h0, ← h1] at hnd
      rw [← hnd, ham]
    · have hpi0 : T.pieceOf (T.bubbleNode nd₀ 0).1 = i := by rw [← h0, hb_piece]
      rw [hpi0, ← h0, ← h1] at hnd
      rw [hnd, ham]
  have hnot_main : ∀ w ∈ side L.markedCurve a ha, compBranch L w ≠ T.main i := by
    intro w hw heq
    have hwa : w = ConnectedComponents.mk a :=
      compBranch_injective L (heq.trans (ham.symm.trans (compBranch_mk L a).symm))
    exact self_not_mem_side L.markedCurve ha (hwa ▸ hw)
  have hedge : ∀ (e : L.markedCurve.val.curve.nodes) (u v : Comp L.markedCurve),
      ((nodeEnd0 L.markedCurve e = u ∧ nodeEnd1 L.markedCurve e = v) ∨
       (nodeEnd0 L.markedCurve e = v ∧ nodeEnd1 L.markedCurve e = u)) →
      u ∈ side L.markedCurve a ha → v ∈ side L.markedCurve a ha →
      (T.pieceOf (compBranch L u) = i ∧
        ∀ x, T.cylinder i (compBranch L u) x = T.cylinder i (T.main i) (L.presentation.normal a).2) →
      (T.pieceOf (compBranch L v) = i ∧
        ∀ x, T.cylinder i (compBranch L v) x = T.cylinder i (T.main i) (L.presentation.normal a).2) := by
    intro e u v huv hu_side hv_side ⟨hu_piece, hu_cyl⟩
    have hu_ne : compBranch L u ≠ T.main i := hnot_main u hu_side
    have hv_ne : compBranch L v ≠ T.main i := hnot_main v hv_side
    -- Extract the pair of branches `(p_u, p_v)` of node `e` with `mk p_u = u`, `mk p_v = v`.
    have hpair_uv : ∃ p_u p_v : L.markedCurve.val.curve.N,
        L.markedCurve.val.curve.Paired p_u p_v ∧
        ConnectedComponents.mk p_u = u ∧ ConnectedComponents.mk p_v = v := by
      rcases huv with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨nodeBranch0 L.markedCurve e, nodeBranch1 L.markedCurve e,
          nodeBranch_paired L.markedCurve e, h0, h1⟩
      · exact ⟨nodeBranch1 L.markedCurve e, nodeBranch0 L.markedCurve e,
          (nodeBranch_paired L.markedCurve e).symm, h1, h0⟩
    obtain ⟨p_u, p_v, hpuv, hpu, hpv⟩ := hpair_uv
    have hbu : (L.presentation.normal p_u).1 = compBranch L u := by
      rw [← hpu, compBranch_mk]
    have hbv : (L.presentation.normal p_v).1 = compBranch L v := by
      rw [← hpv, compBranch_mk]
    -- Since `compBranch L u` is in piece `i` and `≠ T.main i`, `e` must be a bubble node.
    have hbub : ∃ nd : Fin T.nBubble,
        (L.presentation.normal p_u = T.bubbleNode nd 0 ∧ L.presentation.normal p_v = T.bubbleNode nd 1) ∨
        (L.presentation.normal p_u = T.bubbleNode nd 1 ∧ L.presentation.normal p_v = T.bubbleNode nd 0) := by
      rcases paired_glueRel L hpuv with (⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩) | (⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩)
      · exact ⟨nd, Or.inl ⟨h0, h1⟩⟩
      · exfalso
        have hm : compBranch L u = T.main j := hbu.symm.trans (congrArg Prod.fst h0)
        have hji : j = i := by rw [← T.main_piece j, ← hm, hu_piece]
        exact hu_ne (hji ▸ hm)
      · exact ⟨nd, Or.inr ⟨h1, h0⟩⟩
      · exfalso
        have hm : compBranch L u = T.main ⟨j.val + 1, hj⟩ := hbu.symm.trans (congrArg Prod.fst h1)
        have hji : (⟨j.val + 1, hj⟩ : Fin k) = i := by
          rw [← T.main_piece ⟨j.val + 1, hj⟩, ← hm, hu_piece]
        exact hu_ne (hji ▸ hm)
    obtain ⟨nd, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ := hbub
    · have hv_piece : T.pieceOf (compBranch L v) = i := by
        rw [← hbv, h1, ← T.bubbleNode_piece nd, ← h0, hbu, hu_piece]
      refine ⟨hv_piece, fun x => ?_⟩
      have hconst := cylinder_const_of_bubble T (compBranch L v) (by rwa [hv_piece])
        x (L.presentation.normal p_v).2
      rw [hv_piece] at hconst
      rw [hconst]
      have hnd := T.cylinder_node nd
      have hpi0 : T.pieceOf (T.bubbleNode nd 0).1 = i := by rw [← h0, hbu, hu_piece]
      rw [hpi0, ← h0, ← h1, hbu, hbv] at hnd
      exact hnd.symm.trans (hu_cyl (L.presentation.normal p_u).2)
    · have hv_piece : T.pieceOf (compBranch L v) = i := by
        rw [← hbv, h0, T.bubbleNode_piece nd, ← h1, hbu, hu_piece]
      refine ⟨hv_piece, fun x => ?_⟩
      have hconst := cylinder_const_of_bubble T (compBranch L v) (by rwa [hv_piece])
        x (L.presentation.normal p_v).2
      rw [hv_piece] at hconst
      rw [hconst]
      have hnd := T.cylinder_node nd
      have hpi0 : T.pieceOf (T.bubbleNode nd 0).1 = i := by rw [← h0, hbv, hv_piece]
      rw [hpi0, ← h0, ← h1, hbu, hbv] at hnd
      exact hnd.trans (hu_cyl (L.presentation.normal p_u).2)
  let c₀ : L.markedCurve.val.curve.nodes :=
    ⟨L.markedCurve.val.curve.ν a, a, b, hpa.1, rfl, hpa.2.symm⟩
  have hstep : ∀ u v : Comp L.markedCurve,
      reachWithout L.markedCurve c₀ u v →
      u ∈ side L.markedCurve a ha →
      ((T.pieceOf (compBranch L u) = i ∧
        ∀ x, T.cylinder i (compBranch L u) x = T.cylinder i (T.main i) (L.presentation.normal a).2) ↔
       (T.pieceOf (compBranch L v) = i ∧
        ∀ x, T.cylinder i (compBranch L v) x = T.cylinder i (T.main i) (L.presentation.normal a).2)) := by
    intro u v huv
    induction huv with
    | refl _ => intro _; exact Iff.rfl
    | symm x y hxy ih =>
      intro hy
      have hx : x ∈ side L.markedCurve a ha :=
        reachWithout_trans L.markedCurve hy (reachWithout_symm L.markedCurve hxy)
      exact (ih hx).symm
    | trans x y z hxy hyz ih1 ih2 =>
      intro hx
      have hy : y ∈ side L.markedCurve a ha := reachWithout_trans L.markedCurve hx hxy
      exact (ih1 hx).trans (ih2 hy)
    | rel x y hxy =>
      intro hx
      rcases hxy with ⟨e, he, h⟩
      have hy : y ∈ side L.markedCurve a ha :=
        reachWithout_trans L.markedCurve hx (Relation.EqvGen.rel _ _ ⟨e, he, h⟩)
      refine ⟨hedge e x y h hx hy, hedge e y x ?_ hy hx⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
  intro K hK
  have hb_base : T.pieceOf (compBranch L (ConnectedComponents.mk b)) = i ∧
      ∀ x, T.cylinder i (compBranch L (ConnectedComponents.mk b)) x =
        T.cylinder i (T.main i) (L.presentation.normal a).2 := by
    rw [compBranch_mk]
    exact ⟨hb_piece, hb_cyl⟩
  have hK_res := (hstep (ConnectedComponents.mk b) K hK (partner_mem_side L.markedCurve ha)).mp hb_base
  exact ⟨hK_res.1, hnot_main K hK, hK_res.2⟩

/-- Crossing `T.negPoint i` (when `0 < i`) enters a half-tree of pieces strictly `< i`. -/
theorem negEnd_side_piece_lt {i : Fin k} {a : L.markedCurve.val.curve.N}
    (ha : a ∈ L.markedCurve.val.curve.branchPoints)
    (hneg : L.presentation.normal a = T.negPoint i) :
    ∀ K ∈ side L.markedCurve a ha, (T.pieceOf (compBranch L K)).val < i.val := by
  let b := L.markedCurve.val.curve.partner a
  have hpa := L.markedCurve.val.curve.paired_partner ha
  have hgl := paired_glueRel L hpa
  have hb_pos : ∃ (j : Fin k) (hj : j.val + 1 < k),
      j.val + 1 = i.val ∧ L.presentation.normal b = T.posPoint j := by
    rcases hgl with (⟨nd, h0, -⟩ | ⟨j, hj, h0, -⟩) | (⟨nd, -, h1⟩ | ⟨j, hj, h0, h1⟩)
    · exact absurd (hneg.symm.trans h0) (T.ends_ne_bubbleNode i nd 0).1
    · exfalso
      have hm : T.main i = T.main j := congrArg Prod.fst (hneg.symm.trans h0)
      have hij : i = j := T.main_injective hm
      subst hij
      exact T.negEnd_ne_posEnd i (congrArg Prod.snd (hneg.symm.trans h0))
    · exact absurd (hneg.symm.trans h1) (T.ends_ne_bubbleNode i nd 1).1
    · have hm : T.main i = T.main ⟨j.val + 1, hj⟩ := congrArg Prod.fst (hneg.symm.trans h1)
      have hij := congrArg Fin.val (T.main_injective hm)
      exact ⟨j, hj, hij.symm, h0⟩
  obtain ⟨j₀, hj₀, hj₀i, hb_eq⟩ := hb_pos
  let c₀ : L.markedCurve.val.curve.nodes :=
    ⟨L.markedCurve.val.curve.ν a, a, b, hpa.1, rfl, hpa.2.symm⟩
  have hstep : ∀ u v : Comp L.markedCurve,
      reachWithout L.markedCurve c₀ u v →
      ((T.pieceOf (compBranch L u)).val < i.val ↔ (T.pieceOf (compBranch L v)).val < i.val) := by
    intro u v huv
    induction huv with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y hxy =>
      rcases hxy with ⟨e, he, h⟩
      have hne_c : e.1 ≠ L.markedCurve.val.curve.ν a := fun heq => he (Subtype.ext heq)
      have hgl_e := paired_glueRel L (nodeBranch_paired L.markedCurve e)
      have hrel_ends : ∀ (p q : L.markedCurve.val.curve.N),
          L.markedCurve.val.curve.ν p = e.1 →
          T.GlueRel (L.presentation.normal p) (L.presentation.normal q) →
          ((T.pieceOf (L.presentation.normal p).1).val < i.val ↔
           (T.pieceOf (L.presentation.normal q).1).val < i.val) := by
        intro p q hpν hrel
        rcases hrel with ⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩
        · rw [h0, h1, T.bubbleNode_piece nd]
        · rw [h0, h1]
          change (T.pieceOf (T.main j)).val < i.val ↔ (T.pieceOf (T.main ⟨j.val + 1, hj⟩)).val < i.val
          rw [T.main_piece, T.main_piece]
          dsimp
          have hne_ji : j.val + 1 ≠ i.val := by
            intro heq
            have hq_neg : L.presentation.normal q = T.negPoint i := by
              rw [h1]; exact congrArg T.negPoint (Fin.ext heq)
            have hqa : q = a := L.presentation.normal.injective (hq_neg.trans hneg.symm)
            have hpq : T.curveMk (L.presentation.normal p) = T.curveMk (L.presentation.normal q) :=
              Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨j, hj, h0, h1⟩))
            rw [← L.presentation.commute, ← L.presentation.commute] at hpq
            exact hne_c (hpν.symm.trans ((L.presentation.curve.injective hpq).trans (congrArg _ hqa)))
          omega
      have hiff_e : (T.pieceOf (compBranch L (nodeEnd0 L.markedCurve e))).val < i.val ↔
          (T.pieceOf (compBranch L (nodeEnd1 L.markedCurve e))).val < i.val := by
        unfold nodeEnd0 nodeEnd1
        rw [compBranch_mk, compBranch_mk]
        rcases hgl_e with h1 | h1
        · exact hrel_ends _ _ (nodeBranch0_ν L.markedCurve e) h1
        · exact (hrel_ends _ _ (nodeBranch1_ν L.markedCurve e) h1).symm
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiff_e
      · exact hiff_e.symm
  intro K hK
  have hb_lt : (T.pieceOf (compBranch L (ConnectedComponents.mk b))).val < i.val := by
    rw [compBranch_mk, hb_eq]
    change (T.pieceOf (T.main j₀)).val < i.val
    rw [T.main_piece]; omega
  exact (hstep (ConnectedComponents.mk b) K hK).mp hb_lt

/-- Crossing `T.posPoint i` (when `i + 1 < k`) enters a half-tree of pieces strictly `> i`. -/
theorem posEnd_side_piece_gt {i : Fin k} {a : L.markedCurve.val.curve.N}
    (ha : a ∈ L.markedCurve.val.curve.branchPoints)
    (hpos : L.presentation.normal a = T.posPoint i) :
    ∀ K ∈ side L.markedCurve a ha, i.val < (T.pieceOf (compBranch L K)).val := by
  let b := L.markedCurve.val.curve.partner a
  have hpa := L.markedCurve.val.curve.paired_partner ha
  have hgl := paired_glueRel L hpa
  have hb_neg : ∃ (hi : i.val + 1 < k), L.presentation.normal b = T.negPoint ⟨i.val + 1, hi⟩ := by
    rcases hgl with (⟨nd, h0, -⟩ | ⟨j, hj, h0, h1⟩) | (⟨nd, -, h1⟩ | ⟨j, hj, -, h1⟩)
    · exact absurd (hpos.symm.trans h0) (T.ends_ne_bubbleNode i nd 0).2
    · have hm : T.main i = T.main j := congrArg Prod.fst (hpos.symm.trans h0)
      have hij : i = j := T.main_injective hm
      subst hij
      exact ⟨hj, h1⟩
    · exact absurd (hpos.symm.trans h1) (T.ends_ne_bubbleNode i nd 1).2
    · exfalso
      have hm : T.main i = T.main ⟨j.val + 1, hj⟩ := congrArg Prod.fst (hpos.symm.trans h1)
      have hij : i = ⟨j.val + 1, hj⟩ := T.main_injective hm
      rw [← hij] at h1
      exact (T.negEnd_ne_posEnd i).symm (congrArg Prod.snd (hpos.symm.trans h1))
  obtain ⟨hi, hb_eq⟩ := hb_neg
  let c₀ : L.markedCurve.val.curve.nodes :=
    ⟨L.markedCurve.val.curve.ν a, a, b, hpa.1, rfl, hpa.2.symm⟩
  have hstep : ∀ u v : Comp L.markedCurve,
      reachWithout L.markedCurve c₀ u v →
      (i.val < (T.pieceOf (compBranch L u)).val ↔ i.val < (T.pieceOf (compBranch L v)).val) := by
    intro u v huv
    induction huv with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y hxy =>
      rcases hxy with ⟨e, he, h⟩
      have hne_c : e.1 ≠ L.markedCurve.val.curve.ν a := fun heq => he (Subtype.ext heq)
      have hgl_e := paired_glueRel L (nodeBranch_paired L.markedCurve e)
      have hrel_ends : ∀ (p q : L.markedCurve.val.curve.N),
          L.markedCurve.val.curve.ν p = e.1 →
          T.GlueRel (L.presentation.normal p) (L.presentation.normal q) →
          (i.val < (T.pieceOf (L.presentation.normal p).1).val ↔
           i.val < (T.pieceOf (L.presentation.normal q).1).val) := by
        intro p q hpν hrel
        rcases hrel with ⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩
        · rw [h0, h1, T.bubbleNode_piece nd]
        · rw [h0, h1]
          change i.val < (T.pieceOf (T.main j)).val ↔ i.val < (T.pieceOf (T.main ⟨j.val + 1, hj⟩)).val
          rw [T.main_piece, T.main_piece]
          dsimp
          have hne_ji : j.val ≠ i.val := by
            intro heq
            have hp_pos : L.presentation.normal p = T.posPoint i := by
              rw [h0]; exact congrArg T.posPoint (Fin.ext heq)
            have hpa' : p = a := L.presentation.normal.injective (hp_pos.trans hpos.symm)
            exact hne_c (hpν.symm.trans (congrArg _ hpa'))
          omega
      have hiff_e : i.val < (T.pieceOf (compBranch L (nodeEnd0 L.markedCurve e))).val ↔
          i.val < (T.pieceOf (compBranch L (nodeEnd1 L.markedCurve e))).val := by
        unfold nodeEnd0 nodeEnd1
        rw [compBranch_mk, compBranch_mk]
        rcases hgl_e with h1 | h1
        · exact hrel_ends _ _ (nodeBranch0_ν L.markedCurve e) h1
        · exact (hrel_ends _ _ (nodeBranch1_ν L.markedCurve e) h1).symm
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiff_e
      · exact hiff_e.symm
  intro K hK
  have hb_gt : i.val < (T.pieceOf (compBranch L (ConnectedComponents.mk b))).val := by
    rw [compBranch_mk, hb_eq]
    change i.val < (T.pieceOf (T.main ⟨i.val + 1, hi⟩)).val
    rw [T.main_piece]; dsimp; omega
  exact (hstep (ConnectedComponents.mk b) K hK).mp hb_gt

/-! ### Part (B1): Every auxiliary mark lies in `T.puncturedNorm` -/

theorem exists_preimage_of_auxMark (j : Fin r) :
    ∃ q : T.Preimage,
      q ∈ T.puncturedNorm (T.pieceOf q.1) ∧
      L.presentation.curve.symm (T.curveMk q) = L.y j := by
  obtain ⟨q, hq, hdom, -⟩ := Dom.preimage_of_smooth L.presentation (L.y j)
    (Marks.marks_not_node L j) (Marks.marks_ne_end L j)
  refine ⟨q, (T.mem_cylinderDomain_iff (T.pieceOf q.1) q.1 rfl q.2).mp hdom, ?_⟩
  rw [hq, L.presentation.curve.symm_apply_apply]

/-! ### Part (B2): Every piece contains at least one auxiliary mark -/

theorem exists_auxMark_in_piece (i : Fin k) :
    ∃ (j : Fin r) (q : T.Preimage),
      q ∈ T.puncturedNorm i ∧
      L.presentation.curve.symm (T.curveMk q) = L.y j := by
  let K : Comp L.markedCurve := branchComp L (T.main i)
  let xneg : L.markedCurve.val.curve.N := L.presentation.normal.symm (T.negPoint i)
  let xpos : L.markedCurve.val.curve.N := L.presentation.normal.symm (T.posPoint i)
  obtain ⟨_, h3⟩ := three_le_specialOn L.markedCurve K
  have hex : ∃ y ∈ specialOn L.markedCurve.val K, y ≠ xneg ∧ y ≠ xpos := by
    by_contra hno
    push_neg at hno
    have hsub : specialOn L.markedCurve.val K ⊆ ({xneg, xpos} : Set L.markedCurve.val.curve.N) := by
      intro y hy
      by_cases h : y = xneg
      · exact Or.inl h
      · exact Or.inr (hno y hy h)
    have hle := Set.ncard_le_ncard hsub ((Set.finite_singleton xpos).insert xneg)
    have h2 : ({xneg, xpos} : Set L.markedCurve.val.curve.N).ncard ≤ 2 := by
      calc ({xneg, xpos} : Set L.markedCurve.val.curve.N).ncard
          ≤ ({xpos} : Set L.markedCurve.val.curve.N).ncard + 1 := Set.ncard_insert_le xneg {xpos}
        _ = 2 := by rw [Set.ncard_singleton]
    omega
  obtain ⟨y, ⟨hyK, hsp⟩, hyneg, hypos⟩ := hex
  have hy_main : (L.presentation.normal y).1 = T.main i := by
    rw [← compBranch_mk L y, hyK, compBranch_branchComp]
  have hy_ne_neg : L.presentation.normal y ≠ T.negPoint i := fun h =>
    hyneg (L.presentation.normal.injective (h.trans (L.presentation.normal.apply_symm_apply _).symm))
  have hy_ne_pos : L.presentation.normal y ≠ T.posPoint i := fun h =>
    hypos (L.presentation.normal.injective (h.trans (L.presentation.normal.apply_symm_apply _).symm))
  rcases hsp with hybr | ⟨m, hm⟩
  · obtain ⟨m, x, hx, hxs⟩ := exists_mark_in_side L.markedCurve hybr
    have hprop := bubble_side_properties L hybr hy_main hy_ne_neg hy_ne_pos _ hxs
    rw [compBranch_mk] at hprop
    have hx_not0 : L.presentation.normal x ≠ T.negPoint ⟨0, T.one_le⟩ := by
      intro h
      have h0 : T.pieceOf (L.presentation.normal x).1 = ⟨0, T.one_le⟩ := by
        rw [h]; exact T.main_piece ⟨0, T.one_le⟩
      have hi0 : i = ⟨0, T.one_le⟩ := hprop.1.symm.trans h0
      rw [hi0] at hprop
      exact hprop.2.1 (congrArg Prod.fst h)
    have hx_not1 : L.presentation.normal x ≠ T.posPoint ⟨k - 1, by have := T.one_le; omega⟩ := by
      intro h
      have hl : T.pieceOf (L.presentation.normal x).1 = ⟨k - 1, by have := T.one_le; omega⟩ := by
        rw [h]; exact T.main_piece _
      have hil : i = ⟨k - 1, by have := T.one_le; omega⟩ := hprop.1.symm.trans hl
      rw [hil] at hprop
      exact hprop.2.1 (congrArg Prod.fst h)
    obtain ⟨j, hj, -⟩ := mark_aux_of_not_main L hx hx_not0 hx_not1
    refine ⟨j, L.presentation.normal x, ?_, hj⟩
    refine ⟨hprop.1, ?_⟩
    rintro (h | h)
    · exact hprop.2.1 (congrArg Prod.fst h)
    · exact hprop.2.1 (congrArg Prod.fst h)
  · have hy_not0 : L.presentation.normal y ≠ T.negPoint ⟨0, T.one_le⟩ := by
      intro h
      have hi0 : i = ⟨0, T.one_le⟩ := T.main_injective (hy_main.symm.trans (congrArg Prod.fst h))
      rw [hi0] at hy_ne_neg; exact hy_ne_neg h
    have hy_not1 : L.presentation.normal y ≠ T.posPoint ⟨k - 1, by have := T.one_le; omega⟩ := by
      intro h
      have hil : i = ⟨k - 1, by have := T.one_le; omega⟩ :=
        T.main_injective (hy_main.symm.trans (congrArg Prod.fst h))
      rw [hil] at hy_ne_pos; exact hy_ne_pos h
    obtain ⟨j, hj, -⟩ := mark_aux_of_not_main L hm.symm hy_not0 hy_not1
    refine ⟨j, L.presentation.normal y, ?_, hj⟩
    refine ⟨show T.pieceOf (L.presentation.normal y).1 = i by rw [hy_main, T.main_piece], ?_⟩
    rintro (h | h)
    · exact hy_ne_neg h
    · exact hy_ne_pos h

/-! ### Part (B3): Two distinct auxiliary marks on every bubble branch's cylinder level -/

theorem exists_two_auxMarks_same_cylinder (q : T.Preimage)
    (hq : q.1 ≠ T.main (T.pieceOf q.1)) :
    ∃ (j₁ j₂ : Fin r) (q₁ q₂ : T.Preimage),
      j₁ ≠ j₂ ∧
      q₁ ∈ T.puncturedNorm (T.pieceOf q.1) ∧
      q₂ ∈ T.puncturedNorm (T.pieceOf q.1) ∧
      L.presentation.curve.symm (T.curveMk q₁) = L.y j₁ ∧
      L.presentation.curve.symm (T.curveMk q₂) = L.y j₂ ∧
      T.cylinder (T.pieceOf q.1) q₁.1 q₁.2 = T.cylinder (T.pieceOf q.1) q.1 q.2 ∧
      T.cylinder (T.pieceOf q.1) q₂.1 q₂.2 = T.cylinder (T.pieceOf q.1) q.1 q.2 := by
  let i := T.pieceOf q.1
  let K_main : Comp L.markedCurve := branchComp L (T.main i)
  let xq : L.markedCurve.val.curve.N := L.presentation.normal.symm q
  have hxq_ne : ConnectedComponents.mk xq ≠ K_main := by
    intro h
    have hbr := congrArg (compBranch L) h
    rw [compBranch_mk, L.presentation.normal.apply_symm_apply, compBranch_branchComp] at hbr
    exact hq hbr
  obtain ⟨ha, haK, hxq_side⟩ := dirNorm_of_ne L.markedCurve hxq_ne
  let a := (dirNorm L.markedCurve K_main xq).1
  have ha_main : (L.presentation.normal a).1 = T.main i := by
    rw [← compBranch_mk L a, haK, compBranch_branchComp]
  have ha_ne_neg : L.presentation.normal a ≠ T.negPoint i := by
    intro h
    have hlt := negEnd_side_piece_lt L ha h _ hxq_side
    rw [compBranch_mk, L.presentation.normal.apply_symm_apply] at hlt
    exact lt_irrefl _ hlt
  have ha_ne_pos : L.presentation.normal a ≠ T.posPoint i := by
    intro h
    have hgt := posEnd_side_piece_gt L ha h _ hxq_side
    rw [compBranch_mk, L.presentation.normal.apply_symm_apply] at hgt
    exact lt_irrefl _ hgt
  have hq_prop := bubble_side_properties L ha ha_main ha_ne_neg ha_ne_pos _ hxq_side
  rw [compBranch_mk, L.presentation.normal.apply_symm_apply] at hq_prop
  obtain ⟨m₁, m₂, x₁, x₂, hm_ne, hx₁, hx₂, hx₁s, hx₂s⟩ := exists_two_marks_in_side L.markedCurve ha
  have hmk_extract : ∀ (m : Fin (2 + r)) (x : L.markedCurve.val.curve.N),
      L.markedCurve.val.curve.ν x = L.markedCurve.val.mark m →
      ConnectedComponents.mk x ∈ side L.markedCurve a ha →
      ∃ j : Fin r,
        m = finSumFinEquiv (Sum.inr j) ∧
        L.presentation.normal x ∈ T.puncturedNorm i ∧
        L.presentation.curve.symm (T.curveMk (L.presentation.normal x)) = L.y j ∧
        T.cylinder i (L.presentation.normal x).1 (L.presentation.normal x).2 =
          T.cylinder i q.1 q.2 := by
    intro m x hx hxs
    have hp := bubble_side_properties L ha ha_main ha_ne_neg ha_ne_pos _ hxs
    rw [compBranch_mk] at hp
    have hx_not0 : L.presentation.normal x ≠ T.negPoint ⟨0, T.one_le⟩ := by
      intro h
      have hi0 : i = ⟨0, T.one_le⟩ := hp.1.symm.trans (by rw [h]; exact T.main_piece ⟨0, T.one_le⟩)
      rw [hi0] at hp; exact hp.2.1 (congrArg Prod.fst h)
    have hx_not1 : L.presentation.normal x ≠ T.posPoint ⟨k - 1, by have := T.one_le; omega⟩ := by
      intro h
      have hil : i = ⟨k - 1, by have := T.one_le; omega⟩ :=
        hp.1.symm.trans (by rw [h]; exact T.main_piece _)
      rw [hil] at hp; exact hp.2.1 (congrArg Prod.fst h)
    obtain ⟨j, hj, hmj⟩ := mark_aux_of_not_main L hx hx_not0 hx_not1
    refine ⟨j, hmj, ⟨hp.1, ?_⟩, hj, (hp.2.2 _).trans (hq_prop.2.2 q.2).symm⟩
    rintro (h | h)
    · exact hp.2.1 (congrArg Prod.fst h)
    · exact hp.2.1 (congrArg Prod.fst h)
  obtain ⟨j₁, hm₁, hq₁p, hq₁y, hq₁c⟩ := hmk_extract m₁ x₁ hx₁ hx₁s
  obtain ⟨j₂, hm₂, hq₂p, hq₂y, hq₂c⟩ := hmk_extract m₂ x₂ hx₂ hx₂s
  refine ⟨j₁, j₂, L.presentation.normal x₁, L.presentation.normal x₂, ?_, hq₁p, hq₂p, hq₁y, hq₂y, hq₁c, hq₂c⟩
  intro h
  subst h
  exact hm_ne (hm₁.trans hm₂.symm)

end AuxMarks

/-- Complete Part B of `TrajCompactLimitDomainTreeStep`. -/
theorem floerAuxMarks_combinatorics :
    ∀ (k r : ℕ) (T : AN.FloerCylinderTree k) (L : FloerAuxMarks T r),
      (∀ j : Fin r, ∃ q : T.Preimage,
        q ∈ T.puncturedNorm (T.pieceOf q.1) ∧
        L.presentation.curve.symm (T.curveMk q) = L.y j) ∧
      (∀ i : Fin k, ∃ (j : Fin r) (q : T.Preimage),
        q ∈ T.puncturedNorm i ∧
        L.presentation.curve.symm (T.curveMk q) = L.y j) ∧
      (∀ (q : T.Preimage), q.1 ≠ T.main (T.pieceOf q.1) →
        ∃ (j₁ j₂ : Fin r) (q₁ q₂ : T.Preimage),
          j₁ ≠ j₂ ∧
          q₁ ∈ T.puncturedNorm (T.pieceOf q.1) ∧
          q₂ ∈ T.puncturedNorm (T.pieceOf q.1) ∧
          L.presentation.curve.symm (T.curveMk q₁) = L.y j₁ ∧
          L.presentation.curve.symm (T.curveMk q₂) = L.y j₂ ∧
          T.cylinder (T.pieceOf q.1) q₁.1 q₁.2 = T.cylinder (T.pieceOf q.1) q.1 q.2 ∧
          T.cylinder (T.pieceOf q.1) q₂.1 q₂.2 = T.cylinder (T.pieceOf q.1) q.1 q.2) ∧
      (∀ (i : Fin k) (x₀ : AN.RiemannSphere),
        x₀ ≠ T.negEnd i → x₀ ≠ T.posEnd i →
        (∀ (nd : Fin T.nBubble) (s : Fin 2), (T.main i, x₀) ≠ T.bubbleNode nd s) →
        ∀ (q : T.Preimage), q ∈ T.puncturedNorm i →
          T.cylinder i q.1 q.2 = T.cylinder i (T.main i) x₀ →
          q = (T.main i, x₀)) := by
  intro k r T L
  exact ⟨exists_preimage_of_auxMark L, exists_auxMark_in_piece L,
    exists_two_auxMarks_same_cylinder L, eq_main_of_cylinder_eq T⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Combinatorics

