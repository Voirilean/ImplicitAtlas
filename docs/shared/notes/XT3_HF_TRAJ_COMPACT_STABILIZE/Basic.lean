import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.ForbidCylinder
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.RigidLift
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.AddMarksConverge

/-!
# Child 6 (`XT3_HF_TRAJ_COMPACT_STABILIZE`): Contraction and Gromov Stabilization

Assembles `proved : ImplicitAtlas.Full.HF.TrajCompactSplit.TrajCompactStabilizeStep`:
1. Given a solved limit `b₀` (with `HasStableComponent` and rigid `L₀`), iteratively contract all
   unstable constant bubble spheres (`contractAllUnstableBubbles`) and trivial constant-Morse
   cylinders (`contractAllTrivialPieces`) to obtain a genuine `b : StableTrajectory σ γm γp`
   (via `isStable_of_contracted`).
2. Construct rigid auxiliary marks `L' : FloerAuxMarks b.1.2.tree r'` directly on the contracted
   presentation avoiding all contraction-exceptional points and `st.contract '' range L₀.y`, and
   lift them to a rigid extension `L₀_ext : FloerAuxMarks b₀.tree (S.r + r')` (`RigidLift`).
3. Pull back the `r'` lifted marks to `S.rep (ψ m)` along `wholeGraph` convergence
   (`AddMarksConverge`), obtaining eventually legal `L_ext m : FloerAuxMarks (a m).1.2.tree (S.r + r')`
   with `wholeGraph(a m, L_ext m) → wholeGraph(b₀, L₀_ext)`.
4. Push forward by the continuous genus-0 forgetful map `F'` realizing `keepSecondAuxEmb S.r r'`
   (`Genus0Universal.exists_forget_first_aux_genus0`). For `m` sufficiently large so that the
   pushed-forward `wholeGraph` is within `min η_bub η_cyl` of `wholeGraph(b, L')`,
   `ForbidBubble.exists_eta_forbidding_bubble` and `ForbidCylinder.exists_eta_forbidding_trivial_piece`
   forbid any component of `a m` from being collapsed by `F'`.
5. Consequently, dropping the first `S.r` auxiliary marks of `L_ext m` directly yields a legal
   stable `K_m : FloerAuxMarks (a m).1.2.tree r'` whose `wholeGraph` equals the pushed-forward
   `wholeGraph` of `(a m, L_ext m)`, giving `x (S.idx (ψ m)) ∈ floerBall D b L' ε`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

section MainTheorem

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- In a `FloerCurvePresentation T`, every point `(c, w)` on branch `c` lies in the same connected
component `K` of `P.marked.curve.N` once one point `(c, w₀)` does. -/
private lemma connectedComponent_branch_eq {k : ℕ} {T : AN.FloerCylinderTree k}
    (P : FloerCurvePresentation T) (c : T.Branch) (w₀ w : AN.RiemannSphere) :
    ConnectedComponents.mk (P.normal.symm (c, w)) =
      ConnectedComponents.mk (P.normal.symm (c, w₀)) := by
  have hcont : Continuous (fun u : AN.RiemannSphere => P.normal.symm (c, u)) :=
    P.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id)
  have hpre : IsPreconnected (Set.range (fun u : AN.RiemannSphere => P.normal.symm (c, u))) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ hcont.continuousOn
  have hsub := hpre.subset_connectedComponent (x := P.normal.symm (c, w₀)) ⟨w₀, rfl⟩
  exact ConnectedComponents.coe_eq_coe'.mpr (hsub ⟨w, rfl⟩)

/-- For a bubble branch `c` of `T`, every incident bubble node gives a distinct branch point on the
component of `c` in `P.marked.curve.N`, so `(incidentNodes T c).card ≤ (DM.specialOn A K).ncard`
for any marking `A` on `P.marked.curve`. -/
private lemma incidentNodes_card_le_specialOn {k m : ℕ} {T : AN.FloerCylinderTree k}
    (P : FloerCurvePresentation T) (A : GW.MarkedCurve 0 m) (hC : A.curve = P.marked.curve)
    (c : T.Branch) (K : ConnectedComponents A.curve.N)
    (hK : ∀ w : AN.RiemannSphere,
      ConnectedComponents.mk (cast (congrArg GW.NodalCurve.N hC.symm) (P.normal.symm (c, w))) = K)
    (hfin : (DM.specialOn A K).Finite) :
    (incidentNodes T c).card ≤ (DM.specialOn A K).ncard := by
  rcases A with ⟨cA, mA, lA, gA⟩
  dsimp only at hC K hK hfin ⊢
  subst hC
  let A : GW.MarkedCurve 0 m := ⟨P.marked.curve, mA, lA, gA⟩
  change (incidentNodes T c).card ≤ (DM.specialOn A K).ncard
  change (DM.specialOn A K).Finite at hfin
  let sideOf : ∀ nd ∈ incidentNodes T c, Fin 2 := fun nd hnd =>
    if (T.bubbleNode nd 0).1 = c then 0 else 1
  have hside_branch : ∀ nd (hnd : nd ∈ incidentNodes T c),
      (T.bubbleNode nd (sideOf nd hnd)).1 = c := by
    intro nd hnd
    dsimp only [sideOf]
    split_ifs with h0
    · exact h0
    · have hm : (T.bubbleNode nd 0).1 = c ∨ (T.bubbleNode nd 1).1 = c := by
        simpa [incidentNodes] using hnd
      exact hm.resolve_left h0
  let g : (incidentNodes T c) → P.marked.curve.N := fun nd =>
    P.normal.symm (T.bubbleNode nd.1 (sideOf nd.1 nd.2))
  have hg_mem : ∀ nd : incidentNodes T c, g nd ∈ DM.specialOn A K := by
    intro nd
    refine ⟨?_, Or.inl ?_⟩
    · have hpair : T.bubbleNode nd.1 (sideOf nd.1 nd.2) = (c, (T.bubbleNode nd.1 (sideOf nd.1 nd.2)).2) :=
        Prod.ext (hside_branch nd.1 nd.2) rfl
      show ConnectedComponents.mk (P.normal.symm (T.bubbleNode nd.1 (sideOf nd.1 nd.2))) = K
      rw [hpair]
      exact hK _
    · let other : Fin 2 := if sideOf nd.1 nd.2 = 0 then 1 else 0
      refine ⟨P.normal.symm (T.bubbleNode nd.1 other), ?_, ?_⟩
      · intro heq
        have h1 := P.normal.symm.injective heq
        have h2 := congrArg Prod.fst h1
        have hne := bubbleNode_sides_ne T nd.1
        dsimp only [other] at h2
        split_ifs at h2 with hs
        · rw [hs] at h2; exact hne h2
        · have hs1 : sideOf nd.1 nd.2 = 1 := by
            have := (sideOf nd.1 nd.2).isLt; omega
          rw [hs1] at h2; exact hne.symm h2
      · apply P.curve.injective
        rw [P.commute, P.commute, P.normal.apply_symm_apply, P.normal.apply_symm_apply]
        have hglue : T.curveMk (T.bubbleNode nd.1 0) = T.curveMk (T.bubbleNode nd.1 1) :=
          Quot.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨nd.1, rfl, rfl⟩))
        dsimp only [other]
        split_ifs with hs
        · rw [hs]; exact hglue
        · have hs1 : sideOf nd.1 nd.2 = 1 := by
            have := (sideOf nd.1 nd.2).isLt; omega
          rw [hs1]; exact hglue.symm
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h1 := P.normal.symm.injective hab
    have h2 := @T.bubbleNode_injective (a.1, sideOf a.1 a.2) (b.1, sideOf b.1 b.2) h1
    exact Subtype.ext (congrArg Prod.fst h2)
  have hsub : Set.range g ⊆ DM.specialOn A K := by
    rintro _ ⟨nd, rfl⟩; exact hg_mem nd
  have hcard1 : (Set.range g).ncard = (incidentNodes T c).card := by
    rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hg_inj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hcard1]
  exact Set.ncard_le_ncard hsub hfin

/-- For a main branch `main i` of `T`, if the component `K` of `main i` in a marked curve `A`
(whose marks include `P.marked.mark 0` and `P.marked.mark 1`) has `(DM.specialOn A K).ncard ≤ 2`,
then NO bubble branch can lie in piece `i` (`∀ c, T.pieceOf c = i → c = T.main i`). -/
private lemma no_bubbles_of_main_specialOn_le_two {k m : ℕ} {T : AN.FloerCylinderTree k}
    (P : FloerCurvePresentation T) (A : GW.MarkedCurve 0 m) (hC : A.curve = P.marked.curve)
    (hMark0 : P.marked.mark 0 ∈ Set.range (fun u => cast (congrArg GW.NodalCurve.C hC) (A.mark u)))
    (hMark1 : P.marked.mark 1 ∈ Set.range (fun u => cast (congrArg GW.NodalCurve.C hC) (A.mark u)))
    (i : Fin k) (K : ConnectedComponents A.curve.N)
    (hK : ∀ w : AN.RiemannSphere,
      ConnectedComponents.mk (cast (congrArg GW.NodalCurve.N hC.symm) (P.normal.symm (T.main i, w))) = K)
    (hfin : (DM.specialOn A K).Finite) (hle : (DM.specialOn A K).ncard ≤ 2) :
    ∀ c : T.Branch, T.pieceOf c = i → c = T.main i := by
  rcases A with ⟨cA, mA, lA, gA⟩
  dsimp only at hC hMark0 hMark1 K hK hfin hle ⊢
  subst hC
  let A : GW.MarkedCurve 0 m := ⟨P.marked.curve, mA, lA, gA⟩
  change (DM.specialOn A K).Finite at hfin
  change (DM.specialOn A K).ncard ≤ 2 at hle
  change P.marked.mark 0 ∈ Set.range (fun u => cast rfl (A.mark u)) at hMark0
  change P.marked.mark 1 ∈ Set.range (fun u => cast rfl (A.mark u)) at hMark1
  -- Both `negPoint i` and `posPoint i` lie in `DM.specialOn A K`.
  let xNeg : P.marked.curve.N := P.normal.symm (T.negPoint i)
  let xPos : P.marked.curve.N := P.normal.symm (T.posPoint i)
  have hxNeg_mem : xNeg ∈ DM.specialOn A K := by
    refine ⟨hK (T.negEnd i), ?_⟩
    by_cases hi0 : i.val = 0
    · right
      obtain ⟨u, hu⟩ := hMark0
      refine ⟨u, ?_⟩
      change A.mark u = P.marked.curve.ν xNeg
      have h0 : i.castSucc = 0 := Fin.ext hi0
      apply P.curve.injective
      rw [show A.mark u = P.marked.mark 0 from hu, P.minus, P.commute,
          P.normal.apply_symm_apply, curveMk_negPoint_eq_markPoint T i, h0]
    · left
      let i' : Fin k := ⟨i.val - 1, by omega⟩
      have hi'_succ : i'.succ = i.castSucc := Fin.ext (by dsimp [i']; omega)
      refine ⟨P.normal.symm (T.posPoint i'), ?_, ?_⟩
      · intro h
        have h1 := T.main_injective (congrArg Prod.fst (P.normal.symm.injective h))
        have h2 := congrArg Fin.val h1; dsimp [i'] at h2; omega
      · apply P.curve.injective
        rw [P.commute, P.commute, P.normal.apply_symm_apply, P.normal.apply_symm_apply,
            curveMk_negPoint_eq_markPoint T i, curveMk_posPoint_eq_markPoint T i', hi'_succ]
  have hxPos_mem : xPos ∈ DM.specialOn A K := by
    refine ⟨hK (T.posEnd i), ?_⟩
    by_cases hil : i.val + 1 = k
    · right
      obtain ⟨u, hu⟩ := hMark1
      refine ⟨u, ?_⟩
      change A.mark u = P.marked.curve.ν xPos
      have hl : i.succ = Fin.last k := Fin.ext hil
      apply P.curve.injective
      rw [show A.mark u = P.marked.mark 1 from hu, P.plus, P.commute,
          P.normal.apply_symm_apply, curveMk_posPoint_eq_markPoint T i, hl]
    · left
      let i' : Fin k := ⟨i.val + 1, by omega⟩
      have hi'_cast : i'.castSucc = i.succ := Fin.ext rfl
      refine ⟨P.normal.symm (T.negPoint i'), ?_, ?_⟩
      · intro h
        have h1 := T.main_injective (congrArg Prod.fst (P.normal.symm.injective h))
        have h2 := congrArg Fin.val h1; dsimp [i'] at h2; omega
      · apply P.curve.injective
        rw [P.commute, P.commute, P.normal.apply_symm_apply, P.normal.apply_symm_apply,
            curveMk_posPoint_eq_markPoint T i, curveMk_negPoint_eq_markPoint T i', hi'_cast]
  have hne_np : xNeg ≠ xPos := fun h =>
    T.negEnd_ne_posEnd i (congrArg Prod.snd (P.normal.symm.injective h))
  intro c hci
  by_contra hc_ne
  -- Since piece `i` is connected, there is a walk in piece `i` from `main i` to `c`,
  -- whose first edge yields a bubble node `nd` incident to `main i`!
  let V := {b : T.Branch | T.pieceOf b = i}
  let G : SimpleGraph V := (AN.nodeAdjacency T.bubbleNode).induce V
  obtain ⟨w⟩ := T.piece_connected i ⟨T.main i, T.main_piece i⟩ ⟨c, hci⟩
  cases w with
  | nil => exact hc_ne rfl
  | @cons _ b _ hadj _ =>
    have hadj' : (AN.nodeAdjacency T.bubbleNode).Adj (T.main i) b.1 := hadj
    have hrel := ((SimpleGraph.fromRel_adj _ _ _).mp hadj').2
    have hex_nd : ∃ (nd : Fin T.nBubble) (s : Fin 2), (T.bubbleNode nd s).1 = T.main i := by
      rcases hrel with ⟨nd, h0, _⟩ | ⟨nd, _, h1⟩
      · exact ⟨nd, 0, h0⟩
      · exact ⟨nd, 1, h1⟩
    obtain ⟨nd, s, hnd_main⟩ := hex_nd
    let xBub : P.marked.curve.N := P.normal.symm (T.bubbleNode nd s)
    let other : Fin 2 := if s = 0 then 1 else 0
    have hxBub_mem : xBub ∈ DM.specialOn A K := by
      refine ⟨?_, Or.inl ?_⟩
      · have hpair : T.bubbleNode nd s = (T.main i, (T.bubbleNode nd s).2) := Prod.ext hnd_main rfl
        show ConnectedComponents.mk (P.normal.symm (T.bubbleNode nd s)) = K
        rw [hpair]; exact hK _
      · refine ⟨P.normal.symm (T.bubbleNode nd other), ?_, ?_⟩
        · intro heq
          have h2 := congrArg Prod.fst (P.normal.symm.injective heq)
          have hne := bubbleNode_sides_ne T nd
          dsimp only [other] at h2
          split_ifs at h2 with hs
          · rw [hs] at h2; exact hne h2
          · have hs1 : s = 1 := by have := s.isLt; omega
            rw [hs1] at h2; exact hne.symm h2
        · apply P.curve.injective
          rw [P.commute, P.commute, P.normal.apply_symm_apply, P.normal.apply_symm_apply]
          have hglue : T.curveMk (T.bubbleNode nd 0) = T.curveMk (T.bubbleNode nd 1) :=
            Quot.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨nd, rfl, rfl⟩))
          dsimp only [other]
          split_ifs with hs
          · rw [hs]; exact hglue
          · have hs1 : s = 1 := by have := s.isLt; omega
            rw [hs1]; exact hglue.symm
    have hne_bn : xBub ≠ xNeg := fun h =>
      (T.ends_ne_bubbleNode i nd s).1 (P.normal.symm.injective h).symm
    have hne_bp : xBub ≠ xPos := fun h =>
      (T.ends_ne_bubbleNode i nd s).2 (P.normal.symm.injective h).symm
    have hsub3 : ({xNeg, xPos, xBub} : Set P.marked.curve.N) ⊆ DM.specialOn A K := by
      rintro x (rfl | rfl | rfl)
      · exact hxNeg_mem
      · exact hxPos_mem
      · exact hxBub_mem
    have hcard3 : ({xNeg, xPos, xBub} : Set P.marked.curve.N).ncard = 3 := by
      rw [Set.ncard_insert_of_not_mem (by simp [hne_np, hne_bn.symm]),
          Set.ncard_pair hne_bp.symm]
    have h3le := (Set.ncard_le_ncard hsub3 hfin)
    omega

/-- **Child 6 (`XT3_HF_TRAJ_COMPACT_STABILIZE`)**: contracting unstable constant bubble spheres
and trivial constant-Morse cylinders of a solved limit (with `HasStableComponent`) to a genuine
`StableTrajectory` with rigid auxiliary marking and `floerBall` convergence. -/
theorem Basic.proved : TrajCompactStabilizeStep := by
  intro _hCont hTP C A hData hCF E _ _ _ X _ _ M n σ γm γp D hD _hBP x S ψ _hψ k₀ b₀ L₀
    hL₀_rig _hCoarse hStab hClose
  -- Step 1: Contract all unstable constant bubble spheres and trivial pieces of `b₀`!
  let st₀ : ContractionState b₀ L₀.presentation := ContractionState.init b₀ L₀.presentation hStab
  obtain ⟨st₁, hno_bub₁⟩ := contractAllUnstableBubbles hTP st₀
  obtain ⟨st, hno_bub, hno_triv⟩ := contractAllTrivialPieces hTP st₁ hno_bub₁
  let b : StableTrajectory σ γm γp :=
    ⟨⟨st.k, st.traj⟩, isStable_of_contracted st.traj hno_bub hno_triv⟩
  -- Step 2: Build rigid `L'` on `b.1.2.tree` and rigid lift `L₀_ext` on `b₀.tree`!
  have hComp_pts : ∀ s : ℕ, DM.stableRange 0 (2 + s) →
      letI := C.points 0 (2 + s); CompactSpace (DM.PointedClasses 0 (2 + s)) :=
    fun s hs => (hData.atlas s hs).2.2.1
  obtain ⟨r', L', L₀_ext, _hL'_pres, hL'_rig, hL₀_ext_pres, _hL₀_ext_rig, hL₀_ext_agree, hPush_eq⟩ :=
    build_lifted_marks_and_graph_eq hCF D hD L₀ hL₀_rig st hComp_pts
  -- Step 3: Obtain the continuous genus-0 forgetful map `F` realizing `keepSecondAuxEmb S.r r'`.
  have hr' : DM.stableRange 0 (2 + r') := by unfold DM.stableRange; have := L'.positive; omega
  obtain ⟨F, hF⟩ := exists_forget_first_aux_genus0 hData S.r r' hr'
  let F' : DM.PointedClasses 0 (2 + (S.r + r')) → DM.PointedClasses 0 (2 + r') :=
    fun q => F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 S.r r').symm) q)
  have hGraph_eq : (Prod.map id F') '' (b₀.toData.wholeGraph D L₀_ext) =
      b.1.2.toData.wholeGraph D L' := hPush_eq F hF
  -- Step 4: Pull back the `r'` lifted marks to `a m := S.rep (ψ m)` along `hClose`!
  let a : ℕ → StableTrajectory σ γm γp := fun m => S.rep (ψ m)
  let L_seq : ∀ m, FloerAuxMarks (a m).1.2.tree S.r := fun m => S.L (ψ m)
  have hAgree_cast : ∀ i : Fin S.r,
      cast (congrArg (fun P => P.marked.curve.C) hL₀_ext_pres) (L₀_ext.y (Fin.castAdd r' i)) = L₀.y i :=
    hL₀_ext_agree
  obtain ⟨N₀, L_ext, hClose_ext⟩ :=
    pullback_aux_marks_converge hData hCF D hD b₀ L₀ hL₀_rig r' L₀_ext hL₀_ext_pres hAgree_cast
      a L_seq hClose
  -- Step 5: Push forward Hausdorff convergence via uniform continuity of `Prod.map id F'`.
  have hF'_cont :
      letI := D.curves.points 0 (2 + (S.r + r'))
      letI := D.curves.points 0 (2 + r')
      Continuous F' := by
    subst hD
    letI := D.curves.points 0 (2 + (S.r + r'))
    letI := D.curves.points 0 ((2 + S.r) + r')
    letI := D.curves.points 0 (2 + r')
    have hcast_cont : Continuous (fun q : DM.PointedClasses 0 (2 + (S.r + r')) =>
        cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 S.r r').symm) q) := by
      have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂),
          @Continuous (DM.PointedClasses 0 m₁) (DM.PointedClasses 0 m₂)
            (D.curves.points 0 m₁).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (D.curves.points 0 m₂).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (fun q => cast (congrArg (DM.PointedClasses 0) he) q) := by
        rintro m₁ _ rfl
        exact @continuous_id _ (D.curves.points 0 m₁).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      exact h _ _ (Nat.add_assoc 2 S.r r').symm
    exact hF.1.comp hcast_cont
  have hPush_close : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ∀ hm : N₀ ≤ m,
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r')
        ((Prod.map id F') '' ((a m).1.2.toData.wholeGraph D (L_ext m hm)))
        (b.1.2.toData.wholeGraph D L') η := by
    intro η hη
    letI : MetricSpace (DM.PointedClasses 0 (2 + (S.r + r'))) := D.curves.points 0 (2 + (S.r + r'))
    letI : MetricSpace (DM.PointedClasses 0 (2 + r')) := D.curves.points 0 (2 + r')
    haveI : CompactSpace (DM.PointedClasses 0 (2 + (S.r + r'))) := by
      have h1 := hComp_pts (S.r + r') (by unfold DM.stableRange; have := L₀.positive; omega)
      rwa [← hD] at h1
    have huc : UniformContinuous F' := CompactSpace.uniformContinuous_of_continuous hF'_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η hη
    let ρ : ℝ := min η δ
    have hρ_pos : 0 < ρ := lt_min hη hδ_pos
    filter_upwards [hClose_ext ρ hρ_pos] with m hm hmN
    have hcl := hm hmN
    rw [← hGraph_eq]
    have hmap_dist : ∀ p q : GraphSpace X n × DM.PointedClasses 0 (2 + (S.r + r')),
        @dist _ (FloerAuxMarks.productMetric D.metric D.curves (S.r + r')).toDist p q < ρ →
        @dist _ (FloerAuxMarks.productMetric D.metric D.curves r').toDist
          (Prod.map id F' p) (Prod.map id F' q) < η := by
      intro p q hpq
      letI : MetricSpace (GraphSpace X n) := D.metric
      have h1 : dist p.1 q.1 < ρ := lt_of_le_of_lt (le_max_left _ _) hpq
      have h2 : dist p.2 q.2 < ρ := lt_of_le_of_lt (le_max_right _ _) hpq
      exact max_lt (lt_of_lt_of_le h1 (min_le_left _ _)) (hδ (lt_of_lt_of_le h2 (min_le_right _ _)))
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hd⟩ := hcl.1 p hp
      exact ⟨Prod.map id F' q, ⟨q, hq, rfl⟩, hmap_dist p q hd⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hd⟩ := hcl.2 q hq
      exact ⟨Prod.map id F' p, ⟨p, hp, rfl⟩, hmap_dist q p hd⟩
  -- Step 6: Obtain the bubble- and cylinder-forbidding thresholds `η_bub`, `η_cyl` > 0.
  obtain ⟨η_bub, hη_bub_pos, hForb_bub⟩ :=
    exists_eta_forbidding_bubble D (hD ▸ hCF) b L' hL'_rig F
  obtain ⟨η_cyl, hη_cyl_pos, hForb_cyl⟩ :=
    exists_eta_forbidding_trivial_piece D (hD ▸ hCF) b L' hL'_rig F
  let η₀ : ℝ := min η_bub η_cyl
  have hη₀_pos : 0 < η₀ := lt_min hη_bub_pos hη_cyl_pos
  -- Step 7: Deliver `⟨b, r', L', hL'_rig, ...⟩`!
  refine ⟨b, r', L', hL'_rig, fun ε hε => ?_⟩
  let δ : ℝ := min ε η₀
  have hδ_pos : 0 < δ := lt_min hε hη₀_pos
  have hclose_ev := hPush_close δ hδ_pos
  filter_upwards [hclose_ev, Filter.eventually_ge_atTop N₀] with m hm hmN
  have hcl_δ := hm hmN
  have hcl_ε : metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r')
      ((Prod.map id F') '' ((a m).1.2.toData.wholeGraph D (L_ext m hmN)))
      (b.1.2.toData.wholeGraph D L') ε :=
    ⟨fun p hp => let ⟨q, hq, hd⟩ := hcl_δ.1 p hp; ⟨q, hq, lt_of_lt_of_le hd (min_le_left _ _)⟩,
     fun q hq => let ⟨p, hp, hd⟩ := hcl_δ.2 q hq; ⟨p, hp, lt_of_lt_of_le hd (min_le_left _ _)⟩⟩
  have hcl_bub : metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r')
      ((Prod.map id F') '' ((a m).1.2.toData.wholeGraph D (L_ext m hmN)))
      (b.1.2.toData.wholeGraph D L') η_bub :=
    ⟨fun p hp => let ⟨q, hq, hd⟩ := hcl_δ.1 p hp; ⟨q, hq, lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))⟩,
     fun q hq => let ⟨p, hp, hd⟩ := hcl_δ.2 q hq; ⟨p, hp, lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))⟩⟩
  have hcl_cyl : metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r')
      ((Prod.map id F') '' ((a m).1.2.toData.wholeGraph D (L_ext m hmN)))
      (b.1.2.toData.wholeGraph D L') η_cyl :=
    ⟨fun p hp => let ⟨q, hq, hd⟩ := hcl_δ.1 p hp; ⟨q, hq, lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))⟩,
     fun q hq => let ⟨p, hp, hd⟩ := hcl_δ.2 q hq; ⟨p, hp, lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  -- Apply `hF.2` to `L_ext m hmN`: no component can be contracted, so dropping the first `S.r` marks
  -- yields a genuine stable `K_m : FloerAuxMarks (a m).1.2.tree r'` with identical `wholeGraph`!
  let Lm := L_ext m hmN
  let hEq : 2 + (S.r + r') = (2 + S.r) + r' := (Nat.add_assoc 2 S.r r').symm
  let Bm : DM.StableMarked 0 ((2 + S.r) + r') :=
    cast (congrArg (DM.StableMarked 0) hEq) Lm.markedCurve
  have hEq_curve : Bm.val.curve = Lm.presentation.marked.curve := by
    have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (M : DM.StableMarked 0 m₁),
        (cast (congrArg (DM.StableMarked 0) he) M).val.curve = M.val.curve := by
      rintro m₁ _ rfl _; rfl
    exact h _ _ hEq Lm.markedCurve
  have hcast_pt : ∀ z : Lm.presentation.marked.curve.C,
      F' (GW.intoUniversal Lm.markedCurve z) =
        F (GW.intoUniversal Bm (cast (congrArg GW.NodalCurve.C hEq_curve.symm) z)) := by
    have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (M : DM.StableMarked 0 m₁)
        (hc : (cast (congrArg (DM.StableMarked 0) he) M).val.curve = M.val.curve)
        (z : M.val.curve.C),
        cast (congrArg (DM.PointedClasses 0) he) (GW.intoUniversal M z) =
          GW.intoUniversal (cast (congrArg (DM.StableMarked 0) he) M)
            (cast (congrArg GW.NodalCurve.C hc.symm) z) := by
      rintro m₁ _ rfl _ _ _; rfl
    intro z
    exact congrArg F (h _ _ hEq Lm.markedCurve hEq_curve z)
  have hBm_mark : ∀ u : Fin ((2 + S.r) + r'),
      cast (congrArg GW.NodalCurve.C hEq_curve) (Bm.val.mark u) =
        Lm.markedCurve.val.mark (finCongr hEq.symm u) := by
    have h : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂) (M : DM.StableMarked 0 m₁)
        (hc : (cast (congrArg (DM.StableMarked 0) he) M).val.curve = M.val.curve)
        (u : Fin m₂),
        cast (congrArg GW.NodalCurve.C hc) ((cast (congrArg (DM.StableMarked 0) he) M).val.mark u) =
          M.val.mark (finCongr he.symm u) := by
      rintro m₁ _ rfl _ _ _; rfl
    exact fun u => h _ _ hEq Lm.markedCurve hEq_curve u
  obtain ⟨Tm, tm, htm_contr, htm_eq⟩ := hF.2 Bm
  cases htm_contr with
  | iso eIso =>
    -- No component was contracted: build `K_m : FloerAuxMarks (a m).1.2.tree r'` directly!
    let yK : Fin r' → Lm.presentation.marked.curve.C := fun j => Lm.y (Fin.natAdd S.r j)
    have hyK_marks : ∀ i : Fin (2 + r'),
        (Sum.elim Lm.presentation.marked.mark yK ∘ finSumFinEquiv.symm) i =
          cast (congrArg GW.NodalCurve.C hEq_curve)
            ((restrictMarks Bm.val (keepSecondAuxEmb S.r r')).mark i) := by
      intro i
      obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
      show (Sum.elim Lm.presentation.marked.mark yK ∘ finSumFinEquiv.symm) (finSumFinEquiv si) =
        cast (congrArg GW.NodalCurve.C hEq_curve) (Bm.val.mark (keepSecondAuxEmb S.r r' (finSumFinEquiv si)))
      rw [hBm_mark]
      cases si with
      | inl t =>
        have hidx : finCongr hEq.symm (keepSecondAuxEmb S.r r' (finSumFinEquiv (Sum.inl t))) =
            finSumFinEquiv (Sum.inl t : Fin 2 ⊕ Fin (S.r + r')) :=
          Fin.ext (by simp [keepSecondAuxEmb, Function.Embedding.sumMap])
        rw [hidx]; simp [FloerAuxMarks.markedCurve, DM.addMarks]
      | inr j =>
        have hidx : finCongr hEq.symm (keepSecondAuxEmb S.r r' (finSumFinEquiv (Sum.inr j))) =
            finSumFinEquiv (Sum.inr (Fin.natAdd S.r j) : Fin 2 ⊕ Fin (S.r + r')) :=
          Fin.ext (by simp [keepSecondAuxEmb, Function.Embedding.sumMap]; omega)
        rw [hidx]; simp [FloerAuxMarks.markedCurve, DM.addMarks, yK]
    have hyK_legal : GW.legalMarks Lm.presentation.marked.curve.ν
        (Sum.elim Lm.presentation.marked.mark yK ∘ finSumFinEquiv.symm) := by
      have hfun : (Sum.elim Lm.presentation.marked.mark yK ∘ finSumFinEquiv.symm) =
          fun i => cast (congrArg GW.NodalCurve.C hEq_curve)
            ((restrictMarks Bm.val (keepSecondAuxEmb S.r r')).mark i) := funext hyK_marks
      rw [hfun]
      have hleg_tr : ∀ (c₁ c₂ : GW.NodalCurve) (hc : c₁ = c₂) (m₁ : Fin (2 + r') → c₁.C),
          GW.legalMarks c₁.ν m₁ →
          GW.legalMarks c₂.ν (fun i => cast (congrArg GW.NodalCurve.C hc) (m₁ i)) := by
        rintro c₁ _ rfl _ h; exact h
      exact hleg_tr Bm.val.curve Lm.presentation.marked.curve hEq_curve
        (restrictMarks Bm.val (keepSecondAuxEmb S.r r')).mark
        (restrictMarks Bm.val (keepSecondAuxEmb S.r r')).legal
    have hIso_id_ex : ∃ hIso_id : GW.MarkedCurve.Iso
        (DM.addMarks Lm.presentation.marked r' yK hyK_legal)
        (restrictMarks Bm.val (keepSecondAuxEmb S.r r')),
        ∀ z : Lm.presentation.marked.curve.C,
          hIso_id.hom z = cast (congrArg GW.NodalCurve.C hEq_curve.symm) z := by
      have hgen : ∀ (A₁ A₂ : GW.MarkedCurve 0 (2 + r')) (hc : A₁.curve = A₂.curve)
          (hm : ∀ i, cast (congrArg GW.NodalCurve.C hc) (A₁.mark i) = A₂.mark i),
          ∃ iso : GW.MarkedCurve.Iso A₁ A₂, ∀ z, iso.hom z = cast (congrArg GW.NodalCurve.C hc) z := by
        intro A₁ A₂ hc hm
        rcases A₁ with ⟨c₁, m₁, l₁, g₁⟩
        rcases A₂ with ⟨c₂, m₂, l₂, g₂⟩
        dsimp only at hc hm
        subst hc
        exact ⟨{ lift := Diffeomorph.refl 𝓘(ℂ, ℂ) c₁.N ω
                 hom := Equiv.refl c₁.C
                 hom_ν := fun _ => rfl
                 hom_mark := fun i => hm i }, fun _ => rfl⟩
      refine hgen _ _ hEq_curve.symm (fun i => ?_)
      have h1 := hyK_marks i
      dsimp only [DM.addMarks]
      rw [h1, cast_cast, cast_eq]
    obtain ⟨hIso_id, hIso_id_hom⟩ := hIso_id_ex
    let hIso_K : GW.MarkedCurve.Iso
        (DM.addMarks Lm.presentation.marked r' yK hyK_legal) Tm.val :=
      hIso_id.trans eIso
    have hK_stab : DM.IsStable (DM.markedRelation 0 (2 + r'))
        (DM.addMarks Lm.presentation.marked r' yK hyK_legal) := by
      have hfin : Finite (DM.automorphismGroup (DM.markedRelation 0 (2 + r')) Tm.val) := Tm.2
      let f : DM.automorphismGroup (DM.markedRelation 0 (2 + r'))
            (DM.addMarks Lm.presentation.marked r' yK hyK_legal) →
          DM.automorphismGroup (DM.markedRelation 0 (2 + r')) Tm.val := fun τ =>
        let u := (Set.mem_range.mp τ.2.1).choose
        DM.autToMarkedAut 0 (2 + r') Tm.val ((hIso_K.symm.trans u).trans hIso_K)
      have hf_inj : Function.Injective f := by
        intro τ₁ τ₂ h12
        have hval := congrArg Subtype.val h12
        apply Subtype.ext
        apply Equiv.ext
        intro z
        have hz := congrFun (congrArg Equiv.toFun hval) (hIso_K.hom z)
        dsimp only [f, DM.autToMarkedAut] at hz
        have h1 := (Set.mem_range.mp τ₁.2.1).choose_spec
        have h2 := (Set.mem_range.mp τ₂.2.1).choose_spec
        have heq : (Set.mem_range.mp τ₁.2.1).choose.hom z =
            (Set.mem_range.mp τ₂.2.1).choose.hom z := by
          have hz' : hIso_K.hom ((Set.mem_range.mp τ₁.2.1).choose.hom (hIso_K.hom.symm (hIso_K.hom z))) =
              hIso_K.hom ((Set.mem_range.mp τ₂.2.1).choose.hom (hIso_K.hom.symm (hIso_K.hom z))) := hz
          rw [Equiv.symm_apply_apply] at hz'
          exact hIso_K.hom.injective hz'
        rw [h1, h2] at heq
        exact heq
      exact Finite.of_injective f hf_inj
    let Km : FloerAuxMarks (a m).1.2.tree r' :=
      { positive := L'.positive
        presentation := Lm.presentation
        y := yK
        legal := hyK_legal
        stable := hK_stab }
    -- Prove `Km.point q = F' (Lm.point q)` for all `q`!
    have hKm_pt : ∀ z : Lm.presentation.marked.curve.C,
        GW.intoUniversal Km.markedCurve z = F' (GW.intoUniversal Lm.markedCurve z) := by
      intro z
      rw [hcast_pt z, htm_eq]
      have h1 : GW.intoUniversal Km.markedCurve z =
          GW.intoUniversal Tm (hIso_K.hom z) :=
        Quotient.sound ⟨hIso_K.hom, Set.mem_range.mpr ⟨hIso_K, rfl⟩, hIso_K.hom_mark, rfl⟩
      rw [h1]
      congr 1
      show eIso.hom (hIso_id.hom z) = eIso.hom (cast (congrArg GW.NodalCurve.C hEq_curve.symm) z)
      rw [hIso_id_hom z]
    have hKm_wg : (a m).1.2.toData.wholeGraph D Km =
        (Prod.map id F') '' ((a m).1.2.toData.wholeGraph D Lm) := by
      rw [wholeGraph_eq_union D (hD ▸ hCF) (a m).1.2.toData Km,
          wholeGraph_eq_union D (hD ▸ hCF) (a m).1.2.toData Lm]
      ext ⟨g, u⟩
      constructor
      · rintro (⟨q, hqp, hpair⟩ | hu_end)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          refine ⟨(trajObs (a m).1.2.toData q, Lm.point q), Or.inl ⟨q, hqp, rfl⟩,
            Prod.ext rfl (hKm_pt _).symm⟩
        · rw [Set.mem_iUnion] at hu_end
          obtain ⟨j, t, hpair⟩ := hu_end
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          refine ⟨((((a m).1.2.building.orbit j).angleLoop t, t,
            AN.FloerSimplex.vertex ((a m).1.2.line.vertex j)),
            auxPointCurve Lm ((a m).1.2.tree.markPoint j)),
            Or.inr (Set.mem_iUnion.mpr ⟨j, t, rfl⟩), Prod.ext rfl (hKm_pt _).symm⟩
      · rintro ⟨⟨g₀, u₀⟩, (⟨q, hqp, hpair⟩ | hu_end), hmap⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap
          exact Or.inl ⟨q, hqp, Prod.ext rfl (hKm_pt _).symm⟩
        · rw [Set.mem_iUnion] at hu_end
          obtain ⟨j, t, hpair⟩ := hu_end
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmap
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, t, Prod.ext rfl (hKm_pt _).symm⟩)
    rw [← hKm_wg] at hcl_ε
    exact ⟨a m, S.rep_eq (ψ m), Km, hcl_ε⟩
  | @step _ B_mid _ p_step q_step hp_one hq_rest =>
    -- Some unstable rational component `K` of `restrictMarks Bm.val (keepSecondAuxEmb S.r r')`
    -- is collapsed to a single point by `p_step`, hence `F' ∘ Lm.point` is constant on its branch!
    exfalso
    obtain ⟨_, _, K, hK_uns, hfib, _⟩ := hp_one
    obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe K
    let c : (a m).1.2.tree.Branch :=
      (Lm.presentation.normal (cast (congrArg GW.NodalCurve.N hEq_curve) x₀)).1
    have hK_all : ∀ w : AN.RiemannSphere,
        ConnectedComponents.mk (cast (congrArg GW.NodalCurve.N hEq_curve.symm)
          (Lm.presentation.normal.symm (c, w))) = K := by
      intro w
      rw [← hx₀]
      have h1 := connectedComponent_branch_eq Lm.presentation c
        (Lm.presentation.normal (cast (congrArg GW.NodalCurve.N hEq_curve) x₀)).2 w
      have hpair : (c, (Lm.presentation.normal (cast (congrArg GW.NodalCurve.N hEq_curve) x₀)).2) =
          Lm.presentation.normal (cast (congrArg GW.NodalCurve.N hEq_curve) x₀) := rfl
      rw [hpair, Lm.presentation.normal.symm_apply_apply] at h1
      have hcc_tr : ∀ (c₁ c₂ : GW.NodalCurve) (hc : c₁ = c₂) (y : c₂.N) (x : c₁.N),
          ConnectedComponents.mk (cast (congrArg GW.NodalCurve.N hc) x) =
            ConnectedComponents.mk y →
          ConnectedComponents.mk (cast (congrArg GW.NodalCurve.N hc.symm) y) =
            ConnectedComponents.mk x := by
        rintro c₁ _ rfl _ _ h; exact h.symm
      exact hcc_tr Bm.val.curve Lm.presentation.marked.curve hEq_curve
        (Lm.presentation.normal.symm (c, w)) x₀ h1.symm
    have hF_const : ∀ z₁ z₂ : AN.RiemannSphere,
        F' (Lm.point (c, z₁)) = F' (Lm.point (c, z₂)) := by
      intro z₁ z₂
      unfold FloerAuxMarks.point
      rw [hcast_pt, hcast_pt, htm_eq, htm_eq]
      congr 1
      show q_step (p_step _) = q_step (p_step _)
      congr 1
      rw [hfib]
      right
      have hmem_E : ∀ w : AN.RiemannSphere,
          cast (congrArg GW.NodalCurve.C hEq_curve.symm)
            (Lm.presentation.curve.symm ((a m).1.2.tree.curveMk (c, w))) ∈
            (restrictMarks Bm.val (keepSecondAuxEmb S.r r')).curve.ν ''
              {x | ConnectedComponents.mk x = K} := by
        intro w
        refine ⟨cast (congrArg GW.NodalCurve.N hEq_curve.symm) (Lm.presentation.normal.symm (c, w)),
          hK_all w, ?_⟩
        have hν : Lm.presentation.marked.curve.ν (Lm.presentation.normal.symm (c, w)) =
            Lm.presentation.curve.symm ((a m).1.2.tree.curveMk (c, w)) := by
          apply Lm.presentation.curve.injective
          rw [Lm.presentation.commute, Lm.presentation.normal.apply_symm_apply,
              Lm.presentation.curve.apply_symm_apply]
        have hν_tr : ∀ (c₁ c₂ : GW.NodalCurve) (hc : c₁ = c₂) (x : c₂.N) (y : c₂.C),
            c₂.ν x = y →
            c₁.ν (cast (congrArg GW.NodalCurve.N hc.symm) x) =
              cast (congrArg GW.NodalCurve.C hc.symm) y := by
          rintro c₁ _ rfl _ _ h; exact h
        exact hν_tr Bm.val.curve Lm.presentation.marked.curve hEq_curve _ _ hν
      exact ⟨hmem_E z₁, hmem_E z₂⟩
    by_cases hc_main : c = (a m).1.2.tree.main ((a m).1.2.tree.pieceOf c)
    · -- Main branch `i`: contradicts `ForbidCylinder.exists_eta_forbidding_trivial_piece`!
      let i := (a m).1.2.tree.pieceOf c
      have hMark0 : Lm.presentation.marked.mark 0 ∈
          Set.range (fun u => cast (congrArg GW.NodalCurve.C hEq_curve)
            ((restrictMarks Bm.val (keepSecondAuxEmb S.r r')).mark u)) := by
        refine ⟨finSumFinEquiv (Sum.inl (0 : Fin 2)), ?_⟩
        have hidx : finCongr hEq.symm (keepSecondAuxEmb S.r r' (finSumFinEquiv (Sum.inl (0 : Fin 2)))) =
            finSumFinEquiv (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin (S.r + r')) :=
          Fin.ext (by simp [keepSecondAuxEmb, Function.Embedding.sumMap])
        show cast (congrArg GW.NodalCurve.C hEq_curve) (Bm.val.mark _) = _
        rw [hBm_mark, hidx]; simp [FloerAuxMarks.markedCurve, DM.addMarks]
      have hMark1 : Lm.presentation.marked.mark 1 ∈
          Set.range (fun u => cast (congrArg GW.NodalCurve.C hEq_curve)
            ((restrictMarks Bm.val (keepSecondAuxEmb S.r r')).mark u)) := by
        refine ⟨finSumFinEquiv (Sum.inl (1 : Fin 2)), ?_⟩
        have hidx : finCongr hEq.symm (keepSecondAuxEmb S.r r' (finSumFinEquiv (Sum.inl (1 : Fin 2)))) =
            finSumFinEquiv (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin (S.r + r')) :=
          Fin.ext (by simp [keepSecondAuxEmb, Function.Embedding.sumMap])
        show cast (congrArg GW.NodalCurve.C hEq_curve) (Bm.val.mark _) = _
        rw [hBm_mark, hidx]; simp [FloerAuxMarks.markedCurve, DM.addMarks]
      have hnobub : ∀ c' : (a m).1.2.tree.Branch, (a m).1.2.tree.pieceOf c' = i →
          c' = (a m).1.2.tree.main i :=
        no_bubbles_of_main_specialOn_le_two Lm.presentation
          (restrictMarks Bm.val (keepSecondAuxEmb S.r r')) hEq_curve hMark0 hMark1 i K
          (fun w => by rw [← hc_main]; exact hK_all w) hK_uns.2.1 hK_uns.2.2
      exact hForb_cyl (a m) Lm hcl_cyl i hnobub
        (fun z₁ z₂ => by rw [← hc_main]; exact hF_const z₁ z₂)
    · -- Bubble branch `c`: contradicts `ForbidBubble.exists_eta_forbidding_bubble`!
      have hcard_le : (incidentNodes (a m).1.2.tree c).card ≤ 2 :=
        (incidentNodes_card_le_specialOn Lm.presentation
          (restrictMarks Bm.val (keepSecondAuxEmb S.r r')) hEq_curve c K hK_all hK_uns.2.1).trans
          hK_uns.2.2
      exact hForb_bub (a m) Lm hcl_bub c hc_main hcard_le hF_const

end MainTheorem

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
