import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCloseMaps.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence

set_option synthInstance.maxHeartbeats 200000

/-!
# Whole-graph comparison and global homology conservation for uncapped Floer limits

Proves `global_homology_of_limit`: given `CappedGeometryAll`, `Genus0DMData C A`,
`GW.ContinuousFibres C`, and an uncapped limit `T : FloerLimitData S` of genuine capped
`StableTrajectory σ γm γp`s, the global Floer chain satisfies
`D_p.chain - D_0.chain - ∑ i : Fin T.k, T.limit.tree.pieceChain T.limit.map ... i ∈ AN.FloerCap.boundaries X`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.InductiveCaps
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CutoffHomotopy
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveFundamentalClass
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.GraphComparison

local instance (priority := high) instAddCommGroupFloerChains (X : Type) :
    AddCommGroup (AN.FloerCap.Chains X) :=
  FreeAbelianGroup.addCommGroup _

local instance (priority := high) instAddGroupFloerChains (X : Type) :
    AddGroup (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toAddGroup

local instance (priority := high) instSubNegMonoidFloerChains (X : Type) :
    SubNegMonoid (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toSubNegMonoid

local instance (priority := high) instNegFloerChains (X : Type) :
    Neg (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toNeg

local instance (priority := high) instAddCommMonoidFloerChains (X : Type) :
    AddCommMonoid (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toAddCommMonoid

local instance (priority := high) instAddMonoidFloerChains (X : Type) :
    AddMonoid (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toAddMonoid

local instance (priority := high) instAddFloerChains (X : Type) :
    Add (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toAdd

local instance (priority := high) instZeroFloerChains (X : Type) :
    Zero (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toZero

local instance (priority := high) instSubFloerChains (X : Type) :
    Sub (AN.FloerCap.Chains X) :=
  (FreeAbelianGroup.addCommGroup _).toSub

local instance (priority := high) instHSubFloerChains (X : Type) :
    HSub (AN.FloerCap.Chains X) (AN.FloerCap.Chains X) (AN.FloerCap.Chains X) :=
  @instHSub _ (FreeAbelianGroup.addCommGroup _).toSub

local instance (priority := high) instHAddFloerChains (X : Type) :
    HAdd (AN.FloerCap.Chains X) (AN.FloerCap.Chains X) (AN.FloerCap.Chains X) :=
  @instHAdd _ (FreeAbelianGroup.addCommGroup _).toAdd

local instance (priority := high) instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### Basic compactness, orbit-cast, and universal-curve helpers -/

private lemma zero_ne_pi_angle : (0 : AN.AngleCircle) ≠ (Real.pi : AN.AngleCircle) := by
  intro h
  have h0 : ((0 : ℝ) : AN.AngleCircle) = (Real.pi : AN.AngleCircle) := h
  rw [QuotientAddGroup.eq] at h0
  rw [AddSubgroup.mem_zmultiples_iff] at h0
  rcases h0 with ⟨k, hk⟩
  simp only [zsmul_eq_mul, neg_zero, zero_add] at hk
  have h1 : (2 * k : ℝ) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : (2 * k : ℝ) * Real.pi = 1 * Real.pi := by linarith only [hk]
    exact mul_right_cancel₀ hpi hmul
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast h1
  have hmod : (2 * k : ℤ) % 2 = 1 % 2 := congrArg (· % 2) h2
  simp at hmod

private lemma orbit_cast_eq {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v w : Fin (n + 1)} (h : v = w) (γ : σ.Orbit v) :
    (cast (congrArg σ.Orbit h) γ).loop = γ.loop := by
  subst h; rfl

private lemma continuous_cappedOrbit_loop {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {symp : AN.SymplecticStructure 𝓘(ℝ, E) X}
    {H : X → AN.FloerTime → ℝ} (γ : AN.FloerCappedOrbit symp H) : Continuous γ.loop := by
  have hopen : IsOpenMap (fun t : ℝ => (t : AN.FloerTime)) := QuotientAddGroup.isOpenMap_coe
  have hquot : Topology.IsQuotientMap (fun t : ℝ => (t : AN.FloerTime)) :=
    hopen.isQuotientMap continuous_quot_mk QuotientAddGroup.mk_surjective
  rw [hquot.continuous_iff]
  exact γ.smooth.continuous

private lemma patch_total_realise {g m : ℕ} (P : DM.CurvePatch g m) (b : P.B)
    (z : (P.obj b).val.curve.C) :
    P.total (P.realise b z).val = GW.intoUniversal (P.obj b) z := by
  have hw : P.F.proj (P.realise b z).val = b := (P.realise b z).property
  change Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation g m))
      ⟨P.obj (P.F.proj (P.realise b z).val), (P.realise _).symm ⟨(P.realise b z).val, rfl⟩⟩ =
    Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation g m)) ⟨P.obj b, z⟩
  congr 1
  have hgen : ∀ (b' : P.B) (hb' : b' = b) (p : P.F.fibre b') (hp : p.val = (P.realise b z).val),
      (⟨P.obj b', (P.realise b').symm p⟩ : Σ A : DM.StableMarked g m, A.val.curve.C) =
      ⟨P.obj b, z⟩ := by
    intro b' hb' p hp
    subst hb'
    have hp' : p = P.realise b' z := Subtype.ext hp
    subst hp'
    rw [Homeomorph.symm_apply_apply]
  exact hgen (P.F.proj (P.realise b z).val) hw ⟨(P.realise b z).val, rfl⟩ rfl

private lemma intoUniversal_iso {g m : ℕ} {A B : DM.StableMarked g m}
    (e : GW.MarkedCurve.Iso A.val B.val) (x : A.val.curve.C) :
    GW.intoUniversal A x = GW.intoUniversal B (e.hom x) :=
  Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation g m))
    (a := ⟨A, x⟩) (b := ⟨B, e.hom x⟩) ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩

private lemma floerAuxMarks_mark_zero {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) :
    L.presentation.curve (L.markedCurve.val.mark (Fin.castAdd r (0 : Fin 2))) = T.markPoint 0 := by
  have h1 : L.markedCurve.val.mark (Fin.castAdd r (0 : Fin 2)) = L.presentation.marked.mark 0 := by
    change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm)
      (finSumFinEquiv (Sum.inl (0 : Fin 2))) = L.presentation.marked.mark 0
    simp
  rw [h1, L.presentation.minus]

private lemma floerAuxMarks_mark_one {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) :
    L.presentation.curve (L.markedCurve.val.mark (Fin.castAdd r (1 : Fin 2))) = T.markPoint (Fin.last k) := by
  have h1 : L.markedCurve.val.mark (Fin.castAdd r (1 : Fin 2)) = L.presentation.marked.mark 1 := by
    change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm)
      (finSumFinEquiv (Sum.inl (1 : Fin 2))) = L.presentation.marked.mark 1
    simp
  rw [h1, L.presentation.plus]

/-! ### Evaluation lemmas for `cappedCurveMap` -/

private lemma cappedCurveMap_eq_capBlend {X : Type} [TopologicalSpace X] [Nonempty X] {k : ℕ}
    (R : DiagonalRetractData X) (T : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (hnode : ∀ nd,
      map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 0).1 (T.bubbleNode nd 0).2 =
        map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 1).1 (T.bubbleNode nd 1).2)
    (hmain_cont : ∀ i : Fin k, Continuous (T.mainCylinderMap map i))
    (hbub_cont : ∀ i c, T.pieceOf c = i → c ≠ T.main i → Continuous (map i c))
    {γ γ' : Fin (k + 1) → AN.FloerTime → X}
    (hγ : ∀ j, Continuous (γ j)) (hγ' : ∀ j, Continuous (γ' j))
    (hneg : ∀ i : Fin k, AN.TendstoLoopUniformly (T.mainCylinderMap map i)
      (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : ∀ i : Fin k, AN.TendstoLoopUniformly (T.mainCylinderMap map i)
      (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) atTop)
    (E' : ∀ j : Fin (k + 1), Cap (fun z => γ' j (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (hB : BubbleNodesBounded T R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (hdist_neg : ∀ (i : Fin k) (t : AN.AngleCircle) (s : ℝ), s ≤ -R₀ →
      dist (R.embed (T.mainCylinderMap map i (t, s))) (R.embed (γ' i.castSucc (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_pos : ∀ (i : Fin k) (t : AN.AngleCircle) (s : ℝ), R₀ ≤ s →
      dist (R.embed (T.mainCylinderMap map i (t, s))) (R.embed (γ' i.succ (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_orb : ∀ (j : Fin (k + 1)) (t : AN.FloerTime),
      dist (R.embed (γ j t)) (R.embed (γ' j t)) < R.eps)
    {l : Fin (k + 1)} {c : T.Curve} (hc : c ∈ nearEnd T R₀ l) (hnot : c ∉ Set.range T.markPoint) :
    cappedCurveMap R T map hnode hmain_cont hbub_cont hγ hγ' hneg hpos E'
      hB h01 h12 hdist_neg hdist_pos hdist_orb c =
    capBlend R (E' l) (uCurve T map c) (tCurve T c) (tauCurve T hB h01 h12 c) := by
  rcases hc with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
  · exact absurd ⟨l, rfl⟩ hnot
  · have hdom : x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf (T.main i)) (T.main i) := by
      rw [T.main_piece i, AN.cylinderDomain, if_pos rfl]
      exact not_or.mpr ⟨hx0, hx1⟩
    have hu_eq : uCurve T map (T.curveMk (T.main i, x)) = map i (T.main i) x := by
      have h := uCurve_curveMk T map hnode (T.main i, x) hdom
      rwa [T.main_piece i] at h
    have ht_eq : tCurve T (T.curveMk (T.main i, x)) = (T.cylinder i (T.main i) x).1 := by
      have h := congrArg Prod.fst (cylCurve_curveMk T (T.main i, x) hdom)
      rwa [T.main_piece i] at h
    have hmain_val : T.mainCylinderMap map i (T.cylinder i (T.main i) x) = map i (T.main i) x := by
      unfold AN.FloerCylinderTree.mainCylinderMap
      congr 1; exact congrArg Subtype.val ((T.mainEquiv i).symm_apply_apply ⟨x, hx0, hx1⟩)
    have htau_eq : tauCurve T hB h01 h12 (T.curveMk (T.main i, x)) =
        cutoffτ R₀ R₁ R₂ |(T.cylinder i (T.main i) x).2| := by
      change tauPre T R₀ R₁ R₂ (T.main i, x) = _
      unfold tauPre
      rw [T.main_piece i, if_pos rfl, if_neg (not_or.mpr ⟨hx0, hx1⟩)]
    rw [hu_eq, ht_eq, htau_eq]
    change (if T.main i = T.main (T.pieceOf (T.main i)) then
      cutoffCappedSphereFun R (T.mainCylinderMap map (T.pieceOf (T.main i)))
        (E' (T.pieceOf (T.main i)).castSucc)
        (E' (T.pieceOf (T.main i)).succ) R₀ R₁ R₂
        (mainSphereHomeo T (T.pieceOf (T.main i)) x) else _) = _
    rw [T.main_piece i, if_pos rfl, mainSphereHomeo_apply_ne T i hx0 hx1,
      cutoffCappedSphereFun_coord, hmain_val]
    rcases hcond with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · have hs0 : (T.cylinder i (T.main i) x).2 ≤ 0 := by linarith only [hB.1, hs]
      rw [if_pos hs0, abs_of_neg (by linarith only [hB.1, hs])]
    · have hs0 : ¬ (T.cylinder i (T.main i) x).2 ≤ 0 := by linarith only [hB.1, hs]
      rw [if_neg hs0, abs_of_pos (by linarith only [hB.1, hs])]

private lemma cappedCurveMap_eq_center {X : Type} [TopologicalSpace X] {k : ℕ}
    (R : DiagonalRetractData X) (T : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (hnode : ∀ nd,
      map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 0).1 (T.bubbleNode nd 0).2 =
        map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 1).1 (T.bubbleNode nd 1).2)
    (hmain_cont : ∀ i : Fin k, Continuous (T.mainCylinderMap map i))
    (hbub_cont : ∀ i c, T.pieceOf c = i → c ≠ T.main i → Continuous (map i c))
    {γ γ' : Fin (k + 1) → AN.FloerTime → X}
    (hγ : ∀ j, Continuous (γ j)) (hγ' : ∀ j, Continuous (γ' j))
    (hneg : ∀ i : Fin k, AN.TendstoLoopUniformly (T.mainCylinderMap map i)
      (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : ∀ i : Fin k, AN.TendstoLoopUniformly (T.mainCylinderMap map i)
      (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) atTop)
    (E' : ∀ j : Fin (k + 1), Cap (fun z => γ' j (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (hB : BubbleNodesBounded T R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (hdist_neg : ∀ (i : Fin k) (t : AN.AngleCircle) (s : ℝ), s ≤ -R₀ →
      dist (R.embed (T.mainCylinderMap map i (t, s))) (R.embed (γ' i.castSucc (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_pos : ∀ (i : Fin k) (t : AN.AngleCircle) (s : ℝ), R₀ ≤ s →
      dist (R.embed (T.mainCylinderMap map i (t, s))) (R.embed (γ' i.succ (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_orb : ∀ (j : Fin (k + 1)) (t : AN.FloerTime),
      dist (R.embed (γ j t)) (R.embed (γ' j t)) < R.eps)
    {l : Fin (k + 1)} {c : T.Curve} (hc : c ∈ nearEnd T R₂ l) :
    cappedCurveMap R T map hnode hmain_cont hbub_cont hγ hγ' hneg hpos E'
      hB h01 h12 hdist_neg hdist_pos hdist_orb c =
    (E' l).val ⟨0, by simp⟩ := by
  rcases hc with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
  · unfold AN.FloerCylinderTree.markPoint
    split_ifs with hl
    · change (if T.main ⟨l.val, hl⟩ = T.main (T.pieceOf (T.main ⟨l.val, hl⟩)) then
        cutoffCappedSphereFun R _ (E' (T.pieceOf (T.main ⟨l.val, hl⟩)).castSucc)
          (E' (T.pieceOf (T.main ⟨l.val, hl⟩)).succ) R₀ R₁ R₂
          (mainSphereHomeo T (T.pieceOf (T.main ⟨l.val, hl⟩)) (T.negEnd ⟨l.val, hl⟩)) else _) = _
      rw [T.main_piece, if_pos rfl, mainSphereHomeo_negEnd, cutoffCappedSphereFun_coe, if_pos rfl]
      congr 2
    · change (if T.main ⟨k - 1, _⟩ = T.main (T.pieceOf (T.main ⟨k - 1, _⟩)) then
        cutoffCappedSphereFun R _ (E' (T.pieceOf (T.main ⟨k - 1, _⟩)).castSucc)
          (E' (T.pieceOf (T.main ⟨k - 1, _⟩)).succ) R₀ R₁ R₂
          (mainSphereHomeo T (T.pieceOf (T.main ⟨k - 1, _⟩)) (T.posEnd ⟨k - 1, _⟩)) else _) = _
      rw [T.main_piece, if_pos rfl, mainSphereHomeo_posEnd, cutoffCappedSphereFun_infty]
      have hl_eq : (⟨k - 1, by have := T.one_le; omega⟩ : Fin k).succ = l := by
        apply Fin.ext; have := l.isLt; have := T.one_le; change (k - 1) + 1 = l.val; omega
      rw [hl_eq]
  · change (if T.main i = T.main (T.pieceOf (T.main i)) then
      cutoffCappedSphereFun R (T.mainCylinderMap map (T.pieceOf (T.main i)))
        (E' (T.pieceOf (T.main i)).castSucc)
        (E' (T.pieceOf (T.main i)).succ) R₀ R₁ R₂
        (mainSphereHomeo T (T.pieceOf (T.main i)) x) else _) = _
    rw [T.main_piece i, if_pos rfl, mainSphereHomeo_apply_ne T i hx0 hx1,
      cutoffCappedSphereFun_coord]
    rcases hcond with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · rw [if_pos (by linarith only [hB.1, h01, h12, hs]),
        capBlend_of_ge_two _ _ _ _ (cutoffτ_of_ge h01 h12 (by linarith only [hs])).ge]
    · rw [if_neg (by linarith only [hB.1, h01, h12, hs]),
        capBlend_of_ge_two _ _ _ _ (cutoffτ_of_ge h01 h12 hs).ge]

private lemma cappedCurveMap_eq_uCurve {X : Type} [TopologicalSpace X] [Nonempty X] {k : ℕ}
    (R : DiagonalRetractData X) (T : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (hnode : ∀ nd,
      map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 0).1 (T.bubbleNode nd 0).2 =
        map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 1).1 (T.bubbleNode nd 1).2)
    (hmain_cont : ∀ i : Fin k, Continuous (T.mainCylinderMap map i))
    (hbub_cont : ∀ i c, T.pieceOf c = i → c ≠ T.main i → Continuous (map i c))
    {γ γ' : Fin (k + 1) → AN.FloerTime → X}
    (hγ : ∀ j, Continuous (γ j)) (hγ' : ∀ j, Continuous (γ' j))
    (hneg : ∀ i : Fin k, AN.TendstoLoopUniformly (T.mainCylinderMap map i)
      (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : ∀ i : Fin k, AN.TendstoLoopUniformly (T.mainCylinderMap map i)
      (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) atTop)
    (E' : ∀ j : Fin (k + 1), Cap (fun z => γ' j (turn.symm z)))
    {R₀ R₁ R₂ : ℝ} (hB : BubbleNodesBounded T R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    (hdist_neg : ∀ (i : Fin k) (t : AN.AngleCircle) (s : ℝ), s ≤ -R₀ →
      dist (R.embed (T.mainCylinderMap map i (t, s))) (R.embed (γ' i.castSucc (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_pos : ∀ (i : Fin k) (t : AN.AngleCircle) (s : ℝ), R₀ ≤ s →
      dist (R.embed (T.mainCylinderMap map i (t, s))) (R.embed (γ' i.succ (AN.unitCircleToAngle.symm t))) < R.eps)
    (hdist_orb : ∀ (j : Fin (k + 1)) (t : AN.FloerTime),
      dist (R.embed (γ j t)) (R.embed (γ' j t)) < R.eps)
    {c : T.Curve} (hc : ∀ l : Fin (k + 1), c ∉ nearEndOpen T R₀ l) :
    cappedCurveMap R T map hnode hmain_cont hbub_cont hγ hγ' hneg hpos E'
      hB h01 h12 hdist_neg hdist_pos hdist_orb c = uCurve T map c := by
  obtain ⟨q, hq⟩ : ∃ q : T.Preimage, T.curveMk q = c := Quotient.exists_rep c
  subst hq
  have hnot_range : T.curveMk q ∉ Set.range T.markPoint := by
    rintro ⟨l, hl⟩; rw [← hl] at hc; exact hc l (markPoint_mem_nearEndOpen T R₀ l)
  have hdom : q.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1 :=
    (mem_cylinderDomain_iff_not_range T q).mpr hnot_range
  rw [uCurve_curveMk T map hnode q hdom]
  change (if q.1 = T.main (T.pieceOf q.1) then
    cutoffCappedSphereFun R (T.mainCylinderMap map (T.pieceOf q.1))
      (E' (T.pieceOf q.1).castSucc) (E' (T.pieceOf q.1).succ) R₀ R₁ R₂
      (mainSphereHomeo T (T.pieceOf q.1) q.2) else map (T.pieceOf q.1) q.1 q.2) =
    map (T.pieceOf q.1) q.1 q.2
  split_ifs with hm
  · rw [AN.cylinderDomain, if_pos hm] at hdom
    have hne := not_or.mp hdom
    rw [mainSphereHomeo_apply_ne T (T.pieceOf q.1) hne.1 hne.2, cutoffCappedSphereFun_coord]
    have hmain_val : T.mainCylinderMap map (T.pieceOf q.1) (T.cylinder (T.pieceOf q.1) (T.main (T.pieceOf q.1)) q.2) =
        map (T.pieceOf q.1) q.1 q.2 := by
      have h1 : T.mainCylinderMap map (T.pieceOf q.1) (T.cylinder (T.pieceOf q.1) (T.main (T.pieceOf q.1)) q.2) =
          map (T.pieceOf q.1) (T.main (T.pieceOf q.1)) q.2 := by
        unfold AN.FloerCylinderTree.mainCylinderMap
        congr 1; exact congrArg Subtype.val ((T.mainEquiv (T.pieceOf q.1)).symm_apply_apply ⟨q.2, hne⟩)
      exact h1.trans (congrArg (fun b => map (T.pieceOf q.1) b q.2) hm.symm)
    have hle : |(T.cylinder (T.pieceOf q.1) (T.main (T.pieceOf q.1)) q.2).2| ≤ R₀ := by
      rw [abs_le]; constructor
      · by_contra hlt; push_neg at hlt
        exact hc (T.pieceOf q.1).castSucc (Or.inr ⟨T.pieceOf q.1, q.2, hne.1, hne.2,
          by rw [← hm], Or.inl ⟨rfl, hlt⟩⟩)
      · by_contra hlt; push_neg at hlt
        exact hc (T.pieceOf q.1).succ (Or.inr ⟨T.pieceOf q.1, q.2, hne.1, hne.2,
          by rw [← hm], Or.inr ⟨rfl, hlt⟩⟩)
    rw [abs_le] at hle
    by_cases hs : (T.cylinder (T.pieceOf q.1) (T.main (T.pieceOf q.1)) q.2).2 ≤ 0
    · rw [if_pos hs, cutoffτ_of_le (by linarith only [hle.1]), capBlend_of_le_zero _ _ _ _ le_rfl, hmain_val]
    · rw [if_neg hs, cutoffτ_of_le hle.2, capBlend_of_le_zero _ _ _ _ le_rfl, hmain_val]
  · rfl

/-! ### Finite closed-cover gluing, capped-graph membership, and open neighborhoods of marks -/

private lemma continuous_of_finset_closed_cover {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {ι : Type} [Fintype ι] (F : ι → Set Y) (hF : ∀ i, IsClosed (F i))
    (hcov : (⋃ i, F i) = Set.univ) {f : Y → Z} (hf : ∀ i, ContinuousOn f (F i)) :
    Continuous f := by
  have hcl_fin : ∀ t : Finset ι, IsClosed (⋃ i ∈ t, F i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.not_mem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using isClosed_empty
    | @insert b t _ iht =>
      have hbt : (⋃ i ∈ insert b t, F i) = F b ∪ (⋃ i ∈ t, F i) := by
        ext y; simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
        exact ⟨by rintro ⟨i, rfl | hi, hy⟩; exact Or.inl hy; exact Or.inr ⟨i, hi, hy⟩,
          by rintro (hy | ⟨i, hi, hy⟩); exact ⟨b, Or.inl rfl, hy⟩; exact ⟨i, Or.inr hi, hy⟩⟩
      rw [hbt]; exact (hF b).union iht
  have hsub : ∀ s : Finset ι, ContinuousOn f (⋃ i ∈ s, F i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.not_mem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using
        (continuousOn_empty f)
    | @insert a s _ ih =>
      have heq : (⋃ i ∈ insert a s, F i) = F a ∪ (⋃ i ∈ s, F i) := by
        ext y; simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
        exact ⟨by rintro ⟨i, rfl | hi, hy⟩; exact Or.inl hy; exact Or.inr ⟨i, hi, hy⟩,
          by rintro (hy | ⟨i, hi, hy⟩); exact ⟨a, Or.inl rfl, hy⟩; exact ⟨i, Or.inr hi, hy⟩⟩
      rw [heq, continuousOn_iff_continuous_restrict]
      refine continuous_of_isClosed_union ((hF a).preimage continuous_subtype_val)
        ((hcl_fin s).preimage continuous_subtype_val) ?_ ?_ ?_
      · ext ⟨y, hy⟩; simpa using hy
      · exact (hf a).comp continuous_subtype_val.continuousOn fun x hx => hx
      · exact ih.comp continuous_subtype_val.continuousOn fun x hx => hx
  have huniv : ContinuousOn f Set.univ := by
    have heq : (⋃ i ∈ (Finset.univ : Finset ι), F i) = Set.univ := by
      simpa using hcov
    rw [← heq]
    exact hsub Finset.univ
  exact continuous_iff_continuousOn_univ.mpr huniv

private lemma wholeGraph_mem_of_not_range
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n k r : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    [Nonempty X] (D : GraphMetric (GraphSpace X n))
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    {w : a.tree.Curve} (hnot : w ∉ Set.range a.tree.markPoint) :
    ∃ s_pt : AN.FloerSimplex n,
      ((uCurve a.tree a.building.map w, tCurve a.tree w, s_pt), pointCurve L w) ∈ a.wholeGraph D L := by
  obtain ⟨q, hq⟩ : ∃ q : a.tree.Preimage, a.tree.curveMk q = w := Quotient.exists_rep w
  subst hq
  have hdom : q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf q.1) q.1 :=
    (mem_cylinderDomain_iff_not_range a.tree q).mpr hnot
  refine ⟨a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2, ?_⟩
  have hmem : ((a.building.value q,
      (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
      a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2),
      L.point q) ∈ a.wholeGraph D L := by
    unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph
    exact @subset_closure _ _ (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      ⟨q, hdom, rfl⟩
  have hu : uCurve a.tree a.building.map (a.tree.curveMk q) = a.building.value q :=
    uCurve_curveMk a.tree a.building.map a.building.map_node q hdom
  have ht : tCurve a.tree (a.tree.curveMk q) = (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1 :=
    congrArg Prod.fst (cylCurve_curveMk a.tree q hdom)
  have hp : pointCurve L (a.tree.curveMk q) = L.point q := pointCurve_curveMk L q
  rwa [hu, ht, hp]

private lemma exists_nearEnd_subset_open {k : ℕ} (T : AN.FloerCylinderTree k)
    (W : Fin (k + 1) → Set T.Curve) (hW_open : ∀ j, IsOpen (W j))
    (hW_mem : ∀ j, T.markPoint j ∈ W j) :
    ∃ S_e : ℝ, 0 < S_e ∧ ∀ j : Fin (k + 1), nearEnd T S_e j ⊆ W j := by
  have hneg_ex : ∀ i : Fin k, ∃ M : ℝ, ∀ (x : AN.RiemannSphere) (hx0 : x ≠ T.negEnd i)
      (hx1 : x ≠ T.posEnd i), (T.cylinder i (T.main i) x).2 ≤ -M →
      T.curveMk (T.main i, x) ∈ W i.castSucc := by
    intro i
    let F := mainSphereHomeo T i
    let f : AN.RiemannSphere → T.Curve := fun x => T.curveMk (T.main i, x)
    have hf : Continuous f := (continuous_curveMk T).comp (continuous_const.prod_mk continuous_id)
    let O : Set ℂ := OnePoint.some ⁻¹' (F.symm ⁻¹' (f ⁻¹' W i.castSucc))
    have hO_open : IsOpen O :=
      ((hW_open i.castSucc).preimage hf |>.preimage F.symm.continuous).preimage OnePoint.continuous_coe
    have h0_mem : (0 : ℂ) ∈ O := by
      change T.curveMk (T.main i, F.symm (OnePoint.some 0)) ∈ W i.castSucc
      have hF0 : F.symm (OnePoint.some 0) = T.negEnd i := by
        apply F.injective; rw [Homeomorph.apply_symm_apply]; exact (mainSphereHomeo_negEnd T i).symm
      rw [hF0]
      have hmk : T.curveMk (T.main i, T.negEnd i) = T.markPoint i.castSucc :=
        (curveMk_eq_markPoint_iff T (T.main i, T.negEnd i) i.castSucc).mpr (Or.inl ⟨i, rfl, rfl⟩)
      rw [hmk]; exact hW_mem i.castSucc
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO_open 0 h0_mem
    refine ⟨max 1 (-Real.log (r / 2)), fun x hx0 hx1 hs => ?_⟩
    have hcoord_norm : ‖(T.cylinder i (T.main i) x).coord‖ < r := by
      rw [AN.Cylinder.norm_coord]
      have hle : (T.cylinder i (T.main i) x).2 ≤ Real.log (r / 2) := by
        have := le_max_right (1 : ℝ) (-Real.log (r / 2)); linarith only [hs, this]
      calc Real.exp (T.cylinder i (T.main i) x).2
          ≤ Real.exp (Real.log (r / 2)) := Real.exp_le_exp.mpr hle
        _ = r / 2 := Real.exp_log (by linarith only [hr_pos])
        _ < r := by linarith only [hr_pos]
    have hmemO : (T.cylinder i (T.main i) x).coord ∈ O :=
      hr_sub (by rw [Metric.mem_ball, dist_zero_right]; exact hcoord_norm)
    have hFx : F.symm (OnePoint.some (T.cylinder i (T.main i) x).coord) = x := by
      apply F.injective; rw [Homeomorph.apply_symm_apply]
      exact (mainSphereHomeo_apply_ne T i hx0 hx1).symm
    change T.curveMk (T.main i, F.symm (OnePoint.some (T.cylinder i (T.main i) x).coord)) ∈ W i.castSucc at hmemO
    rwa [hFx] at hmemO
  have hpos_ex : ∀ i : Fin k, ∃ M : ℝ, ∀ (x : AN.RiemannSphere) (hx0 : x ≠ T.negEnd i)
      (hx1 : x ≠ T.posEnd i), M ≤ (T.cylinder i (T.main i) x).2 →
      T.curveMk (T.main i, x) ∈ W i.succ := by
    intro i
    let F := mainSphereHomeo T i
    let f : AN.RiemannSphere → T.Curve := fun x => T.curveMk (T.main i, x)
    have hf : Continuous f := (continuous_curveMk T).comp (continuous_const.prod_mk continuous_id)
    let U_sph : Set AN.RiemannSphere := F.symm ⁻¹' (f ⁻¹' W i.succ)
    have hU_open : IsOpen U_sph := (hW_open i.succ).preimage hf |>.preimage F.symm.continuous
    have hinf_mem : (OnePoint.infty : AN.RiemannSphere) ∈ U_sph := by
      change T.curveMk (T.main i, F.symm OnePoint.infty) ∈ W i.succ
      have hFinf : F.symm OnePoint.infty = T.posEnd i := by
        apply F.injective; rw [Homeomorph.apply_symm_apply]; exact (mainSphereHomeo_posEnd T i).symm
      rw [hFinf]
      have hmk : T.curveMk (T.main i, T.posEnd i) = T.markPoint i.succ :=
        (curveMk_eq_markPoint_iff T (T.main i, T.posEnd i) i.succ).mpr (Or.inr ⟨i, rfl, rfl⟩)
      rw [hmk]; exact hW_mem i.succ
    have hnhds : U_sph ∈ 𝓝 (OnePoint.infty : AN.RiemannSphere) := hU_open.mem_nhds hinf_mem
    have hcocl : coclosedCompact ℂ = cocompact ℂ := by
      unfold coclosedCompact cocompact
      refine le_antisymm ?_ ?_
      · refine le_iInf fun s => le_iInf fun hs => ?_
        exact iInf_le_of_le s (iInf_le_of_le hs.isClosed (iInf_le _ hs))
      · refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs => ?_
        exact iInf_le_of_le s (iInf_le _ hs)
    rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_pure, Filter.mem_map,
      hcocl, Filter.mem_cocompact] at hnhds
    obtain ⟨K, hK_comp, hK_sub⟩ := hnhds.1
    obtain ⟨R, hR_sub⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
    let R' : ℝ := max 1 (R + 1)
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨max 1 (Real.log R'), fun x hx0 hx1 hs => ?_⟩
    have hnotK : (T.cylinder i (T.main i) x).coord ∉ K := by
      intro hmem
      have hle : ‖(T.cylinder i (T.main i) x).coord‖ ≤ R := by
        have := hR_sub hmem; rwa [Metric.mem_closedBall, dist_zero_right] at this
      rw [AN.Cylinder.norm_coord] at hle
      have hge : R' ≤ Real.exp (T.cylinder i (T.main i) x).2 := by
        have h1 : Real.log R' ≤ (T.cylinder i (T.main i) x).2 := le_trans (le_max_right _ _) hs
        calc R' = Real.exp (Real.log R') := (Real.exp_log hR'_pos).symm
          _ ≤ Real.exp (T.cylinder i (T.main i) x).2 := Real.exp_le_exp.mpr h1
      have hR1 : R + 1 ≤ R' := le_max_right 1 (R + 1)
      linarith only [hle, hge, hR1]
    have hmemU : OnePoint.some (T.cylinder i (T.main i) x).coord ∈ U_sph := hK_sub hnotK
    have hFx : F.symm (OnePoint.some (T.cylinder i (T.main i) x).coord) = x := by
      apply F.injective; rw [Homeomorph.apply_symm_apply]
      exact (mainSphereHomeo_apply_ne T i hx0 hx1).symm
    change T.curveMk (T.main i, F.symm (OnePoint.some (T.cylinder i (T.main i) x).coord)) ∈ W i.succ at hmemU
    rwa [hFx] at hmemU
  choose Mn hMn using hneg_ex
  choose Mp hMp using hpos_ex
  let Se : ℝ := 1 + ∑ i : Fin k, (|Mn i| + |Mp i|)
  have hsum_nn : 0 ≤ ∑ i : Fin k, (|Mn i| + |Mp i|) :=
    Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨Se, by dsimp only [Se]; linarith only [hsum_nn], fun j c hc => ?_⟩
  rcases hc with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
  · exact hW_mem j
  · have hle : |Mn i| + |Mp i| ≤ ∑ i' : Fin k, (|Mn i'| + |Mp i'|) :=
      Finset.single_le_sum (f := fun i' : Fin k => |Mn i'| + |Mp i'|)
        (fun i' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    rcases hcond with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · have hMn_le : Mn i ≤ Se := by
        have h1 := le_abs_self (Mn i); have h2 := abs_nonneg (Mp i); dsimp only [Se]; linarith only [hle, h1, h2]
      exact hMn i x hx0 hx1 (by linarith only [hs, hMn_le])
    · have hMp_le : Mp i ≤ Se := by
        have h1 := le_abs_self (Mp i); have h2 := abs_nonneg (Mn i); dsimp only [Se]; linarith only [hle, h1, h2]
      exact hMp i x hx0 hx1 (by linarith only [hs, hMp_le])

private lemma continuous_mainCylinderMap_capped
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {T : AN.FloerCylinderTree k}
    {ℓ : AN.FloerMorsePath n k} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (B : AN.FloerSmoothBuilding σ T ℓ γm γp) (i : Fin k) :
    Continuous (T.mainCylinderMap B.map i) := by
  letI := M.symp.manifold
  have hsmooth := (B.map_smooth i (T.main i) (T.main_piece i)).continuousOn
  have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) =
      {x : AN.RiemannSphere | x ≠ T.negEnd i ∧ x ≠ T.posEnd i} := by
    ext x; simp [AN.cylinderDomain, not_or]
  rw [hdom] at hsmooth
  have hcoord_cont : Continuous AN.Cylinder.coord := by
    have hq : Topology.IsQuotientMap (fun p : ℝ × ℝ => ((p.1 : AN.AngleCircle), p.2)) :=
      (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).isQuotientMap
        (continuous_quot_mk.prodMap continuous_id)
        (QuotientAddGroup.mk_surjective.prodMap Function.surjective_id)
    rw [hq.continuous_iff]
    have heq : AN.Cylinder.coord ∘ (fun p : ℝ × ℝ => ((p.1 : AN.AngleCircle), p.2)) =
        fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I) :=
      funext fun p => AN.Cylinder.coord_mk p.1 p.2
    rw [heq]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  let F := mainSphereHomeo T i
  have hsymm_eq : (fun q : AN.Cylinder => ((T.mainEquiv i).symm q).1) =
      fun q : AN.Cylinder => F.symm (OnePoint.some q.coord) := by
    funext q
    apply F.injective; rw [Homeomorph.apply_symm_apply]
    have hmem := ((T.mainEquiv i).symm q).2
    rw [mainSphereHomeo_apply_ne T i hmem.1 hmem.2]
    congr 1; congr 1; exact (T.mainEquiv i).apply_symm_apply q
  have hsymm_cont : Continuous (fun q : AN.Cylinder => ((T.mainEquiv i).symm q).1) := by
    rw [hsymm_eq]
    exact F.symm.continuous.comp (OnePoint.continuous_coe.comp hcoord_cont)
  exact hsmooth.comp_continuous hsymm_cont (fun q => ((T.mainEquiv i).symm q).2)

private lemma continuous_bubble_capped
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {T : AN.FloerCylinderTree k}
    {ℓ : AN.FloerMorsePath n k} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (B : AN.FloerSmoothBuilding σ T ℓ γm γp) (i : Fin k) (c : T.Branch)
    (hc : T.pieceOf c = i) (hne : c ≠ T.main i) :
    Continuous (B.map i c) := by
  letI := M.symp.manifold
  have hsmooth := (B.map_smooth i c hc).continuousOn
  have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i c = Set.univ := by
    rw [AN.cylinderDomain, if_neg hne]
  rw [hdom] at hsmooth
  exact continuous_iff_continuousOn_univ.mpr hsmooth

private lemma orbit_cap_chain_sub_mem {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v w : Fin (n + 1)} (hv : v = w)
    (o : σ.Orbit v) (γ : σ.Orbit w) (ho : cast (congrArg σ.Orbit hv) o = γ)
    (D_o : AN.FloerCap o.loop) (hD_o : D_o.toClass = o.cap)
    (D_γ : AN.FloerCap γ.loop) (hD_γ : D_γ.toClass = γ.cap) :
    D_o.chain - D_γ.chain ∈ AN.FloerCap.boundaries X := by
  subst hv; subst ho
  exact (AN.FloerCap.toClass_eq_iff D_o D_γ).mp (hD_o.trans hD_γ.symm)

private lemma interpCap_eq_loop_chain_sub_mem {X : Type} [TopologicalSpace X]
    (Tc : TriangleChart) (R : DiagonalRetractData X)
    {γ₁ γ₂ : AN.FloerTime → X} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hdist : ∀ t : AN.FloerTime, dist (R.embed (γ₁ t)) (R.embed (γ₂ t)) < R.eps)
    (E : Cap (fun z => γ₂ (turn.symm z))) (heq : γ₁ = γ₂) :
    (triangleCap Tc (interpCap R hγ₁ hγ₂ hdist E)).chain - (triangleCap Tc E).chain ∈
      AN.FloerCap.boundaries X := by
  subst heq
  exact interpCap_self_homology Tc R hγ₁ hdist E

private lemma cap_fin_eq_chain {X : Type} [TopologicalSpace X] {k : ℕ}
    (Tc : TriangleChart) {γ : Fin (k + 1) → AN.FloerTime → X}
    (E : ∀ j : Fin (k + 1), Cap (fun z => γ j (turn.symm z)))
    {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂) :
    (triangleCap Tc (E j₁)).chain = (triangleCap Tc (E j₂)).chain := by
  subst hj; rfl

/-! ### Main global homology theorem via DM chart collapse and 1-parameter cutoff homotopy -/

section MainTheorem

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

set_option maxHeartbeats 1600000 in
theorem global_homology_of_limit
    (C : DM.CurveMetrics) (A : DM.CurveCharts)
    (hData : Genus0DMData C A) (hCF : GW.ContinuousFibres C)
    (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
    (D : GraphMetric (GraphSpace X n)) (hDC : D.curves = C)
    (x : ℕ → FloerModuli σ γm γp) (S : FloerMarkedSeq D x) (T : FloerLimitData S)
    (Tc : TriangleChart)
    (D₀ : AN.FloerCap γm.loop) (hD₀ : D₀.toClass = γm.cap)
    (D_p : AN.FloerCap γp.loop) (hD_p : D_p.toClass = γp.cap) :
    D_p.chain - D₀.chain -
      ∑ i : Fin T.k, T.limit.tree.pieceChain T.limit.map
        (T.limit.orbit i.castSucc).angleLoop (T.limit.orbit i.succ).angleLoop i ∈
      AN.FloerCap.boundaries X := by
  subst hDC
  haveI : Nonempty X := ⟨γm.loop 0⟩
  haveI : CompactSpace X := M.compact
  haveI : T2Space X := M.hausdorff
  haveI : T2Space AN.AngleCircle := t2Space_angleCircle
  haveI : CompactSpace (GraphSpace X n) :=
    TrajAction.MetricIndependence.compactSpace_graphSpace M n
  let U := T.limit
  let tree := U.tree
  let L := T.L_lim
  haveI : CompactSpace tree.Curve := compactSpace_curve L.presentation
  haveI : T2Space tree.Curve := t2Space_curve L.presentation
  obtain ⟨R⟩ := exists_diagonalRetract E X M
  obtain ⟨N_X, hN_open, hN_diag, hN_hom⟩ := ClassCloseMaps.Basic.proved M
  -- Build caps `E_lim j` for `U.orbit j` with `E_lim 0 = D₀` and `E_lim (Fin.last T.k) = D_p`
  let E_start : Cap (fun z => (U.orbit 0).loop (turn.symm z)) :=
    (U.orbit_first_loop.symm ▸ toCap Tc D₀)
  let E_end : Cap (fun z => (U.orbit (Fin.last T.k)).loop (turn.symm z)) :=
    (U.orbit_last_loop.symm ▸ toCap Tc D_p)
  let E_lim : ∀ j : Fin (T.k + 1), Cap (fun z => (U.orbit j).loop (turn.symm z)) := fun j =>
    if h0 : j = 0 then h0 ▸ E_start
    else if hl : j = Fin.last T.k then hl ▸ E_end
    else InductiveCaps.capSeq U Tc E_start j
  have hE_lim_zero : E_lim 0 = E_start := by dsimp only [E_lim]; rw [dif_pos rfl]
  have hE_lim_last : E_lim (Fin.last T.k) = E_end := by
    have hne : Fin.last T.k ≠ (0 : Fin (T.k + 1)) := by
      intro h
      have hval : (Fin.last T.k).val = (0 : Fin (T.k + 1)).val := congrArg Fin.val h
      change T.k = 0 at hval
      have := tree.one_le; omega
    dsimp only [E_lim]; rw [dif_neg hne, dif_pos rfl]
  -- Choose `0 < R₀ < R₁ < R₂` on `tree` avoiding bubble nodes and with `dist < R.eps / 2` on ends
  obtain ⟨R_bub, hRbub⟩ := exists_bubbleNodesBounded tree
  have hγU_cont : ∀ j : Fin (T.k + 1), Continuous (U.orbit j).loop :=
    fun j => continuous_uncappedOrbit_loop (U.orbit j)
  have hR_end : ∃ R_e : ℝ, 0 < R_e ∧
      (∀ (i : Fin T.k) (s : ℝ), s ≤ -R_e → ∀ t : AN.AngleCircle,
        dist (R.embed (tree.mainCylinderMap U.map i (t, s))) (R.embed ((U.orbit i.castSucc).angleLoop t)) < R.eps / 2) ∧
      (∀ (i : Fin T.k) (s : ℝ), R_e ≤ s → ∀ t : AN.AngleCircle,
        dist (R.embed (tree.mainCylinderMap U.map i (t, s))) (R.embed ((U.orbit i.succ).angleLoop t)) < R.eps / 2) := by
    have hneg_ex : ∀ i : Fin T.k, ∃ M : ℝ, ∀ s ≤ -M, ∀ t : AN.AngleCircle,
        dist (R.embed (tree.mainCylinderMap U.map i (t, s))) (R.embed ((U.orbit i.castSucc).angleLoop t)) < R.eps / 2 := by
      intro i
      have hev := eventually_dist_embed_of_tendstoLoopUniformly R (δ := R.eps / 2)
        ((hγU_cont i.castSucc).comp continuous_unitCircleToAngle_symm) (U.asymptotic_neg i) (by linarith only [R.eps_pos])
      rw [Filter.eventually_atBot] at hev
      obtain ⟨B, hB⟩ := hev
      exact ⟨-B, fun s hs => hB s (by linarith only [hs])⟩
    have hpos_ex : ∀ i : Fin T.k, ∃ M : ℝ, ∀ s, M ≤ s → ∀ t : AN.AngleCircle,
        dist (R.embed (tree.mainCylinderMap U.map i (t, s))) (R.embed ((U.orbit i.succ).angleLoop t)) < R.eps / 2 := by
      intro i
      have hev := eventually_dist_embed_of_tendstoLoopUniformly R (δ := R.eps / 2)
        ((hγU_cont i.succ).comp continuous_unitCircleToAngle_symm) (U.asymptotic_pos i) (by linarith only [R.eps_pos])
      rw [Filter.eventually_atTop] at hev
      exact hev
    choose Mn hMn using hneg_ex
    choose Mp hMp using hpos_ex
    let Re : ℝ := 1 + ∑ i : Fin T.k, (|Mn i| + |Mp i|)
    have hsum_nn : 0 ≤ ∑ i : Fin T.k, (|Mn i| + |Mp i|) :=
      Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    refine ⟨Re, by dsimp only [Re]; linarith only [hsum_nn], fun i s hs => ?_, fun i s hs => ?_⟩
    · have hle : |Mn i| + |Mp i| ≤ ∑ j : Fin T.k, (|Mn j| + |Mp j|) :=
        Finset.single_le_sum (f := fun j : Fin T.k => |Mn j| + |Mp j|)
          (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      have hMn_le : Mn i ≤ Re := by
        have h1 := le_abs_self (Mn i); have h2 := abs_nonneg (Mp i); dsimp only [Re]; linarith only [hle, h1, h2]
      exact hMn i s (by linarith only [hs, hMn_le])
    · have hle : |Mn i| + |Mp i| ≤ ∑ j : Fin T.k, (|Mn j| + |Mp j|) :=
        Finset.single_le_sum (f := fun j : Fin T.k => |Mn j| + |Mp j|)
          (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      have hMp_le : Mp i ≤ Re := by
        have h1 := le_abs_self (Mp i); have h2 := abs_nonneg (Mn i); dsimp only [Re]; linarith only [hle, h1, h2]
      exact hMp i s (by linarith only [hs, hMp_le])
  obtain ⟨R_e, hRe_pos, hRe_neg, hRe_pos'⟩ := hR_end
  let R₀ : ℝ := max R_bub R_e
  let R₁ : ℝ := R₀ + 1
  let R₂ : ℝ := R₀ + 2
  have hB_lim : BubbleNodesBounded tree R₀ :=
    ⟨lt_of_lt_of_le hRbub.1 (le_max_left _ _),
      fun nd s i h => lt_of_lt_of_le (hRbub.2 nd s i h) (le_max_left _ _)⟩
  have h01_lim : R₀ < R₁ := by dsimp only [R₁]; linarith
  have h12_lim : R₁ < R₂ := by dsimp only [R₁, R₂]; linarith
  have hdist_lim_neg : ∀ (i : Fin T.k) (t : AN.AngleCircle) (s : ℝ), s ≤ -R₀ →
      dist (R.embed (tree.mainCylinderMap U.map i (t, s))) (R.embed ((U.orbit i.castSucc).angleLoop t)) < R.eps :=
    fun i t s hs => lt_trans (hRe_neg i s (by have := le_max_right R_bub R_e; linarith only [hs, this]) t)
      (by linarith only [R.eps_pos])
  have hdist_lim_pos : ∀ (i : Fin T.k) (t : AN.AngleCircle) (s : ℝ), R₀ ≤ s →
      dist (R.embed (tree.mainCylinderMap U.map i (t, s))) (R.embed ((U.orbit i.succ).angleLoop t)) < R.eps :=
    fun i t s hs => lt_trans (hRe_pos' i s (le_trans (le_max_right R_bub R_e) hs) t)
      (by linarith only [R.eps_pos])
  have hdist_lim_orb : ∀ (j : Fin (T.k + 1)) (t : AN.FloerTime),
      dist (R.embed ((U.orbit j).loop t)) (R.embed ((U.orbit j).loop t)) < R.eps :=
    fun _ _ => by rw [dist_self]; exact R.eps_pos
  -- Build `tauLim : C(tree.Curve, ℝ)` and `uTildeLim : C(tree.Curve, X)`
  let tauLim : C(tree.Curve, ℝ) := tauCurve tree hB_lim h01_lim h12_lim
  let uTildeLim : C(tree.Curve, X) :=
    cappedCurveMap R tree U.map U.map_node
      (fun i => continuous_mainCylinderMap_uncapped U i)
      (fun i c hc hne => continuous_bubble_uncapped U i c hc hne)
      hγU_cont hγU_cont U.asymptotic_neg U.asymptotic_pos E_lim
      hB_lim h01_lim h12_lim hdist_lim_neg hdist_lim_pos hdist_lim_orb
  -- Setup DM chart at `x₀`
  let m_marks : ℕ := 2 + S.r
  have hStable : DM.stableRange 0 m_marks := by
    unfold DM.stableRange; dsimp only [m_marks]; have := S.r_pos; omega
  have hAtlas := hData.atlas S.r hStable
  have hHol := hData.holomorphic S.r hStable
  letI : MetricSpace (DM.PointedClasses 0 m_marks) := D.curves.points 0 m_marks
  letI : MetricSpace (DM.StableClasses 0 m_marks) := D.curves.curves 0 m_marks
  letI : MetricSpace (GraphSpace X n × DM.PointedClasses 0 m_marks) :=
    FloerAuxMarks.productMetric D.metric D.curves S.r
  haveI : CompactSpace (DM.PointedClasses 0 m_marks) := hAtlas.2.2.1
  let x₀ : DM.StableClasses 0 m_marks := DM.DMcoarsePoint (DM.markedRelation 0 m_marks) L.markedCurve
  let P : DM.CurvePatch 0 m_marks := A 0 m_marks hStable x₀
  have hRange_b₀ : x₀ ∈ Set.range P.base := (hAtlas.2.2.2.2.2.1 x₀).1
  have hPatchTop : DM.patchTopology D.curves P := (hAtlas.2.2.2.2.2.1 x₀).2
  obtain ⟨b₀, hb₀⟩ := hRange_b₀
  obtain ⟨e₀⟩ := (DM.markedIso_iff_nonemptyIso).mp (Quotient.exact hb₀)
  have hCF_D : GW.ContinuousFibres D.curves := hCF
  have hpt_cont : Continuous (pointCurve L) := continuous_pointCurve D.curves hCF_D L
  have hpt_inj : Function.Injective (pointCurve L) := injective_pointCurve L T.L_lim_rigid
  -- Continuity of product metric distance in the standard product topology
  have htop_prod : (FloerAuxMarks.productMetric D.metric D.curves S.r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (@instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 m_marks) inferInstance inferInstance) := by
    change @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 m_marks)
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance = _
    congr 1; exact D.compatible
  have hdist_prod_cont : Continuous (fun pq : (GraphSpace X n × DM.PointedClasses 0 m_marks) ×
      (GraphSpace X n × DM.PointedClasses 0 m_marks) => dist pq.1 pq.2) := by
    have h1 : @Continuous _ _
        (@instTopologicalSpaceProd _ _
          (FloerAuxMarks.productMetric D.metric D.curves S.r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (FloerAuxMarks.productMetric D.metric D.curves S.r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) _
        (fun pq : (GraphSpace X n × DM.PointedClasses 0 m_marks) ×
          (GraphSpace X n × DM.PointedClasses 0 m_marks) => dist pq.1 pq.2) := continuous_dist
    rwa [htop_prod] at h1
  have hWG_closed : IsClosed (U.wholeGraph D L) := by
    have h1 : @IsClosed _ (FloerAuxMarks.productMetric D.metric D.curves S.r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (U.wholeGraph D L) :=
      @isClosed_closure _ _ (FloerAuxMarks.productMetric D.metric D.curves S.r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    rwa [htop_prod] at h1
  have hWG_compact : IsCompact (U.wholeGraph D L) := hWG_closed.isCompact
  let K_out : Set tree.Curve := (⋃ l : Fin (T.k + 1), nearEndOpen tree R₂ l)ᶜ
  have hK_out_closed : IsClosed K_out :=
    (isOpen_iUnion fun l => isOpen_nearEndOpen hB_lim (by dsimp only [R₂]; linarith) l).isClosed_compl
  have hK_out_sub : K_out ⊆ (Set.range tree.markPoint)ᶜ := by
    intro c hc hmem
    rcases hmem with ⟨l, rfl⟩
    exact hc (Set.mem_iUnion.mpr ⟨l, markPoint_mem_nearEndOpen tree R₂ l⟩)
  -- Compactness bound 1: antipodal angles force punctures into `⋃ l, nearEndOpen tree R₂ l`
  have hEps1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ (y₁ y₂ : GraphSpace X n) (w₁ w₂ : GraphSpace X n × DM.PointedClasses 0 m_marks)
        (z : DM.PointedClasses 0 m_marks) (c : tree.Curve),
        y₁.2.1 = 0 → y₂.2.1 = (Real.pi : AN.AngleCircle) →
        w₁ ∈ U.wholeGraph D L → w₂ ∈ U.wholeGraph D L →
        dist (y₁, z) w₁ < ε₁ → dist (y₂, z) w₂ < ε₁ → dist z (pointCurve L c) < ε₁ →
        ∃ l : Fin (T.k + 1), c ∈ nearEndOpen tree R₂ l := by
    let Q := GraphSpace X n × GraphSpace X n × (GraphSpace X n × DM.PointedClasses 0 m_marks) ×
      (GraphSpace X n × DM.PointedClasses 0 m_marks) × DM.PointedClasses 0 m_marks × tree.Curve
    let Z : Set Q := {q | q.1.2.1 = 0 ∧ q.2.1.2.1 = (Real.pi : AN.AngleCircle) ∧
      q.2.2.1 ∈ U.wholeGraph D L ∧ q.2.2.2.1 ∈ U.wholeGraph D L ∧ q.2.2.2.2.2 ∈ K_out}
    have hZ_closed : IsClosed Z :=
      ((isClosed_eq ((continuous_fst.comp continuous_snd).comp continuous_fst) continuous_const).inter
      ((isClosed_eq ((continuous_fst.comp continuous_snd).comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      ((hWG_closed.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
      ((hWG_closed.preimage (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).inter
      (hK_out_closed.preimage (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))))
    have hZ_comp : IsCompact Z := hZ_closed.isCompact
    let F : Q → ℝ := fun q =>
      max (dist (q.1, q.2.2.2.2.1) q.2.2.1)
        (max (dist (q.2.1, q.2.2.2.2.1) q.2.2.2.1)
          (dist q.2.2.2.2.1 (pointCurve L q.2.2.2.2.2)))
    have hF_cont : Continuous F :=
      (hdist_prod_cont.comp ((continuous_fst.prod_mk (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))).prod_mk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).max
      ((hdist_prod_cont.comp (((continuous_fst.comp continuous_snd).prod_mk
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))).prod_mk
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))).max
      (continuous_dist.comp ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).prod_mk
        (hpt_cont.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))))
    have hF_pos : ∀ q ∈ Z, 0 < F q := by
      rintro ⟨y₁, y₂, w₁, w₂, z, c⟩ ⟨ht1, ht2, hw1, hw2, hcK⟩
      by_contra hle; push_neg at hle
      have h1 : (y₁, z) = w₁ := dist_le_zero.mp (le_trans (le_max_left _ _) hle)
      have h2 : (y₂, z) = w₂ := dist_le_zero.mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle)
      have h3 : z = pointCurve L c := dist_le_zero.mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle)
      rw [← h1] at hw1; rw [← h2] at hw2
      obtain ⟨c₁, hc1_eq, hc1_out, _⟩ := wholeGraph_uncapped_char R D hCF_D U L T.L_lim_rigid hw1
      obtain ⟨c₂, hc2_eq, hc2_out, _⟩ := wholeGraph_uncapped_char R D hCF_D U L T.L_lim_rigid hw2
      have heq1 : c₁ = c := hpt_inj (hc1_eq.symm.trans h3)
      have heq2 : c₂ = c := hpt_inj (hc2_eq.symm.trans h3)
      rw [heq1] at hc1_out; rw [heq2] at hc2_out
      have hnot := hK_out_sub hcK
      have h0eq : (0 : AN.AngleCircle) = tCurve tree c := ht1.symm.trans (hc1_out hnot).2
      have hpieq : (Real.pi : AN.AngleCircle) = tCurve tree c := ht2.symm.trans (hc2_out hnot).2
      exact zero_ne_pi_angle (h0eq.trans hpieq.symm)
    by_cases hne : Z.Nonempty
    · obtain ⟨q₀, hq₀Z, hq₀Min⟩ := hZ_comp.exists_isMinOn hne hF_cont.continuousOn
      refine ⟨F q₀, hF_pos q₀ hq₀Z, fun y₁ y₂ w₁ w₂ z c ht1 ht2 hw1 hw2 hd1 hd2 hd3 => ?_⟩
      by_contra hnot
      have hcK : c ∈ K_out := by intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩; exact hnot ⟨l, hl⟩
      have hlt : F (y₁, y₂, w₁, w₂, z, c) < F q₀ := max_lt hd1 (max_lt hd2 hd3)
      have hle : F q₀ ≤ F (y₁, y₂, w₁, w₂, z, c) := hq₀Min ⟨ht1, ht2, hw1, hw2, hcK⟩
      linarith only [hlt, hle]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun y₁ y₂ w₁ w₂ z c ht1 ht2 hw1 hw2 _ _ _ => ?_⟩
      by_contra hnot
      have hcK : c ∈ K_out := by intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩; exact hnot ⟨l, hl⟩
      have hmem : (y₁, y₂, w₁, w₂, z, c) ∈ Z := ⟨ht1, ht2, hw1, hw2, hcK⟩
      rw [hne] at hmem; exact hmem
  -- Compactness bound 2: endpoint matching
  have hEps2 : ∃ ε₂ : ℝ, 0 < ε₂ ∧
      (∀ c : tree.Curve, dist (pointCurve L c) (pointCurve L (tree.markPoint 0)) < 2 * ε₂ →
        c ∈ nearEndOpen tree R₂ 0) ∧
      (∀ c : tree.Curve, dist (pointCurve L c) (pointCurve L (tree.markPoint (Fin.last T.k))) < 2 * ε₂ →
        c ∈ nearEndOpen tree R₂ (Fin.last T.k)) := by
    have hpt_emb : Topology.IsClosedEmbedding (pointCurve L) :=
      hpt_cont.isClosedEmbedding hpt_inj
    have hU0_open : IsOpen (nearEndOpen tree R₂ 0) :=
      isOpen_nearEndOpen hB_lim (by dsimp only [R₂]; linarith) 0
    have hUk_open : IsOpen (nearEndOpen tree R₂ (Fin.last T.k)) :=
      isOpen_nearEndOpen hB_lim (by dsimp only [R₂]; linarith) (Fin.last T.k)
    have h0_nhds : pointCurve L ⁻¹' (pointCurve L '' nearEndOpen tree R₂ 0) = nearEndOpen tree R₂ 0 :=
      Set.preimage_image_eq _ hpt_inj
    obtain ⟨V0, hV0_open, hV0_eq⟩ := hpt_emb.isEmbedding.isOpen_iff.mp hU0_open
    obtain ⟨Vk, hVk_open, hVk_eq⟩ := hpt_emb.isEmbedding.isOpen_iff.mp hUk_open
    have h0_in : pointCurve L (tree.markPoint 0) ∈ V0 := by
      change tree.markPoint 0 ∈ pointCurve L ⁻¹' V0
      rw [hV0_eq]; exact markPoint_mem_nearEndOpen tree R₂ 0
    have hk_in : pointCurve L (tree.markPoint (Fin.last T.k)) ∈ Vk := by
      change tree.markPoint (Fin.last T.k) ∈ pointCurve L ⁻¹' Vk
      rw [hVk_eq]; exact markPoint_mem_nearEndOpen tree R₂ (Fin.last T.k)
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.isOpen_iff.mp hV0_open _ h0_in
    obtain ⟨δk, hδk_pos, hδk⟩ := Metric.isOpen_iff.mp hVk_open _ hk_in
    refine ⟨min δ0 δk / 2, by have := lt_min hδ0_pos hδk_pos; linarith only [this], fun c hc => ?_, fun c hc => ?_⟩
    · have hlt : dist (pointCurve L c) (pointCurve L (tree.markPoint 0)) < δ0 := by
        have := min_le_left δ0 δk; linarith only [hc, this]
      have hmem : pointCurve L c ∈ V0 := hδ0 (Metric.mem_ball.mpr hlt)
      change c ∈ pointCurve L ⁻¹' V0 at hmem; rwa [hV0_eq] at hmem
    · have hlt : dist (pointCurve L c) (pointCurve L (tree.markPoint (Fin.last T.k))) < δk := by
        have := min_le_right δ0 δk; linarith only [hc, this]
      have hmem : pointCurve L c ∈ Vk := hδk (Metric.mem_ball.mpr hlt)
      change c ∈ pointCurve L ⁻¹' Vk at hmem; rwa [hVk_eq] at hmem
  -- Compactness bound 3: `dist (R.embed x) (R.embed ((U.orbit l).angleLoop t)) < 3 * R.eps / 4` on `nearEnd tree R₀ l`
  have hEps3 : ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ (l : Fin (T.k + 1)) (y : GraphSpace X n) (w : GraphSpace X n × DM.PointedClasses 0 m_marks)
        (z : DM.PointedClasses 0 m_marks) (c : tree.Curve),
        w ∈ U.wholeGraph D L → c ∈ nearEnd tree R₀ l →
        dist (y, z) w < ε₃ → dist z (pointCurve L c) < ε₃ →
        dist (R.embed y.1) (R.embed ((U.orbit l).angleLoop y.2.1)) < 3 * R.eps / 4 := by
    have hfor : ∀ l : Fin (T.k + 1), ∃ εl : ℝ, 0 < εl ∧
        ∀ (y : GraphSpace X n) (w : GraphSpace X n × DM.PointedClasses 0 m_marks)
          (z : DM.PointedClasses 0 m_marks) (c : tree.Curve),
          w ∈ U.wholeGraph D L → c ∈ nearEnd tree R₀ l →
          dist (y, z) w < εl → dist z (pointCurve L c) < εl →
          dist (R.embed y.1) (R.embed ((U.orbit l).angleLoop y.2.1)) < 3 * R.eps / 4 := by
      intro l
      let Q := GraphSpace X n × (GraphSpace X n × DM.PointedClasses 0 m_marks) ×
        DM.PointedClasses 0 m_marks × tree.Curve
      let Z : Set Q := {q | q.2.1 ∈ U.wholeGraph D L ∧ q.2.2.2 ∈ nearEnd tree R₀ l ∧
        3 * R.eps / 4 ≤ dist (R.embed q.1.1) (R.embed ((U.orbit l).angleLoop q.1.2.1))}
      have hdist_l_cont : Continuous (fun q : Q =>
          dist (R.embed q.1.1) (R.embed ((U.orbit l).angleLoop q.1.2.1))) :=
        continuous_dist.comp ((R.continuous_embed.comp (continuous_fst.comp continuous_fst)).prod_mk
          (R.continuous_embed.comp (((hγU_cont l).comp continuous_unitCircleToAngle_symm).comp
            ((continuous_fst.comp continuous_snd).comp continuous_fst))))
      have hZ_closed : IsClosed Z :=
        (hWG_closed.preimage (continuous_fst.comp continuous_snd)).inter
        (((isClosed_nearEnd hB_lim le_rfl l).preimage
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).inter
        (isClosed_le continuous_const hdist_l_cont))
      let F : Q → ℝ := fun q => max (dist (q.1, q.2.2.1) q.2.1) (dist q.2.2.1 (pointCurve L q.2.2.2))
      have hF_cont : Continuous F :=
        (hdist_prod_cont.comp ((continuous_fst.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_snd))).prod_mk
          (continuous_fst.comp continuous_snd))).max
        (continuous_dist.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prod_mk
          (hpt_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      have hF_pos : ∀ q ∈ Z, 0 < F q := by
        rintro ⟨y, w, z, c⟩ ⟨hw, hcW, hdist_ge⟩
        by_contra hle; push_neg at hle
        have h1 : (y, z) = w := dist_le_zero.mp (le_trans (le_max_left _ _) hle)
        have h2 : z = pointCurve L c := dist_le_zero.mp (le_trans (le_max_right _ _) hle)
        rw [← h1] at hw
        obtain ⟨c', hc'_eq, hc'_out, hc'_mark⟩ := wholeGraph_uncapped_char R D hCF_D U L T.L_lim_rigid hw
        have heq : c' = c := hpt_inj (hc'_eq.symm.trans h2)
        subst heq
        rcases hcW with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
        · have hx := hc'_mark l rfl
          rw [hx, dist_self] at hdist_ge; linarith only [R.eps_pos, hdist_ge]
        · have hdom : x ∈ AN.cylinderDomain tree.main tree.negEnd tree.posEnd (tree.pieceOf (tree.main i)) (tree.main i) := by
            rw [tree.main_piece i, AN.cylinderDomain, if_pos rfl]; exact not_or.mpr ⟨hx0, hx1⟩
          have hnot : tree.curveMk (tree.main i, x) ∉ Set.range tree.markPoint :=
            (mem_cylinderDomain_iff_not_range tree (tree.main i, x)).mp hdom
          obtain ⟨hx, ht⟩ := hc'_out hnot
          have hu_eq : uCurve tree U.map (tree.curveMk (tree.main i, x)) = U.map i (tree.main i) x := by
            have := uCurve_curveMk tree U.map U.map_node (tree.main i, x) hdom
            rwa [tree.main_piece i] at this
          have ht_eq : tCurve tree (tree.curveMk (tree.main i, x)) = (tree.cylinder i (tree.main i) x).1 := by
            have := congrArg Prod.fst (cylCurve_curveMk tree (tree.main i, x) hdom)
            rwa [tree.main_piece i] at this
          have hmain_val : tree.mainCylinderMap U.map i (tree.cylinder i (tree.main i) x) = U.map i (tree.main i) x := by
            unfold AN.FloerCylinderTree.mainCylinderMap
            congr 1; exact congrArg Subtype.val ((tree.mainEquiv i).symm_apply_apply ⟨x, hx0, hx1⟩)
          rw [hx, hu_eq, ht, ht_eq, ← hmain_val] at hdist_ge
          rcases hcond with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
          · have hlt := hRe_neg i (tree.cylinder i (tree.main i) x).2
              (by have := le_max_right R_bub R_e; linarith only [hs, this])
              (tree.cylinder i (tree.main i) x).1
            rw [Prod.mk.eta] at hlt; linarith only [hlt, hdist_ge, R.eps_pos]
          · have hlt := hRe_pos' i (tree.cylinder i (tree.main i) x).2
              (le_trans (le_max_right R_bub R_e) hs)
              (tree.cylinder i (tree.main i) x).1
            rw [Prod.mk.eta] at hlt; linarith only [hlt, hdist_ge, R.eps_pos]
      by_cases hne : Z.Nonempty
      · obtain ⟨q₀, hq₀Z, hq₀Min⟩ := hZ_closed.isCompact.exists_isMinOn hne hF_cont.continuousOn
        refine ⟨F q₀, hF_pos q₀ hq₀Z, fun y w z c hw hcW hd1 hd2 => ?_⟩
        by_contra hnot; push_neg at hnot
        have hlt : F (y, w, z, c) < F q₀ := max_lt hd1 hd2
        have hle : F q₀ ≤ F (y, w, z, c) := hq₀Min ⟨hw, hcW, hnot⟩
        linarith only [hlt, hle]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, zero_lt_one, fun y w z c hw hcW _ _ => ?_⟩
        by_contra hnot; push_neg at hnot
        have hmem : (y, w, z, c) ∈ Z := ⟨hw, hcW, hnot⟩
        rw [hne] at hmem; exact hmem
    choose εl hεl_pos hεl using hfor
    let ε₃ : ℝ := Finset.univ.inf' Finset.univ_nonempty εl
    refine ⟨ε₃, (Finset.lt_inf'_iff _).mpr fun l _ => hεl_pos l, fun l y w z c hw hcW hd1 hd2 => ?_⟩
    have hle : ε₃ ≤ εl l := Finset.inf'_le εl (Finset.mem_univ l)
    exact hεl l y w z c hw hcW (lt_of_lt_of_le hd1 hle) (lt_of_lt_of_le hd2 hle)
  -- Compactness bound 4: pointwise `N_X`-closeness on `K_mid` and on each band `K_out ∩ nearEnd tree R₀ l`
  let K_mid : Set tree.Curve := (⋃ l : Fin (T.k + 1), nearEndOpen tree R₀ l)ᶜ
  have hK_mid_closed : IsClosed K_mid :=
    (isOpen_iUnion fun l => isOpen_nearEndOpen hB_lim le_rfl l).isClosed_compl
  have hK_mid_not_range : K_mid ⊆ (Set.range tree.markPoint)ᶜ := by
    intro c hc hmem; rcases hmem with ⟨l, rfl⟩
    exact hc (Set.mem_iUnion.mpr ⟨l, markPoint_mem_nearEndOpen tree R₀ l⟩)
  have hEps4_mid : ∃ ε₄m : ℝ, 0 < ε₄m ∧
      ∀ (y : GraphSpace X n) (w : GraphSpace X n × DM.PointedClasses 0 m_marks)
        (z : DM.PointedClasses 0 m_marks) (c : tree.Curve),
        w ∈ U.wholeGraph D L → c ∈ K_mid →
        dist (y, z) w < ε₄m → dist z (pointCurve L c) < ε₄m →
        (y.1, uTildeLim c) ∈ N_X := by
    let Q := GraphSpace X n × (GraphSpace X n × DM.PointedClasses 0 m_marks) ×
      DM.PointedClasses 0 m_marks × tree.Curve
    let Z : Set Q := {q | q.2.1 ∈ U.wholeGraph D L ∧ q.2.2.2 ∈ K_mid ∧
      (q.1.1, uTildeLim q.2.2.2) ∉ N_X}
    have hZ_closed : IsClosed Z :=
      (hWG_closed.preimage (continuous_fst.comp continuous_snd)).inter
      ((hK_mid_closed.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))).inter
      (hN_open.isClosed_compl.preimage ((continuous_fst.comp continuous_fst).prod_mk
        (uTildeLim.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    let F : Q → ℝ := fun q => max (dist (q.1, q.2.2.1) q.2.1) (dist q.2.2.1 (pointCurve L q.2.2.2))
    have hF_cont : Continuous F :=
      (hdist_prod_cont.comp ((continuous_fst.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_snd))).prod_mk
        (continuous_fst.comp continuous_snd))).max
      (continuous_dist.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prod_mk
        (hpt_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    have hF_pos : ∀ q ∈ Z, 0 < F q := by
      rintro ⟨y, w, z, c⟩ ⟨hw, hcMid, hnotN⟩
      by_contra hle; push_neg at hle
      have h1 : (y, z) = w := dist_le_zero.mp (le_trans (le_max_left _ _) hle)
      have h2 : z = pointCurve L c := dist_le_zero.mp (le_trans (le_max_right _ _) hle)
      rw [← h1] at hw
      obtain ⟨c', hc'_eq, hc'_out, _⟩ := wholeGraph_uncapped_char R D hCF_D U L T.L_lim_rigid hw
      have heq : c' = c := hpt_inj (hc'_eq.symm.trans h2)
      subst heq
      have hnot_open : ∀ l : Fin (T.k + 1), c' ∉ nearEndOpen tree R₀ l :=
        fun l hl => hcMid (Set.mem_iUnion.mpr ⟨l, hl⟩)
      have huT : uTildeLim c' = uCurve tree U.map c' :=
        cappedCurveMap_eq_uCurve R tree U.map U.map_node _ _ _ _ _ _ E_lim hB_lim h01_lim h12_lim
          hdist_lim_neg hdist_lim_pos hdist_lim_orb hnot_open
      have hx : y.1 = uCurve tree U.map c' := (hc'_out (hK_mid_not_range hcMid)).1
      exact hnotN (hN_diag (Set.mem_diagonal_iff.mpr (by rw [hx, huT])))
    by_cases hne : Z.Nonempty
    · obtain ⟨q₀, hq₀Z, hq₀Min⟩ := hZ_closed.isCompact.exists_isMinOn hne hF_cont.continuousOn
      refine ⟨F q₀, hF_pos q₀ hq₀Z, fun y w z c hw hcMid hd1 hd2 => ?_⟩
      by_contra hnotN
      have hlt : F (y, w, z, c) < F q₀ := max_lt hd1 hd2
      have hle : F q₀ ≤ F (y, w, z, c) := hq₀Min ⟨hw, hcMid, hnotN⟩
      linarith only [hlt, hle]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun y w z c hw hcMid _ _ => ?_⟩
      by_contra hnotN
      have hmem : (y, w, z, c) ∈ Z := ⟨hw, hcMid, hnotN⟩
      rw [hne] at hmem; exact hmem
  have hEps4_band : ∃ ε₄b : ℝ, 0 < ε₄b ∧
      ∀ (l : Fin (T.k + 1)) (y : GraphSpace X n) (w : GraphSpace X n × DM.PointedClasses 0 m_marks)
        (z : DM.PointedClasses 0 m_marks) (c : tree.Curve),
        w ∈ U.wholeGraph D L → c ∈ K_out → c ∈ nearEnd tree R₀ l →
        dist (R.embed y.1) (R.embed ((U.orbit l).angleLoop y.2.1)) ≤ 3 * R.eps / 4 →
        dist (y, z) w < ε₄b → dist z (pointCurve L c) < ε₄b →
        (capBlend R (E_lim l) y.1 y.2.1 (tauLim c), uTildeLim c) ∈ N_X := by
    have hfor : ∀ l : Fin (T.k + 1), ∃ εl : ℝ, 0 < εl ∧
        ∀ (y : GraphSpace X n) (w : GraphSpace X n × DM.PointedClasses 0 m_marks)
          (z : DM.PointedClasses 0 m_marks) (c : tree.Curve),
          w ∈ U.wholeGraph D L → c ∈ K_out → c ∈ nearEnd tree R₀ l →
          dist (R.embed y.1) (R.embed ((U.orbit l).angleLoop y.2.1)) ≤ 3 * R.eps / 4 →
          dist (y, z) w < εl → dist z (pointCurve L c) < εl →
          (capBlend R (E_lim l) y.1 y.2.1 (tauLim c), uTildeLim c) ∈ N_X := by
      intro l
      let Q := GraphSpace X n × (GraphSpace X n × DM.PointedClasses 0 m_marks) ×
        DM.PointedClasses 0 m_marks × tree.Curve
      let Dom : Set Q := {q | q.2.1 ∈ U.wholeGraph D L ∧ q.2.2.2 ∈ K_out ∧
        q.2.2.2 ∈ nearEnd tree R₀ l ∧
        dist (R.embed q.1.1) (R.embed ((U.orbit l).angleLoop q.1.2.1)) ≤ 3 * R.eps / 4}
      have hdist_l_cont : Continuous (fun q : Q =>
          dist (R.embed q.1.1) (R.embed ((U.orbit l).angleLoop q.1.2.1))) :=
        continuous_dist.comp ((R.continuous_embed.comp (continuous_fst.comp continuous_fst)).prod_mk
          (R.continuous_embed.comp (((hγU_cont l).comp continuous_unitCircleToAngle_symm).comp
            ((continuous_fst.comp continuous_snd).comp continuous_fst))))
      have hDom_closed : IsClosed Dom :=
        (hWG_closed.preimage (continuous_fst.comp continuous_snd)).inter
        ((hK_out_closed.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))).inter
        (((isClosed_nearEnd hB_lim le_rfl l).preimage
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).inter
        (isClosed_le hdist_l_cont continuous_const)))
      haveI : CompactSpace Dom := isCompact_iff_compactSpace.mp hDom_closed.isCompact
      have hgx_dom : Continuous (fun q : Dom => q.1.1.1) :=
        (continuous_fst.comp continuous_fst).comp continuous_subtype_val
      have hgt_dom : Continuous (fun q : Dom => q.1.1.2.1) :=
        ((continuous_fst.comp continuous_snd).comp continuous_fst).comp continuous_subtype_val
      have hgτ_dom : Continuous (fun q : Dom => tauLim q.1.2.2.2) :=
        (tauLim.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp
          continuous_subtype_val
      let K_cap : Set (X × AN.AngleCircle × ℝ) :=
        {p | dist (R.embed p.1) (R.embed ((U.orbit l).angleLoop p.2.1)) ≤ 3 * R.eps / 4}
      have hcb_K : Continuous (fun p : K_cap => capBlend R (E_lim l) p.1.1 p.1.2.1 p.1.2.2) := by
        apply continuous_capBlend R (hγU_cont l) (E_lim l)
          (continuous_fst.comp continuous_subtype_val)
          ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
          ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)
        intro p _ _
        have hp : dist (R.embed p.1.1) (R.embed ((U.orbit l).loop (AN.unitCircleToAngle.symm p.1.2.1))) ≤
            3 * R.eps / 4 := p.2
        have hlt : 3 * R.eps / 4 < R.eps := by linarith only [R.eps_pos]
        exact lt_of_le_of_lt hp hlt
      have hmap_K : Continuous (fun q : Dom =>
          (⟨(q.1.1.1, q.1.1.2.1, tauLim q.1.2.2.2), q.2.2.2.2⟩ : K_cap)) :=
        Continuous.subtype_mk (hgx_dom.prod_mk (hgt_dom.prod_mk hgτ_dom)) _
      have hcb_cont : Continuous (fun q : Dom =>
          capBlend R (E_lim l) q.1.1.1 q.1.1.2.1 (tauLim q.1.2.2.2)) :=
        hcb_K.comp hmap_K
      let Z : Set Dom := {q | (capBlend R (E_lim l) q.1.1.1 q.1.1.2.1 (tauLim q.1.2.2.2),
        uTildeLim q.1.2.2.2) ∉ N_X}
      have hZ_closed : IsClosed Z :=
        hN_open.isClosed_compl.preimage (hcb_cont.prod_mk
          ((uTildeLim.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).comp
            continuous_subtype_val))
      let F : Dom → ℝ := fun q =>
        max (dist (q.1.1, q.1.2.2.1) q.1.2.1) (dist q.1.2.2.1 (pointCurve L q.1.2.2.2))
      have hF_cont : Continuous F :=
        ((hdist_prod_cont.comp ((continuous_fst.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_snd))).prod_mk
          (continuous_fst.comp continuous_snd))).max
        (continuous_dist.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prod_mk
          (hpt_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).comp
        continuous_subtype_val
      have hF_pos : ∀ q ∈ Z, 0 < F q := by
        rintro ⟨⟨y, w, z, c⟩, ⟨hw, hcOut, hcEnd, _⟩⟩ hnotN
        by_contra hle; push_neg at hle
        have h1 : (y, z) = w := dist_le_zero.mp (le_trans (le_max_left _ _) hle)
        have h2 : z = pointCurve L c := dist_le_zero.mp (le_trans (le_max_right _ _) hle)
        rw [← h1] at hw
        obtain ⟨c', hc'_eq, hc'_out, _⟩ := wholeGraph_uncapped_char R D hCF_D U L T.L_lim_rigid hw
        have heq : c' = c := hpt_inj (hc'_eq.symm.trans h2)
        subst heq
        have hnot_r := hK_out_sub hcOut
        obtain ⟨hx, ht⟩ := hc'_out hnot_r
        have huT : uTildeLim c' = capBlend R (E_lim l) (uCurve tree U.map c') (tCurve tree c') (tauLim c') :=
          cappedCurveMap_eq_capBlend R tree U.map U.map_node _ _ _ _ _ _ E_lim hB_lim h01_lim h12_lim
            hdist_lim_neg hdist_lim_pos hdist_lim_orb hcEnd hnot_r
        change (capBlend R (E_lim l) y.1 y.2.1 (tauLim c'), uTildeLim c') ∉ N_X at hnotN
        exact hnotN (hN_diag (Set.mem_diagonal_iff.mpr (by rw [hx, ht, huT])))
      by_cases hne : Z.Nonempty
      · obtain ⟨q₀, hq₀Z, hq₀Min⟩ := hZ_closed.isCompact.exists_isMinOn hne hF_cont.continuousOn
        refine ⟨F q₀, hF_pos q₀ hq₀Z, fun y w z c hw hcOut hcEnd hdl hd1 hd2 => ?_⟩
        by_contra hnotN
        let q : Dom := ⟨(y, w, z, c), ⟨hw, hcOut, hcEnd, hdl⟩⟩
        have hlt : F q < F q₀ := max_lt hd1 hd2
        have hle : F q₀ ≤ F q := hq₀Min hnotN
        linarith only [hlt, hle]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, zero_lt_one, fun y w z c hw hcOut hcEnd hdl _ _ => ?_⟩
        by_contra hnotN
        have hmem : (⟨(y, w, z, c), ⟨hw, hcOut, hcEnd, hdl⟩⟩ : Dom) ∈ Z := hnotN
        rw [hne] at hmem; exact hmem
    choose εl hεl_pos hεl using hfor
    let ε₄b : ℝ := Finset.univ.inf' Finset.univ_nonempty εl
    refine ⟨ε₄b, (Finset.lt_inf'_iff _).mpr fun l _ => hεl_pos l,
      fun l y w z c hw hcOut hcEnd hdl hd1 hd2 => ?_⟩
    have hle : ε₄b ≤ εl l := Finset.inf'_le εl (Finset.mem_univ l)
    exact hεl l y w z c hw hcOut hcEnd hdl (lt_of_lt_of_le hd1 hle) (lt_of_lt_of_le hd2 hle)
  -- Combine all 4 compactness thresholds into a single `ε > 0`
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hEps1
  obtain ⟨ε₂, hε₂_pos, hε₂_0, hε₂_k⟩ := hEps2
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := hEps3
  obtain ⟨ε₄m, hε₄m_pos, hε₄m⟩ := hEps4_mid
  obtain ⟨ε₄b, hε₄b_pos, hε₄b⟩ := hEps4_band
  let ε : ℝ := min ε₁ (min ε₂ (min ε₃ (min ε₄m ε₄b)))
  have hε_pos : 0 < ε :=
    lt_min hε₁_pos (lt_min hε₂_pos (lt_min hε₃_pos (lt_min hε₄m_pos hε₄b_pos)))
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le3 : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le4m : ε ≤ ε₄m :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le4b : ε ≤ ε₄b :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Apply `ClassCollapse.Basic.proved` at `b₀` and shrink `V` so the two endpoint marks move by `< ε`
  let U_col : Set (P.T × P.T) := {pq | dist (P.total pq.1) (P.total pq.2) < ε}
  have hU_open : IsOpen U_col :=
    isOpen_Iio.preimage (continuous_dist.comp
      ((hPatchTop.2.2.1.comp continuous_fst).prod_mk (hPatchTop.2.2.1.comp continuous_snd)))
  have hU_diag : Set.diagonal P.T ⊆ U_col := by
    rintro ⟨p, q⟩ hpq
    change dist (P.total p) (P.total q) < ε
    rw [show p = q from hpq, dist_self]; exact hε_pos
  obtain ⟨V0, hV0_open, hb₀V0, hCollapse⟩ := ClassCollapse.Basic.proved P (hHol x₀) b₀ U_col hU_open hU_diag
  let idx0 : Fin m_marks := Fin.castAdd S.r (0 : Fin 2)
  let idx1 : Fin m_marks := Fin.castAdd S.r (1 : Fin 2)
  let V_m0 : Set P.B := {b | dist (P.total (P.F.mark idx0 b)) (P.total (P.F.mark idx0 b₀)) < ε}
  let V_m1 : Set P.B := {b | dist (P.total (P.F.mark idx1 b)) (P.total (P.F.mark idx1 b₀)) < ε}
  have hVm0_open : IsOpen V_m0 :=
    isOpen_Iio.preimage (continuous_dist.comp
      ((hPatchTop.2.2.1.comp (P.F.mark_continuous idx0)).prod_mk continuous_const))
  have hVm1_open : IsOpen V_m1 :=
    isOpen_Iio.preimage (continuous_dist.comp
      ((hPatchTop.2.2.1.comp (P.F.mark_continuous idx1)).prod_mk continuous_const))
  let V : Set P.B := V0 ∩ (V_m0 ∩ V_m1)
  have hV_open : IsOpen V := hV0_open.inter (hVm0_open.inter hVm1_open)
  have hb₀V : b₀ ∈ V := ⟨hb₀V0, by change dist _ _ < ε; rw [dist_self]; exact hε_pos,
    by change dist _ _ < ε; rw [dist_self]; exact hε_pos⟩
  have hBaseOpen : IsOpen (P.base '' V) := hPatchTop.2.1 V hV_open
  have hBaseMem : x₀ ∈ P.base '' V := ⟨b₀, hb₀V, hb₀⟩
  have hEvBase : ∀ᶠ m in atTop,
      DM.DMcoarsePoint (DM.markedRelation 0 m_marks) (S.L (T.ψ m)).markedCurve ∈ P.base '' V := by
    have hconv' : Tendsto (fun m => DM.DMcoarsePoint (DM.markedRelation 0 m_marks) (S.L (T.ψ m)).markedCurve)
        atTop (𝓝 x₀) := by
      have h1 := S.conv.comp T.ψmono.tendsto_atTop
      rwa [← T.base_eq] at h1
    exact hconv'.eventually (hBaseOpen.mem_nhds hBaseMem)
  have hEvGraph := T.graph_tendsto ε hε_pos
  obtain ⟨m, hmBase, hmGraph⟩ := (hEvBase.and hEvGraph).exists
  obtain ⟨b, ⟨hbV0, hbVm0, hbVm1⟩, hbase_b⟩ := hmBase
  obtain ⟨e_m⟩ := (DM.markedIso_iff_nonemptyIso).mp (Quotient.exact hbase_b.symm)
  obtain ⟨φ, hφU, hφFund⟩ := hCollapse b hbV0
  -- Unpack the `m`-th genuine capped stable trajectory
  let k_m : ℕ := (S.rep (T.ψ m)).1.1
  let a_m : FloerTrajectory σ γm γp k_m := (S.rep (T.ψ m)).1.2
  let tree_m := a_m.tree
  let L_m : FloerAuxMarks tree_m S.r := S.L (T.ψ m)
  haveI : CompactSpace tree_m.Curve := compactSpace_curve L_m.presentation
  haveI : T2Space tree_m.Curve := t2Space_curve L_m.presentation
  -- Build the continuous collapse map `φ_curve : C(tree_m.Curve, tree.Curve)`
  let emC : C(L_m.presentation.marked.curve.C, (P.obj b).val.curve.C) := ⟨e_m.hom, e_m.continuous_hom⟩
  let e0C : C((P.obj b₀).val.curve.C, L.presentation.marked.curve.C) := ⟨e₀.hom, e₀.continuous_hom⟩
  let curveLimC : C(L.presentation.marked.curve.C, tree.Curve) :=
    ⟨L.presentation.curve, L.presentation.curve.continuous⟩
  let curveMSymmC : C(tree_m.Curve, L_m.presentation.marked.curve.C) :=
    ⟨L_m.presentation.curve.symm, L_m.presentation.curve.symm.continuous⟩
  let curveMC : C(L_m.presentation.marked.curve.C, tree_m.Curve) :=
    ⟨L_m.presentation.curve, L_m.presentation.curve.continuous⟩
  let φ_curve : C(tree_m.Curve, tree.Curve) :=
    curveLimC.comp (e0C.comp (φ.comp (emC.comp curveMSymmC)))
  have hdist_φ : ∀ w : tree_m.Curve, dist (pointCurve L_m w) (pointCurve L (φ_curve w)) < ε := by
    intro w
    have h1 : pointCurve L_m w = P.total (P.realise b (e_m.hom (L_m.presentation.curve.symm w))).val := by
      unfold pointCurve
      rw [patch_total_realise, ← intoUniversal_iso e_m (L_m.presentation.curve.symm w)]
    have h2 : pointCurve L (φ_curve w) =
        P.total (P.realise b₀ (φ (e_m.hom (L_m.presentation.curve.symm w)))).val := by
      unfold pointCurve
      change GW.intoUniversal L.markedCurve
          (L.presentation.curve.symm (L.presentation.curve (e₀.hom (φ (e_m.hom (L_m.presentation.curve.symm w)))))) = _
      rw [Homeomorph.symm_apply_apply, patch_total_realise, ← intoUniversal_iso e₀]
    rw [h1, h2]
    exact hφU (e_m.hom (L_m.presentation.curve.symm w))
  -- Endpoint mark closeness: `pointCurve L_m (tree_m.markPoint 0)` is `< ε` from `pointCurve L (tree.markPoint 0)`
  have hdist_mark0 : dist (pointCurve L_m (tree_m.markPoint 0)) (pointCurve L (tree.markPoint 0)) < ε := by
    have h1 : pointCurve L_m (tree_m.markPoint 0) = P.total (P.F.mark idx0 b) := by
      unfold pointCurve
      rw [← floerAuxMarks_mark_zero L_m, Homeomorph.symm_apply_apply, intoUniversal_iso e_m,
        e_m.hom_mark, ← patch_total_realise, P.mark b idx0]
    have h2 : pointCurve L (tree.markPoint 0) = P.total (P.F.mark idx0 b₀) := by
      unfold pointCurve
      rw [← floerAuxMarks_mark_zero L, Homeomorph.symm_apply_apply, ← e₀.hom_mark idx0,
        ← intoUniversal_iso e₀, ← patch_total_realise, P.mark b₀ idx0]
    rw [h1, h2]; exact hbVm0
  have hdist_mark1 : dist (pointCurve L_m (tree_m.markPoint (Fin.last k_m)))
      (pointCurve L (tree.markPoint (Fin.last T.k))) < ε := by
    have h1 : pointCurve L_m (tree_m.markPoint (Fin.last k_m)) = P.total (P.F.mark idx1 b) := by
      unfold pointCurve
      rw [← floerAuxMarks_mark_one L_m, Homeomorph.symm_apply_apply, intoUniversal_iso e_m,
        e_m.hom_mark, ← patch_total_realise, P.mark b idx1]
    have h2 : pointCurve L (tree.markPoint (Fin.last T.k)) = P.total (P.F.mark idx1 b₀) := by
      unfold pointCurve
      rw [← floerAuxMarks_mark_one L, Homeomorph.symm_apply_apply, ← e₀.hom_mark idx1,
        ← intoUniversal_iso e₀, ← patch_total_realise, P.mark b₀ idx1]
    rw [h1, h2]; exact hbVm1
  -- Map each mark `j : Fin (k_m + 1)` of `tree_m` into `nearEndOpen tree R₂ (l_m j)`
  have hl_m_ex : ∀ j : Fin (k_m + 1), ∃ l : Fin (T.k + 1),
      φ_curve (tree_m.markPoint j) ∈ nearEndOpen tree R₂ l := by
    intro j
    have hmem0 := wholeGraph_mem_of_markPoint D hCF_D a_m.toData L_m j (0 : AN.AngleCircle)
    have hmemPi := wholeGraph_mem_of_markPoint D hCF_D a_m.toData L_m j (Real.pi : AN.AngleCircle)
    obtain ⟨w₁, hw₁, hd₁⟩ := hmGraph.1 _ hmem0
    obtain ⟨w₂, hw₂, hd₂⟩ := hmGraph.1 _ hmemPi
    exact hε₁ _ _ w₁ w₂ (pointCurve L_m (tree_m.markPoint j)) (φ_curve (tree_m.markPoint j))
      rfl rfl hw₁ hw₂ (lt_of_lt_of_le hd₁ hε_le1) (lt_of_lt_of_le hd₂ hε_le1)
      (lt_of_lt_of_le (hdist_φ (tree_m.markPoint j)) hε_le1)
  choose l_m hl_m using hl_m_ex
  have hl_m_zero : l_m 0 = 0 := by
    have htri : dist (pointCurve L (φ_curve (tree_m.markPoint 0))) (pointCurve L (tree.markPoint 0)) < 2 * ε₂ := by
      calc dist (pointCurve L (φ_curve (tree_m.markPoint 0))) (pointCurve L (tree.markPoint 0))
          ≤ dist (pointCurve L (φ_curve (tree_m.markPoint 0))) (pointCurve L_m (tree_m.markPoint 0)) +
            dist (pointCurve L_m (tree_m.markPoint 0)) (pointCurve L (tree.markPoint 0)) := dist_triangle _ _ _
        _ = dist (pointCurve L_m (tree_m.markPoint 0)) (pointCurve L (φ_curve (tree_m.markPoint 0))) +
            dist (pointCurve L_m (tree_m.markPoint 0)) (pointCurve L (tree.markPoint 0)) := by rw [dist_comm]
        _ < ε + ε := add_lt_add (hdist_φ _) hdist_mark0
        _ ≤ 2 * ε₂ := by linarith only [hε_le2]
    have hmem0 := hε₂_0 (φ_curve (tree_m.markPoint 0)) htri
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_nearEnd hB_lim (by dsimp only [R₂]; linarith) hne)
      (nearEndOpen_subset_nearEnd tree R₂ (l_m 0) (hl_m 0))
      (nearEndOpen_subset_nearEnd tree R₂ 0 hmem0)
  have hl_m_last : l_m (Fin.last k_m) = Fin.last T.k := by
    have htri : dist (pointCurve L (φ_curve (tree_m.markPoint (Fin.last k_m))))
        (pointCurve L (tree.markPoint (Fin.last T.k))) < 2 * ε₂ := by
      calc dist (pointCurve L (φ_curve (tree_m.markPoint (Fin.last k_m))))
            (pointCurve L (tree.markPoint (Fin.last T.k)))
          ≤ dist (pointCurve L (φ_curve (tree_m.markPoint (Fin.last k_m))))
              (pointCurve L_m (tree_m.markPoint (Fin.last k_m))) +
            dist (pointCurve L_m (tree_m.markPoint (Fin.last k_m)))
              (pointCurve L (tree.markPoint (Fin.last T.k))) := dist_triangle _ _ _
        _ = dist (pointCurve L_m (tree_m.markPoint (Fin.last k_m)))
              (pointCurve L (φ_curve (tree_m.markPoint (Fin.last k_m)))) +
            dist (pointCurve L_m (tree_m.markPoint (Fin.last k_m)))
              (pointCurve L (tree.markPoint (Fin.last T.k))) := by rw [dist_comm]
        _ < ε + ε := add_lt_add (hdist_φ _) hdist_mark1
        _ ≤ 2 * ε₂ := by linarith only [hε_le2]
    have hmemk := hε₂_k (φ_curve (tree_m.markPoint (Fin.last k_m))) htri
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_nearEnd hB_lim (by dsimp only [R₂]; linarith) hne)
      (nearEndOpen_subset_nearEnd tree R₂ (l_m (Fin.last k_m)) (hl_m (Fin.last k_m)))
      (nearEndOpen_subset_nearEnd tree R₂ (Fin.last T.k) hmemk)
  -- Helper: `nearEnd tree R₂ l ⊆ nearEndOpen tree R₀ l` and `nearEnd tree R₂ l ⊆ nearEnd tree R₀ l`
  have hnear2_sub_open0 : ∀ l : Fin (T.k + 1), nearEnd tree R₂ l ⊆ nearEndOpen tree R₀ l := by
    intro l c hc
    rcases hc with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
    · exact markPoint_mem_nearEndOpen tree R₀ l
    · refine Or.inr ⟨i, x, hx0, hx1, rfl, ?_⟩
      rcases hcond with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · exact Or.inl ⟨rfl, by dsimp only [R₂] at hs; linarith only [hs]⟩
      · exact Or.inr ⟨rfl, by dsimp only [R₂] at hs; linarith only [hs]⟩
  have hnear2_sub_0 : ∀ l : Fin (T.k + 1), nearEnd tree R₂ l ⊆ nearEnd tree R₀ l :=
    fun l c hc => nearEndOpen_subset_nearEnd tree R₀ l (hnear2_sub_open0 l hc)
  -- Distance bound `< 3 * R.eps / 4` at every non-mark point `w` with `φ_curve w ∈ nearEnd tree R₀ l`,
  -- AND at every mark `j` with `l_m j`
  have hdist_m_band : ∀ (w : tree_m.Curve) (l : Fin (T.k + 1)),
      w ∉ Set.range tree_m.markPoint → φ_curve w ∈ nearEnd tree R₀ l →
      dist (R.embed (uCurve tree_m a_m.building.map w))
        (R.embed ((U.orbit l).angleLoop (tCurve tree_m w))) < 3 * R.eps / 4 := by
    intro w l hnot hEnd
    obtain ⟨s_pt, hmem⟩ := wholeGraph_mem_of_not_range D a_m.toData L_m hnot
    obtain ⟨w_lim, hw_lim, hd⟩ := hmGraph.1 _ hmem
    exact hε₃ l (uCurve tree_m a_m.building.map w, tCurve tree_m w, s_pt) w_lim
      (pointCurve L_m w) (φ_curve w) hw_lim hEnd
      (lt_of_lt_of_le hd hε_le3) (lt_of_lt_of_le (hdist_φ w) hε_le3)
  have hdist_m_orb : ∀ (j : Fin (k_m + 1)) (t : AN.FloerTime),
      dist (R.embed ((a_m.building.orbit j).loop t)) (R.embed ((U.orbit (l_m j)).loop t)) < R.eps := by
    intro j t
    let t' : AN.AngleCircle := AN.unitCircleToAngle t
    have hmem := wholeGraph_mem_of_markPoint D hCF_D a_m.toData L_m j t'
    obtain ⟨w_lim, hw_lim, hd⟩ := hmGraph.1 _ hmem
    have hEnd : φ_curve (tree_m.markPoint j) ∈ nearEnd tree R₀ (l_m j) :=
      hnear2_sub_0 (l_m j) (nearEndOpen_subset_nearEnd tree R₂ (l_m j) (hl_m j))
    have hlt := hε₃ (l_m j)
      (((a_m.building.orbit j).loop (AN.unitCircleToAngle.symm t'), t',
        AN.FloerSimplex.vertex (a_m.line.vertex j))) w_lim
      (pointCurve L_m (tree_m.markPoint j)) (φ_curve (tree_m.markPoint j)) hw_lim hEnd
      (lt_of_lt_of_le hd hε_le3) (lt_of_lt_of_le (hdist_φ _) hε_le3)
    have ht_eq : AN.unitCircleToAngle.symm t' = t := AN.unitCircleToAngle.symm_apply_apply t
    change dist (R.embed ((a_m.building.orbit j).loop (AN.unitCircleToAngle.symm t')))
      (R.embed ((U.orbit (l_m j)).loop (AN.unitCircleToAngle.symm t'))) < 3 * R.eps / 4 at hlt
    rw [ht_eq] at hlt
    linarith only [hlt, R.eps_pos]
  -- Continuity of `uCurve` and `tCurve` on `(Set.range tree_m.markPoint)ᶜ`
  have hu_m_cont : ContinuousOn (uCurve tree_m a_m.building.map) (Set.range tree_m.markPoint)ᶜ :=
    continuousOn_uCurve tree_m L_m.presentation a_m.building.map a_m.building.map_node
      (fun i b hb => by letI := M.symp.manifold; exact (a_m.building.map_smooth i b hb).continuousOn)
  have ht_m_cont : ContinuousOn (tCurve tree_m) (Set.range tree_m.markPoint)ᶜ :=
    continuousOn_tCurve tree_m L_m.presentation
  -- Build `ũ_m : C(tree_m.Curve, X)` and prove `ũ_m` is `N_X`-close to `uTildeLim ∘ φ_curve`
  let uTildeMFun : tree_m.Curve → X := fun w =>
    if h2 : ∃ l : Fin (T.k + 1), φ_curve w ∈ nearEnd tree R₂ l then
      (E_lim h2.choose).val ⟨0, by simp⟩
    else if h0 : ∃ l : Fin (T.k + 1), φ_curve w ∈ nearEnd tree R₀ l then
      capBlend R (E_lim h0.choose) (uCurve tree_m a_m.building.map w)
        (tCurve tree_m w) (tauLim (φ_curve w))
    else
      uCurve tree_m a_m.building.map w
  have huTildeM_in : ∀ (l : Fin (T.k + 1)) (w : tree_m.Curve),
      φ_curve w ∈ nearEnd tree R₂ l → uTildeMFun w = (E_lim l).val ⟨0, by simp⟩ := by
    intro l w hw
    dsimp only [uTildeMFun]
    have hex : ∃ l', φ_curve w ∈ nearEnd tree R₂ l' := ⟨l, hw⟩
    rw [dif_pos hex]
    have heq : hex.choose = l := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_nearEnd hB_lim (by dsimp only [R₂]; linarith) hne)
        hex.choose_spec hw
    rw [heq]
  have huTildeM_band : ∀ (l : Fin (T.k + 1)) (w : tree_m.Curve),
      φ_curve w ∈ nearEnd tree R₀ l →
      uTildeMFun w = capBlend R (E_lim l) (uCurve tree_m a_m.building.map w)
        (tCurve tree_m w) (tauLim (φ_curve w)) := by
    intro l w hw
    dsimp only [uTildeMFun]
    by_cases h2 : ∃ l', φ_curve w ∈ nearEnd tree R₂ l'
    · rw [dif_pos h2]
      have heq : h2.choose = l := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_nearEnd hB_lim le_rfl hne)
          (hnear2_sub_0 h2.choose h2.choose_spec) hw
      rw [heq, tauCurve_eq_two_of_nearEnd hB_lim h01_lim h12_lim (heq ▸ h2.choose_spec),
        capBlend_of_ge_two _ _ _ _ le_rfl]
    · have hex : ∃ l', φ_curve w ∈ nearEnd tree R₀ l' := ⟨l, hw⟩
      rw [dif_neg h2, dif_pos hex]
      have heq : hex.choose = l := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_nearEnd hB_lim le_rfl hne) hex.choose_spec hw
      rw [heq]
  have huTildeM_mid : ∀ w : tree_m.Curve, φ_curve w ∈ K_mid →
      uTildeMFun w = uCurve tree_m a_m.building.map w := by
    intro w hw
    have hnot_open : ∀ l, φ_curve w ∉ nearEndOpen tree R₀ l := fun l hl => hw (Set.mem_iUnion.mpr ⟨l, hl⟩)
    dsimp only [uTildeMFun]
    have hnot2 : ¬ ∃ l, φ_curve w ∈ nearEnd tree R₂ l := by
      rintro ⟨l, hl⟩; exact hnot_open l (hnear2_sub_open0 l hl)
    rw [dif_neg hnot2]
    split_ifs with h0
    · rw [tauCurve_eq_zero_of_not_nearEnd hB_lim h01_lim h12_lim hnot_open,
        capBlend_of_le_zero _ _ _ _ le_rfl]
    · rfl
  have hpre_Kout_not_range : φ_curve ⁻¹' K_out ⊆ (Set.range tree_m.markPoint)ᶜ := by
    rintro w hw ⟨j, rfl⟩
    exact hw (Set.mem_iUnion.mpr ⟨l_m j, hl_m j⟩)
  have hpre_Kmid_not_range : φ_curve ⁻¹' K_mid ⊆ (Set.range tree_m.markPoint)ᶜ := by
    rintro w hw ⟨j, rfl⟩
    exact hw (Set.mem_iUnion.mpr ⟨l_m j, hnear2_sub_open0 (l_m j) (nearEndOpen_subset_nearEnd tree R₂ (l_m j) (hl_m j))⟩)
  have hcont_uTildeM : Continuous uTildeMFun := by
    let idx := Fin (T.k + 1) ⊕ Fin (T.k + 1) ⊕ Unit
    let F : idx → Set tree_m.Curve := fun i => match i with
      | Sum.inl l => φ_curve ⁻¹' nearEnd tree R₂ l
      | Sum.inr (Sum.inl l) => φ_curve ⁻¹' (K_out ∩ nearEnd tree R₀ l)
      | Sum.inr (Sum.inr ()) => φ_curve ⁻¹' K_mid
    have hF_cl : ∀ i, IsClosed (F i) := by
      rintro (l | l | ⟨⟩)
      · exact (isClosed_nearEnd hB_lim (by dsimp only [R₂]; linarith) l).preimage φ_curve.continuous
      · exact (hK_out_closed.inter (isClosed_nearEnd hB_lim le_rfl l)).preimage φ_curve.continuous
      · exact hK_mid_closed.preimage φ_curve.continuous
    have hF_cov : (⋃ i, F i) = Set.univ := by
      ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases h2 : ∃ l, φ_curve w ∈ nearEnd tree R₂ l
      · rcases h2 with ⟨l, hl⟩; exact ⟨Sum.inl l, hl⟩
      · have hOut : φ_curve w ∈ K_out := by
          intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩
          exact h2 ⟨l, nearEndOpen_subset_nearEnd tree R₂ l hl⟩
        by_cases h0 : ∃ l, φ_curve w ∈ nearEnd tree R₀ l
        · rcases h0 with ⟨l, hl⟩; exact ⟨Sum.inr (Sum.inl l), hOut, hl⟩
        · refine ⟨Sum.inr (Sum.inr ()), ?_⟩
          intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩
          exact h0 ⟨l, nearEndOpen_subset_nearEnd tree R₀ l hl⟩
    refine continuous_of_finset_closed_cover F hF_cl hF_cov ?_
    rintro (l | l | ⟨⟩)
    · exact continuousOn_const.congr fun w hw => huTildeM_in l w hw
    · rw [continuousOn_iff_continuous_restrict]
      have hsub_nr : ∀ w : F (Sum.inr (Sum.inl l)), w.1 ∉ Set.range tree_m.markPoint :=
        fun w => hpre_Kout_not_range w.2.1
      have hcb := continuous_capBlend R (hγU_cont l) (E_lim l)
        (hu_m_cont.comp_continuous continuous_subtype_val hsub_nr)
        (ht_m_cont.comp_continuous continuous_subtype_val hsub_nr)
        ((tauLim.continuous.comp φ_curve.continuous).comp continuous_subtype_val)
        (fun w _ _ => lt_trans (hdist_m_band w.1 l (hsub_nr w) w.2.2) (by linarith only [R.eps_pos]))
      exact hcb.congr fun w => (huTildeM_band l w.1 w.2.2).symm
    · exact (hu_m_cont.mono hpre_Kmid_not_range).congr fun w hw => huTildeM_mid w hw
  let uTildeM : C(tree_m.Curve, X) := ⟨uTildeMFun, hcont_uTildeM⟩
  have hClose_m : ∀ w : tree_m.Curve, (uTildeM w, (uTildeLim.comp φ_curve) w) ∈ N_X := by
    intro w
    change (uTildeMFun w, uTildeLim (φ_curve w)) ∈ N_X
    by_cases h2 : ∃ l, φ_curve w ∈ nearEnd tree R₂ l
    · rcases h2 with ⟨l, hl⟩
      rw [huTildeM_in l w hl,
        cappedCurveMap_eq_center R tree U.map U.map_node _ _ _ _ _ _ E_lim hB_lim h01_lim h12_lim
          hdist_lim_neg hdist_lim_pos hdist_lim_orb hl]
      exact hN_diag rfl
    · have hOut : φ_curve w ∈ K_out := by
        intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩
        exact h2 ⟨l, nearEndOpen_subset_nearEnd tree R₂ l hl⟩
      have hnot_r : w ∉ Set.range tree_m.markPoint := hpre_Kout_not_range hOut
      obtain ⟨s_pt, hmem⟩ := wholeGraph_mem_of_not_range D a_m.toData L_m hnot_r
      obtain ⟨w_lim, hw_lim, hd⟩ := hmGraph.1 _ hmem
      by_cases h0 : ∃ l, φ_curve w ∈ nearEnd tree R₀ l
      · rcases h0 with ⟨l, hl⟩
        rw [huTildeM_band l w hl]
        exact hε₄b l (uCurve tree_m a_m.building.map w, tCurve tree_m w, s_pt) w_lim
          (pointCurve L_m w) (φ_curve w) hw_lim hOut hl (hdist_m_band w l hnot_r hl).le
          (lt_of_lt_of_le hd hε_le4b) (lt_of_lt_of_le (hdist_φ w) hε_le4b)
      · have hMid : φ_curve w ∈ K_mid := by
          intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩
          exact h0 ⟨l, nearEndOpen_subset_nearEnd tree R₀ l hl⟩
        rw [huTildeM_mid w hMid]
        exact hε₄m (uCurve tree_m a_m.building.map w, tCurve tree_m w, s_pt) w_lim
          (pointCurve L_m w) (φ_curve w) hw_lim hMid
          (lt_of_lt_of_le hd hε_le4m) (lt_of_lt_of_le (hdist_φ w) hε_le4m)
  have hHom_close : ContinuousMap.Homotopic uTildeM (uTildeLim.comp φ_curve) :=
    hN_hom uTildeM (uTildeLim.comp φ_curve) hClose_m
  -- Choose `0 < S₀ < S₁ < S₂` on `tree_m` so `nearEnd tree_m S₀ j ⊆ φ_curve ⁻¹' (nearEndOpen tree R₂ (l_m j))`
  obtain ⟨S_bub, hSbub⟩ := exists_bubbleNodesBounded tree_m
  obtain ⟨S_e, hSe_pos, hSe_sub⟩ := exists_nearEnd_subset_open tree_m
    (fun j => φ_curve ⁻¹' nearEndOpen tree R₂ (l_m j))
    (fun j => (isOpen_nearEndOpen hB_lim (by dsimp only [R₂]; linarith) (l_m j)).preimage φ_curve.continuous)
    (fun j => hl_m j)
  let S₀ : ℝ := max S_bub S_e
  let S₁ : ℝ := S₀ + 1
  let S₂ : ℝ := S₀ + 2
  have hB_m : BubbleNodesBounded tree_m S₀ :=
    ⟨lt_of_lt_of_le hSbub.1 (le_max_left _ _),
      fun nd s i h => lt_of_lt_of_le (hSbub.2 nd s i h) (le_max_left _ _)⟩
  have h01_m : S₀ < S₁ := by dsimp only [S₁]; linarith
  have h12_m : S₁ < S₂ := by dsimp only [S₁, S₂]; linarith
  have hS0_sub : ∀ j : Fin (k_m + 1), nearEnd tree_m S₀ j ⊆ φ_curve ⁻¹' nearEndOpen tree R₂ (l_m j) := by
    intro j w hw
    apply hSe_sub j
    rcases hw with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨i, x, hx0, hx1, rfl, ?_⟩
      rcases hcond with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · exact Or.inl ⟨rfl, by have := le_max_right S_bub S_e; linarith only [hs, this]⟩
      · exact Or.inr ⟨rfl, le_trans (le_max_right S_bub S_e) hs⟩
  have hS2_sub_S0 : ∀ j : Fin (k_m + 1), nearEnd tree_m S₂ j ⊆ nearEnd tree_m S₀ j := by
    intro j w hw
    rcases hw with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨i, x, hx0, hx1, rfl, ?_⟩
      rcases hcond with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · exact Or.inl ⟨rfl, by dsimp only [S₂] at hs; linarith only [hs]⟩
      · exact Or.inr ⟨rfl, by dsimp only [S₂] at hs; linarith only [hs]⟩
  have hdist_m_neg : ∀ (i : Fin k_m) (t : AN.AngleCircle) (s : ℝ), s ≤ -S₀ →
      dist (R.embed (tree_m.mainCylinderMap a_m.building.map i (t, s)))
        (R.embed ((U.orbit (l_m i.castSucc)).angleLoop t)) < R.eps := by
    intro i t s hs
    let x := ((tree_m.mainEquiv i).symm (t, s)).1
    have hx := ((tree_m.mainEquiv i).symm (t, s)).2
    have hcyl : tree_m.cylinder i (tree_m.main i) x = (t, s) := (tree_m.mainEquiv i).apply_symm_apply (t, s)
    let w := tree_m.curveMk (tree_m.main i, x)
    have hdom : x ∈ AN.cylinderDomain tree_m.main tree_m.negEnd tree_m.posEnd
        (tree_m.pieceOf (tree_m.main i)) (tree_m.main i) := by
      rw [tree_m.main_piece i, AN.cylinderDomain, if_pos rfl]; exact not_or.mpr hx
    have hnot : w ∉ Set.range tree_m.markPoint := (mem_cylinderDomain_iff_not_range tree_m _).mp hdom
    have hw_in : w ∈ nearEnd tree_m S₀ i.castSucc :=
      Or.inr ⟨i, x, hx.1, hx.2, rfl, Or.inl ⟨rfl, by rw [hcyl]; exact hs⟩⟩
    have hφ_in : φ_curve w ∈ nearEnd tree R₀ (l_m i.castSucc) :=
      hnear2_sub_0 _ (nearEndOpen_subset_nearEnd tree R₂ _ (hS0_sub i.castSucc hw_in))
    have hlt := hdist_m_band w (l_m i.castSucc) hnot hφ_in
    have hu_eq : uCurve tree_m a_m.building.map w = tree_m.mainCylinderMap a_m.building.map i (t, s) := by
      have := uCurve_curveMk tree_m a_m.building.map a_m.building.map_node (tree_m.main i, x) hdom
      rw [tree_m.main_piece i] at this; exact this
    have ht_eq : tCurve tree_m w = t := by
      have := congrArg Prod.fst (cylCurve_curveMk tree_m (tree_m.main i, x) hdom)
      rw [tree_m.main_piece i, hcyl] at this; exact this
    rw [hu_eq, ht_eq] at hlt
    linarith only [hlt, R.eps_pos]
  have hdist_m_pos : ∀ (i : Fin k_m) (t : AN.AngleCircle) (s : ℝ), S₀ ≤ s →
      dist (R.embed (tree_m.mainCylinderMap a_m.building.map i (t, s)))
        (R.embed ((U.orbit (l_m i.succ)).angleLoop t)) < R.eps := by
    intro i t s hs
    let x := ((tree_m.mainEquiv i).symm (t, s)).1
    have hx := ((tree_m.mainEquiv i).symm (t, s)).2
    have hcyl : tree_m.cylinder i (tree_m.main i) x = (t, s) := (tree_m.mainEquiv i).apply_symm_apply (t, s)
    let w := tree_m.curveMk (tree_m.main i, x)
    have hdom : x ∈ AN.cylinderDomain tree_m.main tree_m.negEnd tree_m.posEnd
        (tree_m.pieceOf (tree_m.main i)) (tree_m.main i) := by
      rw [tree_m.main_piece i, AN.cylinderDomain, if_pos rfl]; exact not_or.mpr hx
    have hnot : w ∉ Set.range tree_m.markPoint := (mem_cylinderDomain_iff_not_range tree_m _).mp hdom
    have hw_in : w ∈ nearEnd tree_m S₀ i.succ :=
      Or.inr ⟨i, x, hx.1, hx.2, rfl, Or.inr ⟨rfl, by rw [hcyl]; exact hs⟩⟩
    have hφ_in : φ_curve w ∈ nearEnd tree R₀ (l_m i.succ) :=
      hnear2_sub_0 _ (nearEndOpen_subset_nearEnd tree R₂ _ (hS0_sub i.succ hw_in))
    have hlt := hdist_m_band w (l_m i.succ) hnot hφ_in
    have hu_eq : uCurve tree_m a_m.building.map w = tree_m.mainCylinderMap a_m.building.map i (t, s) := by
      have := uCurve_curveMk tree_m a_m.building.map a_m.building.map_node (tree_m.main i, x) hdom
      rw [tree_m.main_piece i] at this; exact this
    have ht_eq : tCurve tree_m w = t := by
      have := congrArg Prod.fst (cylCurve_curveMk tree_m (tree_m.main i, x) hdom)
      rw [tree_m.main_piece i, hcyl] at this; exact this
    rw [hu_eq, ht_eq] at hlt
    linarith only [hlt, R.eps_pos]
  -- Build `tau_m` and `v_m := cappedCurveMap ...` on `tree_m`
  let tau_m : C(tree_m.Curve, ℝ) := tauCurve tree_m hB_m h01_m h12_m
  let v_m : C(tree_m.Curve, X) :=
    cappedCurveMap R tree_m a_m.building.map a_m.building.map_node
      (fun i => continuous_mainCylinderMap_capped a_m.building i)
      (fun i c hc hne => continuous_bubble_capped a_m.building i c hc hne)
      (fun j => continuous_cappedOrbit_loop (a_m.building.orbit j))
      (fun j => hγU_cont (l_m j))
      a_m.building.asymptotic_neg a_m.building.asymptotic_pos
      (fun j => E_lim (l_m j)) hB_m h01_m h12_m hdist_m_neg hdist_m_pos hdist_m_orb
  -- Build explicit homotopy `H_m : v_m ≃ uTildeM` by linearly interpolating `tau_m w` and `tauLim (φ_curve w)`
  let HmFun : unitInterval × tree_m.Curve → X := fun p =>
    if hS : ∃ j : Fin (k_m + 1), p.2 ∈ nearEnd tree_m S₂ j then
      (E_lim (l_m hS.choose)).val ⟨0, by simp⟩
    else if hR : ∃ l : Fin (T.k + 1), φ_curve p.2 ∈ nearEnd tree R₀ l then
      capBlend R (E_lim hR.choose) (uCurve tree_m a_m.building.map p.2) (tCurve tree_m p.2)
        ((1 - (p.1 : ℝ)) * tau_m p.2 + (p.1 : ℝ) * tauLim (φ_curve p.2))
    else
      uCurve tree_m a_m.building.map p.2
  have hHm_in : ∀ (j : Fin (k_m + 1)) (p : unitInterval × tree_m.Curve),
      p.2 ∈ nearEnd tree_m S₂ j → HmFun p = (E_lim (l_m j)).val ⟨0, by simp⟩ := by
    intro j p hp
    dsimp only [HmFun]
    have hex : ∃ j', p.2 ∈ nearEnd tree_m S₂ j' := ⟨j, hp⟩
    rw [dif_pos hex]
    have heq : hex.choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_nearEnd hB_m (by dsimp only [S₂]; linarith) hne)
        hex.choose_spec hp
    rw [heq]
  have hHm_band : ∀ (l : Fin (T.k + 1)) (p : unitInterval × tree_m.Curve),
      φ_curve p.2 ∈ nearEnd tree R₀ l →
      HmFun p = capBlend R (E_lim l) (uCurve tree_m a_m.building.map p.2) (tCurve tree_m p.2)
        ((1 - (p.1 : ℝ)) * tau_m p.2 + (p.1 : ℝ) * tauLim (φ_curve p.2)) := by
    intro l p hp
    dsimp only [HmFun]
    by_cases hS : ∃ j, p.2 ∈ nearEnd tree_m S₂ j
    · rw [dif_pos hS]
      have hφ_in2 : φ_curve p.2 ∈ nearEnd tree R₂ (l_m hS.choose) :=
        nearEndOpen_subset_nearEnd tree R₂ _ (hS0_sub hS.choose (hS2_sub_S0 hS.choose hS.choose_spec))
      have hl_eq : l_m hS.choose = l := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_nearEnd hB_lim le_rfl hne)
          (hnear2_sub_0 _ hφ_in2) hp
      have ht1 : tau_m p.2 = 2 := tauCurve_eq_two_of_nearEnd hB_m h01_m h12_m hS.choose_spec
      have ht2 : tauLim (φ_curve p.2) = 2 := tauCurve_eq_two_of_nearEnd hB_lim h01_lim h12_lim hφ_in2
      rw [hl_eq, ht1, ht2, capBlend_of_ge_two _ _ _ _ (by ring_nf; linarith)]
    · have hex : ∃ l', φ_curve p.2 ∈ nearEnd tree R₀ l' := ⟨l, hp⟩
      rw [dif_neg hS, dif_pos hex]
      have heq : hex.choose = l := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_nearEnd hB_lim le_rfl hne) hex.choose_spec hp
      rw [heq]
  have hHm_mid : ∀ p : unitInterval × tree_m.Curve, φ_curve p.2 ∈ K_mid →
      HmFun p = uCurve tree_m a_m.building.map p.2 := by
    intro p hp
    have hnot_open : ∀ l, φ_curve p.2 ∉ nearEndOpen tree R₀ l := fun l hl => hp (Set.mem_iUnion.mpr ⟨l, hl⟩)
    have hnot_S0 : ∀ j, p.2 ∉ nearEnd tree_m S₀ j := fun j hj =>
      hnot_open (l_m j) (hnear2_sub_open0 (l_m j) (nearEndOpen_subset_nearEnd tree R₂ _ (hS0_sub j hj)))
    have hnotS : ¬ ∃ j, p.2 ∈ nearEnd tree_m S₂ j := fun ⟨j, hj⟩ => hnot_S0 j (hS2_sub_S0 j hj)
    dsimp only [HmFun]
    rw [dif_neg hnotS]
    split_ifs with hR
    · have ht1 : tau_m p.2 = 0 := tauCurve_eq_zero_of_not_nearEnd hB_m h01_m h12_m
        (fun j hj => hnot_S0 j (nearEndOpen_subset_nearEnd tree_m S₀ j hj))
      have ht2 : tauLim (φ_curve p.2) = 0 := tauCurve_eq_zero_of_not_nearEnd hB_lim h01_lim h12_lim hnot_open
      rw [ht1, ht2, mul_zero, mul_zero, add_zero, capBlend_of_le_zero _ _ _ _ le_rfl]
    · rfl
  let Km_out : Set tree_m.Curve := (⋃ j : Fin (k_m + 1), nearEndOpen tree_m S₂ j)ᶜ
  have hKm_out_closed : IsClosed Km_out :=
    (isOpen_iUnion fun j => isOpen_nearEndOpen hB_m (by dsimp only [S₂]; linarith) j).isClosed_compl
  have hKm_out_not_range : Km_out ⊆ (Set.range tree_m.markPoint)ᶜ := by
    rintro w hw ⟨j, rfl⟩; exact hw (Set.mem_iUnion.mpr ⟨j, markPoint_mem_nearEndOpen tree_m S₂ j⟩)
  have hcont_Hm : Continuous HmFun := by
    let idx := Fin (k_m + 1) ⊕ Fin (T.k + 1) ⊕ Unit
    let F : idx → Set (unitInterval × tree_m.Curve) := fun i => match i with
      | Sum.inl j => Set.univ ×ˢ nearEnd tree_m S₂ j
      | Sum.inr (Sum.inl l) => Set.univ ×ˢ (Km_out ∩ φ_curve ⁻¹' nearEnd tree R₀ l)
      | Sum.inr (Sum.inr ()) => Set.univ ×ˢ (φ_curve ⁻¹' K_mid)
    have hF_cl : ∀ i, IsClosed (F i) := by
      rintro (j | l | ⟨⟩)
      · exact isClosed_univ.prod (isClosed_nearEnd hB_m (by dsimp only [S₂]; linarith) j)
      · exact isClosed_univ.prod (hKm_out_closed.inter ((isClosed_nearEnd hB_lim le_rfl l).preimage φ_curve.continuous))
      · exact isClosed_univ.prod (hK_mid_closed.preimage φ_curve.continuous)
    have hF_cov : (⋃ i, F i) = Set.univ := by
      ext ⟨s, w⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hS : ∃ j, w ∈ nearEnd tree_m S₂ j
      · rcases hS with ⟨j, hj⟩; exact ⟨Sum.inl j, Set.mem_univ s, hj⟩
      · have hKm : w ∈ Km_out := by
          intro h; rcases Set.mem_iUnion.mp h with ⟨j, hj⟩
          exact hS ⟨j, nearEndOpen_subset_nearEnd tree_m S₂ j hj⟩
        by_cases hR : ∃ l, φ_curve w ∈ nearEnd tree R₀ l
        · rcases hR with ⟨l, hl⟩; exact ⟨Sum.inr (Sum.inl l), Set.mem_univ s, hKm, hl⟩
        · refine ⟨Sum.inr (Sum.inr ()), Set.mem_univ s, ?_⟩
          intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩
          exact hR ⟨l, nearEndOpen_subset_nearEnd tree R₀ l hl⟩
    refine continuous_of_finset_closed_cover F hF_cl hF_cov ?_
    rintro (j | l | ⟨⟩)
    · exact continuousOn_const.congr fun p hp => hHm_in j p hp.2
    · rw [continuousOn_iff_continuous_restrict]
      have hsub_nr : ∀ p : F (Sum.inr (Sum.inl l)), p.1.2 ∉ Set.range tree_m.markPoint :=
        fun p => hKm_out_not_range p.2.2.1
      have htau_comb : Continuous (fun p : F (Sum.inr (Sum.inl l)) =>
          (1 - (p.1.1 : ℝ)) * tau_m p.1.2 + (p.1.1 : ℝ) * tauLim (φ_curve p.1.2)) :=
        ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).mul
          (tau_m.continuous.comp (continuous_snd.comp continuous_subtype_val))).add
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
          ((tauLim.continuous.comp φ_curve.continuous).comp (continuous_snd.comp continuous_subtype_val)))
      have hcb := continuous_capBlend R (hγU_cont l) (E_lim l)
        (hu_m_cont.comp_continuous (continuous_snd.comp continuous_subtype_val) hsub_nr)
        (ht_m_cont.comp_continuous (continuous_snd.comp continuous_subtype_val) hsub_nr)
        htau_comb
        (fun p _ _ => lt_trans (hdist_m_band p.1.2 l (hsub_nr p) p.2.2.2) (by linarith only [R.eps_pos]))
      exact hcb.congr fun p => (hHm_band l p.1 p.2.2.2).symm
    · exact (hu_m_cont.comp continuousOn_snd fun p hp => hpre_Kmid_not_range hp.2).congr
        fun p hp => hHm_mid p hp.2
  have hHom_cut : ContinuousMap.Homotopic v_m uTildeM := by
    refine ⟨{
      toFun := HmFun
      continuous_toFun := hcont_Hm
      map_zero_left := fun w => by
        change HmFun (0, w) = v_m w
        by_cases hS2 : ∃ j, w ∈ nearEnd tree_m S₂ j
        · rcases hS2 with ⟨j, hj⟩
          rw [hHm_in j (0, w) hj]
          exact (cappedCurveMap_eq_center R tree_m a_m.building.map a_m.building.map_node _ _ _ _ _ _
            (fun j => E_lim (l_m j)) hB_m h01_m h12_m hdist_m_neg hdist_m_pos hdist_m_orb hj).symm
        · have hnot_r : w ∉ Set.range tree_m.markPoint := by
            rintro ⟨j, rfl⟩; exact hS2 ⟨j, Or.inl rfl⟩
          by_cases hS0 : ∃ j, w ∈ nearEnd tree_m S₀ j
          · rcases hS0 with ⟨j, hj⟩
            have hφ0 : φ_curve w ∈ nearEnd tree R₀ (l_m j) :=
              hnear2_sub_0 _ (nearEndOpen_subset_nearEnd tree R₂ _ (hS0_sub j hj))
            rw [hHm_band (l_m j) (0, w) hφ0]
            simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
            exact (cappedCurveMap_eq_capBlend R tree_m a_m.building.map a_m.building.map_node _ _ _ _ _ _
              (fun j => E_lim (l_m j)) hB_m h01_m h12_m hdist_m_neg hdist_m_pos hdist_m_orb hj hnot_r).symm
          · have hnot_open_m : ∀ j, w ∉ nearEndOpen tree_m S₀ j :=
              fun j hj => hS0 ⟨j, nearEndOpen_subset_nearEnd tree_m S₀ j hj⟩
            have hvm_eq : v_m w = uCurve tree_m a_m.building.map w :=
              cappedCurveMap_eq_uCurve R tree_m a_m.building.map a_m.building.map_node _ _ _ _ _ _
                (fun j => E_lim (l_m j)) hB_m h01_m h12_m hdist_m_neg hdist_m_pos hdist_m_orb hnot_open_m
            rw [hvm_eq]
            by_cases hR : ∃ l, φ_curve w ∈ nearEnd tree R₀ l
            · rcases hR with ⟨l, hl⟩
              rw [hHm_band l (0, w) hl]
              simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
              rw [tauCurve_eq_zero_of_not_nearEnd hB_m h01_m h12_m hnot_open_m,
                capBlend_of_le_zero _ _ _ _ le_rfl]
            · have hMid : φ_curve w ∈ K_mid := by
                intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩
                exact hR ⟨l, nearEndOpen_subset_nearEnd tree R₀ l hl⟩
              exact hHm_mid (0, w) hMid
      map_one_left := fun w => by
        change HmFun (1, w) = uTildeM w
        by_cases hS2 : ∃ j, w ∈ nearEnd tree_m S₂ j
        · rcases hS2 with ⟨j, hj⟩
          rw [hHm_in j (1, w) hj]
          exact (huTildeM_in (l_m j) w (nearEndOpen_subset_nearEnd tree R₂ _
            (hS0_sub j (hS2_sub_S0 j hj)))).symm
        · by_cases hR : ∃ l, φ_curve w ∈ nearEnd tree R₀ l
          · rcases hR with ⟨l, hl⟩
            rw [hHm_band l (1, w) hl]
            simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
            exact (huTildeM_band l w hl).symm
          · have hMid : φ_curve w ∈ K_mid := by
              intro h; rcases Set.mem_iUnion.mp h with ⟨l, hl⟩
              exact hR ⟨l, nearEndOpen_subset_nearEnd tree R₀ l hl⟩
            exact (hHm_mid (1, w) hMid).trans (huTildeM_mid w hMid).symm }⟩
  have hHom_vm : ContinuousMap.Homotopic v_m (uTildeLim.comp φ_curve) := hHom_cut.trans hHom_close
  -- Step A: Show `v_m` kills the fundamental class `c_Nm` of `L_m.presentation.marked.curve.surface`
  obtain ⟨c_Nm, hc_Nm⟩ := (ClassCollapseSurface.Basic.proved L_m.presentation.marked.curve.surface).1
  let νm : C(L_m.presentation.marked.curve.surface.carrier, L_m.presentation.marked.curve.C) :=
    ⟨L_m.presentation.marked.curve.ν, L_m.presentation.marked.curve.isQuotientMap.continuous⟩
  let νT_m : C(L_m.presentation.marked.curve.surface.carrier, tree_m.Curve) :=
    curveMC.comp νm
  have hvm_zero : homologyMap (v_m.comp νT_m) 2 c_Nm = 0 := by
    have hiff_m := cappedCurveMap_homology_zero_iff Tc R tree_m L_m.presentation a_m.building.map a_m.building.map_node
      (fun i => continuous_mainCylinderMap_capped a_m.building i)
      (fun i c hc hne => continuous_bubble_capped a_m.building i c hc hne)
      (fun j => continuous_cappedOrbit_loop (a_m.building.orbit j)) (fun j => hγU_cont (l_m j))
      a_m.building.asymptotic_neg a_m.building.asymptotic_pos
      (fun j => E_lim (l_m j)) hB_m h01_m h12_m hdist_m_neg hdist_m_pos hdist_m_orb c_Nm hc_Nm
    dsimp only at hiff_m
    refine hiff_m.mpr ?_
    -- Show `(I_m 0).chain - (I_m (last k_m)).chain + ∑ pieceChain ∈ boundaries` using `a_m.building.homology`!
    let Dm_cap : ∀ j : Fin (k_m + 1), AN.FloerCap (a_m.building.orbit j).loop :=
      fun j => Quotient.out (a_m.building.orbit j).cap
    have hDm_cap : ∀ j : Fin (k_m + 1), (Dm_cap j).toClass = (a_m.building.orbit j).cap :=
      fun j => Quotient.out_eq (a_m.building.orbit j).cap
    have htele_am : (Dm_cap (Fin.last k_m)).chain - (Dm_cap 0).chain -
        ∑ i : Fin k_m, tree_m.pieceChain a_m.building.map
          (a_m.building.orbit i.castSucc).angleLoop (a_m.building.orbit i.succ).angleLoop i ∈
        AN.FloerCap.boundaries X := by
      have hsum_mem : (∑ i : Fin k_m, ((Dm_cap i.succ).chain - (Dm_cap i.castSucc).chain -
          tree_m.pieceChain a_m.building.map
            (a_m.building.orbit i.castSucc).angleLoop (a_m.building.orbit i.succ).angleLoop i)) ∈
          AN.FloerCap.boundaries X :=
        AddSubgroup.sum_mem _ fun i _ =>
          a_m.building.homology i (Dm_cap i.castSucc) (Dm_cap i.succ) (hDm_cap i.castSucc) (hDm_cap i.succ)
      have htele : (∑ i : Fin k_m, ((Dm_cap i.succ).chain - (Dm_cap i.castSucc).chain)) =
          (Dm_cap (Fin.last k_m)).chain - (Dm_cap 0).chain :=
        InductiveCaps.fin_sum_sub fun j : Fin (k_m + 1) => (Dm_cap j).chain
      rwa [Finset.sum_sub_distrib, htele] at hsum_mem
    -- Compare `(I_m 0)` with `D₀` and `Dm_cap 0`
    have horb0_eq := orbit_cast_eq a_m.line.first (a_m.building.orbit 0)
    have hloop0_eq : (a_m.building.orbit 0).loop = γm.loop := by
      rw [← horb0_eq, a_m.building.orbit_first]
    have hcap0_bdry : (Dm_cap 0).chain - D₀.chain ∈ AN.FloerCap.boundaries X :=
      orbit_cap_chain_sub_mem a_m.line.first (a_m.building.orbit 0) γm a_m.building.orbit_first
        (Dm_cap 0) (hDm_cap 0) D₀ hD₀
    have horbk_eq := orbit_cast_eq a_m.line.last (a_m.building.orbit (Fin.last k_m))
    have hloopk_eq : (a_m.building.orbit (Fin.last k_m)).loop = γp.loop := by
      rw [← horbk_eq, a_m.building.orbit_last]
    have hcapk_bdry : (Dm_cap (Fin.last k_m)).chain - D_p.chain ∈ AN.FloerCap.boundaries X :=
      orbit_cap_chain_sub_mem a_m.line.last (a_m.building.orbit (Fin.last k_m)) γp a_m.building.orbit_last
        (Dm_cap (Fin.last k_m)) (hDm_cap (Fin.last k_m)) D_p hD_p
    have hcast_chain_m : ∀ {γ₁ γ₂ : AN.FloerTime → X} (h : γ₁ = γ₂) (c : Cap (fun z => γ₁ (turn.symm z))),
        (triangleCap Tc (h ▸ c : Cap (fun z => γ₂ (turn.symm z)))).chain = (triangleCap Tc c).chain := by
      intro γ₁ γ₂ h c; subst h; rfl
    -- Compare `I_m 0` with `E_lim 0 = E_start` (same loop!) via `interpCap_self_homology` + `triangleCap_toCap_chain`
    have hIm0_bdry : (triangleCap Tc (interpCap R
        (continuous_cappedOrbit_loop (a_m.building.orbit 0)) (hγU_cont (l_m 0))
        (hdist_m_orb 0) (E_lim (l_m 0)))).chain - D₀.chain ∈ AN.FloerCap.boundaries X := by
      have h0_eq : (U.orbit (l_m 0)).loop = (a_m.building.orbit 0).loop := by
        rw [hl_m_zero, U.orbit_first_loop, hloop0_eq]
      have h1 : (triangleCap Tc (interpCap R
          (continuous_cappedOrbit_loop (a_m.building.orbit 0)) (hγU_cont (l_m 0))
          (hdist_m_orb 0) (E_lim (l_m 0)))).chain - (triangleCap Tc (E_lim (l_m 0))).chain ∈
          AN.FloerCap.boundaries X :=
        interpCap_eq_loop_chain_sub_mem Tc R _ _ _ (E_lim (l_m 0)) h0_eq.symm
      have h2 : (triangleCap Tc (E_lim (l_m 0))).chain - D₀.chain ∈ AN.FloerCap.boundaries X := by
        have hEq_chain : (triangleCap Tc (E_lim (l_m 0))).chain = (triangleCap Tc (toCap Tc D₀)).chain :=
          (cap_fin_eq_chain Tc E_lim hl_m_zero).trans
            (by rw [hE_lim_zero]; exact hcast_chain_m U.orbit_first_loop.symm (toCap Tc D₀))
        rw [hEq_chain, triangleCap_toCap_chain Tc D₀, sub_self]
        exact AddSubgroup.zero_mem _
      simpa only [sub_add_sub_cancel] using AddSubgroup.add_mem _ h1 h2
    have hImk_bdry : (triangleCap Tc (interpCap R
        (continuous_cappedOrbit_loop (a_m.building.orbit (Fin.last k_m))) (hγU_cont (l_m (Fin.last k_m)))
        (hdist_m_orb (Fin.last k_m)) (E_lim (l_m (Fin.last k_m))))).chain - D_p.chain ∈
        AN.FloerCap.boundaries X := by
      have hk_eq : (U.orbit (l_m (Fin.last k_m))).loop = (a_m.building.orbit (Fin.last k_m)).loop := by
        rw [hl_m_last, U.orbit_last_loop, hloopk_eq]
      have h1 : (triangleCap Tc (interpCap R
          (continuous_cappedOrbit_loop (a_m.building.orbit (Fin.last k_m))) (hγU_cont (l_m (Fin.last k_m)))
          (hdist_m_orb (Fin.last k_m)) (E_lim (l_m (Fin.last k_m))))).chain -
          (triangleCap Tc (E_lim (l_m (Fin.last k_m)))).chain ∈
          AN.FloerCap.boundaries X :=
        interpCap_eq_loop_chain_sub_mem Tc R _ _ _ (E_lim (l_m (Fin.last k_m))) hk_eq.symm
      have h2 : (triangleCap Tc (E_lim (l_m (Fin.last k_m)))).chain - D_p.chain ∈ AN.FloerCap.boundaries X := by
        have hEq_chain : (triangleCap Tc (E_lim (l_m (Fin.last k_m)))).chain = (triangleCap Tc (toCap Tc D_p)).chain :=
          (cap_fin_eq_chain Tc E_lim hl_m_last).trans
            (by rw [hE_lim_last]; exact hcast_chain_m U.orbit_last_loop.symm (toCap Tc D_p))
        rw [hEq_chain, triangleCap_toCap_chain Tc D_p, sub_self]
        exact AddSubgroup.zero_mem _
      simpa only [sub_add_sub_cancel] using AddSubgroup.add_mem _ h1 h2
    have hcomb : (triangleCap Tc (interpCap R
        (continuous_cappedOrbit_loop (a_m.building.orbit 0)) (hγU_cont (l_m 0))
        (hdist_m_orb 0) (E_lim (l_m 0)))).chain -
        (triangleCap Tc (interpCap R
        (continuous_cappedOrbit_loop (a_m.building.orbit (Fin.last k_m))) (hγU_cont (l_m (Fin.last k_m)))
        (hdist_m_orb (Fin.last k_m)) (E_lim (l_m (Fin.last k_m))))).chain +
        ∑ i : Fin k_m, tree_m.pieceChain a_m.building.map
          (fun t => (a_m.building.orbit i.castSucc).loop (AN.unitCircleToAngle.symm t))
          (fun t => (a_m.building.orbit i.succ).loop (AN.unitCircleToAngle.symm t)) i =
        ((triangleCap Tc (interpCap R
          (continuous_cappedOrbit_loop (a_m.building.orbit 0)) (hγU_cont (l_m 0))
          (hdist_m_orb 0) (E_lim (l_m 0)))).chain - D₀.chain) -
        ((triangleCap Tc (interpCap R
          (continuous_cappedOrbit_loop (a_m.building.orbit (Fin.last k_m))) (hγU_cont (l_m (Fin.last k_m)))
          (hdist_m_orb (Fin.last k_m)) (E_lim (l_m (Fin.last k_m))))).chain - D_p.chain) +
        ((Dm_cap (Fin.last k_m)).chain - D_p.chain) -
        ((Dm_cap 0).chain - D₀.chain) -
        ((Dm_cap (Fin.last k_m)).chain - (Dm_cap 0).chain -
          ∑ i : Fin k_m, tree_m.pieceChain a_m.building.map
            (a_m.building.orbit i.castSucc).angleLoop (a_m.building.orbit i.succ).angleLoop i) := by
      abel
    rw [hcomb]
    exact AddSubgroup.sub_mem _
      (AddSubgroup.sub_mem _
        (AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ hIm0_bdry hImk_bdry) hcapk_bdry)
        hcap0_bdry) htele_am
  -- Step B: Transport `0 = (v_m ∘ νT_m)_* c_Nm` through `hHom_vm`, `ClassBiholo`, and `hφFund` to `uTildeLim`!
  let νb : C((P.obj b).val.curve.surface.carrier, (P.obj b).val.curve.C) :=
    ⟨(P.obj b).val.curve.ν, (P.obj b).val.curve.isQuotientMap.continuous⟩
  let νb₀ : C((P.obj b₀).val.curve.surface.carrier, (P.obj b₀).val.curve.C) :=
    ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩
  let νL : C(L.presentation.marked.curve.surface.carrier, L.presentation.marked.curve.C) :=
    ⟨L.presentation.marked.curve.ν, L.presentation.marked.curve.isQuotientMap.continuous⟩
  let νT_lim : C(L.presentation.marked.curve.surface.carrier, tree.Curve) :=
    curveLimC.comp νL
  let emN : C(L_m.presentation.marked.curve.surface.carrier, (P.obj b).val.curve.surface.carrier) :=
    ⟨e_m.lift, e_m.lift.continuous⟩
  let e0N : C((P.obj b₀).val.curve.surface.carrier, L.presentation.marked.curve.surface.carrier) :=
    ⟨e₀.lift, e₀.lift.continuous⟩
  let c_b : Homology 2 (P.obj b).val.curve.surface.carrier := homologyMap emN 2 c_Nm
  have hc_b_fund : AN.IsFundamentalClass (P.obj b).val.curve.surface c_b :=
    ClassBiholo.Basic.proved L_m.presentation.marked.curve.surface (P.obj b).val.curve.surface e_m.lift hc_Nm
  obtain ⟨c_b₀, hc_b₀_fund, hc_b₀_eq⟩ := hφFund c_b hc_b_fund
  let c_Nlim : Homology 2 L.presentation.marked.curve.surface.carrier := homologyMap e0N 2 c_b₀
  have hc_Nlim_fund : AN.IsFundamentalClass L.presentation.marked.curve.surface c_Nlim :=
    ClassBiholo.Basic.proved (P.obj b₀).val.curve.surface L.presentation.marked.curve.surface e₀.lift hc_b₀_fund
  have hem_comm : emC.comp νm = νb.comp emN := ContinuousMap.ext fun y => e_m.hom_ν y
  have he0_comm : e0C.comp νb₀ = νL.comp e0N := ContinuousMap.ext fun y => e₀.hom_ν y
  have hlim_zero : homologyMap (uTildeLim.comp νT_lim) 2 c_Nlim = 0 := by
    have hstep1 : homologyMap νL 2 c_Nlim = homologyMap e0C 2 (homologyMap νb₀ 2 c_b₀) := by
      dsimp only [c_Nlim]; rw [← homologyMap_comp, ← he0_comm, homologyMap_comp]
    have hstep2 : homologyMap (φ.comp νb) 2 c_b = homologyMap (φ.comp emC) 2 (homologyMap νm 2 c_Nm) := by
      dsimp only [c_b]
      rw [← homologyMap_comp, ContinuousMap.comp_assoc, ← hem_comm,
        ← ContinuousMap.comp_assoc, homologyMap_comp]
    have hc_b₀_eq' : homologyMap νb₀ 2 c_b₀ = homologyMap (φ.comp νb) 2 c_b := hc_b₀_eq.symm
    have hcomp_eq : (uTildeLim.comp φ_curve).comp νT_m =
        (uTildeLim.comp (curveLimC.comp e0C)).comp ((φ.comp emC).comp νm) := by
      refine ContinuousMap.ext fun y => ?_
      change uTildeLim (L.presentation.curve (e₀.hom (φ (e_m.hom
        (L_m.presentation.curve.symm (L_m.presentation.curve (L_m.presentation.marked.curve.ν y))))))) = _
      rw [Homeomorph.symm_apply_apply]; rfl
    calc homologyMap (uTildeLim.comp νT_lim) 2 c_Nlim
        = homologyMap (uTildeLim.comp curveLimC) 2 (homologyMap νL 2 c_Nlim) := by
          dsimp only [νT_lim]; rw [← ContinuousMap.comp_assoc, homologyMap_comp]
      _ = homologyMap (uTildeLim.comp (curveLimC.comp e0C)) 2
            (homologyMap νb₀ 2 c_b₀) := by
          rw [hstep1, ← homologyMap_comp e0C (uTildeLim.comp curveLimC), ContinuousMap.comp_assoc]
      _ = homologyMap (uTildeLim.comp (curveLimC.comp e0C)) 2
            (homologyMap (φ.comp νb) 2 c_b) := by
          rw [hc_b₀_eq']
      _ = homologyMap (uTildeLim.comp (curveLimC.comp e0C)) 2
            (homologyMap ((φ.comp emC).comp νm) 2 c_Nm) := by
          rw [hstep2, ← homologyMap_comp νm (φ.comp emC)]
      _ = homologyMap ((uTildeLim.comp φ_curve).comp νT_m) 2 c_Nm := by
          rw [← homologyMap_comp, ← hcomp_eq]
      _ = homologyMap (v_m.comp νT_m) 2 c_Nm := by
          rw [homologyMap_comp νT_m (uTildeLim.comp φ_curve), homologyMap_comp νT_m v_m,
            ← ClassHomotopy.Basic.proved hHom_vm]
      _ = 0 := hvm_zero
  -- Step C: Extract the global homology identity on `T.limit` via `cappedCurveMap_homology_zero_iff`!
  have hiff_lim := cappedCurveMap_homology_zero_iff Tc R tree L.presentation U.map U.map_node
    (fun i => continuous_mainCylinderMap_uncapped U i)
    (fun i c hc hne => continuous_bubble_uncapped U i c hc hne)
    hγU_cont hγU_cont U.asymptotic_neg U.asymptotic_pos
    E_lim hB_lim h01_lim h12_lim hdist_lim_neg hdist_lim_pos hdist_lim_orb c_Nlim hc_Nlim_fund
  dsimp only at hiff_lim
  replace hlim_zero := hiff_lim.mp hlim_zero
  have hcast_chain : ∀ {γ₁ γ₂ : AN.FloerTime → X} (h : γ₁ = γ₂) (c : Cap (fun z => γ₁ (turn.symm z))),
      (triangleCap Tc (h ▸ c : Cap (fun z => γ₂ (turn.symm z)))).chain = (triangleCap Tc c).chain := by
    intro γ₁ γ₂ h c; subst h; rfl
  have hIL0 : (triangleCap Tc (interpCap R (hγU_cont 0) (hγU_cont 0) (hdist_lim_orb 0) (E_lim 0))).chain -
      D₀.chain ∈ AN.FloerCap.boundaries X := by
    have h1 := interpCap_self_homology Tc R (hγU_cont 0) (hdist_lim_orb 0) (E_lim 0)
    have h2 : (triangleCap Tc (E_lim 0)).chain - D₀.chain ∈ AN.FloerCap.boundaries X := by
      have hEq : (triangleCap Tc (E_lim 0)).chain = (triangleCap Tc (toCap Tc D₀)).chain := by
        rw [hE_lim_zero]; exact hcast_chain U.orbit_first_loop.symm (toCap Tc D₀)
      rw [hEq, triangleCap_toCap_chain Tc D₀, sub_self]; exact AddSubgroup.zero_mem _
    simpa only [sub_add_sub_cancel] using AddSubgroup.add_mem _ h1 h2
  have hILk : (triangleCap Tc (interpCap R (hγU_cont (Fin.last T.k)) (hγU_cont (Fin.last T.k))
      (hdist_lim_orb (Fin.last T.k)) (E_lim (Fin.last T.k)))).chain -
      D_p.chain ∈ AN.FloerCap.boundaries X := by
    have h1 := interpCap_self_homology Tc R (hγU_cont (Fin.last T.k)) (hdist_lim_orb (Fin.last T.k)) (E_lim (Fin.last T.k))
    have h2 : (triangleCap Tc (E_lim (Fin.last T.k))).chain - D_p.chain ∈ AN.FloerCap.boundaries X := by
      have hEq : (triangleCap Tc (E_lim (Fin.last T.k))).chain = (triangleCap Tc (toCap Tc D_p)).chain := by
        rw [hE_lim_last]; exact hcast_chain U.orbit_last_loop.symm (toCap Tc D_p)
      rw [hEq, triangleCap_toCap_chain Tc D_p, sub_self]; exact AddSubgroup.zero_mem _
    simpa only [sub_add_sub_cancel] using AddSubgroup.add_mem _ h1 h2
  have hfin : D_p.chain - D₀.chain -
      ∑ i : Fin T.k, T.limit.tree.pieceChain T.limit.map
        (T.limit.orbit i.castSucc).angleLoop (T.limit.orbit i.succ).angleLoop i =
      ((triangleCap Tc (interpCap R (hγU_cont 0) (hγU_cont 0) (hdist_lim_orb 0) (E_lim 0))).chain - D₀.chain) -
      ((triangleCap Tc (interpCap R (hγU_cont (Fin.last T.k)) (hγU_cont (Fin.last T.k))
        (hdist_lim_orb (Fin.last T.k)) (E_lim (Fin.last T.k)))).chain - D_p.chain) -
      ((triangleCap Tc (interpCap R (hγU_cont 0) (hγU_cont 0) (hdist_lim_orb 0) (E_lim 0))).chain -
       (triangleCap Tc (interpCap R (hγU_cont (Fin.last T.k)) (hγU_cont (Fin.last T.k))
        (hdist_lim_orb (Fin.last T.k)) (E_lim (Fin.last T.k)))).chain +
        ∑ i : Fin T.k, tree.pieceChain U.map
          (fun t => (U.orbit i.castSucc).loop (AN.unitCircleToAngle.symm t))
          (fun t => (U.orbit i.succ).loop (AN.unitCircleToAngle.symm t)) i) := by
    abel
  rw [hfin]
  exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ hIL0 hILk) hlim_zero

end MainTheorem

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.GraphComparison
end
