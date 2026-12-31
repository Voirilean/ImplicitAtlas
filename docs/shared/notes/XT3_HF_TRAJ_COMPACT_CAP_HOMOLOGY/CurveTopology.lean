import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.InductiveCaps
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CutoffHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveFundamentalClass

set_option synthInstance.maxHeartbeats 200000

/-!
# Curve-level topology, `wholeGraph` characterization, and capped curve maps

For any `T : AN.FloerCylinderTree k`:
1. `markIdxCurve : T.Curve → Option (Fin (k + 1))` proves `T.markPoint` is injective and
   characterizes `cylinderDomain` as the complement of `Set.range T.markPoint`.
2. `cylCurve`, `tCurve`, and `uCurve` descend continuously to `(Set.range T.markPoint)ᶜ`.
3. `pointCurve L : T.Curve → DM.PointedClasses 0 (2 + r)` is continuous, and a closed embedding
   when `L.Rigid`.
4. `wholeGraph_mem_of_markPoint` (for `FloerTrajectoryData`) and `wholeGraph_uncapped_char`
   (for `UncappedFloerTrajectory` with `L.Rigid`) characterize the fibers of `wholeGraph`.
5. `nearEnd`, `nearEndOpen`, `tauCurve`, and `cappedCurveMap` construct the continuous cutoff
   curve map `C(T.Curve, X)` and compute its homology pushforward via `CurveFundamentalClass`
   and `CutoffHomotopy`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CutoffHomotopy
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveFundamentalClass

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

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

/-! ### `markIdx` invariant on `FloerCylinderTree.Curve` -/

/-- Identify preimages of the marked/breaking points `q_0, ..., q_k` on `T.Preimage`. -/
def markIdx {k : ℕ} (T : AN.FloerCylinderTree k) (q : T.Preimage) : Option (Fin (k + 1)) :=
  let i := T.pieceOf q.1
  if q = T.negPoint i then some i.castSucc
  else if q = T.posPoint i then some i.succ
  else none

private lemma markIdx_negPoint {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    markIdx T (T.negPoint i) = some i.castSucc := by
  unfold markIdx
  have hp : T.pieceOf (T.negPoint i).1 = i := T.main_piece i
  simp only [hp, ↓reduceIte]

private lemma markIdx_posPoint {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    markIdx T (T.posPoint i) = some i.succ := by
  unfold markIdx
  have hp : T.pieceOf (T.posPoint i).1 = i := T.main_piece i
  have hne : T.posPoint i ≠ T.negPoint i := fun h =>
    T.negEnd_ne_posEnd i (congrArg Prod.snd h).symm
  simp only [hp, hne, ↓reduceIte]

private lemma markIdx_bubbleNode {k : ℕ} (T : AN.FloerCylinderTree k) (n : Fin T.nBubble) (s : Fin 2) :
    markIdx T (T.bubbleNode n s) = none := by
  unfold markIdx AN.FloerCylinderTree.negPoint AN.FloerCylinderTree.posPoint
  dsimp only
  have h := T.ends_ne_bubbleNode (T.pieceOf (T.bubbleNode n s).1) n s
  rw [if_neg h.1.symm, if_neg h.2.symm]

private lemma markIdx_respects_glue {k : ℕ} (T : AN.FloerCylinderTree k)
    {p q : T.Preimage} (h : T.glueSetoid.r p q) : markIdx T p = markIdx T q := by
  induction h with
  | rel x y hr =>
    rcases hr with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · rw [markIdx_bubbleNode, markIdx_bubbleNode]
    · rw [markIdx_posPoint, markIdx_negPoint]
      congr 1
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Descended `markIdx` on `T.Curve`. -/
def markIdxCurve {k : ℕ} (T : AN.FloerCylinderTree k) : T.Curve → Option (Fin (k + 1)) :=
  Quotient.lift (markIdx T) fun _ _ h => markIdx_respects_glue T h

theorem markIdxCurve_markPoint {k : ℕ} (T : AN.FloerCylinderTree k) (l : Fin (k + 1)) :
    markIdxCurve T (T.markPoint l) = some l := by
  unfold AN.FloerCylinderTree.markPoint
  by_cases hl : l.val < k
  · rw [dif_pos hl]
    change markIdx T (T.negPoint ⟨l.val, hl⟩) = some l
    rw [markIdx_negPoint]
    congr 1
  · rw [dif_neg hl]
    change markIdx T (T.posPoint ⟨k - 1, _⟩) = some l
    rw [markIdx_posPoint]
    congr 1; apply Fin.ext
    have hlt := l.isLt; have h1 := T.one_le
    change (k - 1) + 1 = l.val
    omega

theorem markPoint_injective {k : ℕ} (T : AN.FloerCylinderTree k) :
    Function.Injective T.markPoint := by
  intro l₁ l₂ h
  have h1 := congrArg (markIdxCurve T) h
  rw [markIdxCurve_markPoint, markIdxCurve_markPoint] at h1
  exact Option.some.inj h1

theorem curveMk_eq_markPoint_iff {k : ℕ} (T : AN.FloerCylinderTree k)
    (q : T.Preimage) (l : Fin (k + 1)) :
    T.curveMk q = T.markPoint l ↔
      (∃ i : Fin k, q = T.negPoint i ∧ i.castSucc = l) ∨
      (∃ i : Fin k, q = T.posPoint i ∧ i.succ = l) := by
  constructor
  · intro h
    have hm := congrArg (markIdxCurve T) h
    rw [markIdxCurve_markPoint] at hm
    change markIdx T q = some l at hm
    unfold markIdx at hm
    by_cases h1 : q = T.negPoint (T.pieceOf q.1)
    · rw [if_pos h1] at hm
      exact Or.inl ⟨T.pieceOf q.1, h1, Option.some.inj hm⟩
    · rw [if_neg h1] at hm
      by_cases h2 : q = T.posPoint (T.pieceOf q.1)
      · rw [if_pos h2] at hm
        exact Or.inr ⟨T.pieceOf q.1, h2, Option.some.inj hm⟩
      · rw [if_neg h2] at hm; exact absurd hm (by simp)
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · unfold AN.FloerCylinderTree.markPoint
      rw [dif_pos (show i.castSucc.val < k from i.isLt)]
      rfl
    · unfold AN.FloerCylinderTree.markPoint
      by_cases hi : i.succ.val < k
      · rw [dif_pos hi]
        exact T.curveMk_posPoint_eq_negPoint i hi
      · rw [dif_neg hi]
        have heq : i = ⟨k - 1, by have := T.one_le; omega⟩ := by
          apply Fin.ext; have := i.isLt; change i.val = k - 1; simp only [Fin.val_succ] at hi; omega
        rw [heq]

theorem mem_cylinderDomain_iff_not_range {k : ℕ} (T : AN.FloerCylinderTree k) (q : T.Preimage) :
    q.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1 ↔
      T.curveMk q ∉ Set.range T.markPoint := by
  rw [T.mem_cylinderDomain_iff (T.pieceOf q.1) q.1 rfl q.2]
  constructor
  · rintro ⟨_, hne⟩ ⟨l, hl⟩
    rw [eq_comm, curveMk_eq_markPoint_iff] at hl
    rcases hl with ⟨i, hq, _⟩ | ⟨i, hq, _⟩
    · have hi : T.pieceOf q.1 = i := by rw [hq]; exact T.main_piece i
      subst hi; exact hne (Or.inl hq)
    · have hi : T.pieceOf q.1 = i := by rw [hq]; exact T.main_piece i
      subst hi; exact hne (Or.inr hq)
  · intro hnot
    refine ⟨rfl, ?_⟩
    rintro (hq | hq)
    · exact hnot ⟨(T.pieceOf q.1).castSucc, ((curveMk_eq_markPoint_iff T q _).mpr
        (Or.inl ⟨T.pieceOf q.1, hq, rfl⟩)).symm⟩
    · exact hnot ⟨(T.pieceOf q.1).succ, ((curveMk_eq_markPoint_iff T q _).mpr
        (Or.inr ⟨T.pieceOf q.1, hq, rfl⟩)).symm⟩

/-! ### Compactness, Hausdorffness, and quotient map properties of `T.Curve` -/

theorem compactSpace_curve {k : ℕ} {T : AN.FloerCylinderTree k}
    (pres : FloerCurvePresentation T) : CompactSpace T.Curve := by
  haveI : CompactSpace pres.marked.curve.C := pres.marked.curve.compactSpace_C
  exact Homeomorph.compactSpace pres.curve

theorem t2Space_curve {k : ℕ} {T : AN.FloerCylinderTree k}
    (pres : FloerCurvePresentation T) : T2Space T.Curve := by
  haveI : T2Space pres.marked.curve.C := pres.marked.curve.t2Space_C
  exact pres.curve.symm.isEmbedding.t2Space

theorem isQuotientMap_curveMk {k : ℕ} (T : AN.FloerCylinderTree k) :
    Topology.IsQuotientMap T.curveMk :=
  isQuotientMap_quotient_mk'

theorem continuous_curveMk {k : ℕ} (T : AN.FloerCylinderTree k) :
    Continuous T.curveMk :=
  (isQuotientMap_curveMk T).continuous

theorem isClosed_range_markPoint {k : ℕ} {T : AN.FloerCylinderTree k}
    (pres : FloerCurvePresentation T) : IsClosed (Set.range T.markPoint) :=
  @Set.Finite.isClosed _ _ (t2Space_curve pres).t1Space _ (Set.finite_range T.markPoint)

/-! ### Continuous descent of `cylinder` and `map` to `(Set.range T.markPoint)ᶜ` -/

private lemma cylinder_respects_glue_punctured {k : ℕ} (T : AN.FloerCylinderTree k)
    {p q : T.Preimage} (hp : T.curveMk p ∉ Set.range T.markPoint)
    (h : T.glueSetoid.r p q) :
    T.cylinder (T.pieceOf p.1) p.1 p.2 = T.cylinder (T.pieceOf q.1) q.1 q.2 := by
  induction h with
  | rel x y hr =>
    rcases hr with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · have h1 := T.cylinder_node n
      have hp_eq := T.bubbleNode_piece n
      simpa only [← hp_eq] using h1
    · exfalso
      exact hp ⟨i.succ, ((curveMk_eq_markPoint_iff T (T.posPoint i) i.succ).mpr
        (Or.inr ⟨i, rfl, rfl⟩)).symm⟩
  | refl _ => rfl
  | symm x y hxy ih =>
    have hmk : T.curveMk x = T.curveMk y := Quotient.sound (s := T.glueSetoid) hxy
    have hx : T.curveMk x ∉ Set.range T.markPoint := by rwa [hmk]
    exact (ih hx).symm
  | trans x y z hxy _ ih1 ih2 =>
    have hmk : T.curveMk x = T.curveMk y := Quotient.sound (s := T.glueSetoid) hxy
    have hy : T.curveMk y ∉ Set.range T.markPoint := by rwa [← hmk]
    exact (ih1 hp).trans (ih2 hy)

/-- Cylinder coordinate `(t, s) : AN.Cylinder` descended to `T.Curve` (meaningful on `(Set.range T.markPoint)ᶜ`). -/
def cylCurve {k : ℕ} (T : AN.FloerCylinderTree k) (c : T.Curve) : AN.Cylinder :=
  if _ : c ∈ Set.range T.markPoint then (0, 0)
  else
    let q := Quotient.out c
    T.cylinder (T.pieceOf q.1) q.1 q.2

theorem cylCurve_curveMk {k : ℕ} (T : AN.FloerCylinderTree k) (q : T.Preimage)
    (hq : q.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1) :
    cylCurve T (T.curveMk q) = T.cylinder (T.pieceOf q.1) q.1 q.2 := by
  have hnot : T.curveMk q ∉ Set.range T.markPoint := (mem_cylinderDomain_iff_not_range T q).mp hq
  unfold cylCurve
  rw [dif_neg hnot]
  have hrel : T.glueSetoid.r (Quotient.out (T.curveMk q)) q :=
    Quotient.exact (Quotient.out_eq (T.curveMk q))
  have hmk : T.curveMk (Quotient.out (T.curveMk q)) = T.curveMk q := Quotient.out_eq (T.curveMk q)
  have hout : T.curveMk (Quotient.out (T.curveMk q)) ∉ Set.range T.markPoint := by
    rwa [hmk]
  exact cylinder_respects_glue_punctured T hout hrel

/-- Angular coordinate `t : AN.AngleCircle` descended to `T.Curve`. -/
def tCurve {k : ℕ} (T : AN.FloerCylinderTree k) (c : T.Curve) : AN.AngleCircle :=
  (cylCurve T c).1

theorem continuous_ofC_on_nonzero :
    Continuous (fun z : {z : ℂ // z ≠ 0} => AN.Cylinder.ofC z.1) := by
  unfold AN.Cylinder.ofC
  exact continuous_argAngle_on_nonzero.prod_mk
    (Real.continuousOn_log.comp_continuous (continuous_norm.comp continuous_subtype_val)
      (fun z => norm_ne_zero_iff.mpr z.2))

theorem continuousOn_cylCurve {k : ℕ} (T : AN.FloerCylinderTree k)
    (pres : FloerCurvePresentation T) :
    ContinuousOn (cylCurve T) (Set.range T.markPoint)ᶜ := by
  have hopen : IsOpen ((Set.range T.markPoint)ᶜ : Set T.Curve) :=
    (isClosed_range_markPoint pres).isOpen_compl
  have hq : Topology.IsQuotientMap
      (hopen.isOpenMap_subtype_val |> fun _ =>
        Set.restrictPreimage (Set.range T.markPoint)ᶜ T.curveMk) :=
    (isQuotientMap_curveMk T).restrictPreimage_isOpen hopen
  rw [continuousOn_iff_continuous_restrict, hq.continuous_iff]
  -- On each branch `b`, `q ↦ T.cylinder (T.pieceOf b) b q.2` is continuous on `cylinderDomain`
  have heq : ((Set.range T.markPoint)ᶜ.restrict (cylCurve T)) ∘
      Set.restrictPreimage (Set.range T.markPoint)ᶜ T.curveMk =
      fun q : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ =>
        AN.Cylinder.ofC (T.cylinder (T.pieceOf q.1.1) q.1.1 q.1.2).coord := by
    funext q
    have hdom : q.1.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1.1) q.1.1 :=
      (mem_cylinderDomain_iff_not_range T q.1).mpr q.2
    change cylCurve T (T.curveMk q.1) = AN.Cylinder.ofC (T.cylinder (T.pieceOf q.1.1) q.1.1 q.1.2).coord
    rw [cylCurve_curveMk T q.1 hdom, AN.Cylinder.ofC_coord]
  rw [heq]
  have hcoord : Continuous (fun q : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ =>
      (⟨(T.cylinder (T.pieceOf q.1.1) q.1.1 q.1.2).coord,
        AN.Cylinder.coord_ne_zero _⟩ : {z : ℂ // z ≠ 0})) := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro q
    let b : T.Branch := q.1.1
    have hopen_b : IsOpen {p : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ | p.1.1 = b} :=
      (isOpen_discrete {b}).preimage (continuous_fst.comp continuous_subtype_val)
    have hdom_open : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf b) b) := by
      unfold AN.cylinderDomain
      split_ifs
      · exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
      · exact isOpen_univ
    have hcont_b : ContinuousOn (fun x : AN.RiemannSphere => (T.cylinder (T.pieceOf b) b x).coord)
        (AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf b) b) :=
      (T.cylinder_holomorphic (T.pieceOf b) b rfl).continuousOn
    have hq_dom : q.1.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf b) b :=
      (mem_cylinderDomain_iff_not_range T q.1).mpr q.2
    have hca : ContinuousAt (fun p : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ =>
        (T.cylinder (T.pieceOf b) b p.1.2).coord) q :=
      ContinuousAt.comp (f := fun p : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ => p.1.2)
        (hcont_b.continuousAt (hdom_open.mem_nhds hq_dom))
        (continuous_snd.comp continuous_subtype_val).continuousAt
    refine hca.congr ?_
    filter_upwards [hopen_b.mem_nhds (rfl : q.1.1 = b)] with p hp
    rw [hp]
  exact continuous_ofC_on_nonzero.comp hcoord

theorem continuousOn_tCurve {k : ℕ} (T : AN.FloerCylinderTree k)
    (pres : FloerCurvePresentation T) :
    ContinuousOn (tCurve T) (Set.range T.markPoint)ᶜ :=
  continuous_fst.comp_continuousOn (continuousOn_cylCurve T pres)

/-! ### Continuous descent of `map` to `(Set.range T.markPoint)ᶜ` -/

private lemma map_respects_glue_punctured {X : Type} {k : ℕ} (T : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (hnode : ∀ nd,
      map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 0).1 (T.bubbleNode nd 0).2 =
        map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 1).1 (T.bubbleNode nd 1).2)
    {p q : T.Preimage} (hp : T.curveMk p ∉ Set.range T.markPoint)
    (h : T.glueSetoid.r p q) :
    map (T.pieceOf p.1) p.1 p.2 = map (T.pieceOf q.1) q.1 q.2 := by
  induction h with
  | rel x y hr =>
    rcases hr with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · have h1 := hnode n
      have hp_eq := T.bubbleNode_piece n
      simpa only [← hp_eq] using h1
    · exfalso
      exact hp ⟨i.succ, ((curveMk_eq_markPoint_iff T (T.posPoint i) i.succ).mpr
        (Or.inr ⟨i, rfl, rfl⟩)).symm⟩
  | refl _ => rfl
  | symm x y hxy ih =>
    have hmk : T.curveMk x = T.curveMk y := Quotient.sound (s := T.glueSetoid) hxy
    have hx : T.curveMk x ∉ Set.range T.markPoint := by rwa [hmk]
    exact (ih hx).symm
  | trans x y z hxy _ ih1 ih2 =>
    have hmk : T.curveMk x = T.curveMk y := Quotient.sound (s := T.glueSetoid) hxy
    have hy : T.curveMk y ∉ Set.range T.markPoint := by rwa [← hmk]
    exact (ih1 hp).trans (ih2 hy)

/-- Map `u : T.Curve → X` descended from a branch map family (meaningful on `(Set.range T.markPoint)ᶜ`). -/
def uCurve {X : Type} [Nonempty X] {k : ℕ} (T : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X) (c : T.Curve) : X :=
  if _ : c ∈ Set.range T.markPoint then Classical.arbitrary X
  else
    let q := Quotient.out c
    map (T.pieceOf q.1) q.1 q.2

theorem uCurve_curveMk {X : Type} [Nonempty X] {k : ℕ} (T : AN.FloerCylinderTree k)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (hnode : ∀ nd,
      map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 0).1 (T.bubbleNode nd 0).2 =
        map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 1).1 (T.bubbleNode nd 1).2)
    (q : T.Preimage)
    (hq : q.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1) :
    uCurve T map (T.curveMk q) = map (T.pieceOf q.1) q.1 q.2 := by
  have hnot : T.curveMk q ∉ Set.range T.markPoint := (mem_cylinderDomain_iff_not_range T q).mp hq
  unfold uCurve
  rw [dif_neg hnot]
  have hrel : T.glueSetoid.r (Quotient.out (T.curveMk q)) q :=
    Quotient.exact (Quotient.out_eq (T.curveMk q))
  have hmk : T.curveMk (Quotient.out (T.curveMk q)) = T.curveMk q := Quotient.out_eq (T.curveMk q)
  have hout : T.curveMk (Quotient.out (T.curveMk q)) ∉ Set.range T.markPoint := by
    rwa [hmk]
  exact map_respects_glue_punctured T map hnode hout hrel

theorem continuousOn_uCurve {X : Type} [TopologicalSpace X] [Nonempty X] {k : ℕ}
    (T : AN.FloerCylinderTree k) (pres : FloerCurvePresentation T)
    (map : Fin k → T.Branch → AN.RiemannSphere → X)
    (hnode : ∀ nd,
      map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 0).1 (T.bubbleNode nd 0).2 =
        map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd 1).1 (T.bubbleNode nd 1).2)
    (hcont : ∀ i c, T.pieceOf c = i →
      ContinuousOn (map i c) (AN.cylinderDomain T.main T.negEnd T.posEnd i c)) :
    ContinuousOn (uCurve T map) (Set.range T.markPoint)ᶜ := by
  have hopen : IsOpen ((Set.range T.markPoint)ᶜ : Set T.Curve) :=
    (isClosed_range_markPoint pres).isOpen_compl
  have hq : Topology.IsQuotientMap
      (Set.restrictPreimage (Set.range T.markPoint)ᶜ T.curveMk) :=
    (isQuotientMap_curveMk T).restrictPreimage_isOpen hopen
  rw [continuousOn_iff_continuous_restrict, hq.continuous_iff]
  have heq : ((Set.range T.markPoint)ᶜ.restrict (uCurve T map)) ∘
      Set.restrictPreimage (Set.range T.markPoint)ᶜ T.curveMk =
      fun q : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ =>
        map (T.pieceOf q.1.1) q.1.1 q.1.2 := by
    funext q
    have hdom : q.1.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1.1) q.1.1 :=
      (mem_cylinderDomain_iff_not_range T q.1).mpr q.2
    exact uCurve_curveMk T map hnode q.1 hdom
  rw [heq, continuous_iff_continuousAt]
  intro q
  let b : T.Branch := q.1.1
  have hopen_b : IsOpen {p : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ | p.1.1 = b} :=
    (isOpen_discrete {b}).preimage (continuous_fst.comp continuous_subtype_val)
  have hdom_open : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf b) b) := by
    unfold AN.cylinderDomain
    split_ifs
    · exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
    · exact isOpen_univ
  have hq_dom : q.1.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf b) b :=
    (mem_cylinderDomain_iff_not_range T q.1).mpr q.2
  have hca : ContinuousAt (fun p : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ =>
      map (T.pieceOf b) b p.1.2) q :=
    ContinuousAt.comp (f := fun p : T.curveMk ⁻¹' (Set.range T.markPoint)ᶜ => p.1.2)
      ((hcont (T.pieceOf b) b rfl).continuousAt (hdom_open.mem_nhds hq_dom))
      (continuous_snd.comp continuous_subtype_val).continuousAt
  refine hca.congr ?_
  filter_upwards [hopen_b.mem_nhds (rfl : q.1.1 = b)] with p hp
  rw [hp]

/-! ### Universal curve map `pointCurve` and `wholeGraph` characterization -/

/-- Coarse universal curve point associated to `c : T.Curve`. -/
def pointCurve {k r : ℕ} {T : AN.FloerCylinderTree k} (L : FloerAuxMarks T r)
    (c : T.Curve) : DM.PointedClasses 0 (2 + r) :=
  GW.intoUniversal L.markedCurve (L.presentation.curve.symm c)

theorem pointCurve_curveMk {k r : ℕ} {T : AN.FloerCylinderTree k} (L : FloerAuxMarks T r)
    (q : T.Preimage) : pointCurve L (T.curveMk q) = L.point q := rfl

theorem continuous_pointCurve {k r : ℕ} {T : AN.FloerCylinderTree k}
    (C : DM.CurveMetrics) (hCF : GW.ContinuousFibres C) (L : FloerAuxMarks T r) :
    letI := C.points 0 (2 + r)
    Continuous (pointCurve L) := by
  letI := C.points 0 (2 + r)
  exact (hCF 0 (2 + r) L.markedCurve).comp L.presentation.curve.symm.continuous

theorem injective_pointCurve {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (hR : L.Rigid) :
    Function.Injective (pointCurve L) := by
  intro c₁ c₂ h
  obtain ⟨e, he, hm, heq⟩ := Quotient.exact h
  let σ : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) L.markedCurve.val := ⟨e, he, hm⟩
  have hσ : σ = 1 := hR.elim _ _
  have hx := congrArg
    (fun f : DM.automorphismGroup (DM.markedRelation 0 (2 + r)) L.markedCurve.val =>
      f.val (L.presentation.curve.symm c₁)) hσ
  have hsymm : L.presentation.curve.symm c₁ = L.presentation.curve.symm c₂ :=
    (show e (L.presentation.curve.symm c₁) = L.presentation.curve.symm c₁ from hx).symm.trans heq
  exact L.presentation.curve.symm.injective hsymm

private lemma coclosedCompact_complex_eq_cocompact : coclosedCompact ℂ = cocompact ℂ := by
  unfold coclosedCompact cocompact
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s => le_iInf fun hs => ?_
    exact iInf_le_of_le s (iInf_le_of_le hs.isClosed (iInf_le _ hs))
  · refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs => ?_
    exact iInf_le_of_le s (iInf_le _ hs)

private lemma continuous_angleCircle_toC :
    Continuous (fun t : AN.AngleCircle => AN.Cylinder.coord (t, 0)) := by
  have hq : Topology.IsQuotientMap (fun r : ℝ => (r : AN.AngleCircle)) :=
    QuotientAddGroup.isOpenMap_coe.isQuotientMap continuous_quot_mk QuotientAddGroup.mk_surjective
  rw [hq.continuous_iff]
  have heq : (fun r : ℝ => AN.Cylinder.coord ((r : AN.AngleCircle), 0)) =
      fun r : ℝ => Complex.exp ((0 : ℝ) + (r : ℂ) * Complex.I) :=
    funext fun r => AN.Cylinder.coord_mk r 0
  change Continuous (fun r : ℝ => AN.Cylinder.coord ((r : AN.AngleCircle), 0))
  rw [heq]
  exact Complex.continuous_exp.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

private lemma injective_angleCircle_toC :
    Function.Injective (fun t : AN.AngleCircle => AN.Cylinder.coord (t, 0)) := fun _ _ h =>
  congrArg Prod.fst (AN.Cylinder.coord_injective h)

theorem t2Space_angleCircle : T2Space AN.AngleCircle :=
  T2Space.of_injective_continuous injective_angleCircle_toC continuous_angleCircle_toC

/-- Helper: pointwise convergence from `AN.TendstoLoopUniformly`. -/
theorem tendsto_of_tendstoLoopUniformly {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ : AN.AngleCircle → X} {l : Filter ℝ}
    (h : AN.TendstoLoopUniformly U γ l) (t₀ : AN.AngleCircle) :
    Tendsto (fun s => U (t₀, s)) l (𝓝 (γ t₀)) := by
  rw [tendsto_nhds]
  intro V hV hγ
  have hne_open : IsOpen ({t : AN.AngleCircle | t ≠ t₀}) := by
    have heq : ({t : AN.AngleCircle | t ≠ t₀}) =
        (fun t : AN.AngleCircle => AN.Cylinder.coord (t, 0)) ⁻¹'
          {z : ℂ | z ≠ AN.Cylinder.coord (t₀, 0)} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_preimage, ne_eq, not_iff_not]
      exact ⟨fun h => by rw [h], fun h => injective_angleCircle_toC h⟩
    rw [heq]
    exact isOpen_ne.preimage continuous_angleCircle_toC
  let W : Set (X × AN.AngleCircle) := V ×ˢ Set.univ ∪ Set.univ ×ˢ {t | t ≠ t₀}
  have hW_open : IsOpen W := (hV.prod isOpen_univ).union (isOpen_univ.prod hne_open)
  have hW_mem : ∀ t : AN.AngleCircle, (γ t, t) ∈ W := fun t => by
    by_cases ht : t = t₀
    · subst ht; exact Or.inl ⟨hγ, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, ht⟩
  filter_upwards [h W hW_open hW_mem] with s hs
  rcases hs t₀ with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact absurd rfl h2

/-- Helper: uniform `R.embed`-distance bound from `AN.TendstoLoopUniformly`. -/
theorem eventually_dist_embed_of_tendstoLoopUniformly {X : Type} [TopologicalSpace X]
    (R : DiagonalRetractData X) {U : AN.Cylinder → X} {γ : AN.AngleCircle → X}
    (hγ : Continuous γ) {l : Filter ℝ} (h : AN.TendstoLoopUniformly U γ l)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in l, ∀ t : AN.AngleCircle, dist (R.embed (U (t, s))) (R.embed (γ t)) < δ := by
  let W : Set (X × AN.AngleCircle) := {p | dist (R.embed p.1) (R.embed (γ p.2)) < δ}
  have hW_open : IsOpen W := isOpen_Iio.preimage
    (continuous_dist.comp ((R.continuous_embed.comp continuous_fst).prod_mk
      (R.continuous_embed.comp (hγ.comp continuous_snd))))
  have hW_mem : ∀ t : AN.AngleCircle, (γ t, t) ∈ W := fun t => by
    change dist (R.embed (γ t)) (R.embed (γ t)) < δ
    rw [dist_self]; exact hδ
  exact h W hW_open hW_mem

section WholeGraph

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n k r : ℕ}

omit [FiniteDimensional ℝ E] in
private lemma wholeGraph_mem_of_seq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n))
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    (u : ℕ → a.tree.Preimage) (pt : GraphSpace X n × DM.PointedClasses 0 (2 + r))
    (hdom : ∀ m, (u m).2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf (u m).1) (u m).1)
    (h1 : Tendsto (fun m => a.building.value (u m)) atTop (𝓝 pt.1.1))
    (h2 : Tendsto (fun m => (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).1) atTop (𝓝 pt.1.2.1))
    (h3 : Tendsto (fun m => a.line.line (a.tree.pieceOf (u m).1)
      (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).2) atTop (𝓝 pt.1.2.2))
    (h4 : letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := D.curves.points 0 (2 + r)
      Tendsto (fun m => L.point (u m)) atTop (𝓝 pt.2)) :
    pt ∈ a.wholeGraph D L := by
  letI tZ : TopologicalSpace (DM.PointedClasses 0 (2 + r)) :=
    (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have ht_prod : Tendsto (fun m =>
      ((a.building.value (u m),
        (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).1,
        a.line.line (a.tree.pieceOf (u m).1) (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).2),
        L.point (u m))) atTop (𝓝 pt) :=
    (h1.prod_mk_nhds (h2.prod_mk_nhds h3)).prod_mk_nhds h4
  have hcl : pt ∈ closure {p : GraphSpace X n × DM.PointedClasses 0 (2 + r) |
      ∃ q : a.tree.Preimage,
        q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf q.1) q.1 ∧
        p = ((a.building.value q,
          (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
          a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2),
          L.point q)} :=
    mem_closure_of_tendsto ht_prod (Filter.Eventually.of_forall fun m => ⟨u m, hdom m, rfl⟩)
  unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph
  have htop_eq : (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r)) inferInstance tZ := by
    change @instTopologicalSpaceProd (GraphSpace X n) (DM.PointedClasses 0 (2 + r))
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace tZ = _
    congr 1; exact D.compatible
  change pt ∈ @closure _ (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
  rw [htop_eq]
  exact hcl

omit [FiniteDimensional ℝ E] in
private lemma wholeGraph_mem_of_negPoint {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    (i : Fin k) (t : AN.AngleCircle) :
    (((a.building.orbit i.castSucc).loop (AN.unitCircleToAngle.symm t), t,
      AN.FloerSimplex.vertex (a.line.vertex i.castSucc)),
      pointCurve L (a.tree.markPoint i.castSucc)) ∈ a.wholeGraph D L := by
  letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := D.curves.points 0 (2 + r)
  let F := mainSphereHomeo a.tree i
  let u : ℕ → a.tree.Preimage := fun m => (a.tree.main i, ((a.tree.mainEquiv i).symm (t, -(m : ℝ))).1)
  have hdom : ∀ m, (u m).2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf (u m).1) (u m).1 := fun m => by
    have hp : a.tree.pieceOf (u m).1 = i := a.tree.main_piece i
    rw [hp, AN.cylinderDomain, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ((a.tree.mainEquiv i).symm (t, -(m : ℝ))).2
  have hcyl : ∀ m, a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2 = (t, -(m : ℝ)) := fun m => by
    have hp : a.tree.pieceOf (u m).1 = i := a.tree.main_piece i
    rw [hp]
    exact (a.tree.mainEquiv i).apply_symm_apply (t, -(m : ℝ))
  have hneg_t : Tendsto (fun m : ℕ => -(m : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => a.building.value (u m)) atTop
      (𝓝 ((a.building.orbit i.castSucc).loop (AN.unitCircleToAngle.symm t))) := by
    refine ((tendsto_of_tendstoLoopUniformly (a.building.asymptotic_neg i) t).comp hneg_t).congr fun m => ?_
    exact congrArg (fun j => a.building.map j (a.tree.main i) ((a.tree.mainEquiv i).symm (t, -(m : ℝ))).1)
      (a.tree.main_piece i).symm
  have h2 : Tendsto (fun m : ℕ => (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).1) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr fun m => (congrArg Prod.fst (hcyl m)).symm
  have h3 : Tendsto (fun m : ℕ => a.line.line (a.tree.pieceOf (u m).1)
      (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).2) atTop
      (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.castSucc))) := by
    refine ((a.line.leftLimit i).comp hneg_t).congr fun m => ?_
    have hp : a.tree.pieceOf (u m).1 = i := a.tree.main_piece i
    rw [hp]
    have h2' := congrArg Prod.snd (hcyl m); rw [hp] at h2'
    exact congrArg (a.line.line i) h2'.symm
  have h4 : Tendsto (fun m => L.point (u m)) atTop (𝓝 (pointCurve L (a.tree.markPoint i.castSucc))) := by
    have hcoord_zero : Tendsto (fun m : ℕ => AN.Cylinder.coord (t, -(m : ℝ))) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun m : ℕ => ‖AN.Cylinder.coord (t, -(m : ℝ))‖) = fun m : ℕ => Real.exp (-(m : ℝ)) :=
        funext fun m => AN.Cylinder.norm_coord _
      rw [heq]
      exact Real.tendsto_exp_atBot.comp hneg_t
    have hpt_tend : Tendsto (fun m => (u m).2) atTop (𝓝 (a.tree.negEnd i)) := by
      have hF_eq : ∀ m, (u m).2 = F.symm (OnePoint.some (AN.Cylinder.coord (t, -(m : ℝ)))) := fun m => by
        apply F.injective; rw [Homeomorph.apply_symm_apply]
        have hmem := ((a.tree.mainEquiv i).symm (t, -(m : ℝ))).2
        change (if (u m).2 = a.tree.negEnd i then _ else if (u m).2 = a.tree.posEnd i then _ else
          OnePoint.some (a.tree.cylinder i (a.tree.main i) (u m).2).coord) = _
        rw [if_neg hmem.1, if_neg hmem.2]
        congr 1; congr 1; exact (a.tree.mainEquiv i).apply_symm_apply (t, -(m : ℝ))
      have hF0 : F.symm (OnePoint.some (0 : ℂ)) = a.tree.negEnd i := by
        apply F.injective; rw [Homeomorph.apply_symm_apply]; exact (mainSphereHomeo_negEnd a.tree i).symm
      rw [funext hF_eq, ← hF0]
      exact (F.symm.continuous.tendsto _).comp ((OnePoint.continuous_coe.tendsto 0).comp hcoord_zero)
    have hpre_tend : Tendsto u atTop (𝓝 (a.tree.negPoint i)) :=
      tendsto_const_nhds.prod_mk_nhds hpt_tend
    have hmk_eq : a.tree.curveMk (a.tree.negPoint i) = a.tree.markPoint i.castSucc :=
      (curveMk_eq_markPoint_iff a.tree (a.tree.negPoint i) i.castSucc).mpr (Or.inl ⟨i, rfl, rfl⟩)
    rw [← hmk_eq]
    exact ((continuous_pointCurve D.curves hCF L).comp (continuous_curveMk a.tree)).continuousAt.tendsto.comp
      hpre_tend
  exact wholeGraph_mem_of_seq D a L u _ hdom h1 h2 h3 h4

omit [FiniteDimensional ℝ E] in
private lemma wholeGraph_mem_of_posPoint {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    (i : Fin k) (t : AN.AngleCircle) :
    (((a.building.orbit i.succ).loop (AN.unitCircleToAngle.symm t), t,
      AN.FloerSimplex.vertex (a.line.vertex i.succ)),
      pointCurve L (a.tree.markPoint i.succ)) ∈ a.wholeGraph D L := by
  letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := D.curves.points 0 (2 + r)
  let F := mainSphereHomeo a.tree i
  let u : ℕ → a.tree.Preimage := fun m => (a.tree.main i, ((a.tree.mainEquiv i).symm (t, (m : ℝ))).1)
  have hdom : ∀ m, (u m).2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf (u m).1) (u m).1 := fun m => by
    have hp : a.tree.pieceOf (u m).1 = i := a.tree.main_piece i
    rw [hp, AN.cylinderDomain, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    exact ((a.tree.mainEquiv i).symm (t, (m : ℝ))).2
  have hcyl : ∀ m, a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2 = (t, (m : ℝ)) := fun m => by
    have hp : a.tree.pieceOf (u m).1 = i := a.tree.main_piece i
    rw [hp]
    exact (a.tree.mainEquiv i).apply_symm_apply (t, (m : ℝ))
  have hpos_t : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun m : ℕ => a.building.value (u m)) atTop
      (𝓝 ((a.building.orbit i.succ).loop (AN.unitCircleToAngle.symm t))) := by
    refine ((tendsto_of_tendstoLoopUniformly (a.building.asymptotic_pos i) t).comp hpos_t).congr fun m => ?_
    exact congrArg (fun j => a.building.map j (a.tree.main i) ((a.tree.mainEquiv i).symm (t, (m : ℝ))).1)
      (a.tree.main_piece i).symm
  have h2 : Tendsto (fun m : ℕ => (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).1) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr fun m => (congrArg Prod.fst (hcyl m)).symm
  have h3 : Tendsto (fun m : ℕ => a.line.line (a.tree.pieceOf (u m).1)
      (a.tree.cylinder (a.tree.pieceOf (u m).1) (u m).1 (u m).2).2) atTop
      (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.succ))) := by
    refine ((a.line.rightLimit i).comp hpos_t).congr fun m => ?_
    have hp : a.tree.pieceOf (u m).1 = i := a.tree.main_piece i
    rw [hp]
    have h2' := congrArg Prod.snd (hcyl m); rw [hp] at h2'
    exact congrArg (a.line.line i) h2'.symm
  have h4 : Tendsto (fun m => L.point (u m)) atTop (𝓝 (pointCurve L (a.tree.markPoint i.succ))) := by
    have hcoord_inf : Tendsto (fun m : ℕ => OnePoint.some (AN.Cylinder.coord (t, (m : ℝ))))
        atTop (𝓝 (OnePoint.infty : AN.RiemannSphere)) := by
      rw [tendsto_nhds]
      intro V hV hinf
      have hVnhds : V ∈ 𝓝 (OnePoint.infty : AN.RiemannSphere) := hV.mem_nhds hinf
      rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_pure, Filter.mem_map,
        coclosedCompact_complex_eq_cocompact, Filter.mem_cocompact] at hVnhds
      obtain ⟨K, hK_comp, hK_sub⟩ := hVnhds.1
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
      have hbig : ∀ᶠ m : ℕ in atTop, R < Real.exp (m : ℝ) :=
        (Real.tendsto_exp_atTop.comp hpos_t).eventually (Filter.eventually_gt_atTop R)
      filter_upwards [hbig] with m hm
      apply hK_sub
      intro hmem
      have hball := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, AN.Cylinder.norm_coord] at hball
      linarith only [hm, hball]
    have hpt_tend : Tendsto (fun m => (u m).2) atTop (𝓝 (a.tree.posEnd i)) := by
      have hF_eq : ∀ m, (u m).2 = F.symm (OnePoint.some (AN.Cylinder.coord (t, (m : ℝ)))) := fun m => by
        apply F.injective; rw [Homeomorph.apply_symm_apply]
        have hmem := ((a.tree.mainEquiv i).symm (t, (m : ℝ))).2
        change (if (u m).2 = a.tree.negEnd i then _ else if (u m).2 = a.tree.posEnd i then _ else
          OnePoint.some (a.tree.cylinder i (a.tree.main i) (u m).2).coord) = _
        rw [if_neg hmem.1, if_neg hmem.2]
        congr 1; congr 1; exact (a.tree.mainEquiv i).apply_symm_apply (t, (m : ℝ))
      have hFinf : F.symm OnePoint.infty = a.tree.posEnd i := by
        apply F.injective; rw [Homeomorph.apply_symm_apply]; exact (mainSphereHomeo_posEnd a.tree i).symm
      rw [funext hF_eq, ← hFinf]
      exact (F.symm.continuous.tendsto _).comp hcoord_inf
    have hpre_tend : Tendsto u atTop (𝓝 (a.tree.posPoint i)) :=
      tendsto_const_nhds.prod_mk_nhds hpt_tend
    have hmk_eq : a.tree.curveMk (a.tree.posPoint i) = a.tree.markPoint i.succ :=
      (curveMk_eq_markPoint_iff a.tree (a.tree.posPoint i) i.succ).mpr (Or.inr ⟨i, rfl, rfl⟩)
    rw [← hmk_eq]
    exact ((continuous_pointCurve D.curves hCF L).comp (continuous_curveMk a.tree)).continuousAt.tendsto.comp
      hpre_tend
  exact wholeGraph_mem_of_seq D a L u _ hdom h1 h2 h3 h4

omit [FiniteDimensional ℝ E] in
/-- Every asymptotic point `((γ_j(t), t, vertex v_j), pointCurve L (markPoint j))` lies in
`a.wholeGraph D L` for any `FloerTrajectoryData`. -/
theorem wholeGraph_mem_of_markPoint {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    (j : Fin (k + 1)) (t : AN.AngleCircle) :
    (((a.building.orbit j).loop (AN.unitCircleToAngle.symm t), t,
      AN.FloerSimplex.vertex (a.line.vertex j)),
      pointCurve L (a.tree.markPoint j)) ∈ a.wholeGraph D L := by
  by_cases hj : j.val < k
  · let i : Fin k := ⟨j.val, hj⟩
    have hij : i.castSucc = j := Fin.ext rfl
    rw [← hij]
    exact wholeGraph_mem_of_negPoint D hCF a L i t
  · let i : Fin k := ⟨k - 1, by have := a.tree.one_le; omega⟩
    have hij : i.succ = j := by
      apply Fin.ext; have := j.isLt; have := a.tree.one_le; change (k - 1) + 1 = j.val; omega
    rw [← hij]
    exact wholeGraph_mem_of_posPoint D hCF a L i t

omit [FiniteDimensional ℝ E] in
/-- Exact fiber characterization of `UncappedFloerTrajectory.wholeGraph` when `L.Rigid`. -/
theorem wholeGraph_uncapped_char {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    [Nonempty X] (R : DiagonalRetractData X)
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (U : UncappedFloerTrajectory σ γm γp k) (L : FloerAuxMarks U.tree r) (_hR : L.Rigid)
    {y : GraphSpace X n × DM.PointedClasses 0 (2 + r)} (hy : y ∈ U.wholeGraph D L) :
    ∃ c : U.tree.Curve, y.2 = pointCurve L c ∧
      (c ∉ Set.range U.tree.markPoint →
        y.1.1 = uCurve U.tree U.map c ∧ y.1.2.1 = tCurve U.tree c) ∧
      (∀ l : Fin (k + 1), c = U.tree.markPoint l →
        y.1.1 = (U.orbit l).angleLoop y.1.2.1) := by
  letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := D.curves.points 0 (2 + r)
  haveI : CompactSpace X := M.compact
  haveI : T2Space X := M.hausdorff
  haveI : CompactSpace U.tree.Curve := compactSpace_curve L.presentation
  haveI : T2Space U.tree.Curve := t2Space_curve L.presentation
  have hseq : ∃ u : ℕ → U.tree.Preimage,
      (∀ m, (u m).2 ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd
        (U.tree.pieceOf (u m).1) (u m).1) ∧
      Tendsto (fun m => U.map (U.tree.pieceOf (u m).1) (u m).1 (u m).2) atTop (𝓝 y.1.1) ∧
      Tendsto (fun m => (U.tree.cylinder (U.tree.pieceOf (u m).1) (u m).1 (u m).2).1) atTop (𝓝 y.1.2.1) ∧
      Tendsto (fun m => L.point (u m)) atTop (𝓝 y.2) := by
    let mProd : MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
      FloerAuxMarks.productMetric D.metric D.curves r
    have hcl_m : ∀ ε : ℝ, 0 < ε → ∃ p ∈ {p : GraphSpace X n × DM.PointedClasses 0 (2 + r) |
        ∃ q : U.tree.Preimage,
          q.2 ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd (U.tree.pieceOf q.1) q.1 ∧
          p = ((U.map (U.tree.pieceOf q.1) q.1 q.2,
            (U.tree.cylinder (U.tree.pieceOf q.1) q.1 q.2).1,
            U.line.line (U.tree.pieceOf q.1) (U.tree.cylinder (U.tree.pieceOf q.1) q.1 q.2).2),
            L.point q)}, @dist _ mProd.toDist y p < ε :=
      (@Metric.mem_closure_iff _ mProd.toPseudoMetricSpace _ y).mp hy
    have hpick : ∀ m : ℕ, ∃ q : U.tree.Preimage,
        q.2 ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd (U.tree.pieceOf q.1) q.1 ∧
        @dist _ mProd.toDist y ((U.map (U.tree.pieceOf q.1) q.1 q.2,
          (U.tree.cylinder (U.tree.pieceOf q.1) q.1 q.2).1,
          U.line.line (U.tree.pieceOf q.1) (U.tree.cylinder (U.tree.pieceOf q.1) q.1 q.2).2),
          L.point q) < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨p, ⟨q, hdom, rfl⟩, hdist⟩ := hcl_m (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨q, hdom, hdist⟩
    choose u hu_dom hu_dist using hpick
    let g1 : ℕ → GraphSpace X n := fun m =>
      (U.map (U.tree.pieceOf (u m).1) (u m).1 (u m).2,
       (U.tree.cylinder (U.tree.pieceOf (u m).1) (u m).1 (u m).2).1,
       U.line.line (U.tree.pieceOf (u m).1) (U.tree.cylinder (U.tree.pieceOf (u m).1) (u m).1 (u m).2).2)
    have h1_metric : Tendsto g1 atTop
        (@nhds _ D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace y.1) := by
      rw [Filter.tendsto_def]
      intro s hs
      obtain ⟨ε, hε, hball⟩ := (@Metric.mem_nhds_iff _ D.metric.toPseudoMetricSpace _ _).mp hs
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      apply hball
      change @dist _ D.metric.toDist (g1 m) y.1 < ε
      have hd1 : @dist _ D.metric.toDist (g1 m) y.1 ≤ @dist _ mProd.toDist y (g1 m, L.point (u m)) := by
        rw [@dist_comm _ D.metric.toPseudoMetricSpace]; exact le_max_left _ _
      have hdiv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      linarith only [hd1, hu_dist m, hdiv, hN]
    rw [D.compatible] at h1_metric
    have h2_metric : Tendsto (fun m => L.point (u m)) atTop (𝓝 y.2) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun m hm => ?_⟩
      have hd2 : dist (L.point (u m)) y.2 ≤ @dist _ mProd.toDist y (g1 m, L.point (u m)) := by
        rw [dist_comm]; exact le_max_right _ _
      have hdiv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      linarith only [hd2, hu_dist m, hdiv, hN]
    exact ⟨u, hu_dom, (continuous_fst.tendsto y.1).comp h1_metric,
      ((continuous_fst.comp continuous_snd).tendsto y.1).comp h1_metric, h2_metric⟩
  obtain ⟨u, hu_dom, hu_x, hu_t, hu_z⟩ := hseq
  -- Extract a cluster point `q₀` of `u` in compact `U.tree.Preimage` (no `FirstCountableTopology` needed!)
  have hcomp_pre : IsCompact (Set.univ : Set U.tree.Preimage) := by
    have hcomp_sph : IsCompact (Set.univ : Set AN.RiemannSphere) := isCompact_univ
    simpa only [Set.univ_prod_univ] using
      (isCompact_univ : IsCompact (Set.univ : Set U.tree.Branch)).prod hcomp_sph
  obtain ⟨q₀, _, hcl_q0⟩ := hcomp_pre.exists_clusterPt (f := Filter.map u atTop)
    (by simp only [Filter.principal_univ, le_top])
  let G : Filter ℕ := atTop ⊓ Filter.comap u (𝓝 q₀)
  haveI hG_ne : G.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [Filter.inf_eq_bot_iff] at hbot
    rcases hbot with ⟨s, hs, t', ht', hdisj⟩
    rw [Filter.mem_comap] at ht'
    rcases ht' with ⟨t, ht, hsub⟩
    have hmem : t ∩ u '' s ∈ 𝓝 q₀ ⊓ Filter.map u atTop :=
      Filter.inter_mem_inf ht (Filter.image_mem_map hs)
    rcases hcl_q0.nonempty_of_mem hmem with ⟨_, hxt, m, hm, rfl⟩
    exact Set.eq_empty_iff_forall_not_mem.mp hdisj m ⟨hm, hsub hxt⟩
  have hq_tend : Tendsto u G (𝓝 q₀) := Filter.tendsto_comap.mono_left inf_le_right
  let c : U.tree.Curve := U.tree.curveMk q₀
  have hc_tend : Tendsto (fun m => U.tree.curveMk (u m)) G (𝓝 c) :=
    ((continuous_curveMk U.tree).tendsto q₀).comp hq_tend
  have hz_eq : y.2 = pointCurve L c := by
    have h1 : Tendsto (fun m => L.point (u m)) G (𝓝 y.2) := hu_z.mono_left inf_le_left
    have h2 : Tendsto (fun m => L.point (u m)) G (𝓝 (pointCurve L c)) :=
      ((continuous_pointCurve D.curves hCF L).tendsto c).comp hc_tend
    exact tendsto_nhds_unique h1 h2
  refine ⟨c, hz_eq, ?_, ?_⟩
  · intro hc_not
    have hopen : IsOpen ((Set.range U.tree.markPoint)ᶜ : Set U.tree.Curve) :=
      (isClosed_range_markPoint L.presentation).isOpen_compl
    have hx_sub : Tendsto (fun m => uCurve U.tree U.map (U.tree.curveMk (u m))) G (𝓝 y.1.1) := by
      have heq : (fun m => uCurve U.tree U.map (U.tree.curveMk (u m))) =
          fun m => U.map (U.tree.pieceOf (u m).1) (u m).1 (u m).2 :=
        funext fun m => uCurve_curveMk U.tree U.map U.map_node (u m) (hu_dom m)
      rw [heq]; exact hu_x.mono_left inf_le_left
    have ht_sub : Tendsto (fun m => tCurve U.tree (U.tree.curveMk (u m))) G (𝓝 y.1.2.1) := by
      have heq : (fun m => tCurve U.tree (U.tree.curveMk (u m))) =
          fun m => (U.tree.cylinder (U.tree.pieceOf (u m).1) (u m).1 (u m).2).1 :=
        funext fun m => congrArg Prod.fst (cylCurve_curveMk U.tree (u m) (hu_dom m))
      rw [heq]; exact hu_t.mono_left inf_le_left
    have hu_cont : ContinuousAt (uCurve U.tree U.map) c :=
      (continuousOn_uCurve U.tree L.presentation U.map U.map_node
        (fun i b hb => (U.map_smooth i b hb).continuousOn)).continuousAt (hopen.mem_nhds hc_not)
    have ht_cont : ContinuousAt (tCurve U.tree) c :=
      (continuousOn_tCurve U.tree L.presentation).continuousAt (hopen.mem_nhds hc_not)
    exact ⟨tendsto_nhds_unique hx_sub (hu_cont.tendsto.comp hc_tend),
      injective_angleCircle_toC (tendsto_nhds_unique
        ((continuous_angleCircle_toC.tendsto _).comp ht_sub)
        ((continuous_angleCircle_toC.tendsto _).comp (ht_cont.tendsto.comp hc_tend)))⟩
  · intro l hcl
    have hq0_mk : U.tree.curveMk q₀ = U.tree.markPoint l := hcl
    rw [curveMk_eq_markPoint_iff] at hq0_mk
    -- Along `G`, `u m → q₀` in discrete×RiemannSphere, so eventually `(u m).1 = q₀.1`!
    have hbr_ev : ∀ᶠ m in G, (u m).1 = q₀.1 :=
      ((continuous_fst.tendsto q₀).comp hq_tend).eventually (isOpen_discrete {q₀.1} |>.mem_nhds rfl)
    have hpt_tend : Tendsto (fun m => (u m).2) G (𝓝 q₀.2) :=
      (continuous_snd.tendsto q₀).comp hq_tend
    have hγ_cont : Continuous (U.orbit l).angleLoop :=
      (InductiveCaps.continuous_uncappedOrbit_loop (U.orbit l)).comp continuous_unitCircleToAngle_symm
    -- Prove `dist (R.embed y.1.1) (R.embed ((U.orbit l).angleLoop y.1.2.1)) = 0`
    have hdist0 : dist (R.embed y.1.1) (R.embed ((U.orbit l).angleLoop y.1.2.1)) = 0 := by
      apply le_antisymm _ dist_nonneg
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      have hsub_x : Tendsto (fun m => R.embed (U.map (U.tree.pieceOf (u m).1) (u m).1 (u m).2))
          G (𝓝 (R.embed y.1.1)) :=
        (R.continuous_embed.tendsto _).comp (hu_x.mono_left inf_le_left)
      have hsub_γ : Tendsto (fun m => R.embed ((U.orbit l).angleLoop
          (U.tree.cylinder (U.tree.pieceOf (u m).1) (u m).1 (u m).2).1))
          G (𝓝 (R.embed ((U.orbit l).angleLoop y.1.2.1))) :=
        ((R.continuous_embed.comp hγ_cont).tendsto _).comp (hu_t.mono_left inf_le_left)
      have hdist_tend : Tendsto (fun m =>
          dist (R.embed (U.map (U.tree.pieceOf (u m).1) (u m).1 (u m).2))
            (R.embed ((U.orbit l).angleLoop
              (U.tree.cylinder (U.tree.pieceOf (u m).1) (u m).1 (u m).2).1)))
          G (𝓝 (dist (R.embed y.1.1) (R.embed ((U.orbit l).angleLoop y.1.2.1)))) :=
        hsub_x.dist hsub_γ
      have hev_lt : ∀ᶠ m in G,
          dist (R.embed (U.map (U.tree.pieceOf (u m).1) (u m).1 (u m).2))
            (R.embed ((U.orbit l).angleLoop
              (U.tree.cylinder (U.tree.pieceOf (u m).1) (u m).1 (u m).2).1)) < ε := by
        rcases hq0_mk with ⟨i, hq0_eq, hil⟩ | ⟨i, hq0_eq, hil⟩
        · subst hil
          have hpt_ne : ∀ᶠ m in G, (u m).2 ≠ U.tree.negEnd i := by
            filter_upwards [hbr_ev] with m hm
            have hdom := hu_dom m
            rw [hm, hq0_eq] at hdom
            have hp : U.tree.pieceOf (U.tree.main i) = i := U.tree.main_piece i
            change (u m).2 ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd
              (U.tree.pieceOf (U.tree.main i)) (U.tree.main i) at hdom
            rw [hp, AN.cylinderDomain, if_pos rfl] at hdom
            intro heq; exact hdom (Or.inl heq)
          have hpt_nhds : Tendsto (fun m => (u m).2) G (𝓝[≠] U.tree.negEnd i) := by
            rw [tendsto_nhdsWithin_iff]
            exact ⟨by rwa [hq0_eq] at hpt_tend, hpt_ne⟩
          have hs_bot : Tendsto (fun m => (U.tree.cylinder i (U.tree.main i) (u m).2).2)
              G atBot := (U.tree.cylinder_tendsto_neg i).comp hpt_nhds
          have hasym := eventually_dist_embed_of_tendstoLoopUniformly R hγ_cont (U.asymptotic_neg i) hε
          filter_upwards [hbr_ev, hs_bot.eventually hasym] with m hm hdist
          have hdom := hu_dom m
          have hbr : (u m).1 = U.tree.main i := by rw [hm, hq0_eq]; rfl
          have hmem : (u m).2 ≠ U.tree.negEnd i ∧ (u m).2 ≠ U.tree.posEnd i := by
            rw [hbr, U.tree.main_piece i, AN.cylinderDomain, if_pos rfl] at hdom
            exact not_or.mp hdom
          have hmain_val : U.tree.mainCylinderMap U.map i
              (U.tree.cylinder i (U.tree.main i) (u m).2) = U.map i (U.tree.main i) (u m).2 := by
            unfold AN.FloerCylinderTree.mainCylinderMap
            congr 1
            exact congrArg Subtype.val ((U.tree.mainEquiv i).symm_apply_apply ⟨(u m).2, hmem⟩)
          have hsp := hdist (U.tree.cylinder i (U.tree.main i) (u m).2).1
          rw [Prod.mk.eta, hmain_val] at hsp
          simpa only [hbr, U.tree.main_piece i] using hsp
        · subst hil
          have hpt_ne : ∀ᶠ m in G, (u m).2 ≠ U.tree.posEnd i := by
            filter_upwards [hbr_ev] with m hm
            have hdom := hu_dom m
            rw [hm, hq0_eq] at hdom
            have hp : U.tree.pieceOf (U.tree.main i) = i := U.tree.main_piece i
            change (u m).2 ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd
              (U.tree.pieceOf (U.tree.main i)) (U.tree.main i) at hdom
            rw [hp, AN.cylinderDomain, if_pos rfl] at hdom
            intro heq; exact hdom (Or.inr heq)
          have hpt_nhds : Tendsto (fun m => (u m).2) G (𝓝[≠] U.tree.posEnd i) := by
            rw [tendsto_nhdsWithin_iff]
            exact ⟨by rwa [hq0_eq] at hpt_tend, hpt_ne⟩
          have hs_top : Tendsto (fun m => (U.tree.cylinder i (U.tree.main i) (u m).2).2)
              G atTop := (U.tree.cylinder_tendsto_pos i).comp hpt_nhds
          have hasym := eventually_dist_embed_of_tendstoLoopUniformly R hγ_cont (U.asymptotic_pos i) hε
          filter_upwards [hbr_ev, hs_top.eventually hasym] with m hm hdist
          have hdom := hu_dom m
          have hbr : (u m).1 = U.tree.main i := by rw [hm, hq0_eq]; rfl
          have hmem : (u m).2 ≠ U.tree.negEnd i ∧ (u m).2 ≠ U.tree.posEnd i := by
            rw [hbr, U.tree.main_piece i, AN.cylinderDomain, if_pos rfl] at hdom
            exact not_or.mp hdom
          have hmain_val : U.tree.mainCylinderMap U.map i
              (U.tree.cylinder i (U.tree.main i) (u m).2) = U.map i (U.tree.main i) (u m).2 := by
            unfold AN.FloerCylinderTree.mainCylinderMap
            congr 1
            exact congrArg Subtype.val ((U.tree.mainEquiv i).symm_apply_apply ⟨(u m).2, hmem⟩)
          have hsp := hdist (U.tree.cylinder i (U.tree.main i) (u m).2).1
          rw [Prod.mk.eta, hmain_val] at hsp
          simpa only [hbr, U.tree.main_piece i] using hsp
      exact le_of_tendsto hdist_tend (hev_lt.mono fun _ h => h.le)
    have hembed_eq : R.embed y.1.1 = R.embed ((U.orbit l).angleLoop y.1.2.1) :=
      dist_eq_zero.mp hdist0
    have hproj := congrArg R.proj hembed_eq
    rwa [R.proj_embed, R.proj_embed] at hproj

end WholeGraph

/-! ### Cutoff neighborhoods `nearEnd`, `nearEndOpen`, `tauCurve`, and `cappedCurveMap` -/

section CutoffCurve

/-- Closed cutoff neighborhood of `T.markPoint l` (`|s| ≥ R_cut` on the adjacent main branch(es)). -/
def nearEnd {k : ℕ} (T : AN.FloerCylinderTree k) (R_cut : ℝ) (l : Fin (k + 1)) : Set T.Curve :=
  {c | c = T.markPoint l ∨
    ∃ (i : Fin k) (x : AN.RiemannSphere),
      x ≠ T.negEnd i ∧ x ≠ T.posEnd i ∧ c = T.curveMk (T.main i, x) ∧
      ((i.castSucc = l ∧ (T.cylinder i (T.main i) x).2 ≤ -R_cut) ∨
       (i.succ = l ∧ R_cut ≤ (T.cylinder i (T.main i) x).2))}

/-- Open cutoff neighborhood of `T.markPoint l` (`|s| > R_cut` on the adjacent main branch(es)). -/
def nearEndOpen {k : ℕ} (T : AN.FloerCylinderTree k) (R_cut : ℝ) (l : Fin (k + 1)) : Set T.Curve :=
  {c | c = T.markPoint l ∨
    ∃ (i : Fin k) (x : AN.RiemannSphere),
      x ≠ T.negEnd i ∧ x ≠ T.posEnd i ∧ c = T.curveMk (T.main i, x) ∧
      ((i.castSucc = l ∧ (T.cylinder i (T.main i) x).2 < -R_cut) ∨
       (i.succ = l ∧ R_cut < (T.cylinder i (T.main i) x).2))}

/-- Condition that no bubble node of `T` lies in `|s| ≥ R₀` on any main branch. -/
def BubbleNodesBounded {k : ℕ} (T : AN.FloerCylinderTree k) (R₀ : ℝ) : Prop :=
  0 < R₀ ∧ ∀ (nd : Fin T.nBubble) (s : Fin 2) (i : Fin k),
    (T.bubbleNode nd s).1 = T.main i →
      |(T.cylinder i (T.main i) (T.bubbleNode nd s).2).2| < R₀

theorem exists_bubbleNodesBounded {k : ℕ} (T : AN.FloerCylinderTree k) :
    ∃ R₀ : ℝ, BubbleNodesBounded T R₀ := by
  let R₀ : ℝ := 1 + ∑ p : (Fin T.nBubble × Fin 2) × Fin k,
    |(T.cylinder p.2 (T.main p.2) (T.bubbleNode p.1.1 p.1.2).2).2|
  have hsum_nn : 0 ≤ ∑ p : (Fin T.nBubble × Fin 2) × Fin k,
      |(T.cylinder p.2 (T.main p.2) (T.bubbleNode p.1.1 p.1.2).2).2| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨R₀, by dsimp only [R₀]; linarith only [hsum_nn], fun nd s i _ => ?_⟩
  have hle : |(T.cylinder i (T.main i) (T.bubbleNode nd s).2).2| ≤
      ∑ p : (Fin T.nBubble × Fin 2) × Fin k,
        |(T.cylinder p.2 (T.main p.2) (T.bubbleNode p.1.1 p.1.2).2).2| :=
    Finset.single_le_sum
      (f := fun p : (Fin T.nBubble × Fin 2) × Fin k =>
        |(T.cylinder p.2 (T.main p.2) (T.bubbleNode p.1.1 p.1.2).2).2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ ((nd, s), i))
  dsimp only [R₀]; linarith only [hle]

/-- If `(T.main i, x)` has `|(T.cylinder i (T.main i) x).2| ≥ R₀` (with `BubbleNodesBounded T R₀`)
and `x ∉ {negEnd i, posEnd i}`, then `(T.main i, x)` is not glued to any other point in `T.Preimage`. -/
theorem eq_of_glue_nearEnd {k : ℕ} {T : AN.FloerCylinderTree k} {R₀ : ℝ}
    (hB : BubbleNodesBounded T R₀) {i : Fin k} {x : AN.RiemannSphere}
    (hx0 : x ≠ T.negEnd i) (hx1 : x ≠ T.posEnd i)
    (hge : R₀ ≤ |(T.cylinder i (T.main i) x).2|)
    {q : T.Preimage} (hq : T.curveMk q = T.curveMk (T.main i, x)) :
    q = (T.main i, x) := by
  have hrel : T.glueSetoid.r q (T.main i, x) := Quotient.exact hq
  -- Prove that `(T.main i, x)` is not related by `GlueRel` (in either direction) to anything
  have hno : ∀ y : T.Preimage, ¬ T.GlueRel y (T.main i, x) ∧ ¬ T.GlueRel (T.main i, x) y := by
    intro y
    constructor
    · rintro (⟨nd, _, h2⟩ | ⟨j, hj, _, h2⟩)
      · have hbr : (T.bubbleNode nd 1).1 = T.main i := congrArg Prod.fst h2.symm
        have hpt : (T.bubbleNode nd 1).2 = x := congrArg Prod.snd h2.symm
        have hlt := hB.2 nd 1 i hbr
        rw [hpt] at hlt; linarith only [hlt, hge]
      · have hbr : T.main ⟨j.val + 1, hj⟩ = T.main i := congrArg Prod.fst h2.symm
        have hij : ⟨j.val + 1, hj⟩ = i := T.main_injective hbr
        have hpt : T.negEnd ⟨j.val + 1, hj⟩ = x := congrArg Prod.snd h2.symm
        rw [hij] at hpt; exact hx0 hpt.symm
    · rintro (⟨nd, h1, _⟩ | ⟨j, _, h1, _⟩)
      · have hbr : (T.bubbleNode nd 0).1 = T.main i := congrArg Prod.fst h1.symm
        have hpt : (T.bubbleNode nd 0).2 = x := congrArg Prod.snd h1.symm
        have hlt := hB.2 nd 0 i hbr
        rw [hpt] at hlt; linarith only [hlt, hge]
      · have hbr : T.main j = T.main i := congrArg Prod.fst h1.symm
        have hij : j = i := T.main_injective hbr
        have hpt : T.posEnd j = x := congrArg Prod.snd h1.symm
        rw [hij] at hpt; exact hx1 hpt.symm
  -- Any `EqvGen` chain ending at `(T.main i, x)` must be trivial
  have htriv : ∀ a b : T.Preimage, T.glueSetoid.r a b →
      (a = (T.main i, x) ↔ b = (T.main i, x)) := by
    intro a b hab
    induction hab with
    | rel u v hr =>
      constructor
      · intro hu; subst hu; exact absurd hr (hno v).2
      · intro hv; subst hv; exact absurd hr (hno u).1
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (htriv q (T.main i, x) hrel).mpr rfl

theorem markPoint_mem_nearEndOpen {k : ℕ} (T : AN.FloerCylinderTree k) (R_cut : ℝ)
    (l : Fin (k + 1)) : T.markPoint l ∈ nearEndOpen T R_cut l := Or.inl rfl

theorem nearEndOpen_subset_nearEnd {k : ℕ} (T : AN.FloerCylinderTree k) (R_cut : ℝ)
    (l : Fin (k + 1)) : nearEndOpen T R_cut l ⊆ nearEnd T R_cut l := by
  rintro c (rfl | ⟨i, x, hx0, hx1, rfl, (⟨hl, hs⟩ | ⟨hl, hs⟩)⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i, x, hx0, hx1, rfl, Or.inl ⟨hl, hs.le⟩⟩
  · exact Or.inr ⟨i, x, hx0, hx1, rfl, Or.inr ⟨hl, hs.le⟩⟩

theorem disjoint_nearEnd {k : ℕ} {T : AN.FloerCylinderTree k} {R₀ R_cut : ℝ}
    (hB : BubbleNodesBounded T R₀) (hge : R₀ ≤ R_cut) {l₁ l₂ : Fin (k + 1)} (hne : l₁ ≠ l₂) :
    Disjoint (nearEnd T R_cut l₁) (nearEnd T R_cut l₂) := by
  rw [Set.disjoint_left]
  intro c hc1 hc2
  rcases hc1 with rfl | ⟨i₁, x₁, hx10, hx11, rfl, h1⟩
  · rcases hc2 with hmk | ⟨i₂, x₂, hx20, hx21, hmk, _⟩
    · exact hne (markPoint_injective T hmk)
    · have hnot : T.curveMk (T.main i₂, x₂) ∉ Set.range T.markPoint := by
        rw [← mem_cylinderDomain_iff_not_range]
        rw [T.main_piece i₂, AN.cylinderDomain, if_pos rfl]
        exact not_or.mpr ⟨hx20, hx21⟩
      exact hnot ⟨l₁, hmk⟩
  · rcases hc2 with hmk | ⟨i₂, x₂, hx20, hx21, hmk, h2⟩
    · have hnot : T.curveMk (T.main i₁, x₁) ∉ Set.range T.markPoint := by
        rw [← mem_cylinderDomain_iff_not_range]
        rw [T.main_piece i₁, AN.cylinderDomain, if_pos rfl]
        exact not_or.mpr ⟨hx10, hx11⟩
      exact hnot ⟨l₂, hmk.symm⟩
    · have habs1 : R₀ ≤ |(T.cylinder i₁ (T.main i₁) x₁).2| := by
        rcases h1 with ⟨_, hs⟩ | ⟨_, hs⟩
        · exact le_trans hge (by rw [abs_of_neg (by linarith only [hB.1, hge, hs])]; linarith only [hs])
        · exact le_trans hge (by rw [abs_of_pos (by linarith only [hB.1, hge, hs])]; exact hs)
      have heq := eq_of_glue_nearEnd hB hx10 hx11 habs1 hmk.symm
      have hi : i₂ = i₁ := T.main_injective (congrArg Prod.fst heq)
      subst hi
      have hx : x₂ = x₁ := congrArg Prod.snd heq
      subst hx
      rcases h1 with ⟨rfl, hs1⟩ | ⟨rfl, hs1⟩ <;> rcases h2 with ⟨hl, hs2⟩ | ⟨hl, hs2⟩
      · exact hne hl
      · linarith only [hB.1, hge, hs1, hs2]
      · linarith only [hB.1, hge, hs1, hs2]
      · exact hne hl

private lemma isClosed_onePoint_closedBall (R : ℝ) :
    IsClosed (OnePoint.some '' Metric.closedBall (0 : ℂ) R : Set AN.RiemannSphere) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_pure, Filter.mem_map,
      coclosedCompact_complex_eq_cocompact, Filter.mem_cocompact]
    refine ⟨⟨Metric.closedBall (0 : ℂ) R, isCompact_closedBall (0 : ℂ) R, ?_⟩, hx⟩
    intro z hz hmem
    rcases hmem with ⟨w, hw, hweq⟩
    exact hz (OnePoint.coe_injective hweq ▸ hw)
  | coe z =>
    have hz : z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := fun h => hx ⟨z, h, rfl⟩
    have hopen : IsOpen (OnePoint.some '' (Metric.closedBall (0 : ℂ) R)ᶜ : Set AN.RiemannSphere) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isCompact_closedBall (0 : ℂ) R).isClosed.isOpen_compl
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨z, hz, rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, heq⟩
    exact hw (OnePoint.coe_injective heq ▸ hu)

theorem isClosed_nearEnd {k : ℕ} {T : AN.FloerCylinderTree k} {R₀ R_cut : ℝ}
    (hB : BubbleNodesBounded T R₀) (hge : R₀ ≤ R_cut) (l : Fin (k + 1)) :
    IsClosed (nearEnd T R_cut l) := by
  rw [← (isQuotientMap_curveMk T).isClosed_preimage]
  -- Check preimage is closed on each discrete branch `b`!
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨b, x⟩ hnot
  -- Show `{y : AN.RiemannSphere | (b, y) ∉ curveMk ⁻¹' nearEnd T R_cut l}` is open!
  suffices hbr : IsOpen {y : AN.RiemannSphere | T.curveMk (b, y) ∉ nearEnd T R_cut l} by
    refine ⟨{b} ×ˢ {y | T.curveMk (b, y) ∉ nearEnd T R_cut l}, ?_,
      (isOpen_discrete {b}).prod hbr, ⟨rfl, hnot⟩⟩
    rintro ⟨b', y⟩ ⟨hb', hy⟩
    rw [Set.mem_singleton_iff] at hb'; subst hb'; exact hy
  rw [← isClosed_compl_iff]
  have hcompl : ({y : AN.RiemannSphere | T.curveMk (b, y) ∉ nearEnd T R_cut l})ᶜ =
      {y : AN.RiemannSphere | T.curveMk (b, y) ∈ nearEnd T R_cut l} := by
    ext y; simp
  rw [hcompl]
  by_cases hmain : b = T.main (T.pieceOf b)
  · obtain ⟨i, rfl⟩ : ∃ i, b = T.main i := ⟨T.pieceOf b, hmain⟩
    let F := mainSphereHomeo T i
    have hset : {y : AN.RiemannSphere | T.curveMk (T.main i, y) ∈ nearEnd T R_cut l} =
        (if i.castSucc = l then F ⁻¹' (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp (-R_cut))) else ∅) ∪
        (if i.succ = l then F ⁻¹' (OnePoint.some '' Metric.ball (0 : ℂ) (Real.exp R_cut))ᶜ else ∅) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro (hmk | ⟨j, x', hx0, hx1, hmk, hcond⟩)
        · rw [curveMk_eq_markPoint_iff] at hmk
          rcases hmk with ⟨j, hq, hjl⟩ | ⟨j, hq, hjl⟩
          · have hij : j = i := T.main_injective (congrArg Prod.fst hq).symm
            subst hij
            have hy : y = T.negEnd j := congrArg Prod.snd hq
            subst hy
            left; rw [if_pos hjl, Set.mem_preimage, mainSphereHomeo_negEnd]
            exact ⟨0, by simp [Metric.mem_closedBall, (Real.exp_pos _).le], rfl⟩
          · have hij : j = i := T.main_injective (congrArg Prod.fst hq).symm
            subst hij
            have hy : y = T.posEnd j := congrArg Prod.snd hq
            subst hy
            right; rw [if_pos hjl, Set.mem_preimage, mainSphereHomeo_posEnd]
            rintro ⟨z, _, h⟩; exact OnePoint.coe_ne_infty z h
        · have habs : R₀ ≤ |(T.cylinder j (T.main j) x').2| := by
            rcases hcond with ⟨_, hs⟩ | ⟨_, hs⟩
            · exact le_trans hge (by rw [abs_of_neg (by linarith only [hB.1, hge, hs])]; linarith only [hs])
            · exact le_trans hge (by rw [abs_of_pos (by linarith only [hB.1, hge, hs])]; exact hs)
          have heq := eq_of_glue_nearEnd hB hx0 hx1 habs hmk
          have hij : i = j := T.main_injective (congrArg Prod.fst heq)
          subst hij
          have hy : y = x' := congrArg Prod.snd heq
          subst hy
          have hFy : F y = OnePoint.some (T.cylinder i (T.main i) y).coord := by
            change (if y = T.negEnd i then _ else if y = T.posEnd i then _ else _) = _
            rw [if_neg hx0, if_neg hx1]
          rcases hcond with ⟨hl, hs⟩ | ⟨hl, hs⟩
          · left; rw [if_pos hl, Set.mem_preimage, hFy]
            refine ⟨(T.cylinder i (T.main i) y).coord, ?_, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right, AN.Cylinder.norm_coord]
            exact Real.exp_le_exp.mpr hs
          · right; rw [if_pos hl, Set.mem_preimage, hFy]
            rintro ⟨z, hz, hzeq⟩
            have hz' := OnePoint.coe_injective hzeq
            subst hz'
            rw [Metric.mem_ball, dist_zero_right, AN.Cylinder.norm_coord] at hz
            have := Real.exp_lt_exp.mp hz
            linarith only [hs, this]
      · rintro (hL | hR)
        · split_ifs at hL with hl
          · by_cases hy0 : y = T.negEnd i
            · subst hy0; exact Or.inl ((curveMk_eq_markPoint_iff T _ l).mpr (Or.inl ⟨i, rfl, hl⟩))
            · by_cases hy1 : y = T.posEnd i
              · subst hy1; rw [Set.mem_preimage, mainSphereHomeo_posEnd] at hL
                rcases hL with ⟨z, _, h⟩; exact absurd h (OnePoint.coe_ne_infty z)
              · rw [Set.mem_preimage] at hL
                have hFy : F y = OnePoint.some (T.cylinder i (T.main i) y).coord := by
                  change (if y = T.negEnd i then _ else if y = T.posEnd i then _ else _) = _
                  rw [if_neg hy0, if_neg hy1]
                rw [hFy] at hL
                rcases hL with ⟨z, hz, hzeq⟩
                have hz' := OnePoint.coe_injective hzeq
                subst hz'
                rw [Metric.mem_closedBall, dist_zero_right, AN.Cylinder.norm_coord] at hz
                exact Or.inr ⟨i, y, hy0, hy1, rfl, Or.inl ⟨hl, Real.exp_le_exp.mp hz⟩⟩
          · exact hL.elim
        · split_ifs at hR with hl
          · by_cases hy1 : y = T.posEnd i
            · subst hy1; exact Or.inl ((curveMk_eq_markPoint_iff T _ l).mpr (Or.inr ⟨i, rfl, hl⟩))
            · by_cases hy0 : y = T.negEnd i
              · subst hy0; rw [Set.mem_preimage, mainSphereHomeo_negEnd] at hR
                exact absurd ⟨0, by simp [Metric.mem_ball, Real.exp_pos], rfl⟩ hR
              · rw [Set.mem_preimage] at hR
                have hFy : F y = OnePoint.some (T.cylinder i (T.main i) y).coord := by
                  change (if y = T.negEnd i then _ else if y = T.posEnd i then _ else _) = _
                  rw [if_neg hy0, if_neg hy1]
                rw [hFy] at hR
                have hs : R_cut ≤ (T.cylinder i (T.main i) y).2 := by
                  by_contra hlt; push_neg at hlt
                  exact hR ⟨(T.cylinder i (T.main i) y).coord,
                    by rw [Metric.mem_ball, dist_zero_right, AN.Cylinder.norm_coord]; exact Real.exp_lt_exp.mpr hlt, rfl⟩
                exact Or.inr ⟨i, y, hy0, hy1, rfl, Or.inr ⟨hl, hs⟩⟩
          · exact hR.elim
    rw [hset]
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact (isClosed_onePoint_closedBall (Real.exp (-R_cut))).preimage F.continuous
      · exact isClosed_empty
    · split_ifs
      · exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl.preimage F.continuous
      · exact isClosed_empty
  · -- On a bubble branch `b ≠ main i`, the set is EMPTY!
    have hempty : {y : AN.RiemannSphere | T.curveMk (b, y) ∈ nearEnd T R_cut l} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro (hmk | ⟨j, x', hx0, hx1, hmk, hcond⟩)
      · rw [curveMk_eq_markPoint_iff] at hmk
        rcases hmk with ⟨j, hq, _⟩ | ⟨j, hq, _⟩
        · have hb : b = T.main j := congrArg Prod.fst hq
          have hj : T.pieceOf b = j := by rw [hb]; exact T.main_piece j
          exact hmain (hj ▸ hb)
        · have hb : b = T.main j := congrArg Prod.fst hq
          have hj : T.pieceOf b = j := by rw [hb]; exact T.main_piece j
          exact hmain (hj ▸ hb)
      · have habs : R₀ ≤ |(T.cylinder j (T.main j) x').2| := by
          rcases hcond with ⟨_, hs⟩ | ⟨_, hs⟩
          · exact le_trans hge (by rw [abs_of_neg (by linarith only [hB.1, hge, hs])]; linarith only [hs])
          · exact le_trans hge (by rw [abs_of_pos (by linarith only [hB.1, hge, hs])]; exact hs)
        have heq := eq_of_glue_nearEnd hB hx0 hx1 habs hmk
        have hb : b = T.main j := congrArg Prod.fst heq
        have hj : T.pieceOf b = j := by rw [hb]; exact T.main_piece j
        exact hmain (hj ▸ hb)
    rw [hempty]; exact isClosed_empty

theorem isOpen_nearEndOpen {k : ℕ} {T : AN.FloerCylinderTree k} {R₀ R_cut : ℝ}
    (hB : BubbleNodesBounded T R₀) (hge : R₀ ≤ R_cut) (l : Fin (k + 1)) :
    IsOpen (nearEndOpen T R_cut l) := by
  rw [← (isQuotientMap_curveMk T).isOpen_preimage]
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨b, x⟩ hmem
  suffices hbr : IsOpen {y : AN.RiemannSphere | T.curveMk (b, y) ∈ nearEndOpen T R_cut l} by
    refine ⟨{b} ×ˢ {y | T.curveMk (b, y) ∈ nearEndOpen T R_cut l}, ?_,
      (isOpen_discrete {b}).prod hbr, ⟨rfl, hmem⟩⟩
    rintro ⟨b', y⟩ ⟨hb', hy⟩
    rw [Set.mem_singleton_iff] at hb'; subst hb'; exact hy
  by_cases hmain : b = T.main (T.pieceOf b)
  · obtain ⟨i, rfl⟩ : ∃ i, b = T.main i := ⟨T.pieceOf b, hmain⟩
    let F := mainSphereHomeo T i
    have hset : {y : AN.RiemannSphere | T.curveMk (T.main i, y) ∈ nearEndOpen T R_cut l} =
        (if i.castSucc = l then F ⁻¹' (OnePoint.some '' Metric.ball (0 : ℂ) (Real.exp (-R_cut))) else ∅) ∪
        (if i.succ = l then F ⁻¹' (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp R_cut))ᶜ else ∅) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro (hmk | ⟨j, x', hx0, hx1, hmk, hcond⟩)
        · rw [curveMk_eq_markPoint_iff] at hmk
          rcases hmk with ⟨j, hq, hjl⟩ | ⟨j, hq, hjl⟩
          · have hij : j = i := T.main_injective (congrArg Prod.fst hq).symm
            subst hij
            have hy : y = T.negEnd j := congrArg Prod.snd hq
            subst hy
            left; rw [if_pos hjl, Set.mem_preimage, mainSphereHomeo_negEnd]
            exact ⟨0, by simp [Metric.mem_ball, Real.exp_pos], rfl⟩
          · have hij : j = i := T.main_injective (congrArg Prod.fst hq).symm
            subst hij
            have hy : y = T.posEnd j := congrArg Prod.snd hq
            subst hy
            right; rw [if_pos hjl, Set.mem_preimage, mainSphereHomeo_posEnd]
            rintro ⟨z, _, h⟩; exact OnePoint.coe_ne_infty z h
        · have habs : R₀ ≤ |(T.cylinder j (T.main j) x').2| := by
            rcases hcond with ⟨_, hs⟩ | ⟨_, hs⟩
            · exact le_trans hge (by rw [abs_of_neg (by linarith only [hB.1, hge, hs])]; linarith only [hs])
            · exact le_trans hge (by rw [abs_of_pos (by linarith only [hB.1, hge, hs])]; exact hs.le)
          have heq := eq_of_glue_nearEnd hB hx0 hx1 habs hmk
          have hij : i = j := T.main_injective (congrArg Prod.fst heq)
          subst hij
          have hy : y = x' := congrArg Prod.snd heq
          subst hy
          have hFy : F y = OnePoint.some (T.cylinder i (T.main i) y).coord := by
            change (if y = T.negEnd i then _ else if y = T.posEnd i then _ else _) = _
            rw [if_neg hx0, if_neg hx1]
          rcases hcond with ⟨hl, hs⟩ | ⟨hl, hs⟩
          · left; rw [if_pos hl, Set.mem_preimage, hFy]
            refine ⟨(T.cylinder i (T.main i) y).coord, ?_, rfl⟩
            rw [Metric.mem_ball, dist_zero_right, AN.Cylinder.norm_coord]
            exact Real.exp_lt_exp.mpr hs
          · right; rw [if_pos hl, Set.mem_preimage, hFy]
            rintro ⟨z, hz, hzeq⟩
            have hz' := OnePoint.coe_injective hzeq
            subst hz'
            rw [Metric.mem_closedBall, dist_zero_right, AN.Cylinder.norm_coord] at hz
            have := Real.exp_le_exp.mp hz
            linarith only [hs, this]
      · rintro (hL | hR)
        · split_ifs at hL with hl
          · by_cases hy0 : y = T.negEnd i
            · subst hy0; exact Or.inl ((curveMk_eq_markPoint_iff T _ l).mpr (Or.inl ⟨i, rfl, hl⟩))
            · by_cases hy1 : y = T.posEnd i
              · subst hy1; rw [Set.mem_preimage, mainSphereHomeo_posEnd] at hL
                rcases hL with ⟨z, _, h⟩; exact absurd h (OnePoint.coe_ne_infty z)
              · rw [Set.mem_preimage] at hL
                have hFy : F y = OnePoint.some (T.cylinder i (T.main i) y).coord := by
                  change (if y = T.negEnd i then _ else if y = T.posEnd i then _ else _) = _
                  rw [if_neg hy0, if_neg hy1]
                rw [hFy] at hL
                rcases hL with ⟨z, hz, hzeq⟩
                have hz' := OnePoint.coe_injective hzeq
                subst hz'
                rw [Metric.mem_ball, dist_zero_right, AN.Cylinder.norm_coord] at hz
                exact Or.inr ⟨i, y, hy0, hy1, rfl, Or.inl ⟨hl, Real.exp_lt_exp.mp hz⟩⟩
          · exact hL.elim
        · split_ifs at hR with hl
          · by_cases hy1 : y = T.posEnd i
            · subst hy1; exact Or.inl ((curveMk_eq_markPoint_iff T _ l).mpr (Or.inr ⟨i, rfl, hl⟩))
            · by_cases hy0 : y = T.negEnd i
              · subst hy0; rw [Set.mem_preimage, mainSphereHomeo_negEnd] at hR
                exact absurd ⟨0, by simp [Metric.mem_closedBall, (Real.exp_pos _).le], rfl⟩ hR
              · rw [Set.mem_preimage] at hR
                have hFy : F y = OnePoint.some (T.cylinder i (T.main i) y).coord := by
                  change (if y = T.negEnd i then _ else if y = T.posEnd i then _ else _) = _
                  rw [if_neg hy0, if_neg hy1]
                rw [hFy] at hR
                have hs : R_cut < (T.cylinder i (T.main i) y).2 := by
                  by_contra hle; push_neg at hle
                  exact hR ⟨(T.cylinder i (T.main i) y).coord,
                    by rw [Metric.mem_closedBall, dist_zero_right, AN.Cylinder.norm_coord]; exact Real.exp_le_exp.mpr hle, rfl⟩
                exact Or.inr ⟨i, y, hy0, hy1, rfl, Or.inr ⟨hl, hs⟩⟩
          · exact hR.elim
    rw [hset]
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).preimage F.continuous
      · exact isOpen_empty
    · split_ifs
      · exact (isClosed_onePoint_closedBall (Real.exp R_cut)).isOpen_compl.preimage F.continuous
      · exact isOpen_empty
  · have hempty : {y : AN.RiemannSphere | T.curveMk (b, y) ∈ nearEndOpen T R_cut l} = ∅ := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      have hcl := nearEndOpen_subset_nearEnd T R_cut l hy
      rcases hcl with hmk | ⟨j, x', hx0, hx1, hmk, hcond⟩
      · rw [curveMk_eq_markPoint_iff] at hmk
        rcases hmk with ⟨j, hq, _⟩ | ⟨j, hq, _⟩
        · have hb : b = T.main j := congrArg Prod.fst hq
          have hj : T.pieceOf b = j := by rw [hb]; exact T.main_piece j
          exact hmain (hj ▸ hb)
        · have hb : b = T.main j := congrArg Prod.fst hq
          have hj : T.pieceOf b = j := by rw [hb]; exact T.main_piece j
          exact hmain (hj ▸ hb)
      · have habs : R₀ ≤ |(T.cylinder j (T.main j) x').2| := by
          rcases hcond with ⟨_, hs⟩ | ⟨_, hs⟩
          · exact le_trans hge (by rw [abs_of_neg (by linarith only [hB.1, hge, hs])]; linarith only [hs])
          · exact le_trans hge (by rw [abs_of_pos (by linarith only [hB.1, hge, hs])]; exact hs)
        have heq := eq_of_glue_nearEnd hB hx0 hx1 habs hmk
        have hb : b = T.main j := congrArg Prod.fst heq
        have hj : T.pieceOf b = j := by rw [hb]; exact T.main_piece j
        exact hmain (hj ▸ hb)
    rw [hempty]; exact isOpen_empty

/-- Preimage cutoff function `T.Preimage → ℝ`: `cutoffτ R₀ R₁ R₂ |s|` on main branches, `2` at ends, `0` on bubble branches. -/
def tauPre {k : ℕ} (T : AN.FloerCylinderTree k) (R₀ R₁ R₂ : ℝ) (q : T.Preimage) : ℝ :=
  let i := T.pieceOf q.1
  if q.1 = T.main i then
    if q.2 = T.negEnd i ∨ q.2 = T.posEnd i then 2
    else cutoffτ R₀ R₁ R₂ |(T.cylinder i (T.main i) q.2).2|
  else 0

private lemma tauPre_respects_glue {k : ℕ} {T : AN.FloerCylinderTree k}
    {R₀ R₁ R₂ : ℝ} (hB : BubbleNodesBounded T R₀)
    {p q : T.Preimage} (h : T.glueSetoid.r p q) :
    tauPre T R₀ R₁ R₂ p = tauPre T R₀ R₁ R₂ q := by
  have hbubble : ∀ (nd : Fin T.nBubble) (s : Fin 2), tauPre T R₀ R₁ R₂ (T.bubbleNode nd s) = 0 := by
    intro nd s
    unfold tauPre
    dsimp only
    split_ifs with hm hend
    · exfalso
      have hne := T.ends_ne_bubbleNode (T.pieceOf (T.bubbleNode nd s).1) nd s
      rcases hend with h0 | h1
      · exact hne.1 (Prod.ext hm.symm h0.symm)
      · exact hne.2 (Prod.ext hm.symm h1.symm)
    · have hlt := hB.2 nd s (T.pieceOf (T.bubbleNode nd s).1) hm
      exact cutoffτ_of_le hlt.le
    · rfl
  induction h with
  | rel x y hr =>
    rcases hr with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · rw [hbubble nd 0, hbubble nd 1]
    · unfold tauPre
      have hp1 : T.pieceOf (T.posPoint i).1 = i := T.main_piece i
      have hp2 : T.pieceOf (T.negPoint ⟨i.val + 1, hi⟩).1 = ⟨i.val + 1, hi⟩ :=
        T.main_piece ⟨i.val + 1, hi⟩
      change (if T.main i = T.main (T.pieceOf (T.main i)) then
          if T.posEnd i = T.negEnd (T.pieceOf (T.main i)) ∨ T.posEnd i = T.posEnd (T.pieceOf (T.main i)) then 2 else _ else 0) =
        (if T.main ⟨i.val + 1, hi⟩ = T.main (T.pieceOf (T.main ⟨i.val + 1, hi⟩)) then
          if T.negEnd ⟨i.val + 1, hi⟩ = T.negEnd (T.pieceOf (T.main ⟨i.val + 1, hi⟩)) ∨
            T.negEnd ⟨i.val + 1, hi⟩ = T.posEnd (T.pieceOf (T.main ⟨i.val + 1, hi⟩)) then 2 else _ else 0)
      simp only [T.main_piece, ↓reduceIte, or_true, true_or]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Continuous cutoff function `tauCurve : C(T.Curve, ℝ)` taking values in `[0, 2]`. -/
def tauCurve {k : ℕ} (T : AN.FloerCylinderTree k) {R₀ R₁ R₂ : ℝ}
    (hB : BubbleNodesBounded T R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂) : C(T.Curve, ℝ) where
  toFun := Quotient.lift (tauPre T R₀ R₁ R₂) fun _ _ h => tauPre_respects_glue hB h
  continuous_toFun := by
    rw [(isQuotientMap_curveMk T).continuous_iff]
    change Continuous (tauPre T R₀ R₁ R₂)
    rw [continuous_iff_continuousAt]
    rintro ⟨b, x₀⟩
    have hopen_b : IsOpen ({b} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
      (isOpen_discrete {b}).prod isOpen_univ
    by_cases hmain : b = T.main (T.pieceOf b)
    · obtain ⟨i, rfl⟩ : ∃ i, b = T.main i := ⟨T.pieceOf b, hmain⟩
      let F := mainSphereHomeo T i
      let g : AN.RiemannSphere → ℝ := fun z =>
        match z with
        | OnePoint.infty => 2
        | OnePoint.some w => if w = 0 then 2 else cutoffτ R₀ R₁ R₂ |Real.log ‖w‖|
      have hg_cont : Continuous g := by
        rw [continuous_iff_continuousAt]
        intro z
        induction z using OnePoint.rec with
        | infty =>
          let V : Set AN.RiemannSphere := (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp R₂))ᶜ
          have hV_open : IsOpen V := (isClosed_onePoint_closedBall (Real.exp R₂)).isOpen_compl
          have hinf : OnePoint.infty ∈ V := by rintro ⟨w, _, h⟩; exact OnePoint.coe_ne_infty w h
          refine (continuousAt_const (y := (2 : ℝ))).congr (Filter.EventuallyEq.symm
            (Filter.eventually_of_mem (hV_open.mem_nhds hinf) fun y hy => ?_))
          induction y using OnePoint.rec with
          | infty => rfl
          | coe w =>
            have hwgt : Real.exp R₂ < ‖w‖ := by
              by_contra hle; push_neg at hle
              exact hy ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
            have hwpos : 0 < ‖w‖ := lt_trans (Real.exp_pos R₂) hwgt
            have hlog : R₂ < Real.log ‖w‖ := (Real.lt_log_iff_exp_lt hwpos).mpr hwgt
            change (if w = 0 then 2 else cutoffτ R₀ R₁ R₂ |Real.log ‖w‖|) = 2
            rw [if_neg (norm_pos_iff.mp hwpos), abs_of_pos (by linarith only [hB.1, h01, h12, hlog])]
            exact cutoffτ_of_ge h01 h12 hlog.le
        | coe w₀ =>
          by_cases hw₀ : ‖w₀‖ < Real.exp (-R₂)
          · let V : Set AN.RiemannSphere := OnePoint.some '' Metric.ball (0 : ℂ) (Real.exp (-R₂))
            have hV_open : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
            refine (continuousAt_const (y := (2 : ℝ))).congr (Filter.EventuallyEq.symm
              (Filter.eventually_of_mem (hV_open.mem_nhds ⟨w₀, by simpa [Metric.mem_ball, dist_zero_right] using hw₀, rfl⟩)
                fun y hy => ?_))
            rcases hy with ⟨w, hw, rfl⟩
            rw [Metric.mem_ball, dist_zero_right] at hw
            change (if w = 0 then 2 else cutoffτ R₀ R₁ R₂ |Real.log ‖w‖|) = 2
            by_cases hw0 : w = 0
            · rw [if_pos hw0]
            · rw [if_neg hw0]
              have hlog : Real.log ‖w‖ < -R₂ := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hw0)).mpr hw
              rw [abs_of_neg (by linarith only [hB.1, h01, h12, hlog])]
              exact cutoffτ_of_ge h01 h12 (by linarith only [hlog])
          · push_neg at hw₀
            have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos (-R₂)) hw₀)
            rw [OnePoint.continuousAt_coe]
            have hcont_at : ContinuousAt (fun w : ℂ => cutoffτ R₀ R₁ R₂ |Real.log ‖w‖|) w₀ :=
              ((continuous_cutoffτ h01 h12).comp continuous_abs).continuousAt.comp
                ((Real.continuousAt_log (norm_ne_zero_iff.mpr hw₀_ne)).comp continuous_norm.continuousAt)
            refine hcont_at.congr ?_
            filter_upwards [isOpen_ne.mem_nhds hw₀_ne] with w hw
            change cutoffτ R₀ R₁ R₂ |Real.log ‖w‖| = (if w = 0 then 2 else cutoffτ R₀ R₁ R₂ |Real.log ‖w‖|)
            rw [if_neg hw]
      have hagree : ∀ q ∈ ({T.main i} ×ˢ (Set.univ : Set AN.RiemannSphere)),
          tauPre T R₀ R₁ R₂ q = g (F q.2) := by
        rintro ⟨b', y⟩ ⟨hb', _⟩
        rw [Set.mem_singleton_iff] at hb'; subst hb'
        unfold tauPre
        rw [T.main_piece i, if_pos rfl]
        by_cases hy0 : y = T.negEnd i
        · subst hy0; rw [if_pos (Or.inl rfl), mainSphereHomeo_negEnd]; change 2 = if (0 : ℂ) = 0 then 2 else _; rw [if_pos rfl]
        · by_cases hy1 : y = T.posEnd i
          · subst hy1; rw [if_pos (Or.inr rfl), mainSphereHomeo_posEnd]
          · rw [if_neg (not_or.mpr ⟨hy0, hy1⟩)]
            have hFy : F y = OnePoint.some (T.cylinder i (T.main i) y).coord := by
              change (if y = T.negEnd i then _ else if y = T.posEnd i then _ else _) = _
              rw [if_neg hy0, if_neg hy1]
            rw [hFy]
            change cutoffτ R₀ R₁ R₂ |(T.cylinder i (T.main i) y).2| =
              if (T.cylinder i (T.main i) y).coord = 0 then 2 else cutoffτ R₀ R₁ R₂ |Real.log ‖(T.cylinder i (T.main i) y).coord‖|
            rw [if_neg (AN.Cylinder.coord_ne_zero _), AN.Cylinder.norm_coord, Real.log_exp]
      exact ((hg_cont.comp F.continuous).comp continuous_snd).continuousAt.congr
        (Filter.EventuallyEq.symm (Filter.eventually_of_mem (hopen_b.mem_nhds ⟨rfl, Set.mem_univ _⟩) hagree))
    · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm
        (Filter.eventually_of_mem (hopen_b.mem_nhds ⟨rfl, Set.mem_univ _⟩) fun q hq => ?_))
      rcases q with ⟨b', y⟩
      have hb' : b' = b := hq.1
      subst hb'
      unfold tauPre; rw [if_neg hmain]

theorem tauCurve_eq_zero_of_not_nearEnd {k : ℕ} {T : AN.FloerCylinderTree k}
    {R₀ R₁ R₂ : ℝ} (hB : BubbleNodesBounded T R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    {c : T.Curve} (hc : ∀ l : Fin (k + 1), c ∉ nearEndOpen T R₀ l) :
    tauCurve T hB h01 h12 c = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : T.Preimage, T.curveMk q = c := Quotient.exists_rep c
  subst hq
  change tauPre T R₀ R₁ R₂ q = 0
  unfold tauPre
  dsimp only
  split_ifs with hm hend
  · exfalso
    rcases hend with h0 | h1
    · exact hc (T.pieceOf q.1).castSucc (by
        have hmk : T.curveMk q = T.markPoint (T.pieceOf q.1).castSucc :=
          (curveMk_eq_markPoint_iff T q _).mpr (Or.inl ⟨T.pieceOf q.1, Prod.ext hm h0, rfl⟩)
        rw [hmk]; exact markPoint_mem_nearEndOpen T R₀ _)
    · exact hc (T.pieceOf q.1).succ (by
        have hmk : T.curveMk q = T.markPoint (T.pieceOf q.1).succ :=
          (curveMk_eq_markPoint_iff T q _).mpr (Or.inr ⟨T.pieceOf q.1, Prod.ext hm h1, rfl⟩)
        rw [hmk]; exact markPoint_mem_nearEndOpen T R₀ _)
  · push_neg at hend
    have hle : |(T.cylinder (T.pieceOf q.1) (T.main (T.pieceOf q.1)) q.2).2| ≤ R₀ := by
      rw [abs_le]
      constructor
      · by_contra hlt; push_neg at hlt
        exact hc (T.pieceOf q.1).castSucc (Or.inr ⟨T.pieceOf q.1, q.2, hend.1, hend.2,
          by rw [← hm], Or.inl ⟨rfl, hlt⟩⟩)
      · by_contra hlt; push_neg at hlt
        exact hc (T.pieceOf q.1).succ (Or.inr ⟨T.pieceOf q.1, q.2, hend.1, hend.2,
          by rw [← hm], Or.inr ⟨rfl, hlt⟩⟩)
    exact cutoffτ_of_le hle
  · rfl

theorem tauCurve_eq_two_of_nearEnd {k : ℕ} {T : AN.FloerCylinderTree k}
    {R₀ R₁ R₂ : ℝ} (hB : BubbleNodesBounded T R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂)
    {l : Fin (k + 1)} {c : T.Curve} (hc : c ∈ nearEnd T R₂ l) :
    tauCurve T hB h01 h12 c = 2 := by
  rcases hc with rfl | ⟨i, x, hx0, hx1, rfl, hcond⟩
  · unfold AN.FloerCylinderTree.markPoint
    split_ifs with hl
    · change tauPre T R₀ R₁ R₂ (T.negPoint ⟨l.val, hl⟩) = 2
      unfold tauPre AN.FloerCylinderTree.negPoint; simp [T.main_piece]
    · change tauPre T R₀ R₁ R₂ (T.posPoint ⟨k - 1, _⟩) = 2
      unfold tauPre AN.FloerCylinderTree.posPoint; simp [T.main_piece]
  · change tauPre T R₀ R₁ R₂ (T.main i, x) = 2
    unfold tauPre
    rw [T.main_piece i, if_pos rfl, if_neg (not_or.mpr ⟨hx0, hx1⟩)]
    have habs : R₂ ≤ |(T.cylinder i (T.main i) x).2| := by
      rcases hcond with ⟨_, hs⟩ | ⟨_, hs⟩
      · rw [abs_of_neg (by linarith only [hB.1, h01, h12, hs])]; linarith only [hs]
      · rw [abs_of_pos (by linarith only [hB.1, h01, h12, hs])]; exact hs
    exact cutoffτ_of_ge h01 h12 habs

/-- Continuous capped curve map `C(T.Curve, X)` obtained by applying `cutoffCappedSphere` on each
main branch and `map` unchanged on bubble branches. -/
def cappedCurveMap {X : Type} [TopologicalSpace X] {k : ℕ}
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
      dist (R.embed (γ j t)) (R.embed (γ' j t)) < R.eps) :
    C(T.Curve, X) :=
  let pre : T.Preimage → X := fun q =>
    let i := T.pieceOf q.1
    if q.1 = T.main i then
      cutoffCappedSphereFun R (T.mainCylinderMap map i) (E' i.castSucc) (E' i.succ) R₀ R₁ R₂
        (mainSphereHomeo T i q.2)
    else map i q.1 q.2
  have hpre_main_inside : ∀ (i : Fin k) (x : AN.RiemannSphere),
      x ≠ T.negEnd i → x ≠ T.posEnd i →
      |(T.cylinder i (T.main i) x).2| ≤ R₀ →
      cutoffCappedSphereFun R (T.mainCylinderMap map i) (E' i.castSucc) (E' i.succ) R₀ R₁ R₂
        (mainSphereHomeo T i x) = map i (T.main i) x := by
    intro i x hx0 hx1 habs
    have hF : mainSphereHomeo T i x = OnePoint.some (T.cylinder i (T.main i) x).coord := by
      change (if x = T.negEnd i then _ else if x = T.posEnd i then _ else _) = _
      rw [if_neg hx0, if_neg hx1]
    rw [hF, cutoffCappedSphereFun_coord]
    have hval : T.mainCylinderMap map i (T.cylinder i (T.main i) x) = map i (T.main i) x := by
      unfold AN.FloerCylinderTree.mainCylinderMap
      congr 1; exact congrArg Subtype.val ((T.mainEquiv i).symm_apply_apply ⟨x, hx0, hx1⟩)
    rw [abs_le] at habs
    by_cases hs : (T.cylinder i (T.main i) x).2 ≤ 0
    · rw [if_pos hs, cutoffτ_of_le (by linarith only [habs.1]), capBlend_of_le_zero _ _ _ _ le_rfl, hval]
    · rw [if_neg hs, cutoffτ_of_le habs.2, capBlend_of_le_zero _ _ _ _ le_rfl, hval]
  have hrespect : ∀ {p q : T.Preimage}, T.glueSetoid.r p q → pre p = pre q := by
    intro p q h
    induction h with
    | rel x y hr =>
      rcases hr with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · have hside : ∀ s : Fin 2, pre (T.bubbleNode nd s) =
            map (T.pieceOf (T.bubbleNode nd s).1) (T.bubbleNode nd s).1 (T.bubbleNode nd s).2 := by
          intro s; dsimp only [pre]
          split_ifs with hm
          · have hne := T.ends_ne_bubbleNode (T.pieceOf (T.bubbleNode nd s).1) nd s
            have h0 : (T.bubbleNode nd s).2 ≠ T.negEnd (T.pieceOf (T.bubbleNode nd s).1) :=
              fun he => hne.1 (Prod.ext hm.symm he.symm)
            have h1 : (T.bubbleNode nd s).2 ≠ T.posEnd (T.pieceOf (T.bubbleNode nd s).1) :=
              fun he => hne.2 (Prod.ext hm.symm he.symm)
            have hlt := hB.2 nd s (T.pieceOf (T.bubbleNode nd s).1) hm
            rw [hpre_main_inside _ _ h0 h1 hlt.le, ← hm]
          · rfl
        rw [hside 0, hside 1]
        have hp := T.bubbleNode_piece nd
        simpa only [← hp] using hnode nd
      · dsimp only [pre]
        have hp1 : T.pieceOf (T.posPoint i).1 = i := T.main_piece i
        have hp2 : T.pieceOf (T.negPoint ⟨i.val + 1, hi⟩).1 = ⟨i.val + 1, hi⟩ :=
          T.main_piece ⟨i.val + 1, hi⟩
        change (if T.main i = T.main (T.pieceOf (T.main i)) then
            cutoffCappedSphereFun R _ (E' (T.pieceOf (T.main i)).castSucc) (E' (T.pieceOf (T.main i)).succ) R₀ R₁ R₂
              (mainSphereHomeo T (T.pieceOf (T.main i)) (T.posEnd i)) else _) =
          (if T.main ⟨i.val + 1, hi⟩ = T.main (T.pieceOf (T.main ⟨i.val + 1, hi⟩)) then
            cutoffCappedSphereFun R _ (E' (T.pieceOf (T.main ⟨i.val + 1, hi⟩)).castSucc)
              (E' (T.pieceOf (T.main ⟨i.val + 1, hi⟩)).succ) R₀ R₁ R₂
              (mainSphereHomeo T (T.pieceOf (T.main ⟨i.val + 1, hi⟩)) (T.negEnd ⟨i.val + 1, hi⟩)) else _)
        simp only [T.main_piece, ↓reduceIte, mainSphereHomeo_posEnd, mainSphereHomeo_negEnd,
          cutoffCappedSphereFun_infty, cutoffCappedSphereFun_coe]
        have hidx : (⟨i.val + 1, hi⟩ : Fin k).castSucc = i.succ := Fin.ext rfl
        have hp1' : T.pieceOf (T.main i) = i := T.main_piece i
        have hp2' : T.pieceOf (T.main ⟨i.val + 1, hi⟩) = ⟨i.val + 1, hi⟩ :=
          T.main_piece ⟨i.val + 1, hi⟩
        rw [hp1', hp2', hidx]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  { toFun := Quotient.lift pre fun _ _ h => hrespect h
    continuous_toFun := by
      rw [(isQuotientMap_curveMk T).continuous_iff]
      change Continuous pre
      rw [continuous_iff_continuousAt]
      rintro ⟨b, x₀⟩
      have hopen_b : IsOpen ({b} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
        (isOpen_discrete {b}).prod isOpen_univ
      by_cases hmain : b = T.main (T.pieceOf b)
      · obtain ⟨i, rfl⟩ : ∃ i, b = T.main i := ⟨T.pieceOf b, hmain⟩
        let g := (cutoffCappedSphere R (hmain_cont i) (hγ i.castSucc) (hγ i.succ)
          (hγ' i.castSucc) (hγ' i.succ) (hneg i) (hpos i) (E' i.castSucc) (E' i.succ)
          hB.1 h01 h12 (hdist_neg i) (hdist_pos i) (hdist_orb i.castSucc) (hdist_orb i.succ)).comp
          ⟨mainSphereHomeo T i, (mainSphereHomeo T i).continuous⟩
        refine (g.continuous.comp continuous_snd).continuousAt.congr ?_
        filter_upwards [hopen_b.mem_nhds ⟨rfl, Set.mem_univ _⟩] with q hq
        rcases q with ⟨b', y⟩
        have hb' : b' = T.main i := hq.1
        subst hb'
        dsimp only [pre, g]
        rw [T.main_piece i, if_pos rfl]
        rfl
      · refine ((hbub_cont (T.pieceOf b) b rfl hmain).comp continuous_snd).continuousAt.congr ?_
        filter_upwards [hopen_b.mem_nhds ⟨rfl, Set.mem_univ _⟩] with q hq
        rcases q with ⟨b', y⟩
        have hb' : b' = b := hq.1
        subst hb'
        dsimp only [pre]
        rw [if_neg hmain]
        rfl }

/-- Chain-level homology law for `cappedCurveMap`: pushes the fundamental class of `T.Curve` to
the sum of `interpCap` endpoints + all `pieceChain`s modulo `AN.FloerCap.boundaries X` (iff)! -/
theorem cappedCurveMap_homology_zero_iff {X : Type} [TopologicalSpace X] {k : ℕ}
    (Tc : TriangleChart) (R : DiagonalRetractData X) (T : AN.FloerCylinderTree k)
    (pres : FloerCurvePresentation T)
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
    (c_N : Homology 2 pres.marked.curve.surface.carrier)
    (hc_N : AN.IsFundamentalClass pres.marked.curve.surface c_N) :
    let g := cappedCurveMap R T map hnode hmain_cont hbub_cont hγ hγ' hneg hpos E'
      hB h01 h12 hdist_neg hdist_pos hdist_orb
    let I : ∀ j : Fin (k + 1), Cap (fun z => γ j (turn.symm z)) :=
      fun j => interpCap R (hγ j) (hγ' j) (hdist_orb j) (E' j)
    homologyMap (g.comp ((⟨pres.curve, pres.curve.continuous⟩ : C(_, _)).comp
      ⟨pres.marked.curve.ν, pres.marked.curve.isQuotientMap.continuous⟩)) 2 c_N = 0 ↔
    (triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain +
      ∑ i : Fin k, T.pieceChain map
        (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
        (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i ∈
      AN.FloerCap.boundaries X := by
  intro g I
  let brMap : T.Branch → C(AN.RiemannSphere, X) := fun b =>
    g.comp ⟨fun x => T.curveMk (b, x), (continuous_curveMk T).comp (continuous_const.prod_mk continuous_id)⟩
  have hsum := curve_pushforward_eq_sum_branches T pres c_N hc_N g
  dsimp only at hsum
  have hpush_sum :
      relClass (∑ b : T.Branch, pushChain (brMap b) 2 sphereParamCycle)
        (Submodule.sum_mem _ fun b _ => pushChain_relCycles (brMap b) (fun _ h => h.elim) 2 sphereParamCycle_mem_cycles) =
      ∑ b : T.Branch, homologyMap (brMap b) 2 sphereFundClass := by
    let qMap := Submodule.mkQ ((relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype)
    change qMap ⟨∑ b : T.Branch, pushChain (brMap b) 2 sphereParamCycle, _⟩ =
      ∑ b : T.Branch, qMap ⟨pushChain (brMap b) 2 sphereParamCycle, _⟩
    rw [← map_sum qMap]
    congr 1; apply Subtype.ext; simp
  have hiff_bdry :
      homologyMap (g.comp ((⟨pres.curve, pres.curve.continuous⟩ : C(_, _)).comp
        ⟨pres.marked.curve.ν, pres.marked.curve.isQuotientMap.continuous⟩)) 2 c_N = 0 ↔
      (∑ b : T.Branch, AN.sphereChain (brMap b)) ∈ AN.FloerCap.boundaries X := by
    have hsum' : homologyMap (g.comp ((⟨pres.curve, pres.curve.continuous⟩ : C(_, _)).comp
        ⟨pres.marked.curve.ν, pres.marked.curve.isQuotientMap.continuous⟩)) 2 c_N =
        ∑ b : T.Branch, homologyMap (brMap b) 2 sphereFundClass := hsum
    rw [hsum', ← hpush_sum]
    change Submodule.Quotient.mk
        (p := (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype) _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change (∑ b : T.Branch, pushChain (brMap b) 2 sphereParamCycle) ∈ relBoundaries (∅ : Set X) 2 ↔ _
    rw [mem_relBoundaries_iff_mem_floerBoundaries, map_sum,
      Finset.sum_congr rfl fun b _ => chainToFloer_push_sphereParamCycle (brMap b)]
  -- Group `∑ b : T.Branch` by piece `i : Fin k` using `T.pieceOf`, and split `main i` vs bubble branches!
  have hgroup : (∑ b : T.Branch, AN.sphereChain (brMap b)) =
      ∑ i : Fin k, (AN.sphereChain (brMap (T.main i)) +
        ∑ b ∈ Finset.univ.filter (fun b : T.Branch => T.pieceOf b = i ∧ b ≠ T.main i), AN.sphereChain (brMap b)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := T.pieceOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : T.main i ∈ Finset.univ.filter (fun b : T.Branch => T.pieceOf b = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.main_piece i⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b; simp [and_comm]
  have hbub_eq : ∀ (i : Fin k) (b : T.Branch), T.pieceOf b = i → b ≠ T.main i →
      AN.sphereChain (brMap b) = AN.sphereChain (map i b) := by
    intro i b hb hne
    congr 1; funext x
    change (cappedCurveMap R T map hnode hmain_cont hbub_cont hγ hγ' hneg hpos E'
      hB h01 h12 hdist_neg hdist_pos hdist_orb) (T.curveMk (b, x)) = map i b x
    unfold cappedCurveMap
    dsimp only [ContinuousMap.coe_mk]
    change (if b = T.main (T.pieceOf b) then _ else map (T.pieceOf b) b x) = map i b x
    rw [hb, if_neg hne]
  have hmain_diff : ∀ i : Fin k,
      AN.sphereChain (brMap (T.main i)) -
        ((triangleCap Tc (I i.castSucc)).chain +
          AN.annulusChain (AN.compactifiedCylinderMap (T.mainCylinderMap map i)
            (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
            (fun t => γ i.succ (AN.unitCircleToAngle.symm t))) -
          (triangleCap Tc (I i.succ)).chain) ∈
      AN.FloerCap.boundaries X := by
    intro i
    let f_cut := cutoffCappedSphere R (hmain_cont i) (hγ i.castSucc) (hγ i.succ)
      (hγ' i.castSucc) (hγ' i.succ) (hneg i) (hpos i) (E' i.castSucc) (E' i.succ)
      hB.1 h01 h12 (hdist_neg i) (hdist_pos i) (hdist_orb i.castSucc) (hdist_orb i.succ)
    have hcomp_eq : brMap (T.main i) = f_cut.comp ⟨mainSphereHomeo T i, (mainSphereHomeo T i).continuous⟩ := by
      refine ContinuousMap.ext fun x => ?_
      change (cappedCurveMap R T map hnode hmain_cont hbub_cont hγ hγ' hneg hpos E'
        hB h01 h12 hdist_neg hdist_pos hdist_orb) (T.curveMk (T.main i, x)) =
        f_cut (mainSphereHomeo T i x)
      unfold cappedCurveMap
      dsimp only [ContinuousMap.coe_mk]
      change (if T.main i = T.main (T.pieceOf (T.main i)) then _ else _) = _
      rw [T.main_piece i, if_pos rfl]
      rfl
    have hhom_eq : homologyMap (brMap (T.main i)) 2 sphereFundClass =
        homologyMap f_cut 2 sphereFundClass := by
      rw [hcomp_eq, homologyMap_comp, homologyMap_mainSphereHomeo T i]
    have hdiff1 : AN.sphereChain (brMap (T.main i)) - AN.sphereChain f_cut ∈ AN.FloerCap.boundaries X := by
      rw [← chainToFloer_push_sphereParamCycle, ← chainToFloer_push_sphereParamCycle,
        ← map_sub, ← mem_relBoundaries_iff_mem_floerBoundaries]
      exact (Submodule.Quotient.eq
        (p := (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype)).mp hhom_eq
    have hdiff2 := sphereChain_cutoffCappedSphere Tc R (hmain_cont i) (hγ i.castSucc) (hγ i.succ)
      (hγ' i.castSucc) (hγ' i.succ) (hneg i) (hpos i) (E' i.castSucc) (E' i.succ)
      hB.1 h01 h12 (hdist_neg i) (hdist_pos i) (hdist_orb i.castSucc) (hdist_orb i.succ)
    have hsub : AN.sphereChain (brMap (T.main i)) -
        ((triangleCap Tc (I i.castSucc)).chain +
          AN.annulusChain (AN.compactifiedCylinderMap (T.mainCylinderMap map i)
            (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
            (fun t => γ i.succ (AN.unitCircleToAngle.symm t))) -
          (triangleCap Tc (I i.succ)).chain) =
        (AN.sphereChain (brMap (T.main i)) - AN.sphereChain f_cut) +
        (AN.sphereChain f_cut -
          ((triangleCap Tc (I i.castSucc)).chain +
            AN.annulusChain (AN.compactifiedCylinderMap (T.mainCylinderMap map i)
              (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
              (fun t => γ i.succ (AN.unitCircleToAngle.symm t))) -
            (triangleCap Tc (I i.succ)).chain)) := by abel
    rw [hsub]
    exact AddSubgroup.add_mem _ hdiff1 hdiff2
  have htele : (∑ i : Fin k, ((triangleCap Tc (I i.castSucc)).chain - (triangleCap Tc (I i.succ)).chain)) =
      (triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain := by
    have h := InductiveCaps.fin_sum_sub (fun j : Fin (k + 1) => (triangleCap Tc (I j)).chain)
    have hneg_eq : (∑ i : Fin k, ((triangleCap Tc (I i.castSucc)).chain - (triangleCap Tc (I i.succ)).chain)) =
        -(∑ i : Fin k, ((triangleCap Tc (I i.succ)).chain - (triangleCap Tc (I i.castSucc)).chain)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by abel
    rw [hneg_eq, h]; abel
  have hsum_diff : (∑ b : T.Branch, AN.sphereChain (brMap b)) -
      ((triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain +
        ∑ i : Fin k, T.pieceChain map
          (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
          (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i) ∈
      AN.FloerCap.boundaries X := by
    have heq : (∑ b : T.Branch, AN.sphereChain (brMap b)) -
        ((triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain +
          ∑ i : Fin k, T.pieceChain map
            (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
            (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i) =
        ∑ i : Fin k, (AN.sphereChain (brMap (T.main i)) -
          ((triangleCap Tc (I i.castSucc)).chain +
            AN.annulusChain (AN.compactifiedCylinderMap (T.mainCylinderMap map i)
              (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
              (fun t => γ i.succ (AN.unitCircleToAngle.symm t))) -
            (triangleCap Tc (I i.succ)).chain)) := by
      rw [hgroup, ← htele, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpc : T.pieceChain map
          (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
          (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i =
          AN.annulusChain (AN.compactifiedCylinderMap (T.mainCylinderMap map i)
            (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
            (fun t => γ i.succ (AN.unitCircleToAngle.symm t))) +
          ∑ b ∈ Finset.univ.filter (fun b : T.Branch => T.pieceOf b = i ∧ b ≠ T.main i),
            AN.sphereChain (brMap b) := by
        unfold AN.FloerCylinderTree.pieceChain
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbf := Finset.mem_filter.mp hb
        exact (hbub_eq i b hbf.2.1 hbf.2.2).symm
      rw [hpc]; abel
    rw [heq]
    exact AddSubgroup.sum_mem _ fun i _ => hmain_diff i
  rw [hiff_bdry]
  constructor
  · intro hsum_bdry
    have hfin : (triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain +
        ∑ i : Fin k, T.pieceChain map
          (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
          (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i =
        (∑ b : T.Branch, AN.sphereChain (brMap b)) -
        ((∑ b : T.Branch, AN.sphereChain (brMap b)) -
          ((triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain +
            ∑ i : Fin k, T.pieceChain map
              (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
              (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i)) := by abel
    rw [hfin]
    exact AddSubgroup.sub_mem _ hsum_bdry hsum_diff
  · intro htarget
    have hfin : (∑ b : T.Branch, AN.sphereChain (brMap b)) =
        ((∑ b : T.Branch, AN.sphereChain (brMap b)) -
          ((triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain +
            ∑ i : Fin k, T.pieceChain map
              (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
              (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i)) +
        ((triangleCap Tc (I 0)).chain - (triangleCap Tc (I (Fin.last k))).chain +
          ∑ i : Fin k, T.pieceChain map
            (fun t => γ i.castSucc (AN.unitCircleToAngle.symm t))
            (fun t => γ i.succ (AN.unitCircleToAngle.symm t)) i) := by abel
    rw [hfin]
    exact AddSubgroup.add_mem _ hsum_diff htarget

end CutoffCurve

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology
end
