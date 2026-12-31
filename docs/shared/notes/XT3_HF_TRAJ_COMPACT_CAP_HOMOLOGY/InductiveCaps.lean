import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveFundamentalClass

set_option synthInstance.maxHeartbeats 200000

/-!
# Inductive intermediate cap construction along an uncapped Floer limit

Given an uncapped limit trajectory `T : FloerLimitData S` (with fixed endpoint caps `γm, γp`),
constructs by induction on `j = 0, ..., k` a family of genuine `AN.FloerCap` caps for the
intermediate orbits `T.limit.orbit j` satisfying `AN.FloerSmoothBuilding.homology` on every piece
`i : Fin k` (extending across the main cylinder via `CapOps.extendCap` and grafting each bubble
sphere of piece `i` via `CapOps.conjSphere` + `CapOps.graftSphere`).

Reduces `Nonempty (CappedLimitLift T)` to the single global homology equation
`D_p.chain - D_0.chain - ∑ i : Fin k, T.limit.tree.pieceChain T.limit.map ... i ∈ AN.FloerCap.boundaries X`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.InductiveCaps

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

/-! ### Converting continuous `AN.RiemannSphere → X` maps to `BasedDisk` and grafting -/

/-- Turn a continuous map `f : C(AN.RiemannSphere, X)` into a `BasedDisk (f OnePoint.infty)` via
`AN.sphereParam ∘ T.param.symm`. -/
def basedDiskOfSphere {X : Type} [TopologicalSpace X] (T : TriangleChart)
    (f : C(AN.RiemannSphere, X)) : BasedDisk (f OnePoint.infty) where
  val := f.comp ⟨AN.sphereParam ∘ T.param.symm, continuous_sphereParam.comp T.param.symm.continuous⟩
  property z := by
    change f (AN.sphereParam (T.param.symm (boundaryPoint z))) = f OnePoint.infty
    congr 1
    let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).val
    have ht0 : 0 ≤ t := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property.1
    have ht1 : t < 1 := by
      have h := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property.2
      linarith only [h]
    have ht_eq : (t : AN.FloerTime) = turn.symm z :=
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (turn.symm z)
    have hbz : boundaryPoint z = boundaryPoint (turn (t : AN.FloerTime)) := by
      rw [ht_eq, Homeomorph.apply_symm_apply]
    rw [hbz]
    have hbdry_inf : ∀ p : AN.FloerSimplex 2,
        (p.val 0 = 0 ∨ p.val 1 = 1 ∨ p.val 0 = p.val 1) →
        AN.sphereParam p = OnePoint.infty := by
      intro p hp
      unfold AN.sphereParam
      have hl : 1 ≤ max (-3 * (p.val 0 - 1 / 3))
          (max (3 * (p.val 1 - 2 / 3)) (3 * ((p.val 0 - 1 / 3) - (p.val 1 - 2 / 3)))) := by
        rcases hp with h0 | h1 | heq
        · exact le_trans (by linarith only [h0]) (le_max_left _ _)
        · exact le_trans (by linarith only [h1]) (le_trans (le_max_left _ _) (le_max_right _ _))
        · exact le_trans (by linarith only [heq]) (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [if_neg (not_lt.mpr hl)]
    by_cases h1 : t < 1 / 3
    · let q : AN.FloerSimplex 2 :=
        ⟨![0, 3 * t], by
          refine ⟨fun i j hij => ?_, fun i => ?_⟩
          · fin_cases i <;> fin_cases j <;> (simp at hij ⊢; try linarith only [ht0, h1])
          · fin_cases i <;> (simp; try constructor <;> linarith only [ht0, h1])⟩
      have hq : T.param q = boundaryPoint (turn (t : AN.FloerTime)) := by
        have h := T.first q rfl
        have hval : q.val 1 / 3 = t := by change (3 * t) / 3 = t; ring
        rwa [hval] at h
      rw [← hq, Homeomorph.symm_apply_apply]
      exact hbdry_inf q (Or.inl rfl)
    · by_cases h2 : t < 2 / 3
      · let q : AN.FloerSimplex 2 :=
          ⟨![3 * t - 1, 1], by
            refine ⟨fun i j hij => ?_, fun i => ?_⟩
            · fin_cases i <;> fin_cases j <;> (simp at hij ⊢; try linarith only [h1, h2])
            · fin_cases i <;> (simp; try constructor <;> linarith only [h1, h2])⟩
        have hq : T.param q = boundaryPoint (turn (t : AN.FloerTime)) := by
          have h := T.second q rfl
          have hval : (1 + q.val 0) / 3 = t := by change (1 + (3 * t - 1)) / 3 = t; ring
          rwa [hval] at h
        rw [← hq, Homeomorph.symm_apply_apply]
        exact hbdry_inf q (Or.inr (Or.inl rfl))
      · let q : AN.FloerSimplex 2 :=
          ⟨![3 * (1 - t), 3 * (1 - t)], by
            refine ⟨fun i j hij => ?_, fun i => ?_⟩
            · fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · fin_cases i <;> simp <;> constructor <;> linarith only [h2, ht1]⟩
        have hq : T.param q = boundaryPoint (turn (t : AN.FloerTime)) := by
          have h := T.third q rfl
          have hval : 1 - q.val 0 / 3 = t := by change 1 - 3 * (1 - t) / 3 = t; ring
          rwa [hval] at h
        rw [← hq, Homeomorph.symm_apply_apply]
        exact hbdry_inf q (Or.inr (Or.inr rfl))

theorem triangleCap_basedDiskOfSphere_sub {X : Type} [TopologicalSpace X]
    (T : TriangleChart) (f : C(AN.RiemannSphere, X)) :
    (triangleCap T (basedDiskOfSphere T f)).chain -
      (triangleCap T (constantCap (f OnePoint.infty))).chain =
    AN.sphereChain f := by
  unfold AN.FloerCap.chain triangleCap basedDiskOfSphere constantCap AN.sphereChain
  congr 1
  congr 1
  funext q
  change f (AN.sphereParam (T.param.symm (T.param q))) = f (AN.sphereParam q)
  rw [Homeomorph.symm_apply_apply]

/-- Graft a continuous bubble sphere `f : C(AN.RiemannSphere, X)` onto a cap `E : Cap γ` along a
path `β : Path (f OnePoint.infty) (E.val ⟨0, by simp⟩)`. -/
def graftBubbleSphere {X : Type} [TopologicalSpace X] (T : TriangleChart)
    {γ : LoopCircle → X} (E : Cap γ) (f : C(AN.RiemannSphere, X))
    (β : Path (f OnePoint.infty) (E.val ⟨0, by simp⟩)) : Cap γ :=
  graftSphere E (conjSphere β (basedDiskOfSphere T f))

theorem graftBubbleSphere_homology {X : Type} [TopologicalSpace X] (T : TriangleChart)
    {γ : LoopCircle → X} (E : Cap γ) (f : C(AN.RiemannSphere, X))
    (β : Path (f OnePoint.infty) (E.val ⟨0, by simp⟩)) :
    (triangleCap T (graftBubbleSphere T E f β)).chain - (triangleCap T E).chain -
      AN.sphereChain f ∈ AN.FloerCap.boundaries X := by
  have hSI : SphereImageStatement X := sphereImage_proved X
  let D : DiskChain := recapDiskChain T
  let B := basedDiskOfSphere T f
  let C0 := constantCap (f OnePoint.infty)
  have hglued : gluedClass D B C0 = gluedClass D (graftSphere E (conjSphere β B)) E := by
    rw [gluedClass_graftSphere hSI D E (conjSphere β B), gluedClass_conjSphere hSI D β B]
  have hq := (gluedClass_eq_iff_floerCap_sub_eq T E (graftSphere E (conjSphere β B)) C0 B).mp hglued
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
    triangleCap_basedDiskOfSphere_sub T f] at hq
  exact QuotientAddGroup.eq_iff_sub_mem.mp hq.symm

/-! ### Path-connectedness of every bubble sphere in piece `i` to the positive orbit `γ_{i+1}` -/

section PieceConnectivity

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n k : ℕ}

theorem continuous_mainCylinderMap_uncapped {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (i : Fin k) :
    Continuous (U.tree.mainCylinderMap U.map i) := by
  have hdom : AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i (U.tree.main i) =
      ({U.tree.negEnd i, U.tree.posEnd i} : Set AN.RiemannSphere)ᶜ := by
    rw [AN.cylinderDomain, if_pos rfl]
  have hcont_map : ContinuousOn (U.map i (U.tree.main i))
      ({U.tree.negEnd i, U.tree.posEnd i} : Set AN.RiemannSphere)ᶜ := by
    rw [← hdom]
    exact (U.map_smooth i (U.tree.main i) (U.tree.main_piece i)).continuousOn
  have hcont_sub : Continuous (fun q : AN.Cylinder => ((U.tree.mainEquiv i).symm q).1) := by
    -- Factor through `AN.Cylinder.coord : AN.Cylinder → ℂ \ {0}` and `mainSphereHomeo`
    let F := CurveFundamentalClass.mainSphereHomeo U.tree i
    have heq : (fun q : AN.Cylinder => ((U.tree.mainEquiv i).symm q).1) =
        fun q => F.symm (OnePoint.some q.coord) := by
      funext q
      apply F.injective
      rw [Homeomorph.apply_symm_apply]
      have hmem := ((U.tree.mainEquiv i).symm q).2
      have hcyl : U.tree.cylinder i (U.tree.main i) ((U.tree.mainEquiv i).symm q).1 = q :=
        (U.tree.mainEquiv i).apply_symm_apply q
      change (if ((U.tree.mainEquiv i).symm q).1 = U.tree.negEnd i then _ else
        if ((U.tree.mainEquiv i).symm q).1 = U.tree.posEnd i then _ else
        OnePoint.some (U.tree.cylinder i (U.tree.main i) ((U.tree.mainEquiv i).symm q).1).coord) = _
      rw [if_neg hmem.1, if_neg hmem.2, hcyl]
    rw [heq]
    have hcoord : Continuous (fun q : AN.Cylinder => q.coord) := by
      unfold AN.Cylinder.coord
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul
        (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst))
    exact F.symm.continuous.comp (OnePoint.continuous_coe.comp hcoord)
  refine hcont_map.comp_continuous hcont_sub fun q => ?_
  have hmem := ((U.tree.mainEquiv i).symm q).2
  rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact hmem

theorem continuous_bubble_uncapped {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (i : Fin k) (c : U.tree.Branch)
    (hc : U.tree.pieceOf c = i) (hne : c ≠ U.tree.main i) :
    Continuous (U.map i c) := by
  have hdom : AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i c = Set.univ := by
    rw [AN.cylinderDomain, if_neg hne]
  have h := (U.map_smooth i c hc).continuousOn
  rw [hdom] at h
  exact continuous_iff_continuousOn_univ.mpr h

theorem continuous_uncappedOrbit_loop {σ : AN.FloerHamiltonianSimplex M.symp n}
    {v : Fin (n + 1)} (γ : UncappedOrbit σ v) : Continuous γ.loop := by
  have hopen : IsOpenMap (fun t : ℝ => (t : AN.FloerTime)) := QuotientAddGroup.isOpenMap_coe
  have hquot : Topology.IsQuotientMap (fun t : ℝ => (t : AN.FloerTime)) :=
    hopen.isQuotientMap continuous_quot_mk QuotientAddGroup.mk_surjective
  rw [hquot.continuous_iff]
  exact γ.smooth.continuous

theorem joined_bubble_to_posOrbit {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (i : Fin k) (c : U.tree.Branch)
    (hc : U.tree.pieceOf c = i) (hne : c ≠ U.tree.main i) :
    Joined (U.map i c OnePoint.infty) ((U.orbit i.succ).loop 0) := by
  -- Every point on `main i \ {negEnd i, posEnd i}` is joined to `(U.orbit i.succ).loop 0` via the compactified cylinder
  have hmain_join : ∀ x : AN.RiemannSphere, x ≠ U.tree.negEnd i → x ≠ U.tree.posEnd i →
      Joined (U.map i (U.tree.main i) x) ((U.orbit i.succ).loop 0) := by
    intro x hx0 hx1
    let q : AN.Cylinder := U.tree.mainEquiv i ⟨x, hx0, hx1⟩
    have hxq : U.tree.mainCylinderMap U.map i q = U.map i (U.tree.main i) x := by
      unfold AN.FloerCylinderTree.mainCylinderMap
      congr 1
      exact congrArg Subtype.val ((U.tree.mainEquiv i).symm_apply_apply ⟨x, hx0, hx1⟩)
    obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective q.1
    -- Connect `(q.1, q.2)` to `(q.1, +∞)` inside `compactifiedCylinderAngle`, then walk along `γ_{i+1}`
    have hcomp := continuous_compactifiedCylinderAngle
      (continuous_mainCylinderMap_uncapped U i)
      ((continuous_uncappedOrbit_loop (U.orbit i.castSucc)).comp continuous_unitCircleToAngle_symm)
      ((continuous_uncappedOrbit_loop (U.orbit i.succ)).comp continuous_unitCircleToAngle_symm)
      (U.asymptotic_neg i) (U.asymptotic_pos i)
    -- Find `r₀ ∈ (-1, 1)` with `r₀ / (1 - r₀^2) = q.2`
    let r₀ : ℝ := if q.2 = 0 then 0 else (-1 + Real.sqrt (1 + 4 * q.2 ^ 2)) / (2 * q.2)
    have hr₀_eq : r₀ / (1 - r₀ ^ 2) = q.2 ∧ -1 < r₀ ∧ r₀ < 1 := by
      by_cases hq2 : q.2 = 0
      · simp [r₀, hq2]
      · have hsq_pos : 1 < Real.sqrt (1 + 4 * q.2 ^ 2) :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ < Real.sqrt (1 + 4 * q.2 ^ 2) :=
              Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_ne_zero hq2])
        have hsq_sq : (Real.sqrt (1 + 4 * q.2 ^ 2)) ^ 2 = 1 + 4 * q.2 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hsq_lt : Real.sqrt (1 + 4 * q.2 ^ 2) < 1 + 2 * |q.2| := by
          rw [Real.sqrt_lt' (by positivity)]
          have habs : |q.2| ^ 2 = q.2 ^ 2 := sq_abs q.2
          have habs_pos : 0 < |q.2| := abs_pos.mpr hq2
          nlinarith only [habs, habs_pos]
        have hr_def : r₀ = (-1 + Real.sqrt (1 + 4 * q.2 ^ 2)) / (2 * q.2) := if_neg hq2
        have hnum_pos : 0 < -1 + Real.sqrt (1 + 4 * q.2 ^ 2) := by linarith only [hsq_pos]
        have hlt1 : |r₀| < 1 := by
          rw [hr_def, abs_div, abs_of_pos hnum_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            div_lt_one (by positivity)]
          linarith only [hsq_lt]
        have hbounds := abs_lt.mp hlt1
        have hquad : q.2 * r₀ ^ 2 + r₀ - q.2 = 0 := by
          rw [hr_def]
          field_simp [hq2]
          nlinarith only [hsq_sq]
        have hden_ne : 1 - r₀ ^ 2 ≠ 0 := by nlinarith only [hbounds.1, hbounds.2]
        refine ⟨?_, hbounds.1, hbounds.2⟩
        rw [div_eq_iff hden_ne]
        linarith only [hquad]
    have hjoin1 : Joined (U.map i (U.tree.main i) x) ((U.orbit i.succ).angleLoop q.1) := by
      refine ⟨{
        toFun := fun s => compactifiedCylinderAngle (U.tree.mainCylinderMap U.map i)
          (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop
          (q.1, (1 - (s : ℝ)) * r₀ + (s : ℝ) * 1)
        continuous_toFun := hcomp.comp (continuous_const.prod_mk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)))
        source' := by
          change compactifiedCylinderAngle (U.tree.mainCylinderMap U.map i) _ _
            (q.1, (1 - (0 : ℝ)) * r₀ + (0 : ℝ) * 1) = U.map i (U.tree.main i) x
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          unfold compactifiedCylinderAngle
          rw [if_neg (not_le.mpr hr₀_eq.2.1), if_neg (not_le.mpr hr₀_eq.2.2), hr₀_eq.1]
          exact hxq
        target' := by
          change compactifiedCylinderAngle (U.tree.mainCylinderMap U.map i) _ _
            (q.1, (1 - (1 : ℝ)) * r₀ + (1 : ℝ) * 1) = (U.orbit i.succ).angleLoop q.1
          simp only [sub_self, zero_mul, one_mul, zero_add]
          unfold compactifiedCylinderAngle
          rw [if_neg (by norm_num), if_pos le_rfl] }⟩
    have hjoin2 : Joined ((U.orbit i.succ).angleLoop q.1) ((U.orbit i.succ).loop 0) := by
      refine ⟨{
        toFun := fun s => (U.orbit i.succ).angleLoop ((((1 - (s : ℝ)) * t₀ : ℝ) : AN.AngleCircle))
        continuous_toFun := ((continuous_uncappedOrbit_loop (U.orbit i.succ)).comp
          continuous_unitCircleToAngle_symm).comp
          (continuous_quot_mk.comp ((continuous_const.sub continuous_subtype_val).mul continuous_const))
        source' := by
          change (U.orbit i.succ).angleLoop ((((1 - (0 : ℝ)) * t₀ : ℝ) : AN.AngleCircle)) = _
          rw [sub_zero, one_mul, ht₀]
        target' := by
          change (U.orbit i.succ).angleLoop ((((1 - (1 : ℝ)) * t₀ : ℝ) : AN.AngleCircle)) = _
          rw [sub_self, zero_mul]
          show (U.orbit i.succ).loop (AN.unitCircleToAngle.symm 0) = (U.orbit i.succ).loop 0
          simp }⟩
    exact hjoin1.trans hjoin2
  -- Walk in the connected dual graph of piece `i` from `c` to `main i`
  have hwalk := (U.tree.piece_connected i) ⟨c, hc⟩ ⟨U.tree.main i, U.tree.main_piece i⟩
  obtain ⟨w⟩ := hwalk
  -- Prove by induction on the walk that for any `b` with `pieceOf b = i` and any valid point `x` on `b`
  -- (`x ∈ cylinderDomain`), `Joined (U.map i b x) ((U.orbit i.succ).loop 0)`
  have hstep : ∀ {b₁ b₂ : {b : U.tree.Branch // U.tree.pieceOf b = i}},
      ((AN.nodeAdjacency U.tree.bubbleNode).induce {b | U.tree.pieceOf b = i}).Adj b₁ b₂ →
      ∀ (x₁ : AN.RiemannSphere),
        x₁ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b₁.1 →
      (∃ x₂ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b₂.1,
        Joined (U.map i b₁.1 x₁) (U.map i b₂.1 x₂)) := by
    intro b₁ b₂ hadj x₁ hx₁
    have hrel : (∃ nd, (U.tree.bubbleNode nd 0).1 = b₁.1 ∧ (U.tree.bubbleNode nd 1).1 = b₂.1) ∨
        (∃ nd, (U.tree.bubbleNode nd 0).1 = b₂.1 ∧ (U.tree.bubbleNode nd 1).1 = b₁.1) := by
      simpa [SimpleGraph.induce, AN.nodeAdjacency, SimpleGraph.fromRel] using hadj.2
    have hjoin_in_branch : ∀ (b : U.tree.Branch) (hb : U.tree.pieceOf b = i)
        (y₁ y₂ : AN.RiemannSphere),
        y₁ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b →
        y₂ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b →
        Joined (U.map i b y₁) (U.map i b y₂) := by
      intro b hb y₁ y₂ hy₁ hy₂
      by_cases hbm : b = U.tree.main i
      · subst hbm
        rw [AN.cylinderDomain, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hy₁ hy₂
        exact (hmain_join y₁ hy₁.1 hy₁.2).trans (hmain_join y₂ hy₂.1 hy₂.2).symm
      · haveI : PreconnectedSpace AN.RiemannSphere := riemannSphere_connected
        haveI : PathConnectedSpace AN.RiemannSphere := by
          -- Every two points in `AN.RiemannSphere` are joined (via `OnePoint.some 0`)
          have h0 : ∀ y : AN.RiemannSphere, Joined (OnePoint.some (0 : ℂ)) y := by
            intro y
            induction y using OnePoint.rec with
            | coe z =>
              exact ⟨{
                toFun := fun s => OnePoint.some ((s : ℝ) • z)
                continuous_toFun := OnePoint.continuous_coe.comp
                  (continuous_subtype_val.smul continuous_const)
                source' := by simp
                target' := by simp }⟩
            | infty =>
              refine (show Joined (OnePoint.some (0 : ℂ)) (OnePoint.some (1 : ℂ)) from ⟨{
                toFun := fun s => OnePoint.some ((s : ℝ) : ℂ)
                continuous_toFun := OnePoint.continuous_coe.comp
                  (Complex.continuous_ofReal.comp continuous_subtype_val)
                source' := by simp
                target' := by simp }⟩).trans ?_
              exact ⟨{
                toFun := fun s => AN.RiemannSphere.inv (OnePoint.some ((1 - (s : ℝ) : ℝ) : ℂ))
                continuous_toFun := AN.RiemannSphere.continuous_inv.comp
                  (OnePoint.continuous_coe.comp
                    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)))
                source' := by simp [AN.RiemannSphere.inv_coe]
                target' := by simp [AN.RiemannSphere.inv_coe] }⟩
          exact pathConnectedSpace_iff_univ.mpr ⟨OnePoint.some 0, Set.mem_univ _,
            fun {_} _ => joinedIn_univ.mpr (h0 _)⟩
        have hj : Joined y₁ y₂ := PathConnectedSpace.joined y₁ y₂
        exact ⟨hj.somePath.map (continuous_bubble_uncapped U i b hb hbm)⟩
    rcases hrel with ⟨nd, h0, h1⟩ | ⟨nd, h0, h1⟩
    · have hp0 : U.tree.pieceOf (U.tree.bubbleNode nd 0).1 = i := by rw [h0]; exact b₁.2
      have hnd_eq := U.map_node nd
      rw [hp0] at hnd_eq
      let y₁ : AN.RiemannSphere := (U.tree.bubbleNode nd 0).2
      let y₂ : AN.RiemannSphere := (U.tree.bubbleNode nd 1).2
      have hy₁ : y₁ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b₁.1 := by
        unfold AN.cylinderDomain; split_ifs with hm
        · rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          have he := U.tree.ends_ne_bubbleNode i nd 0
          constructor
          · intro h; exact he.1 (Prod.ext (hm.symm.trans h0.symm) h.symm)
          · intro h; exact he.2 (Prod.ext (hm.symm.trans h0.symm) h.symm)
        · trivial
      have hy₂ : y₂ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b₂.1 := by
        unfold AN.cylinderDomain; split_ifs with hm
        · rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          have he := U.tree.ends_ne_bubbleNode i nd 1
          constructor
          · intro h; exact he.1 (Prod.ext (hm.symm.trans h1.symm) h.symm)
          · intro h; exact he.2 (Prod.ext (hm.symm.trans h1.symm) h.symm)
        · trivial
      refine ⟨y₂, hy₂, (hjoin_in_branch b₁.1 b₁.2 x₁ y₁ hx₁ hy₁).trans ?_⟩
      have hnode_val : U.map i b₁.1 y₁ = U.map i b₂.1 y₂ := by
        dsimp only [y₁, y₂]; rw [← h0, ← h1]; exact hnd_eq
      rw [hnode_val]
    · have hp0 : U.tree.pieceOf (U.tree.bubbleNode nd 0).1 = i := by rw [h0]; exact b₂.2
      have hnd_eq := U.map_node nd
      rw [hp0] at hnd_eq
      let y₁ : AN.RiemannSphere := (U.tree.bubbleNode nd 1).2
      let y₂ : AN.RiemannSphere := (U.tree.bubbleNode nd 0).2
      have hy₁ : y₁ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b₁.1 := by
        unfold AN.cylinderDomain; split_ifs with hm
        · rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          have he := U.tree.ends_ne_bubbleNode i nd 1
          constructor
          · intro h; exact he.1 (Prod.ext (hm.symm.trans h1.symm) h.symm)
          · intro h; exact he.2 (Prod.ext (hm.symm.trans h1.symm) h.symm)
        · trivial
      have hy₂ : y₂ ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i b₂.1 := by
        unfold AN.cylinderDomain; split_ifs with hm
        · rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          have he := U.tree.ends_ne_bubbleNode i nd 0
          constructor
          · intro h; exact he.1 (Prod.ext (hm.symm.trans h0.symm) h.symm)
          · intro h; exact he.2 (Prod.ext (hm.symm.trans h0.symm) h.symm)
        · trivial
      refine ⟨y₂, hy₂, (hjoin_in_branch b₁.1 b₁.2 x₁ y₁ hx₁ hy₁).trans ?_⟩
      have hnode_val : U.map i b₁.1 y₁ = U.map i b₂.1 y₂ := by
        dsimp only [y₁, y₂]; rw [← h0, ← h1]; exact hnd_eq.symm
      rw [hnode_val]
  have hind : ∀ {a b : {b : U.tree.Branch // U.tree.pieceOf b = i}},
      ((AN.nodeAdjacency U.tree.bubbleNode).induce {b | U.tree.pieceOf b = i}).Walk a b →
      b = ⟨U.tree.main i, U.tree.main_piece i⟩ →
      ∀ x ∈ AN.cylinderDomain U.tree.main U.tree.negEnd U.tree.posEnd i a.1,
        Joined (U.map i a.1 x) ((U.orbit i.succ).loop 0) := by
    intro a b walk
    induction walk with
    | nil =>
      intro hb x hx
      subst hb
      rw [AN.cylinderDomain, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hx
      exact hmain_join x hx.1 hx.2
    | cons hadj _ ih =>
      intro hb x hx
      obtain ⟨x₂, hx₂, hj⟩ := hstep hadj x hx
      exact hj.trans (ih hb x₂ hx₂)
  exact hind w rfl OnePoint.infty (by rw [AN.cylinderDomain, if_neg hne]; trivial)

/-! ### Folding bubble spheres onto a cap and inductive cap sequence -/

/-- Graft a list of bubble branches of piece `i` onto a cap `E` of `(U.orbit i.succ).loop`. -/
def graftBubbleList {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (i : Fin k)
    (T : TriangleChart) :
    (bs : List U.tree.Branch) →
    (∀ c ∈ bs, U.tree.pieceOf c = i ∧ c ≠ U.tree.main i) →
    Cap (fun z => (U.orbit i.succ).loop (turn.symm z)) →
    Cap (fun z => (U.orbit i.succ).loop (turn.symm z))
  | [], _, E => E
  | c :: cs, hcs, E =>
    let hc := hcs c (List.mem_cons_self _ _)
    let f : C(AN.RiemannSphere, X) := ⟨U.map i c, continuous_bubble_uncapped U i c hc.1 hc.2⟩
    have hj_end : Joined (f OnePoint.infty) ((U.orbit i.succ).loop 0) :=
      joined_bubble_to_posOrbit U i c hc.1 hc.2
    have hj_cap : Joined ((U.orbit i.succ).loop 0) (E.val ⟨0, by simp⟩) := by
      have h0 : E.val (boundaryPoint (turn (0 : AN.FloerTime))) = (U.orbit i.succ).loop 0 := by
        rw [E.property]; dsimp only; rw [Homeomorph.symm_apply_apply]
      have hmem : ∀ s : unitInterval,
          ‖((1 - (s : ℝ) : ℝ) : ℂ) * (boundaryPoint (turn (0 : AN.FloerTime))).val‖ ≤ 1 := fun s => by
        have hb1 : ‖(boundaryPoint (turn (0 : AN.FloerTime))).val‖ = 1 :=
          (turn (0 : AN.FloerTime)).property
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2),
          hb1, mul_one]
        linarith only [s.2.1]
      have hrad : Joined (E.val (boundaryPoint (turn (0 : AN.FloerTime)))) (E.val ⟨0, by simp⟩) :=
        ⟨{
          toFun := fun s => E.val ⟨((1 - (s : ℝ) : ℝ) : ℂ) * (boundaryPoint (turn (0 : AN.FloerTime))).val, hmem s⟩
          continuous_toFun := E.val.continuous.comp (Continuous.subtype_mk
            ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
              continuous_const) hmem)
          source' := by
            change E.val ⟨((1 - (0 : ℝ) : ℝ) : ℂ) * _, _⟩ = _
            congr 1; apply Subtype.ext; simp
          target' := by
            change E.val ⟨((1 - (1 : ℝ) : ℝ) : ℂ) * _, _⟩ = _
            congr 1; apply Subtype.ext; simp }⟩
      rwa [h0] at hrad
    let β : Path (f OnePoint.infty) (E.val ⟨0, by simp⟩) := (hj_end.trans hj_cap).somePath
    graftBubbleList U i T cs (fun d hd => hcs d (List.mem_cons_of_mem c hd))
      (graftBubbleSphere T E f β)

theorem graftBubbleList_homology {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (i : Fin k) (T : TriangleChart)
    (bs : List U.tree.Branch)
    (hbs : ∀ c ∈ bs, U.tree.pieceOf c = i ∧ c ≠ U.tree.main i)
    (E : Cap (fun z => (U.orbit i.succ).loop (turn.symm z))) :
    (triangleCap T (graftBubbleList U i T bs hbs E)).chain - (triangleCap T E).chain -
      (bs.map (fun c => AN.sphereChain (U.map i c))).sum ∈
      AN.FloerCap.boundaries X := by
  induction bs generalizing E with
  | nil =>
    simp only [graftBubbleList, List.map_nil, List.sum_nil, sub_self, sub_zero]
    exact AddSubgroup.zero_mem _
  | cons c cs ih =>
    dsimp only [graftBubbleList, List.map_cons, List.sum_cons]
    set hc := hbs c (List.mem_cons_self _ _)
    set f : C(AN.RiemannSphere, X) := ⟨U.map i c, continuous_bubble_uncapped U i c hc.1 hc.2⟩
    let hcs' : ∀ d ∈ cs, U.tree.pieceOf d = i ∧ d ≠ U.tree.main i :=
      fun d hd => hbs d (List.mem_cons_of_mem c hd)
    set E' := graftBubbleSphere T E f _
    have h1 : (triangleCap T E').chain - (triangleCap T E).chain - AN.sphereChain (U.map i c) ∈
        AN.FloerCap.boundaries X := graftBubbleSphere_homology T E f _
    have h2 := ih hcs' E'
    have hsum : (triangleCap T (graftBubbleList U i T cs hcs' E')).chain - (triangleCap T E).chain -
        (AN.sphereChain (U.map i c) + (cs.map (fun d => AN.sphereChain (U.map i d))).sum) =
        ((triangleCap T (graftBubbleList U i T cs hcs' E')).chain - (triangleCap T E').chain -
          (cs.map (fun d => AN.sphereChain (U.map i d))).sum) +
        ((triangleCap T E').chain - (triangleCap T E).chain - AN.sphereChain (U.map i c)) := by
      abel
    rw [hsum]
    exact AddSubgroup.add_mem _ h2 h1

/-- Advance a cap across piece `i`: extend along the main cylinder and graft all bubble spheres of piece `i`. -/
def stepPieceCap {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart) (i : Fin k)
    (E : Cap (fun z => (U.orbit i.castSucc).loop (turn.symm z))) :
    Cap (fun z => (U.orbit i.succ).loop (turn.symm z)) :=
  let H := cylinderCollar (continuous_mainCylinderMap_uncapped U i)
    (continuous_uncappedOrbit_loop (U.orbit i.castSucc))
    (continuous_uncappedOrbit_loop (U.orbit i.succ))
    (U.asymptotic_neg i) (U.asymptotic_pos i)
  let E_cyl := extendCap H E
  let S : Finset U.tree.Branch :=
    Finset.univ.filter (fun c : U.tree.Branch => U.tree.pieceOf c = i ∧ c ≠ U.tree.main i)
  graftBubbleList U i T S.toList
    (fun _ hc => (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2) E_cyl

theorem stepPieceCap_homology {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart) (i : Fin k)
    (E : Cap (fun z => (U.orbit i.castSucc).loop (turn.symm z))) :
    (triangleCap T (stepPieceCap U T i E)).chain - (triangleCap T E).chain -
      U.tree.pieceChain U.map (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop i ∈
      AN.FloerCap.boundaries X := by
  unfold stepPieceCap AN.FloerCylinderTree.pieceChain
  dsimp only
  let H := cylinderCollar (continuous_mainCylinderMap_uncapped U i)
    (continuous_uncappedOrbit_loop (U.orbit i.castSucc))
    (continuous_uncappedOrbit_loop (U.orbit i.succ))
    (U.asymptotic_neg i) (U.asymptotic_pos i)
  let E_cyl := extendCap H E
  let S : Finset U.tree.Branch :=
    Finset.univ.filter (fun c : U.tree.Branch => U.tree.pieceOf c = i ∧ c ≠ U.tree.main i)
  let hS : ∀ c ∈ S.toList, U.tree.pieceOf c = i ∧ c ≠ U.tree.main i :=
    fun _ hc => (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2
  have h1 := extendCap_annulus_homology T (continuous_mainCylinderMap_uncapped U i)
    (continuous_uncappedOrbit_loop (U.orbit i.castSucc))
    (continuous_uncappedOrbit_loop (U.orbit i.succ))
    (U.asymptotic_neg i) (U.asymptotic_pos i) E
  have h2 := graftBubbleList_homology U i T S.toList hS E_cyl
  have hsum_eq : (S.toList.map (fun c => AN.sphereChain (U.map i c))).sum =
      ∑ c ∈ S, AN.sphereChain (U.map i c) := by
    change (Multiset.map (fun c => AN.sphereChain (U.map i c)) (S.toList : Multiset _)).sum = _
    rw [Finset.coe_toList]; rfl
  rw [hsum_eq] at h2
  have hsplit : (triangleCap T (graftBubbleList U i T S.toList hS E_cyl)).chain -
      (triangleCap T E).chain -
      (AN.annulusChain (AN.compactifiedCylinderMap (U.tree.mainCylinderMap U.map i)
        (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop) +
        ∑ c ∈ S, AN.sphereChain (U.map i c)) =
      ((triangleCap T (graftBubbleList U i T S.toList hS E_cyl)).chain -
        (triangleCap T E_cyl).chain - ∑ c ∈ S, AN.sphereChain (U.map i c)) +
      ((triangleCap T E_cyl).chain - (triangleCap T E).chain -
        AN.annulusChain (AN.compactifiedCylinderMap (U.tree.mainCylinderMap U.map i)
          (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop)) := by
    abel
  change (triangleCap T (graftBubbleList U i T S.toList hS E_cyl)).chain - (triangleCap T E).chain -
      (AN.annulusChain (AN.compactifiedCylinderMap (U.tree.mainCylinderMap U.map i)
        (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop) +
        ∑ c ∈ S, AN.sphereChain (U.map i c)) ∈
    AN.FloerCap.boundaries X
  rw [hsplit]
  exact AddSubgroup.add_mem _ h2 h1

/-- Inductive sequence of caps `capSeq U T E₀ j` along `j = 0, ..., k` starting from `E₀` at `j = 0`. -/
def capSeqAux {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart)
    (E₀ : Cap (fun z => (U.orbit 0).loop (turn.symm z))) :
    (j : ℕ) → (hj : j ≤ k) → Cap (fun z => (U.orbit ⟨j, Nat.lt_succ_of_le hj⟩).loop (turn.symm z))
  | 0, _ => E₀
  | j + 1, hj =>
    have hj' : j < k := Nat.lt_of_succ_le hj
    stepPieceCap U T ⟨j, hj'⟩ (capSeqAux U T E₀ j (le_of_lt hj'))

def capSeq {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart)
    (E₀ : Cap (fun z => (U.orbit 0).loop (turn.symm z))) (j : Fin (k + 1)) :
    Cap (fun z => (U.orbit j).loop (turn.symm z)) :=
  capSeqAux U T E₀ j.val (Nat.le_of_lt_succ j.isLt)

theorem capSeq_zero {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart)
    (E₀ : Cap (fun z => (U.orbit 0).loop (turn.symm z))) :
    capSeq U T E₀ 0 = E₀ := rfl

theorem capSeq_succ {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart)
    (E₀ : Cap (fun z => (U.orbit 0).loop (turn.symm z))) (i : Fin k) :
    capSeq U T E₀ i.succ = stepPieceCap U T i (capSeq U T E₀ i.castSucc) := rfl

theorem capSeq_step_homology {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart)
    (E₀ : Cap (fun z => (U.orbit 0).loop (turn.symm z))) (i : Fin k) :
    (triangleCap T (capSeq U T E₀ i.succ)).chain -
      (triangleCap T (capSeq U T E₀ i.castSucc)).chain -
      U.tree.pieceChain U.map (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop i ∈
      AN.FloerCap.boundaries X := by
  rw [capSeq_succ]
  exact stepPieceCap_homology U T i (capSeq U T E₀ i.castSucc)

theorem fin_sum_sub {G : Type*} [AddCommGroup G] :
    ∀ {k : ℕ} (f : Fin (k + 1) → G),
      (∑ i : Fin k, (f i.succ - f i.castSucc)) = f (Fin.last k) - f 0
  | 0, f => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [fin_sum_sub (fun j => f j.castSucc)]
    change (f (Fin.last k).castSucc - f 0) + (f (Fin.last (k + 1)) - f (Fin.last k).castSucc) =
      f (Fin.last (k + 1)) - f 0
    abel

theorem capSeq_telescope {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (U : UncappedFloerTrajectory σ γm γp k) (T : TriangleChart)
    (E₀ : Cap (fun z => (U.orbit 0).loop (turn.symm z))) :
    (triangleCap T (capSeq U T E₀ (Fin.last k))).chain -
      (triangleCap T E₀).chain -
      ∑ i : Fin k, U.tree.pieceChain U.map
        (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop i ∈
      AN.FloerCap.boundaries X := by
  have hsum : ∀ i : Fin k,
      (triangleCap T (capSeq U T E₀ i.succ)).chain -
        (triangleCap T (capSeq U T E₀ i.castSucc)).chain -
        U.tree.pieceChain U.map (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop i ∈
        AN.FloerCap.boundaries X := capSeq_step_homology U T E₀
  have htot := AddSubgroup.sum_mem (AN.FloerCap.boundaries X)
    (fun i (_ : i ∈ Finset.univ) => hsum i)
  have htel : ∑ i : Fin k, ((triangleCap T (capSeq U T E₀ i.succ)).chain -
        (triangleCap T (capSeq U T E₀ i.castSucc)).chain -
        U.tree.pieceChain U.map (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop i) =
      (triangleCap T (capSeq U T E₀ (Fin.last k))).chain - (triangleCap T E₀).chain -
        ∑ i : Fin k, U.tree.pieceChain U.map
          (U.orbit i.castSucc).angleLoop (U.orbit i.succ).angleLoop i := by
    rw [Finset.sum_sub_distrib, fin_sum_sub (fun j : Fin (k + 1) =>
      (triangleCap T (capSeq U T E₀ j)).chain), capSeq_zero]
  rwa [htel] at htot

/-! ### Reduction of `Nonempty (CappedLimitLift T)` to the single global homology equation -/

private theorem floerCap_cast_chain {γ₁ γ₂ : AN.FloerTime → X} (h : γ₁ = γ₂)
    (D : AN.FloerCap γ₁) : (h ▸ D : AN.FloerCap γ₂).chain = D.chain := by
  subst h; rfl

theorem cappedLimitLift_of_global_homology
    [FiniteDimensional ℝ E]
    {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
    {S : FloerMarkedSeq D x} (T : FloerLimitData S)
    (Dm : AN.FloerCap γm.loop) (hDm : Dm.toClass = γm.cap)
    (Dp : AN.FloerCap γp.loop) (hDp : Dp.toClass = γp.cap)
    (hglobal : Dp.chain - Dm.chain -
      ∑ i : Fin T.k, T.limit.tree.pieceChain T.limit.map
        (T.limit.orbit i.castSucc).angleLoop (T.limit.orbit i.succ).angleLoop i ∈
      AN.FloerCap.boundaries X) :
    Nonempty (CappedLimitLift T) := by
  let Tc : TriangleChart := canonicalTriangleChart
  let Dm_cast : AN.FloerCap (T.limit.orbit 0).loop := T.limit.orbit_first_loop.symm ▸ Dm
  let Dp_cast : AN.FloerCap (T.limit.orbit (Fin.last T.k)).loop := T.limit.orbit_last_loop.symm ▸ Dp
  let E₀ : Cap (fun z => (T.limit.orbit 0).loop (turn.symm z)) := toCap Tc Dm_cast
  have hE₀_chain : (triangleCap Tc E₀).chain = Dm.chain := by
    dsimp only [E₀]
    rw [triangleCap_toCap_chain Tc Dm_cast, floerCap_cast_chain T.limit.orbit_first_loop.symm Dm]
  have hloop_turn : ∀ j : Fin (T.k + 1),
      (fun t => (T.limit.orbit j).loop (turn.symm (turn t))) = (T.limit.orbit j).loop :=
    fun j => funext fun t => congrArg (T.limit.orbit j).loop (turn.symm_apply_apply t)
  let capOf : ∀ j : Fin (T.k + 1), AN.FloerCap (T.limit.orbit j).loop :=
    fun j => hloop_turn j ▸ triangleCap Tc (capSeq T.limit Tc E₀ j)
  have hcapOf_chain : ∀ j : Fin (T.k + 1),
      (capOf j).chain = (triangleCap Tc (capSeq T.limit Tc E₀ j)).chain :=
    fun j => floerCap_cast_chain (hloop_turn j) (triangleCap Tc (capSeq T.limit Tc E₀ j))
  -- At `j = Fin.last T.k`, `capOf (Fin.last T.k)` has the same class as `Dp_cast`!
  have hlast_diff : Dp_cast.chain - (capOf (Fin.last T.k)).chain ∈ AN.FloerCap.boundaries X := by
    have htel := capSeq_telescope T.limit Tc E₀
    rw [hE₀_chain, ← hcapOf_chain (Fin.last T.k)] at htel
    have hcast : Dp_cast.chain = Dp.chain := floerCap_cast_chain T.limit.orbit_last_loop.symm Dp
    rw [hcast]
    have hsub : Dp.chain - (capOf (Fin.last T.k)).chain =
        (Dp.chain - Dm.chain - ∑ i : Fin T.k, T.limit.tree.pieceChain T.limit.map
          (T.limit.orbit i.castSucc).angleLoop (T.limit.orbit i.succ).angleLoop i) -
        ((capOf (Fin.last T.k)).chain - Dm.chain - ∑ i : Fin T.k, T.limit.tree.pieceChain T.limit.map
          (T.limit.orbit i.castSucc).angleLoop (T.limit.orbit i.succ).angleLoop i) := by
      abel
    rw [hsub]
    exact AddSubgroup.sub_mem _ hglobal htel
  let mkOrbit : ∀ j : Fin (T.k + 1), σ.Orbit (T.limit.line.vertex j) := fun j =>
    { loop := (T.limit.orbit j).loop
      smooth := (T.limit.orbit j).smooth
      ode := (T.limit.orbit j).ode
      cap := (capOf j).toClass }
  have horbit_first : cast (congrArg σ.Orbit T.limit.line.first) (mkOrbit 0) = γm := by
    rcases γm with ⟨lm, hsm, hom, cm⟩
    have hmain : ∀ (v : Fin (n + 1)) (hv : v = 0)
        (o : AN.FloerCappedOrbit M.symp (σ.hamiltonian (AN.FloerSimplex.vertex v)))
        (hl : o.loop = lm)
        (hc : (hl ▸ (Quotient.out o.cap) : AN.FloerCap lm).toClass = cm),
        cast (congrArg σ.Orbit hv) o = ⟨lm, hsm, hom, cm⟩ := by
      intro v hv o hl hc
      subst hv
      rcases o with ⟨lo, hso, hoo, co⟩
      dsimp only at hl hc
      subst hl
      have hco : co = cm := by
        rw [← hc]
        exact (Quotient.out_eq co).symm
      subst hco
      rfl
    refine hmain (T.limit.line.vertex 0) T.limit.line.first (mkOrbit 0) T.limit.orbit_first_loop ?_
    refine ((AN.FloerCap.toClass_eq_iff (T.limit.orbit_first_loop ▸ Quotient.out (mkOrbit 0).cap) Dm).mpr ?_).trans hDm
    rw [floerCap_cast_chain]
    have h1 : (Quotient.out (mkOrbit 0).cap).toClass = (capOf 0).toClass := Quotient.out_eq _
    have h2 : (Quotient.out (mkOrbit 0).cap).chain - (capOf 0).chain ∈ AN.FloerCap.boundaries X :=
      (AN.FloerCap.toClass_eq_iff _ _).mp h1
    change (Quotient.out (mkOrbit 0).cap).chain - Dm.chain ∈ AN.FloerCap.boundaries X
    have h3 : (capOf 0).chain = Dm.chain := by rw [hcapOf_chain 0, capSeq_zero, hE₀_chain]
    rwa [h3] at h2
  have horbit_last : cast (congrArg σ.Orbit T.limit.line.last) (mkOrbit (Fin.last T.k)) = γp := by
    rcases γp with ⟨lp, hsp, hop, cp⟩
    have hmain : ∀ (v : Fin (n + 1)) (hv : v = Fin.last n)
        (o : AN.FloerCappedOrbit M.symp (σ.hamiltonian (AN.FloerSimplex.vertex v)))
        (hl : o.loop = lp)
        (hc : (hl ▸ (Quotient.out o.cap) : AN.FloerCap lp).toClass = cp),
        cast (congrArg σ.Orbit hv) o = ⟨lp, hsp, hop, cp⟩ := by
      intro v hv o hl hc
      subst hv
      rcases o with ⟨lo, hso, hoo, co⟩
      dsimp only at hl hc
      subst hl
      have hco : co = cp := by
        rw [← hc]
        exact (Quotient.out_eq co).symm
      subst hco
      rfl
    refine hmain (T.limit.line.vertex (Fin.last T.k)) T.limit.line.last
      (mkOrbit (Fin.last T.k)) T.limit.orbit_last_loop ?_
    refine ((AN.FloerCap.toClass_eq_iff (T.limit.orbit_last_loop ▸ Quotient.out (mkOrbit (Fin.last T.k)).cap) Dp).mpr ?_).trans hDp
    rw [floerCap_cast_chain]
    have h1 : (Quotient.out (mkOrbit (Fin.last T.k)).cap).toClass = (capOf (Fin.last T.k)).toClass :=
      Quotient.out_eq _
    have h2 : (Quotient.out (mkOrbit (Fin.last T.k)).cap).chain - (capOf (Fin.last T.k)).chain ∈
        AN.FloerCap.boundaries X := (AN.FloerCap.toClass_eq_iff _ _).mp h1
    have h3 : (capOf (Fin.last T.k)).chain - Dp.chain ∈ AN.FloerCap.boundaries X := by
      have hcast : Dp_cast.chain = Dp.chain := floerCap_cast_chain T.limit.orbit_last_loop.symm Dp
      rw [hcast] at hlast_diff
      have hneg := AddSubgroup.neg_mem _ hlast_diff
      rwa [neg_sub] at hneg
    have hadd := AddSubgroup.add_mem _ h2 h3
    have hsimp : ((Quotient.out (mkOrbit (Fin.last T.k)).cap).chain - (capOf (Fin.last T.k)).chain) +
        ((capOf (Fin.last T.k)).chain - Dp.chain) =
        (Quotient.out (mkOrbit (Fin.last T.k)).cap).chain - Dp.chain := by abel
    rwa [hsimp] at hadd
  refine ⟨{
    building :=
      { orbit := mkOrbit
        orbit_first := horbit_first
        orbit_last := horbit_last
        map := T.limit.map
        map_smooth := T.limit.map_smooth
        map_node := T.limit.map_node
        asymptotic_neg := T.limit.asymptotic_neg
        asymptotic_pos := T.limit.asymptotic_pos
        finite_energy := T.limit.finite_energy
        homology := by
          intro i D₀ D₁ hD₀ hD₁
          have h0 : D₀.chain - (capOf i.castSucc).chain ∈ AN.FloerCap.boundaries X :=
            (AN.FloerCap.toClass_eq_iff D₀ (capOf i.castSucc)).mp hD₀
          have h1 : D₁.chain - (capOf i.succ).chain ∈ AN.FloerCap.boundaries X :=
            (AN.FloerCap.toClass_eq_iff D₁ (capOf i.succ)).mp hD₁
          have hstep := capSeq_step_homology T.limit Tc E₀ i
          rw [← hcapOf_chain i.succ, ← hcapOf_chain i.castSucc] at hstep
          have hcomb : D₁.chain - D₀.chain -
              T.limit.tree.pieceChain T.limit.map
                (mkOrbit i.castSucc).angleLoop (mkOrbit i.succ).angleLoop i =
              (D₁.chain - (capOf i.succ).chain) - (D₀.chain - (capOf i.castSucc).chain) +
                ((capOf i.succ).chain - (capOf i.castSucc).chain -
                  T.limit.tree.pieceChain T.limit.map
                    (T.limit.orbit i.castSucc).angleLoop (T.limit.orbit i.succ).angleLoop i) := by
            abel
          rw [hcomb]
          exact AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ h1 h0) hstep }
    map_eq := rfl
    orbit_loop_eq := fun _ => rfl }⟩

end PieceConnectivity

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.InductiveCaps
end
