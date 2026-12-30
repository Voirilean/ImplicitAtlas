import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.Basic

/-!
# Connected period data, `capIso : capChangeGroup X ≃+ sphereGroup D x`, and Morse–Smale pair

Constructs (independently of `MorseRevisedBReadout.label_complete` and `Bm 0`):
1. `goodMorseSmalePair`: existence of a Morse–Smale pair `(J, H₀, gradient, smale)` on any closed
   symplectic manifold `M`, directly from mainline `MorseComparison.proved`.
2. `h2ToFloer`: canonical injective group homomorphism
   `GW.H₂ X →+ AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X` induced by `chainToFloer`,
   sending `gluedClass D v u` to `mk (triangleCap T v).chain - mk (triangleCap T u).chain`.
3. `gluedClass_based_path_invariant`: invariance of spherical `gluedClass` under change of
   basepoint along a continuous path, via `prism_formula` boundary cancellation.
4. `capIsoOfConnected`: canonical additive isomorphism `capChangeGroup X ≃+ sphereGroup D x` on any
   connected manifold `X`, proved via the explicit inverse of `AN.sphereParam` on the open
   `2`-simplex.
5. `triangle_recaps_of_connected`: exact equivalence
   `Recaps D (capIso b) p.val q.val ↔ Recapped b (toANOrbit T hT p) (toANOrbit T hT q)`.
6. `connectedPeriodPackage`: bundles `(D, T, hT, x, c, a, hc, ha, capIso, triangle_recaps, J, H₀, F, hSmale)`
   from `CappedGeometryAll` and `MorseComparison.proved`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

local instance (priority := high) {Y : Type} : AddCommGroup (AN.FloerCap.Chains Y) :=
  FreeAbelianGroup.addCommGroup _

local instance (priority := high) {Y : Type} : AddGroup (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddGroup

local instance (priority := high) {Y : Type} : AddMonoid (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddMonoid

local instance (priority := high) {Y : Type} : AddZeroClass (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddZeroClass

local instance (priority := high) {Y : Type} : Add (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAdd

local instance (priority := high) {Y : Type} : Sub (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toSub

local instance (priority := high) {Y : Type} : Neg (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toNeg

local instance (priority := high) {Y : Type} : AddCommMagma (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddCommMagma

/-! ## Part 1: Morse–Smale pair on any closed symplectic manifold -/

/-- Every closed symplectic manifold admits at least one compatible almost complex structure `J`,
Morse function `H₀`, and Morse–Smale gradient flow `F` (from mainline `MorseComparison.proved`). -/
theorem goodMorseSmalePair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) :
    MC.GoodPairStatement M :=
  (ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.proved E X M).1.1

/-! ## Part 2: Connected manifolds are path-connected -/

private lemma joined_chart_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (z : X) :
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ U, Joined z w := by
  let e := chartAt E z
  have hz : e z ∈ e.target := e.map_source (mem_chart_source E z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) hz
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e z) r,
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨mem_chart_source E z, Metric.mem_ball_self hr⟩, fun w hw => ?_⟩
  have hconv : Convex ℝ (Metric.ball (e z) r) := convex_ball (e z) r
  let γE : Path (e z) (e w) :=
    { toFun := fun t => (1 - (t : ℝ)) • e z + (t : ℝ) • e w
      continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
      source' := by simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      target' := by simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] }
  have hγE_mem : ∀ t : unitInterval, γE t ∈ e.target := fun t =>
    hball (hconv (Metric.mem_ball_self hr) hw.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring))
  refine ⟨{ toFun := fun t => e.symm (γE t)
            continuous_toFun := e.continuousOn_symm.comp_continuous γE.continuous hγE_mem
            source' := by
              change e.symm (γE 0) = z
              rw [γE.source]
              exact e.left_inv (mem_chart_source E z)
            target' := by
              change e.symm (γE 1) = w
              rw [γE.target]
              exact e.left_inv hw.1 }⟩

theorem joined_of_connected_charted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X] (x y : X) :
    Joined x y := by
  let S : Set X := {z | Joined x z}
  have hopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hUo, hzU, hU⟩ := joined_chart_ball (E := E) z
    exact ⟨U, fun w hw => hz.trans (hU w hw), hUo, hzU⟩
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hUo, hzU, hU⟩ := joined_chart_ball (E := E) z
    exact ⟨U, fun w hw hxw => hz (hxw.trans (hU w hw).symm), hUo, hzU⟩
  have hne : S.Nonempty := ⟨x, Joined.refl x⟩
  have huniv : S = Set.univ := (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  have hy : y ∈ S := huniv.symm ▸ mem_univ y
  exact hy

/-! ## Part 3: Canonical injective map `h2ToFloer : GW.H₂ X →+ FloerCap.Chains X ⧸ boundaries X` -/

section HomologyMap

variable {X : Type} [TopologicalSpace X]

/-- Injective group homomorphism `GW.H₂ X →+ AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X`
induced by `chainToFloer`. -/
def h2ToFloer : GW.H₂ X →+ AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X :=
  QuotientAddGroup.lift ((relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype).toAddSubgroup
    ((QuotientAddGroup.mk' (AN.FloerCap.boundaries X)).comp
      (chainToFloer.comp (relCycles (∅ : Set X) 2).subtype.toAddMonoidHom))
    (by
      intro c hc
      change QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (chainToFloer c.val) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact (mem_relBoundaries_iff_mem_floerBoundaries c.val).mp hc)

theorem h2ToFloer_relClass (c : Chain 2 X) (hc : c ∈ relCycles (∅ : Set X) 2) :
    h2ToFloer (relClass c hc) = QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (chainToFloer c) :=
  rfl

theorem h2ToFloer_injective : Function.Injective (h2ToFloer (X := X)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (chainToFloer c) = 0 at ha
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ha
  have hbd : c ∈ relBoundaries (∅ : Set X) 2 :=
    (mem_relBoundaries_iff_mem_floerBoundaries c).mpr ha
  exact (Submodule.Quotient.mk_eq_zero _).mpr hbd

private def bdryCircleMap : C(ℝ, CappingDisk) where
  toFun s := boundaryPoint (circleModel (Circle.exp (2 * Real.pi * s)))
  continuous_toFun :=
    (Continuous.subtype_mk continuous_subtype_val _).comp
      (circleModel.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))

private def realSeg (a b : ℝ) : Simplex 1 ℝ where
  toFun p := a * p.1 0 + b * p.1 1
  continuous_toFun :=
    (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))

private def realTri (a b c : ℝ) : Simplex 2 ℝ where
  toFun p := a * p.1 0 + b * p.1 1 + c * p.1 2
  continuous_toFun :=
    ((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
      (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))

private lemma realTri_boundary (a b c : ℝ) :
    boundary 2 (Finsupp.single (realTri a b c) 1) =
      Finsupp.single (realSeg b c) 1 - Finsupp.single (realSeg a c) 1 +
        Finsupp.single (realSeg a b) 1 := by
  have hf0 : (realTri a b c).comp (faceMap 1 0) = realSeg b c := by
    refine ContinuousMap.ext fun p => ?_
    change a * 0 + b * p.1 0 + c * p.1 1 = b * p.1 0 + c * p.1 1
    ring
  have hf1 : (realTri a b c).comp (faceMap 1 1) = realSeg a c := by
    refine ContinuousMap.ext fun p => ?_
    change a * p.1 0 + b * 0 + c * p.1 1 = a * p.1 0 + c * p.1 1
    ring
  have hf2 : (realTri a b c).comp (faceMap 1 2) = realSeg a b := by
    refine ContinuousMap.ext fun p => ?_
    change a * p.1 0 + b * p.1 1 + c * 0 = a * p.1 0 + b * p.1 1
    ring
  change boundaryPos 1 (Finsupp.single (realTri a b c) 1) = _
  rw [boundaryPos_single, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
    show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg]
  abel

private def realBdryFiller : Chain 2 ℝ :=
  Finsupp.single (realTri 0 (1 / 3) (2 / 3)) 1 +
    Finsupp.single (realTri 0 (2 / 3) 1) 1 -
    Finsupp.single (realTri (2 / 3) 1 (2 / 3)) 1 -
    Finsupp.single (realTri (2 / 3) (2 / 3) (2 / 3)) 1

private lemma boundary_realBdryFiller :
    boundary 2 realBdryFiller =
      Finsupp.single (realSeg (1 / 3) (2 / 3)) 1 - Finsupp.single (realSeg 1 (2 / 3)) 1 +
        Finsupp.single (realSeg 0 (1 / 3)) 1 - Finsupp.single (realSeg 0 1) 1 := by
  simp only [realBdryFiller, map_sub, map_add, realTri_boundary]
  abel

private def localDiskChainOfChart (T : TriangleChart) : DiskChain where
  chain := Finsupp.single (chartSimplex T) 1 - pushChain bdryCircleMap 2 realBdryFiller
  oriented := by
    have hbd_chart : boundary 2 (Finsupp.single (chartSimplex T) 1) =
        pushChain bdryCircleMap 1
          (Finsupp.single (realSeg (1 / 3) (2 / 3)) 1 - Finsupp.single (realSeg 1 (2 / 3)) 1 +
            Finsupp.single (realSeg 0 (1 / 3)) 1) := by
      have hf0 : (chartSimplex T).comp (faceMap 1 0) = bdryCircleMap.comp (realSeg (1 / 3) (2 / 3)) := by
        refine ContinuousMap.ext fun p => ?_
        have hsum : p.1 0 + p.1 1 = 1 := by
          have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
        have h1 : (stdToFloer2 (faceMap 1 0 p)).1 1 = 1 := by
          change p.1 0 + p.1 1 = 1; exact hsum
        have h0 : (stdToFloer2 (faceMap 1 0 p)).1 0 = p.1 1 := rfl
        refine (T.second (stdToFloer2 (faceMap 1 0 p)) h1).trans ?_
        rw [h0, turn_real]
        congr 4
        change (1 + p.1 1) / 3 = (1 / 3) * p.1 0 + (2 / 3) * p.1 1
        linarith only [hsum]
      have hf1 : (chartSimplex T).comp (faceMap 1 1) = bdryCircleMap.comp (realSeg 1 (2 / 3)) := by
        refine ContinuousMap.ext fun p => ?_
        have hsum : p.1 0 + p.1 1 = 1 := by
          have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
        have heq : (stdToFloer2 (faceMap 1 1 p)).1 0 = (stdToFloer2 (faceMap 1 1 p)).1 1 := by
          change p.1 1 = 0 + p.1 1; ring
        have h0 : (stdToFloer2 (faceMap 1 1 p)).1 0 = p.1 1 := rfl
        refine (T.third (stdToFloer2 (faceMap 1 1 p)) heq).trans ?_
        rw [h0, turn_real]
        congr 4
        change 1 - p.1 1 / 3 = 1 * p.1 0 + (2 / 3) * p.1 1
        linarith only [hsum]
      have hf2 : (chartSimplex T).comp (faceMap 1 2) = bdryCircleMap.comp (realSeg 0 (1 / 3)) := by
        refine ContinuousMap.ext fun p => ?_
        have h0 : (stdToFloer2 (faceMap 1 2 p)).1 0 = 0 := rfl
        have h1 : (stdToFloer2 (faceMap 1 2 p)).1 1 = p.1 1 := by
          change p.1 1 + 0 = p.1 1; ring
        refine (T.first (stdToFloer2 (faceMap 1 2 p)) h0).trans ?_
        rw [h1, turn_real]
        congr 4
        change p.1 1 / 3 = 0 * p.1 0 + (1 / 3) * p.1 1
        ring
      change boundaryPos 1 (Finsupp.single (chartSimplex T) 1) = _
      rw [boundaryPos_single, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
        show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg,
        map_sub, map_add, pushChain_single]
      abel
    have hrim : bdryCircleMap.comp (realSeg 0 1) = rim := by
      refine ContinuousMap.ext fun p => ?_
      change boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (0 * p.1 0 + 1 * p.1 1)))) =
        boundaryPoint (circleModel (Circle.exp (2 * Real.pi * p.1 1)))
      rw [zero_mul, one_mul, zero_add]
    rw [map_sub, hbd_chart, boundary_pushChain, boundary_realBdryFiller]
    simp only [map_sub, map_add, pushChain_single, hrim]
    abel

/-- On any glued cap class `gluedClass D v u`, `h2ToFloer` evaluates to the difference of the
corresponding `triangleCap` chains modulo `AN.FloerCap.boundaries X`. -/
theorem h2ToFloer_gluedClass (D : DiskChain) (T : TriangleChart) {γ : LoopCircle → X}
    (u v : Cap γ) :
    h2ToFloer (gluedClass D v u) =
      QuotientAddGroup.mk (triangleCap T v).chain - QuotientAddGroup.mk (triangleCap T u).chain := by
  let DT := localDiskChainOfChart T
  rw [gluedClass_indep D DT v u, gluedClass, h2ToFloer_relClass]
  have hcomp_eq : v.val.comp bdryCircleMap = u.val.comp bdryCircleMap := by
    refine ContinuousMap.ext fun s => ?_
    exact (v.property _).trans (u.property _).symm
  have hdisk : diskChain DT v - diskChain DT u =
      Finsupp.single (v.val.comp (chartSimplex T)) 1 -
        Finsupp.single (u.val.comp (chartSimplex T)) 1 := by
    simp only [diskChain, DT, localDiskChainOfChart, map_sub, pushChain_single, ← pushChain_comp,
      hcomp_eq]
    abel
  have hchainV : chainToFloer (Finsupp.single (v.val.comp (chartSimplex T)) 1) =
      (triangleCap T v).chain := by
    rw [chainToFloer_single_one]
    congr 1
    funext q
    change v.val (T.param (stdToFloer2 (stdToFloer2.symm q))) = v.val (T.param q)
    rw [Homeomorph.apply_symm_apply]
  have hchainU : chainToFloer (Finsupp.single (u.val.comp (chartSimplex T)) 1) =
      (triangleCap T u).chain := by
    rw [chainToFloer_single_one]
    congr 1
    funext q
    change u.val (T.param (stdToFloer2 (stdToFloer2.symm q))) = u.val (T.param q)
    rw [Homeomorph.apply_symm_apply]
  rw [hdisk, map_sub, hchainV, hchainU, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_sub]

/-! ## Part 4: Basepoint invariance of spherical classes along paths -/

private lemma prism1_eq_of_eq_on_rim {Y : Type} [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × CappingDisk, Y))
    (heq : ∀ (t : unitInterval) (z : CappingDisk), z ∈ Set.range boundaryPoint → H₁ (t, z) = H₂ (t, z)) :
    prism1 H₁ (Finsupp.single rim 1) = prism1 H₂ (Finsupp.single rim 1) := by
  unfold prism1
  rw [lift_single_one, lift_single_one]
  have hterm : ∀ v : Fin 3 → Fin 2 × Bool, term H₁ rim v = term H₂ rim v := fun v => by
    refine ContinuousMap.ext fun p => ?_
    exact heq _ _ ⟨circleModel (Circle.exp (2 * Real.pi * (spaceCoord v p).1 1)), rfl⟩
  rw [hterm, hterm]

/-- Along any path `Joined x y`, every spherical class based at `y` equals a spherical class
based at `x` in `GW.H₂ X`. -/
theorem gluedClass_based_path_invariant (D : DiskChain) {x y : X} (hxy : Joined x y)
    (u : BasedDisk y) :
    ∃ u' : BasedDisk x, gluedClass D u' (constantCap x) = gluedClass D u (constantCap y) := by
  obtain ⟨γ⟩ := hxy
  -- Radial collar homotopy: at `t = 0`, disk is `u'` (collar `γ` on `1/2 ≤ ‖z‖ ≤ 1`, `u(2z)` on `‖z‖ ≤ 1/2`);
  -- at `t = 1`, disk is `u`; for all `z ∈ ∂D`, `H(t, z) = γ(t)`.
  let Hfun : unitInterval × CappingDisk → X := fun p =>
    let t : ℝ := p.1.val
    let r : ℝ := ‖p.2.val‖
    if h : 2 * r ≤ 1 + t then
      u.val ⟨((2 / (1 + t)) : ℝ) • p.2.val, by
        have ht : 0 ≤ t := p.1.2.1
        have hpos : 0 < 1 + t := by linarith only [ht]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
          div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith only [h]⟩
    else
      γ ⟨max 0 (min 1 (2 - 2 * r + t)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hH_cont : Continuous Hfun := by
    let S₁ : Set (unitInterval × CappingDisk) := {p | 2 * ‖p.2.val‖ ≤ 1 + (p.1 : ℝ)}
    let S₂ : Set (unitInterval × CappingDisk) := {p | 1 + (p.1 : ℝ) ≤ 2 * ‖p.2.val‖}
    have hS₁ : IsClosed S₁ :=
      isClosed_le (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
    have hS₂ : IsClosed S₂ :=
      isClosed_le (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
    let f₁ : unitInterval × CappingDisk → X := fun p =>
      let t : ℝ := p.1.val
      let s : ℝ := min 1 (2 / (1 + t))
      let w : ℂ := ((2 / (1 + t)) : ℝ) • p.2.val
      let w' : CappingDisk :=
        if hw : ‖w‖ ≤ 1 then ⟨w, hw⟩ else ⟨(‖w‖⁻¹ : ℝ) • w, by
          have hwpos : 0 < ‖w‖ := by linarith only [not_le.mp hw]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le), inv_mul_cancel₀ hwpos.ne']⟩
      u.val w'
    let f₂ : unitInterval × CappingDisk → X := fun p =>
      γ ⟨max 0 (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))),
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
    have hf₁_cont : ContinuousOn f₁ S₁ := by
      let g : S₁ → CappingDisk := fun p =>
        ⟨((2 / (1 + (p.1.1 : ℝ))) : ℝ) • p.1.2.val, by
          have ht : 0 ≤ (p.1.1 : ℝ) := p.1.1.2.1
          have hpos : 0 < 1 + (p.1.1 : ℝ) := by linarith only [ht]
          have hp' : 2 * ‖p.1.2.val‖ ≤ 1 + (p.1.1 : ℝ) := p.2
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
            div_mul_eq_mul_div, div_le_iff₀ hpos]
          linarith only [hp']⟩
      have hg_cont : Continuous g := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.smul ?_ (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        refine continuous_const.div (continuous_const.add
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) ?_
        intro p
        have ht : 0 ≤ (p.1.1 : ℝ) := p.1.1.2.1
        linarith only [ht]
      rw [continuousOn_iff_continuous_restrict]
      refine (u.val.continuous.comp hg_cont).congr fun p => ?_
      have hnorm : ‖((2 / (1 + (p.1.1 : ℝ))) : ℝ) • p.1.2.val‖ ≤ 1 := (g p).2
      change u.val (g p) = f₁ p.1
      simp only [f₁, dif_pos hnorm]
      rfl
    have hf₂_cont : Continuous f₂ := by
      refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
      refine continuous_const.max (continuous_const.min ?_)
      exact (continuous_const.sub (continuous_const.mul
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).add
        (continuous_subtype_val.comp continuous_fst)
    have hEq1 : ∀ p ∈ S₁, Hfun p = f₁ p := fun p hp => by
      have hp' : 2 * ‖p.2.val‖ ≤ 1 + (p.1 : ℝ) := hp
      have hnorm : ‖((2 / (1 + (p.1 : ℝ))) : ℝ) • p.2.val‖ ≤ 1 := by
        have ht : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have hpos : 0 < 1 + (p.1 : ℝ) := by linarith only [ht]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
          div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith only [hp']
      simp only [Hfun, f₁, dif_pos hp', dif_pos hnorm]
    have hEq2 : ∀ p ∈ S₂, Hfun p = f₂ p := fun p hp => by
      by_cases h1 : 2 * ‖p.2.val‖ ≤ 1 + (p.1 : ℝ)
      · have heq : 2 * ‖p.2.val‖ = 1 + (p.1 : ℝ) := le_antisymm h1 hp
        have ht : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have hpos : 0 < 1 + (p.1 : ℝ) := by linarith only [ht]
        have hnorm : ‖((2 / (1 + (p.1 : ℝ))) : ℝ) • p.2.val‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le),
            div_mul_eq_mul_div, heq, div_self hpos.ne']
        have hbd : Hfun p = y := by
          simp only [Hfun, dif_pos h1]
          exact u.property ⟨((2 / (1 + (p.1 : ℝ))) : ℝ) • p.2.val, hnorm⟩
        have hf2_eq : f₂ p = y := by
          have hval : max (0 : ℝ) (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))) = 1 := by
            rw [heq, show (2 - (1 + (p.1 : ℝ)) + (p.1 : ℝ)) = 1 by ring]
            norm_num
          change γ ⟨max 0 (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))), _⟩ = y
          have hsub : (⟨max 0 (min 1 (2 - 2 * ‖p.2.val‖ + (p.1 : ℝ))),
              ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : unitInterval) = 1 :=
            Subtype.ext hval
          rw [hsub]
          exact γ.target
        exact hbd.trans hf2_eq.symm
      · simp only [Hfun, f₂, dif_neg h1]
    have hc1 : ContinuousOn Hfun S₁ := hf₁_cont.congr hEq1
    have hc2 : ContinuousOn Hfun S₂ := hf₂_cont.continuousOn.congr hEq2
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : Hfun ⁻¹' C = (S₁ ∩ Hfun ⁻¹' C) ∪ (S₂ ∩ Hfun ⁻¹' C) := by
      ext p
      simp only [mem_union, mem_inter_iff, mem_preimage]
      constructor
      · intro hp
        rcases le_total (2 * ‖p.2.val‖) (1 + (p.1 : ℝ)) with h | h
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
      · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
    rw [hpre]
    exact (hc1.preimage_isClosed_of_isClosed hS₁ hC).union (hc2.preimage_isClosed_of_isClosed hS₂ hC)
  let H : C(unitInterval × CappingDisk, X) := ⟨Hfun, hH_cont⟩
  let Hc : C(unitInterval × CappingDisk, X) :=
    ⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩
  have hH_bdry : ∀ (t : unitInterval) (z : CappingDisk), z ∈ Set.range boundaryPoint →
      H (t, z) = γ t := by
    rintro t z ⟨w, rfl⟩
    have hw : ‖(boundaryPoint w).val‖ = 1 := w.property
    change Hfun (t, boundaryPoint w) = γ t
    by_cases h1 : 2 * ‖(boundaryPoint w).val‖ ≤ 1 + (t : ℝ)
    · have ht1 : (t : ℝ) = 1 := by linarith only [hw, h1, t.2.2]
      have ht_eq : t = 1 := Subtype.ext ht1
      simp only [Hfun, dif_pos h1]
      have hsc : ((2 / (1 + (t : ℝ))) : ℝ) • (boundaryPoint w).val = (boundaryPoint w).val := by
        rw [ht1]; norm_num
      have hsub : (⟨((2 / (1 + (t : ℝ))) : ℝ) • (boundaryPoint w).val,
          by rw [hsc]; exact (boundaryPoint w).2⟩ : CappingDisk) = boundaryPoint w :=
        Subtype.ext hsc
      rw [hsub, u.property w, ht_eq, γ.target]
    · simp only [Hfun, dif_neg h1, hw]
      have hval : max (0 : ℝ) (min 1 (2 - 2 * 1 + (t : ℝ))) = (t : ℝ) := by
        rw [show (2 - 2 * 1 + (t : ℝ)) = (t : ℝ) by ring, min_eq_right t.2.2, max_eq_right t.2.1]
      have hsub : (⟨max 0 (min 1 (2 - 2 * 1 + (t : ℝ))),
          ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : unitInterval) = t :=
        Subtype.ext hval
      rw [hsub]
  let u' : BasedDisk x :=
    ⟨⟨fun z => H (0, z), H.continuous.comp (continuous_const.prod_mk continuous_id)⟩,
      fun w => (hH_bdry 0 (boundaryPoint w) ⟨w, rfl⟩).trans γ.source⟩
  have hH0 : ∀ z, H (0, z) = u'.val z := fun _ => rfl
  have hH1 : ∀ z, H (1, z) = u.val z := fun z => by
    change Hfun (1, z) = u.val z
    have h1 : 2 * ‖z.val‖ ≤ 1 + ((1 : unitInterval) : ℝ) := by
      have hz := z.2
      change 2 * ‖z.val‖ ≤ 1 + 1
      linarith only [hz]
    simp only [Hfun, dif_pos h1]
    congr 1
    apply Subtype.ext
    change ((2 / (1 + 1 : ℝ)) : ℝ) • z.val = z.val
    norm_num
  have hHc0 : ∀ z, Hc (0, z) = (constantCap x).val z := fun _ => γ.source
  have hHc1 : ∀ z, Hc (1, z) = (constantCap y).val z := fun _ => γ.target
  have hp1 := LinearMap.congr_fun (prism_formula H u'.val u.val hH0 hH1) D.chain
  have hp2 := LinearMap.congr_fun (prism_formula Hc (constantCap x).val (constantCap y).val hHc0 hHc1) D.chain
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hp1 hp2
  have hbd : boundaryPos 1 D.chain = Finsupp.single rim 1 := D.oriented
  rw [hbd] at hp1 hp2
  have hpr : prism1 H (Finsupp.single rim 1) = prism1 Hc (Finsupp.single rim 1) :=
    prism1_eq_of_eq_on_rim H Hc (fun t z hz => hH_bdry t z hz)
  refine ⟨u', ?_⟩
  rw [gluedClass, gluedClass, relClass, relClass, Submodule.Quotient.eq]
  refine (mem_relBoundaries_empty_iff _).mpr ⟨prism2 Hc D.chain - prism2 H D.chain, ?_⟩
  rw [map_sub]
  change boundaryPos 2 (prism2 Hc D.chain) - boundaryPos 2 (prism2 H D.chain) =
    (diskChain D u' - diskChain D (constantCap x)) - (diskChain D u - diskChain D (constantCap y))
  have hsub : (boundaryPos 2 (prism2 Hc D.chain) + prism1 Hc (Finsupp.single rim 1)) -
      (boundaryPos 2 (prism2 H D.chain) + prism1 H (Finsupp.single rim 1)) =
      (diskChain D (constantCap y) - diskChain D (constantCap x)) -
      (diskChain D u - diskChain D u') := by
    rw [hp1, hp2]
    rfl
  rw [hpr] at hsub
  have hcancel : (boundaryPos 2 (prism2 Hc D.chain) + prism1 Hc (Finsupp.single rim 1)) -
      (boundaryPos 2 (prism2 H D.chain) + prism1 Hc (Finsupp.single rim 1)) =
      boundaryPos 2 (prism2 Hc D.chain) - boundaryPos 2 (prism2 H D.chain) := by abel
  rw [hcancel] at hsub
  rw [hsub]
  abel

/-! ## Part 5: Explicit homeomorphism inverse of `AN.sphereParam` -/

private def triGauge (q₀ q₁ : ℝ) : ℝ :=
  max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁)))

private lemma triGauge_nonneg (q₀ q₁ : ℝ) : 0 ≤ triGauge q₀ q₁ := by
  unfold triGauge
  have h1 : -3 * q₀ ≤ max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁))) := le_max_left _ _
  have h2 : 3 * q₁ ≤ max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 3 * (q₀ - q₁) ≤ max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith only [h1, h2, h3]

private lemma triGauge_smul {c : ℝ} (hc : 0 ≤ c) (q₀ q₁ : ℝ) :
    triGauge (c * q₀) (c * q₁) = c * triGauge q₀ q₁ := by
  unfold triGauge
  rw [show -3 * (c * q₀) = c * (-3 * q₀) by ring,
    show 3 * (c * q₁) = c * (3 * q₁) by ring,
    show 3 * (c * q₀ - c * q₁) = c * (3 * (q₀ - q₁)) by ring,
    mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

private lemma triGauge_le_six_max (q₀ q₁ : ℝ) :
    triGauge q₀ q₁ ≤ 6 * max |q₀| |q₁| := by
  have h0 : |q₀| ≤ max |q₀| |q₁| := le_max_left _ _
  have h1 : |q₁| ≤ max |q₀| |q₁| := le_max_right _ _
  have hnn : 0 ≤ max |q₀| |q₁| := le_trans (abs_nonneg q₀) h0
  have h0a := neg_le_abs q₀
  have h0b := le_abs_self q₀
  have h1a := neg_le_abs q₁
  have h1b := le_abs_self q₁
  unfold triGauge
  apply max_le
  · linarith only [h0, h0a, hnn]
  · apply max_le
    · linarith only [h1, h1b, hnn]
    · linarith only [h0, h1, h0b, h1a]

private lemma norm_le_triGauge (z : ℂ) : ‖z‖ ≤ (4 / 3 : ℝ) * triGauge z.im z.re := by
  have h1 : -3 * z.im ≤ triGauge z.im z.re := le_max_left _ _
  have h2 : 3 * z.re ≤ triGauge z.im z.re := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 3 * (z.im - z.re) ≤ triGauge z.im z.re := (le_max_right _ _).trans (le_max_right _ _)
  have hre : |z.re| ≤ (2 / 3 : ℝ) * triGauge z.im z.re := abs_le.mpr ⟨by linarith only [h1, h3], by linarith only [h2, triGauge_nonneg z.im z.re]⟩
  have him : |z.im| ≤ (2 / 3 : ℝ) * triGauge z.im z.re := abs_le.mpr ⟨by linarith only [h1, triGauge_nonneg z.im z.re], by linarith only [h2, h3]⟩
  have hnz : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
  linarith only [hre, him, hnz]

private def simplexGauge (p : AN.FloerSimplex 2) : ℝ :=
  triGauge (p.val 0 - 1 / 3) (p.val 1 - 2 / 3)

private lemma continuous_simplexGauge : Continuous simplexGauge := by
  unfold simplexGauge triGauge
  have h0 : Continuous (fun p : AN.FloerSimplex 2 => p.val 0 - 1 / 3) :=
    ((continuous_apply 0).comp continuous_subtype_val).sub continuous_const
  have h1 : Continuous (fun p : AN.FloerSimplex 2 => p.val 1 - 2 / 3) :=
    ((continuous_apply 1).comp continuous_subtype_val).sub continuous_const
  exact (continuous_const.mul h0).max ((continuous_const.mul h1).max (continuous_const.mul (h0.sub h1)))

private lemma simplexGauge_le_one (p : AN.FloerSimplex 2) : simplexGauge p ≤ 1 := by
  have h0 := (p.property.2 0).1
  have h1 := (p.property.2 1).2
  have h01 : p.val 0 ≤ p.val 1 := p.property.1 (by decide : (0 : Fin 2) ≤ 1)
  unfold simplexGauge triGauge
  apply max_le
  · linarith only [h0]
  · apply max_le
    · linarith only [h1]
    · linarith only [h01]

private lemma simplexGauge_eq_one_iff (p : AN.FloerSimplex 2) :
    simplexGauge p = 1 ↔ p.val 0 = 0 ∨ p.val 1 = 1 ∨ p.val 0 = p.val 1 := by
  have h0 := (p.property.2 0).1
  have h1 := (p.property.2 1).2
  have h01 : p.val 0 ≤ p.val 1 := p.property.1 (by decide : (0 : Fin 2) ≤ 1)
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have hlt : simplexGauge p < 1 := by
      unfold simplexGauge triGauge
      apply max_lt
      · have : 0 < p.val 0 := lt_of_le_of_ne h0 hne.1.symm
        linarith only [this]
      · apply max_lt
        · have : p.val 1 < 1 := lt_of_le_of_ne h1 hne.2.1
          linarith only [this]
        · have : p.val 0 < p.val 1 := lt_of_le_of_ne h01 hne.2.2
          linarith only [this]
    linarith only [h, hlt]
  · intro h
    refine le_antisymm (simplexGauge_le_one p) ?_
    unfold simplexGauge triGauge
    rcases h with h | h | h
    · exact le_trans (by linarith only [h]) (le_max_left _ _)
    · exact le_trans (by linarith only [h]) ((le_max_left _ _).trans (le_max_right _ _))
    · exact le_trans (by linarith only [h]) ((le_max_right _ _).trans (le_max_right _ _))

/-- Inverse of `AN.sphereParam` on `ℂ`, mapping `ℂ` continuously into the open interior of
`AN.FloerSimplex 2`. -/
private def sphereParamInv (z : ℂ) : AN.FloerSimplex 2 :=
  let m : ℝ := triGauge z.im z.re
  let q₀ : ℝ := z.im / (1 + m)
  let q₁ : ℝ := z.re / (1 + m)
  ⟨![q₀ + 1 / 3, q₁ + 2 / 3], by
    have hm : 0 ≤ m := triGauge_nonneg z.im z.re
    have hpos : 0 < 1 + m := by linarith only [hm]
    have h1 : -3 * z.im ≤ m := le_max_left _ _
    have h2 : 3 * z.re ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : 3 * (z.im - z.re) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hq0 : -3 * q₀ < 1 := by
      have : -3 * z.im < 1 + m := by linarith only [h1]
      change -3 * (z.im / (1 + m)) < 1
      rw [show -3 * (z.im / (1 + m)) = (-3 * z.im) / (1 + m) by ring]
      exact (div_lt_one hpos).mpr this
    have hq1 : 3 * q₁ < 1 := by
      have : 3 * z.re < 1 + m := by linarith only [h2]
      change 3 * (z.re / (1 + m)) < 1
      rw [show 3 * (z.re / (1 + m)) = (3 * z.re) / (1 + m) by ring]
      exact (div_lt_one hpos).mpr this
    have hq01 : 3 * (q₀ - q₁) < 1 := by
      have : 3 * (z.im - z.re) < 1 + m := by linarith only [h3]
      change 3 * (z.im / (1 + m) - z.re / (1 + m)) < 1
      rw [show 3 * (z.im / (1 + m) - z.re / (1 + m)) = (3 * (z.im - z.re)) / (1 + m) by ring]
      exact (div_lt_one hpos).mpr this
    constructor
    · intro i j hij
      fin_cases i
      · fin_cases j
        · exact le_rfl
        · change q₀ + 1 / 3 ≤ q₁ + 2 / 3
          linarith only [hq01]
      · fin_cases j
        · exact absurd hij (by decide)
        · exact le_rfl
    · intro i
      fin_cases i
      · simp; constructor <;> linarith only [hq0, hq1, hq01]
      · simp; constructor <;> linarith only [hq0, hq1, hq01]⟩

private lemma continuous_sphereParamInv : Continuous sphereParamInv := by
  have hm_cont : Continuous (fun z : ℂ => triGauge z.im z.re) := by
    unfold triGauge
    exact (continuous_const.mul Complex.continuous_im).max
      ((continuous_const.mul Complex.continuous_re).max
        (continuous_const.mul (Complex.continuous_im.sub Complex.continuous_re)))
  have hden : ∀ z : ℂ, 1 + triGauge z.im z.re ≠ 0 := fun z => by
    have := triGauge_nonneg z.im z.re
    linarith only [this]
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · change Continuous (fun z : ℂ => z.im / (1 + triGauge z.im z.re) + 1 / 3)
    exact (Complex.continuous_im.div (continuous_const.add hm_cont) hden).add continuous_const
  · change Continuous (fun z : ℂ => z.re / (1 + triGauge z.im z.re) + 2 / 3)
    exact (Complex.continuous_re.div (continuous_const.add hm_cont) hden).add continuous_const

private lemma simplexGauge_sphereParamInv (z : ℂ) :
    simplexGauge (sphereParamInv z) = triGauge z.im z.re / (1 + triGauge z.im z.re) := by
  have hm : 0 ≤ triGauge z.im z.re := triGauge_nonneg z.im z.re
  have hpos : 0 < 1 + triGauge z.im z.re := by linarith only [hm]
  have hinv_nonneg : 0 ≤ (1 + triGauge z.im z.re)⁻¹ := inv_nonneg.mpr hpos.le
  unfold simplexGauge sphereParamInv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, add_sub_cancel_right]
  rw [div_eq_inv_mul, div_eq_inv_mul, triGauge_smul hinv_nonneg, ← div_eq_inv_mul]

private lemma sphereParamInv_sphereParam {p : AN.FloerSimplex 2} (hp : simplexGauge p < 1) :
    sphereParamInv (((p.val 1 - 2 / 3 : ℝ) + (p.val 0 - 1 / 3 : ℝ) * Complex.I) /
      ((1 - simplexGauge p : ℝ) : ℂ)) = p := by
  set q₀ := p.val 0 - 1 / 3
  set q₁ := p.val 1 - 2 / 3
  set l := simplexGauge p
  have hl : 0 < 1 - l := by linarith only [hp]
  have hinv : 0 ≤ (1 - l)⁻¹ := inv_nonneg.mpr hl.le
  set z : ℂ := ((q₁ : ℂ) + (q₀ : ℂ) * Complex.I) / ((1 - l : ℝ) : ℂ)
  have hz_re : z.re = q₁ / (1 - l) := by
    simp only [z, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero]
  have hz_im : z.im = q₀ / (1 - l) := by
    simp only [z, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, zero_add]
  have hm : triGauge z.im z.re = l / (1 - l) := by
    rw [hz_im, hz_re, div_eq_inv_mul, div_eq_inv_mul, triGauge_smul hinv, ← div_eq_inv_mul]
    rfl
  have h1m : 1 + triGauge z.im z.re = 1 / (1 - l) := by
    rw [hm]
    field_simp [hl.ne']
  apply Subtype.ext
  funext i
  fin_cases i
  · change z.im / (1 + triGauge z.im z.re) + 1 / 3 = p.val 0
    rw [h1m, hz_im]
    field_simp [hl.ne']
    ring
  · change z.re / (1 + triGauge z.im z.re) + 2 / 3 = p.val 1
    rw [h1m, hz_re]
    field_simp [hl.ne']
    ring

private lemma coclosedCompact_complex_eq_cocompact :
    coclosedCompact ℂ = cocompact ℂ := by
  unfold coclosedCompact cocompact
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s => le_iInf fun hs => ?_
    exact iInf_le_of_le s (iInf_le_of_le hs.isClosed (iInf_le _ hs))
  · refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs => ?_
    exact iInf_le_of_le s (iInf_le _ hs)

private lemma continuous_sphereParam : Continuous AN.sphereParam := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : simplexGauge p < 1
  · have hev : ∀ᶠ q in 𝓝 p, simplexGauge q < 1 :=
      (isOpen_lt continuous_simplexGauge continuous_const).mem_nhds hp
    let g : AN.FloerSimplex 2 → AN.RiemannSphere := fun q =>
      OnePoint.some (((q.val 1 - 2 / 3 : ℝ) + (q.val 0 - 1 / 3 : ℝ) * Complex.I) /
        ((1 - simplexGauge q : ℝ) : ℂ))
    have hg : ContinuousAt g p := by
      refine (OnePoint.continuous_coe.continuousAt).comp ?_
      refine ContinuousAt.div ?_ ?_ ?_
      · refine ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)
        · exact (Complex.continuous_ofReal.comp (((continuous_apply 1).comp continuous_subtype_val).sub continuous_const)).continuousAt
        · exact (Complex.continuous_ofReal.comp (((continuous_apply 0).comp continuous_subtype_val).sub continuous_const)).continuousAt
      · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_simplexGauge)).continuousAt
      · exact Complex.ofReal_ne_zero.mpr (by linarith only [hp])
    refine hg.congr ?_
    filter_upwards [hev] with q hq
    change g q = AN.sphereParam q
    unfold AN.sphereParam
    exact (if_pos hq).symm
  · have hp1 : simplexGauge p = 1 := le_antisymm (simplexGauge_le_one p) (not_lt.mp hp)
    have hval : AN.sphereParam p = OnePoint.infty := by
      unfold AN.sphereParam
      exact if_neg (by change ¬ simplexGauge p < 1; exact hp)
    rw [ContinuousAt, hval, Filter.tendsto_def]
    intro s hs
    rw [OnePoint.nhds_infty_eq, coclosedCompact_complex_eq_cocompact, Filter.mem_sup,
      Filter.mem_map, Filter.mem_pure, Filter.mem_cocompact] at hs
    rcases hs with ⟨⟨K, hKc, hKsub⟩, hinf⟩
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let R' : ℝ := max R 0
    have hR' : 0 ≤ R' := le_max_right R 0
    let δ : ℝ := max (1 / 2) (1 - 1 / (12 * (R' + 1)))
    have hδ : δ < 1 := by
      apply max_lt (by norm_num)
      have hpos : 0 < 12 * (R' + 1) := by linarith only [hR']
      have : 0 < 1 / (12 * (R' + 1)) := div_pos one_pos hpos
      linarith only [this]
    have hev : ∀ᶠ q in 𝓝 p, δ < simplexGauge q :=
      (isOpen_lt continuous_const continuous_simplexGauge).mem_nhds (by
        change δ < simplexGauge p
        rw [hp1]
        exact hδ)
    filter_upwards [hev] with q hq
    change (if simplexGauge q < 1 then
      OnePoint.some (((q.val 1 - 2 / 3 : ℝ) + (q.val 0 - 1 / 3 : ℝ) * Complex.I) /
        ((1 - simplexGauge q : ℝ) : ℂ))
      else OnePoint.infty) ∈ s
    by_cases hql : simplexGauge q < 1
    · rw [if_pos hql]
      apply hKsub
      intro hmem
      set q₀ := q.val 0 - 1 / 3
      set q₁ := q.val 1 - 2 / 3
      set z : ℂ := ((q₁ : ℂ) + (q₀ : ℂ) * Complex.I) / ((1 - simplexGauge q : ℝ) : ℂ)
      have hzb : ‖z‖ ≤ R' := by
        have h1 : z ∈ Metric.closedBall (0 : ℂ) R := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact h1.trans (le_max_left R 0)
      have hnum : simplexGauge q / 6 ≤ ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ := by
        have h6 := triGauge_le_six_max q₀ q₁
        have hmax : max |q₀| |q₁| ≤ ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ := by
          set w : ℂ := (q₁ : ℂ) + (q₀ : ℂ) * Complex.I
          have hwre : w.re = q₁ := by simp [w]
          have hwim : w.im = q₀ := by simp [w]
          have hsq : ‖w‖ = Real.sqrt (w.re * w.re + w.im * w.im) := by
            rw [← Complex.normSq_apply]
            rfl
          apply max_le
          · rw [← hwim, ← Real.sqrt_sq_eq_abs, hsq]
            exact Real.sqrt_le_sqrt (by nlinarith only [mul_self_nonneg w.re])
          · rw [← hwre, ← Real.sqrt_sq_eq_abs, hsq]
            exact Real.sqrt_le_sqrt (by nlinarith only [mul_self_nonneg w.im])
        change triGauge q₀ q₁ / 6 ≤ _
        linarith only [h6, hmax]
      have hden_pos : 0 < 1 - simplexGauge q := by linarith only [hql]
      have hnorm_z : ‖z‖ = ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ / (1 - simplexGauge q) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      have hq_half : (1 / 2 : ℝ) < simplexGauge q := lt_of_le_of_lt (le_max_left _ _) hq
      have hq_R : 1 - 1 / (12 * (R' + 1)) < simplexGauge q := lt_of_le_of_lt (le_max_right _ _) hq
      have hden_lt : 1 - simplexGauge q < 1 / (12 * (R' + 1)) := by linarith only [hq_R]
      have hmul : (1 - simplexGauge q) * ‖z‖ = ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ := by
        rw [hnorm_z, mul_div_cancel₀ _ hden_pos.ne']
      have h12 : 12 * (R' + 1) > 0 := by linarith only [hR']
      have hprod : (1 - simplexGauge q) * R' < R' / (12 * (R' + 1)) := by
        by_cases hR0 : R' = 0
        · rw [hR0, mul_zero, zero_div]
          -- handled below via `simplexGauge q / 6` directly
          exfalso
          have hnz0 : ‖z‖ = 0 := le_antisymm (by rw [hR0] at hzb; exact hzb) (norm_nonneg _)
          rw [hnz0, mul_zero] at hmul
          linarith only [hq_half, hnum, hmul]
        · have hRpos : 0 < R' := lt_of_le_of_ne hR' (Ne.symm hR0)
          calc (1 - simplexGauge q) * R' < (1 / (12 * (R' + 1))) * R' :=
                mul_lt_mul_of_pos_right hden_lt hRpos
            _ = R' / (12 * (R' + 1)) := by ring
      have hRdiv : R' / (12 * (R' + 1)) < 1 / 12 := by
        rw [div_lt_div_iff₀ h12 (by norm_num : (0 : ℝ) < 12)]
        linarith only [hR']
      have hle : (1 - simplexGauge q) * ‖z‖ ≤ (1 - simplexGauge q) * R' :=
        mul_le_mul_of_nonneg_left hzb hden_pos.le
      linarith only [hq_half, hnum, hmul, hle, hprod, hRdiv]
    · rw [if_neg hql]
      exact hinf

private lemma sphereParam_bdry {p : AN.FloerSimplex 2} (h : simplexGauge p = 1) :
    AN.sphereParam p = OnePoint.infty := by
  unfold AN.sphereParam
  exact if_neg (by change ¬ simplexGauge p < 1; linarith only [h])

/-! ## Part 6: Image of `sphereGroup D x` under `h2ToFloer` equals `capChangeGroup X` -/

theorem h2ToFloer_mem_capChangeGroup (D : DiskChain) (T : TriangleChart) (x : X)
    (a : sphereGroup D x) :
    h2ToFloer a.val ∈ capChangeGroup X := by
  have hmem : a.val ∈ spherical D x := by
    rw [← sphereGroup_eq_spherical D x]
    exact a.property
  obtain ⟨s, u, _, hu⟩ := hmem
  rw [← hu, h2ToFloer_gluedClass D T (constantCap x) u]
  -- Define `f : RiemannSphere → X` matching `u ∘ T.param` on `AN.FloerSimplex 2`.
  let f : AN.RiemannSphere → X := fun z =>
    match z with
    | OnePoint.infty => x
    | OnePoint.some w => u.val (T.param (sphereParamInv w))
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    cases z with
    | none =>
      rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      have hU_open : ∃ V, V ⊆ U ∧ IsOpen V ∧ x ∈ V := mem_nhds_iff.mp hU
      obtain ⟨V, hVU, hVo, hxV⟩ := hU_open
      let K : Set (AN.FloerSimplex 2) := (fun p => u.val (T.param p)) ⁻¹' Vᶜ
      have hK_closed : IsClosed K :=
        hVo.isClosed_compl.preimage (u.val.continuous.comp T.param.continuous)
      have hK_compact : IsCompact K := hK_closed.isCompact
      have hK_lt : ∀ p ∈ K, simplexGauge p < 1 := by
        intro p hp
        refine lt_of_le_of_ne (simplexGauge_le_one p) fun hp1 => hp ?_
        have hbd : p.val 0 = 0 ∨ p.val 1 = 1 ∨ p.val 0 = p.val 1 :=
          (simplexGauge_eq_one_iff p).mp hp1
        have hmem_bd : T.param p ∈ Set.range boundaryPoint := by
          rcases hbd with h0 | h1 | h01
          · exact ⟨_, (T.first p h0).symm⟩
          · exact ⟨_, (T.second p h1).symm⟩
          · exact ⟨_, (T.third p h01).symm⟩
        rcases hmem_bd with ⟨w, hw⟩
        change u.val (T.param p) ∈ V
        rw [← hw, u.property w]
        exact hxV
      have hbound : ∃ l₀ : ℝ, l₀ < 1 ∧ ∀ p ∈ K, simplexGauge p ≤ l₀ := by
        by_cases hKne : K.Nonempty
        · obtain ⟨p₀, hp₀K, hp₀max⟩ := hK_compact.exists_isMaxOn hKne continuous_simplexGauge.continuousOn
          exact ⟨simplexGauge p₀, hK_lt p₀ hp₀K, fun p hp => hp₀max hp⟩
        · exact ⟨0, by norm_num, fun p hp => absurd ⟨p, hp⟩ hKne⟩
      obtain ⟨l₀, hl₀, hKl₀⟩ := hbound
      let R : ℝ := max 0 ((4 / 3 : ℝ) * (max 0 l₀ / (1 - max 0 l₀)) + 1)
      have hKball : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
      change f ⁻¹' U ∈ 𝓝 OnePoint.infty
      rw [OnePoint.nhds_infty_eq, coclosedCompact_complex_eq_cocompact, Filter.mem_sup,
        Filter.mem_map, Filter.mem_pure, Filter.mem_cocompact]
      refine ⟨⟨Metric.closedBall (0 : ℂ) R, hKball, fun w hw => ?_⟩, hVU hxV⟩
      apply hVU
      by_contra hnotV
      have hmemK : sphereParamInv w ∈ K := hnotV
      have hle : simplexGauge (sphereParamInv w) ≤ max 0 l₀ :=
        (hKl₀ _ hmemK).trans (le_max_right 0 l₀)
      rw [simplexGauge_sphereParamInv] at hle
      have hm_nn : 0 ≤ triGauge w.im w.re := triGauge_nonneg w.im w.re
      have hden : 0 < 1 + triGauge w.im w.re := by linarith only [hm_nn]
      have hl0' : max 0 l₀ < 1 := max_lt one_pos hl₀
      have h1l0 : 0 < 1 - max 0 l₀ := by linarith only [hl0']
      have hm_le : triGauge w.im w.re ≤ max 0 l₀ / (1 - max 0 l₀) := by
        rw [div_le_iff₀ hden] at hle
        rw [le_div_iff₀ h1l0]
        nlinarith only [hle, hm_nn, hl0']
      have hwnorm : ‖w‖ ≤ R := by
        have h1 := norm_le_triGauge w
        have h2 : (4 / 3 : ℝ) * triGauge w.im w.re ≤ (4 / 3 : ℝ) * (max 0 l₀ / (1 - max 0 l₀)) :=
          mul_le_mul_of_nonneg_left hm_le (by norm_num)
        have h3 : (4 / 3 : ℝ) * (max 0 l₀ / (1 - max 0 l₀)) + 1 ≤ R := le_max_right _ _
        linarith only [h1, h2, h3]
      exact hw (by rwa [Metric.mem_closedBall, dist_zero_right])
    | some w =>
      have hcomp : Continuous (fun w' : ℂ => f (OnePoint.some w')) :=
        u.val.continuous.comp (T.param.continuous.comp continuous_sphereParamInv)
      have hlim : Tendsto (fun w' : ℂ => f (OnePoint.some w')) (𝓝 w) (𝓝 (f (OnePoint.some w))) :=
        hcomp.continuousAt
      change Tendsto f (𝓝 (OnePoint.some w)) (𝓝 (f (OnePoint.some w)))
      rw [OnePoint.nhds_coe_eq]
      exact hlim
  have hchain_eq : (triangleCap T u).chain - (triangleCap T (constantCap x)).chain =
      AN.sphereChain f := by
    unfold AN.sphereChain AN.FloerCap.chain
    congr 1
    · congr 1
      funext p
      by_cases hpl : simplexGauge p < 1
      · change u.val (T.param p) = f (AN.sphereParam p)
        have hsp : AN.sphereParam p = OnePoint.some
            (((p.val 1 - 2 / 3 : ℝ) + (p.val 0 - 1 / 3 : ℝ) * Complex.I) /
              ((1 - simplexGauge p : ℝ) : ℂ)) := if_pos hpl
        rw [hsp]
        change u.val (T.param p) = u.val (T.param (sphereParamInv _))
        rw [sphereParamInv_sphereParam hpl]
      · have hp1 : simplexGauge p = 1 := le_antisymm (simplexGauge_le_one p) (not_lt.mp hpl)
        change u.val (T.param p) = f (AN.sphereParam p)
        rw [sphereParam_bdry hp1]
        change u.val (T.param p) = x
        have hbd : p.val 0 = 0 ∨ p.val 1 = 1 ∨ p.val 0 = p.val 1 :=
          (simplexGauge_eq_one_iff p).mp hp1
        rcases hbd with h0 | h1 | h01
        · rw [T.first p h0]; exact u.property _
        · rw [T.second p h1]; exact u.property _
        · rw [T.third p h01]; exact u.property _
  rw [← QuotientAddGroup.mk_sub, hchain_eq]
  exact AddSubgroup.subset_closure ⟨f, hf_cont, rfl⟩

theorem capChangeGroup_le_range_h2ToFloer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [ConnectedSpace X]
    (D : DiskChain) (T : TriangleChart) (x : X)
    (b : capChangeGroup X) :
    ∃ a : sphereGroup D x, h2ToFloer a.val = b.val := by
  have hle : capChangeGroup X ≤ (sphereGroup D x).map h2ToFloer := by
    unfold capChangeGroup
    rw [AddSubgroup.closure_le]
    rintro c ⟨f, hf, rfl⟩
    let u_f : BasedDisk (f OnePoint.infty) :=
      ⟨⟨fun z => f (AN.sphereParam (T.param.symm z)),
          hf.comp (continuous_sphereParam.comp T.param.symm.continuous)⟩,
        fun w => by
          change f (AN.sphereParam (T.param.symm (boundaryPoint w))) = f OnePoint.infty
          have hbd : simplexGauge (T.param.symm (boundaryPoint w)) = 1 := by
            by_contra hne
            have hlt : simplexGauge (T.param.symm (boundaryPoint w)) < 1 :=
              lt_of_le_of_ne (simplexGauge_le_one _) hne
            -- On `T.param.symm (boundaryPoint w)`, its image under `T.param` is `boundaryPoint w`,
            -- which lies on `∂CappingDisk`, so it must lie on `∂(FloerSimplex 2)`!
            -- Wait: let's prove `T.param` maps interior of `FloerSimplex 2` into `‖z‖ < 1` or use `T.first/second/third`!
            -- Even simpler: `boundaryPoint w = T.param p` for an explicit boundary point `p` of `FloerSimplex 2`!
            have hex : ∃ p : AN.FloerSimplex 2, simplexGauge p = 1 ∧ T.param p = boundaryPoint w := by
              let t_circ : AN.FloerTime := turn.symm w
              let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t_circ).val
              have hr0 : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) 0 t_circ).2.1
              have hr1 : r < 1 := by
                have h := (AddCircle.equivIco (1 : ℝ) 0 t_circ).2.2
                simpa only [zero_add] using h
              have hturn : turn (r : AN.FloerTime) = w := by
                have hq : (r : AN.FloerTime) = t_circ :=
                  (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply t_circ
                rw [hq]
                exact turn.apply_symm_apply w
              by_cases h13 : r ≤ 1 / 3
              · let p : AN.FloerSimplex 2 := ⟨![0, 3 * r], by
                  constructor
                  · intro i j hij
                    fin_cases i
                    · fin_cases j
                      · exact le_rfl
                      · change (0 : ℝ) ≤ 3 * r; linarith only [hr0]
                    · fin_cases j
                      · exact absurd hij (by decide)
                      · exact le_rfl
                  · intro i
                    fin_cases i
                    · change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1; exact ⟨le_rfl, by norm_num⟩
                    · change (0 : ℝ) ≤ 3 * r ∧ 3 * r ≤ 1
                      exact ⟨by linarith only [hr0], by linarith only [h13]⟩⟩
                refine ⟨p, (simplexGauge_eq_one_iff p).mpr (Or.inl rfl), ?_⟩
                rw [T.first p rfl]
                change boundaryPoint (turn (((3 * r / 3 : ℝ)) : AN.FloerTime)) = boundaryPoint w
                rw [show (3 * r / 3 : ℝ) = r by ring, hturn]
              · by_cases h23 : r ≤ 2 / 3
                · let p : AN.FloerSimplex 2 := ⟨![3 * r - 1, 1], by
                    constructor
                    · intro i j hij
                      fin_cases i
                      · fin_cases j
                        · exact le_rfl
                        · change 3 * r - 1 ≤ 1; linarith only [h23]
                      · fin_cases j
                        · exact absurd hij (by decide)
                        · exact le_rfl
                    · intro i
                      fin_cases i
                      · change (0 : ℝ) ≤ 3 * r - 1 ∧ 3 * r - 1 ≤ 1
                        exact ⟨by linarith only [h13], by linarith only [h23]⟩
                      · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; exact ⟨by norm_num, le_rfl⟩⟩
                  refine ⟨p, (simplexGauge_eq_one_iff p).mpr (Or.inr (Or.inl rfl)), ?_⟩
                  rw [T.second p rfl]
                  change boundaryPoint (turn ((((1 + (3 * r - 1)) / 3 : ℝ)) : AN.FloerTime)) = boundaryPoint w
                  rw [show ((1 + (3 * r - 1)) / 3 : ℝ) = r by ring, hturn]
                · let p : AN.FloerSimplex 2 := ⟨![3 * (1 - r), 3 * (1 - r)], by
                    constructor
                    · intro i j hij
                      fin_cases i
                      · fin_cases j <;> exact le_rfl
                      · fin_cases j
                        · exact absurd hij (by decide)
                        · exact le_rfl
                    · intro i
                      fin_cases i
                      · change (0 : ℝ) ≤ 3 * (1 - r) ∧ 3 * (1 - r) ≤ 1
                        exact ⟨by linarith only [hr1], by linarith only [h23]⟩
                      · change (0 : ℝ) ≤ 3 * (1 - r) ∧ 3 * (1 - r) ≤ 1
                        exact ⟨by linarith only [hr1], by linarith only [h23]⟩⟩
                  refine ⟨p, (simplexGauge_eq_one_iff p).mpr (Or.inr (Or.inr rfl)), ?_⟩
                  rw [T.third p rfl]
                  change boundaryPoint (turn (((1 - 3 * (1 - r) / 3 : ℝ)) : AN.FloerTime)) = boundaryPoint w
                  rw [show (1 - 3 * (1 - r) / 3 : ℝ) = r by ring, hturn]
            obtain ⟨p, hp1, hpT⟩ := hex
            have hp_eq : T.param.symm (boundaryPoint w) = p := by
              rw [← hpT, Homeomorph.symm_apply_apply]
            rw [hp_eq] at hne
            exact hne hp1
          rw [sphereParam_bdry hbd]⟩
    obtain ⟨u', hu'⟩ := gluedClass_based_path_invariant D
      (joined_of_connected_charted (E := E) x (f OnePoint.infty)) u_f
    refine ⟨gluedClass D u' (constantCap x), ?_, ?_⟩
    · change gluedClass D u' (constantCap x) ∈ (sphereGroup D x : Set (GW.H₂ X))
      rw [sphereGroup_eq_spherical D x]
      exact ⟨Quot.mk _ u', u', rfl, rfl⟩
    · rw [hu', h2ToFloer_gluedClass D T (constantCap (f OnePoint.infty)) u_f, ← QuotientAddGroup.mk_sub]
      congr 1
      unfold AN.sphereChain AN.FloerCap.chain
      congr 1
      · congr 1
        funext p
        change f (AN.sphereParam (T.param.symm (T.param p))) = f (AN.sphereParam p)
        rw [Homeomorph.symm_apply_apply]
  obtain ⟨a, ha, hab⟩ := hle b.property
  exact ⟨⟨a, ha⟩, hab⟩

/-- Canonical additive isomorphism `capChangeGroup X ≃+ sphereGroup D x` on any connected
manifold `X`, characterized by `h2ToFloer (capIso b).val = b.val`. -/
def capIsoOfConnected {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [ConnectedSpace X]
    (D : DiskChain) (T : TriangleChart) (x : X) :
    capChangeGroup X ≃+ sphereGroup D x :=
  (AddEquiv.ofBijective
    ({ toFun := fun a : sphereGroup D x => ⟨h2ToFloer a.val, h2ToFloer_mem_capChangeGroup D T x a⟩
       map_zero' := Subtype.ext (map_zero h2ToFloer)
       map_add' := fun a₁ a₂ => Subtype.ext (map_add h2ToFloer a₁.val a₂.val) } :
      sphereGroup D x →+ capChangeGroup X)
    ⟨fun a₁ a₂ h => Subtype.ext (h2ToFloer_injective (congrArg Subtype.val h)),
     fun b => by
       obtain ⟨a, ha⟩ := capChangeGroup_le_range_h2ToFloer (E := E) D T x b
       exact ⟨a, Subtype.ext ha⟩⟩).symm

theorem h2ToFloer_capIsoOfConnected {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [ConnectedSpace X]
    (D : DiskChain) (T : TriangleChart) (x : X) (b : capChangeGroup X) :
    h2ToFloer (capIsoOfConnected (E := E) D T x b).val = b.val := by
  have h := (capIsoOfConnected (E := E) D T x).symm.apply_symm_apply b
  exact congrArg Subtype.val h

/-! ## Part 7: Exact `triangle_recaps` compatibility -/

theorem triangle_recaps_of_connected {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [ConnectedSpace X] {M : GW.ClosedSymplectic E X}
    (D : DiskChain) (T : TriangleChart) (hT : TriangleStatement X) (x : X)
    (H : Hamiltonian M) (b : capChangeGroup X) (p q : P_H D H x) :
    Recaps D (capIsoOfConnected (E := E) D T x b) p.val q.val ↔
      Recapped b (toANOrbit D T hT p) (toANOrbit D T hT q) := by
  constructor
  · rintro ⟨l, u, v, hp, hq, hglued⟩
    have hloop : (toANOrbit D T hT q).loop = (toANOrbit D T hT p).loop := by
      funext t
      change q.val.base.loop (turn t) = p.val.base.loop (turn t)
      rw [hp, hq]
    have hp_loop : p.val.base.loop = l.loop := congrArg (fun c : CappedLoop D M x => c.base.loop) hp
    have hq_loop : q.val.base.loop = l.loop := congrArg (fun c : CappedLoop D M x => c.base.loop) hq
    let u' : Cap p.val.base.loop := ⟨u.val, fun z => (u.property z).trans (congrFun hp_loop.symm z)⟩
    let v' : Cap q.val.base.loop := ⟨v.val, fun z => (v.property z).trans (congrFun hq_loop.symm z)⟩
    refine ⟨hloop, triangleCap T u', triangleCap T v', ?_, ?_, ?_⟩
    · have hcap : p.val.cap = capClass D u' := by
        cases p with
        | mk pc hpc =>
          dsimp only at hp hp_loop u'
          subst hp
          rfl
      change (triangleCap T u').toClass = Quotient.lift _ _ p.val.cap
      rw [hcap]
      rfl
    · have hcap : q.val.cap = capClass D v' := by
        cases q with
        | mk qc hqc =>
          dsimp only at hq hq_loop v'
          subst hq
          rfl
      change (triangleCap T v').toClass = Quotient.lift _ _ q.val.cap
      rw [hcap]
      rfl
    · have hcu : (triangleCap T u').chain = (triangleCap T u).chain := rfl
      have hcv : (triangleCap T v').chain = (triangleCap T v).chain := rfl
      rw [hcu, hcv, ← h2ToFloer_gluedClass D T u v, hglued, h2ToFloer_capIsoOfConnected]
  · rintro ⟨hloop, D₀, D₁, hD₀, hD₁, hdiff⟩
    have hbase_loop : q.val.base.loop = p.val.base.loop := by
      funext z
      have hz := congrFun hloop (turn.symm z)
      simpa only [toANOrbit, Homeomorph.apply_symm_apply] using hz
    have hbase : q.val.base = p.val.base := by
      cases hp : p.val.base
      cases hq : q.val.base
      rw [hp, hq] at hbase_loop
      dsimp only at hbase_loop
      subst hbase_loop
      rfl
    obtain ⟨u, hu⟩ := Quotient.exists_rep p.val.cap
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep q.val.cap
    let v : Cap p.val.base.loop := ⟨v₀.val, fun z => (v₀.property z).trans (congrFun hbase_loop z)⟩
    have hq_eq : q.val = ⟨p.val.base, capClass D v⟩ := by
      cases q with
      | mk qc hqc =>
        cases qc with
        | mk qbase qcap =>
          dsimp only at hbase hv₀ v
          subst hbase
          exact congrArg (CappedLoop.mk p.val.base) hv₀.symm
    have hp_eq : p.val = ⟨p.val.base, capClass D u⟩ := by
      cases p with
      | mk pc hpc =>
        cases pc with
        | mk pbase pcap =>
          dsimp only at hu
          exact congrArg (CappedLoop.mk pbase) hu.symm
    have hD₀_eq : QuotientAddGroup.mk' (AN.FloerCap.boundaries X) D₀.chain =
        QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (triangleCap T u).chain := by
      have hcls : D₀.toClass = (triangleCap T u).toClass := by
        rw [hD₀]
        change Quotient.lift _ _ p.val.cap = _
        rw [← hu]
        rfl
      rw [AN.FloerCap.toClass_eq_iff] at hcls
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have hneg : -D₀.chain + (triangleCap T u).chain = -(D₀.chain - (triangleCap T u).chain) := by
        rw [neg_sub, sub_eq_add_neg, add_comm]
      rw [hneg]
      exact AddSubgroup.neg_mem _ hcls
    have hD₁_eq : QuotientAddGroup.mk' (AN.FloerCap.boundaries X) D₁.chain =
        QuotientAddGroup.mk' (AN.FloerCap.boundaries X) (triangleCap T v).chain := by
      have hcls : D₁.toClass = (triangleCap T v₀).toClass := by
        rw [hD₁]
        change Quotient.lift _ _ q.val.cap = _
        rw [← hv₀]
        rfl
      rw [AN.FloerCap.toClass_eq_iff] at hcls
      have hchain_v : (triangleCap T v₀).chain = (triangleCap T v).chain := rfl
      rw [hchain_v] at hcls
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have hneg : -D₁.chain + (triangleCap T v).chain = -(D₁.chain - (triangleCap T v).chain) := by
        rw [neg_sub, sub_eq_add_neg, add_comm]
      rw [hneg]
      exact AddSubgroup.neg_mem _ hcls
    have hglued : gluedClass D v u = (capIsoOfConnected (E := E) D T x b).val := by
      apply h2ToFloer_injective
      rw [h2ToFloer_gluedClass D T u v]
      rw [← QuotientAddGroup.mk'_apply (AN.FloerCap.boundaries X),
        ← QuotientAddGroup.mk'_apply (AN.FloerCap.boundaries X),
        ← hD₁_eq, ← hD₀_eq]
      exact hdiff.trans (h2ToFloer_capIsoOfConnected (E := E) D T x b).symm
    exact ⟨p.val.base, u, v, hp_eq, hq_eq, hglued⟩

end HomologyMap

/-! ## Part 8: Bundled connected period & Morse–Smale data package -/

/-- Bundled period, cap-isomorphism, and Morse–Smale package for any connected closed symplectic
manifold `M`, constructed directly from `CappedGeometryAll` and mainline `MorseComparison.proved`. -/
structure ConnectedPeriodPackage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X) where
  disk : DiskChain
  triangle : TriangleChart
  triangleStmt : TriangleStatement X
  x : X
  c : sphereGroup disk x →+ ℤ
  a : sphereGroup disk x →+ ℝ
  cperiod : ChernPeriod disk M c
  aperiod : AreaPeriod disk M a
  capIso : capChangeGroup X ≃+ sphereGroup disk x
  triangle_recaps : ∀ (H : Hamiltonian M) (b : capChangeGroup X) (p q : P_H disk H x),
    Recaps disk (capIso b) p.val q.val ↔
      Recapped b (toANOrbit disk triangle triangleStmt p) (toANOrbit disk triangle triangleStmt q)
  J : MC.CompatibleJ M
  H₀ : X → ℝ
  gradient : MC.GradientFlow J H₀
  smale : MC.IsMorseSmale gradient

/-- Constructs `ConnectedPeriodPackage M` for any connected closed symplectic manifold `M`
from `CappedGeometryAll` and mainline `MorseComparison.proved`. -/
def connectedPeriodPackage_of_cappedGeometry
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X)
    (hCap : HamiltonianFloerSplit.CappedGeometryAll) :
    ConnectedPeriodPackage M := by
  have hCG := hCap E X M
  have hT : TriangleStatement X := triangleStatement_proved X
  let T : TriangleChart := Classical.choice hT.1
  let D : DiskChain := diskChainOfChart T
  let x : X := Classical.arbitrary X
  have hPer := hCG.2.2.2.1 D x
  let c : sphereGroup D x →+ ℤ := hPer.1.choose
  have hc : ChernPeriod D M c := hPer.1.choose_spec.1
  let a : sphereGroup D x →+ ℝ := hPer.2.1.choose
  have ha : AreaPeriod D M a := hPer.2.1.choose_spec.1
  have hGP := goodMorseSmalePair M
  let J : MC.CompatibleJ M := hGP.choose
  let H₀ : X → ℝ := hGP.choose_spec.choose
  let gradient : MC.GradientFlow J H₀ := hGP.choose_spec.choose_spec.choose
  have smale : MC.IsMorseSmale gradient := hGP.choose_spec.choose_spec.choose_spec
  exact
    { disk := D
      triangle := T
      triangleStmt := hT
      x := x
      c := c
      a := a
      cperiod := hc
      aperiod := ha
      capIso := capIsoOfConnected (E := E) D T x
      triangle_recaps := triangle_recaps_of_connected (E := E) D T hT x
      J := J
      H₀ := H₀
      gradient := gradient
      smale := smale }

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation
end
