import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence

set_option synthInstance.maxHeartbeats 200000

/-!
# Recapping group action on Floer trajectory moduli spaces (Pardon Def. 10.2.3(v))

Proves `actionStatement_proved`, establishing `ActionStatement σ a γm γm' γp γp' hm hp`
given `CoverStatement M` (from `CappedGeometryAll`) and topological uniqueness of
`DM.PointedClasses 0 (2 + r)` (`r ≥ 1`):
1. Constructs `recapDiskChain T : DiskChain` from `TriangleChart.canonicalTriangleChart`,
   whose boundary filler cancels identically in `diskChain D v - diskChain D u`, giving a direct
   chain-level equivalence between `gluedClass D v₁ u₁ = gluedClass D v₀ u₀` in `GW.H₂ X` and
   `[(triangleCap T v₁).chain] - [(triangleCap T u₁).chain] =
    [(triangleCap T v₀).chain] - [(triangleCap T u₀).chain]` in
   `AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X` via `SimplexEquiv`.
2. Proves path-connectedness of all intermediate asymptotic orbits along any Floer trajectory
   using the homeomorphism extension of `cylinder i (main i)` on `AN.RiemannSphere` and
   `TendstoLoopUniformly` at the two ends.
3. Transports the `sphereGroup` recapping action from `CoverStatement M` to every intermediate
   orbit, proves canonical uniqueness of `Recapped a γ γ'`, constructs the recapped trajectory
   preserving `tree`, `line`, `map`, and `IsStable`, and proves Gromov continuity using
   `MetricIndependence.gromovTopology_eq_of_points_top_eq`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.ActionMap

/-! ### 1. Boundary-cancelling `DiskChain` and chain-level recapping equivalence -/

section ChainComparison

private def bdrySimplex (f : stdSimplex ℝ (Fin 3) → ℝ) (hf : Continuous f) :
    Simplex 2 CappingDisk where
  toFun p := boundaryPoint (turn ((f p : ℝ) : AN.FloerTime))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    have hcoe : Continuous (fun r : ℝ => (r : AN.FloerTime)) := continuous_quot_mk
    exact hbp.comp (turn.continuous.comp (hcoe.comp hf))

private def bdryEdge (f : stdSimplex ℝ (Fin 2) → ℝ) (hf : Continuous f) :
    Simplex 1 CappingDisk where
  toFun p := boundaryPoint (turn ((f p : ℝ) : AN.FloerTime))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    have hcoe : Continuous (fun r : ℝ => (r : AN.FloerTime)) := continuous_quot_mk
    exact hbp.comp (turn.continuous.comp (hcoe.comp hf))

private def rArc01 : Simplex 1 CappingDisk :=
  bdryEdge (fun p => p.1 1 / 3)
    (((continuous_apply 1).comp continuous_subtype_val).div_const 3)

private def rArc12 : Simplex 1 CappingDisk :=
  bdryEdge (fun p => (1 + p.1 1) / 3)
    ((continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def rArc02Rev : Simplex 1 CappingDisk :=
  bdryEdge (fun p => 1 - p.1 1 / 3)
    (continuous_const.sub (((continuous_apply 1).comp continuous_subtype_val).div_const 3))

private def rArc02Fwd : Simplex 1 CappingDisk :=
  bdryEdge (fun p => 2 * p.1 1 / 3)
    ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def rArc20Fwd : Simplex 1 CappingDisk :=
  bdryEdge (fun p => (2 + p.1 1) / 3)
    ((continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def rPtTwoThirds : CappingDisk :=
  boundaryPoint (turn ((2 / 3 : ℝ) : AN.FloerTime))

private def rTriFill1 : Simplex 2 CappingDisk :=
  bdrySimplex (fun p => (p.1 1 + 2 * p.1 2) / 3)
    ((((continuous_apply 1).comp continuous_subtype_val).add
      (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).div_const 3)

private def rTriFill2 : Simplex 2 CappingDisk :=
  bdrySimplex (fun p => 2 * p.1 1 / 3 + p.1 2)
    (((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).div_const 3).add
      ((continuous_apply 2).comp continuous_subtype_val))

private def rTriFill3 : Simplex 2 CappingDisk :=
  bdrySimplex (fun p => (2 + p.1 1) / 3)
    ((continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def recapFiller : Chain 2 CappingDisk :=
  Finsupp.single rTriFill1 1 + Finsupp.single rTriFill2 1 -
    Finsupp.single rTriFill3 1 - Finsupp.single (constSimplex 2 rPtTwoThirds) 1

private theorem rTriFill1_faces :
    rTriFill1.comp (faceMap 1 0) = rArc12 ∧
    rTriFill1.comp (faceMap 1 1) = rArc02Fwd ∧
    rTriFill1.comp (faceMap 1 2) = rArc01 := by
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_⟩
  · have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    change boundaryPoint (turn (((p.1 0 + 2 * p.1 1) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn (((1 + p.1 1) / 3 : ℝ) : AN.FloerTime))
    congr 3; linarith only [hsum]
  · change boundaryPoint (turn (((0 + 2 * p.1 1) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((2 * p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring
  · change boundaryPoint (turn (((p.1 1 + 2 * 0) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring

private theorem rTriFill2_faces :
    rTriFill2.comp (faceMap 1 0) = rArc20Fwd ∧
    rTriFill2.comp (faceMap 1 1) = rim ∧
    rTriFill2.comp (faceMap 1 2) = rArc02Fwd := by
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_⟩
  · have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    change boundaryPoint (turn ((2 * p.1 0 / 3 + p.1 1 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn (((2 + p.1 1) / 3 : ℝ) : AN.FloerTime))
    congr 3; linarith only [hsum]
  · change boundaryPoint (turn ((2 * 0 / 3 + p.1 1 : ℝ) : AN.FloerTime)) =
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * p.1 1)))
    rw [show 2 * (0 : ℝ) / 3 + p.1 1 = p.1 1 by ring, turn_real]
  · change boundaryPoint (turn ((2 * p.1 1 / 3 + 0 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((2 * p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring

private theorem rTriFill3_faces :
    rTriFill3.comp (faceMap 1 0) = rArc02Rev ∧
    rTriFill3.comp (faceMap 1 1) = constSimplex 1 rPtTwoThirds ∧
    rTriFill3.comp (faceMap 1 2) = rArc20Fwd := by
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_⟩
  · have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    change boundaryPoint (turn (((2 + p.1 0) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((1 - p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; linarith only [hsum]
  · change boundaryPoint (turn (((2 + 0) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((2 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring
  · rfl

private theorem boundary_recapFiller :
    boundary 2 recapFiller =
      Finsupp.single rArc12 1 - Finsupp.single rArc02Rev 1 + Finsupp.single rArc01 1 -
        Finsupp.single rim 1 := by
  have hb1 : boundary 2 (Finsupp.single rTriFill1 1) =
      Finsupp.single rArc12 1 - Finsupp.single rArc02Fwd 1 + Finsupp.single rArc01 1 := by
    change boundaryPos 1 (Finsupp.single rTriFill1 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, rTriFill1_faces.1, rTriFill1_faces.2.1,
      rTriFill1_faces.2.2, Finsupp.single_neg]
    abel
  have hb2 : boundary 2 (Finsupp.single rTriFill2 1) =
      Finsupp.single rArc20Fwd 1 - Finsupp.single rim 1 + Finsupp.single rArc02Fwd 1 := by
    change boundaryPos 1 (Finsupp.single rTriFill2 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, rTriFill2_faces.1, rTriFill2_faces.2.1,
      rTriFill2_faces.2.2, Finsupp.single_neg]
    abel
  have hb3 : boundary 2 (Finsupp.single rTriFill3 1) =
      Finsupp.single rArc02Rev 1 - Finsupp.single (constSimplex 1 rPtTwoThirds) 1 +
        Finsupp.single rArc20Fwd 1 := by
    change boundaryPos 1 (Finsupp.single rTriFill3 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, rTriFill3_faces.1, rTriFill3_faces.2.1,
      rTriFill3_faces.2.2, Finsupp.single_neg]
    abel
  have hbc : boundary 2 (Finsupp.single (constSimplex 2 rPtTwoThirds) 1) =
      Finsupp.single (constSimplex 1 rPtTwoThirds) 1 := by
    change boundaryPos 1 (Finsupp.single (constSimplex 2 rPtTwoThirds) 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, Finsupp.single_neg]
    have h0 : (constSimplex 2 rPtTwoThirds).comp (faceMap 1 0) = constSimplex 1 rPtTwoThirds := rfl
    have h1 : (constSimplex 2 rPtTwoThirds).comp (faceMap 1 1) = constSimplex 1 rPtTwoThirds := rfl
    have h2 : (constSimplex 2 rPtTwoThirds).comp (faceMap 1 2) = constSimplex 1 rPtTwoThirds := rfl
    rw [h0, h1, h2]
    abel
  simp only [recapFiller, map_sub, map_add, hb1, hb2, hb3, hbc]
  abel

private theorem chartSimplex_boundary' (T : TriangleChart) :
    boundary 2 (Finsupp.single (chartSimplex T) 1) =
      Finsupp.single rArc12 1 - Finsupp.single rArc02Rev 1 + Finsupp.single rArc01 1 := by
  have hf0 : (chartSimplex T).comp (faceMap 1 0) = rArc12 := by
    refine ContinuousMap.ext fun p => ?_
    have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    have h1 : (stdToFloer2 (faceMap 1 0 p)).1 1 = 1 := by
      change p.1 0 + p.1 1 = 1; exact hsum
    have h0 : (stdToFloer2 (faceMap 1 0 p)).1 0 = p.1 1 := rfl
    exact (T.second (stdToFloer2 (faceMap 1 0 p)) h1).trans (by rw [h0]; rfl)
  have hf1 : (chartSimplex T).comp (faceMap 1 1) = rArc02Rev := by
    refine ContinuousMap.ext fun p => ?_
    have heq : (stdToFloer2 (faceMap 1 1 p)).1 0 = (stdToFloer2 (faceMap 1 1 p)).1 1 := by
      change p.1 1 = 0 + p.1 1; ring
    have h0 : (stdToFloer2 (faceMap 1 1 p)).1 0 = p.1 1 := rfl
    exact (T.third (stdToFloer2 (faceMap 1 1 p)) heq).trans (by rw [h0]; rfl)
  have hf2 : (chartSimplex T).comp (faceMap 1 2) = rArc01 := by
    refine ContinuousMap.ext fun p => ?_
    have h0 : (stdToFloer2 (faceMap 1 2 p)).1 0 = 0 := rfl
    have h1 : (stdToFloer2 (faceMap 1 2 p)).1 1 = p.1 1 := by
      change p.1 1 + 0 = p.1 1; ring
    exact (T.first (stdToFloer2 (faceMap 1 2 p)) h0).trans (by rw [h1]; rfl)
  change boundaryPos 1 (Finsupp.single (chartSimplex T) 1) = _
  rw [boundaryPos_single, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
    show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg]
  abel

/-- A `DiskChain` built directly from a `TriangleChart` whose boundary filler cancels identically
in every difference `diskChain D v - diskChain D u`. -/
def recapDiskChain (T : TriangleChart) : DiskChain where
  chain := Finsupp.single (chartSimplex T) 1 - recapFiller
  oriented := by
    rw [map_sub, chartSimplex_boundary' T, boundary_recapFiller]
    abel

private theorem pushChain_recapFiller_eq {X : Type} [TopologicalSpace X] {γ : LoopCircle → X}
    (u v : Cap γ) :
    pushChain u.val 2 recapFiller = pushChain v.val 2 recapFiller := by
  have heq : ∀ (σ : Simplex 2 CappingDisk), (∀ p, σ p ∈ Set.range boundaryPoint) →
      u.val.comp σ = v.val.comp σ := by
    intro σ hσ
    refine ContinuousMap.ext fun p => ?_
    obtain ⟨z, hz⟩ := hσ p
    change u.val (σ p) = v.val (σ p)
    rw [← hz]
    exact (u.property z).trans (v.property z).symm
  simp only [recapFiller, map_sub, map_add, pushChain_single]
  rw [heq rTriFill1 (fun p => ⟨_, rfl⟩), heq rTriFill2 (fun p => ⟨_, rfl⟩),
    heq rTriFill3 (fun p => ⟨_, rfl⟩), heq (constSimplex 2 rPtTwoThirds) (fun _ => ⟨_, rfl⟩)]

theorem diskChain_recapDiskChain_sub {X : Type} [TopologicalSpace X] (T : TriangleChart)
    {γ : LoopCircle → X} (v u : Cap γ) :
    diskChain (recapDiskChain T) v - diskChain (recapDiskChain T) u =
      Finsupp.single (v.val.comp (chartSimplex T)) 1 -
        Finsupp.single (u.val.comp (chartSimplex T)) 1 := by
  simp only [diskChain, recapDiskChain, map_sub, pushChain_single]
  rw [pushChain_recapFiller_eq v u]
  abel

theorem chainToFloer_chartSimplex {X : Type} [TopologicalSpace X] (T : TriangleChart)
    {γ : LoopCircle → X} (u : Cap γ) :
    chainToFloer (Finsupp.single (u.val.comp (chartSimplex T)) 1) = (triangleCap T u).chain := by
  rw [chainToFloer_single_one]
  congr 1
  funext q
  change u.val (T.param (stdToFloer2 (stdToFloer2.symm q))) = u.val (T.param q)
  rw [Homeomorph.apply_symm_apply]

/-- Chain-level recapping equivalence: two cap differences have the same glued `GW.H₂ X` class
with respect to `recapDiskChain T` iff the corresponding `AN.FloerCap` chain differences agree in
`AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X`. -/
theorem gluedClass_eq_iff_floerCap_sub_eq {X : Type} [TopologicalSpace X] (T : TriangleChart)
    {γ₀ γ₁ : LoopCircle → X} (u₀ v₀ : Cap γ₀) (u₁ v₁ : Cap γ₁) :
    gluedClass (recapDiskChain T) v₁ u₁ = gluedClass (recapDiskChain T) v₀ u₀ ↔
      (QuotientAddGroup.mk (triangleCap T v₁).chain -
          QuotientAddGroup.mk (triangleCap T u₁).chain :
        AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) =
        QuotientAddGroup.mk (triangleCap T v₀).chain -
          QuotientAddGroup.mk (triangleCap T u₀).chain := by
  have h1 : gluedClass (recapDiskChain T) v₁ u₁ = gluedClass (recapDiskChain T) v₀ u₀ ↔
      (diskChain (recapDiskChain T) v₁ - diskChain (recapDiskChain T) u₁) -
        (diskChain (recapDiskChain T) v₀ - diskChain (recapDiskChain T) u₀) ∈
          relBoundaries (∅ : Set X) 2 := by
    unfold gluedClass relClass
    rw [Submodule.Quotient.eq]
    rfl
  rw [h1, diskChain_recapDiskChain_sub T v₁ u₁, diskChain_recapDiskChain_sub T v₀ u₀,
    mem_relBoundaries_iff_mem_floerBoundaries]
  simp only [map_sub, chainToFloer_chartSimplex]
  rw [← QuotientAddGroup.eq_iff_sub_mem]
  simp only [QuotientAddGroup.mk_sub]

/-- Convert an `AN.FloerCap γ` back to a disk cap `Cap (fun z => γ (turn.symm z))` via `T.param.symm`. -/
def toCap {X : Type} [TopologicalSpace X] (T : TriangleChart) {γ : AN.FloerTime → X}
    (D : AN.FloerCap γ) : Cap (fun z => γ (turn.symm z)) where
  val := D.disk.comp ⟨T.param.symm, T.param.symm.continuous⟩
  property z := by
    let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).val
    have ht0 : 0 ≤ t := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property.1
    have ht1 : t < 1 := by
      have h := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property.2
      linarith only [h]
    have ht_eq : (t : AN.FloerTime) = turn.symm z :=
      AddCircle.coe_equivIco_mk_apply (1 : ℝ) 0 (turn.symm z)
    have hbz : boundaryPoint z = boundaryPoint (turn (t : AN.FloerTime)) := by
      rw [ht_eq, Homeomorph.apply_symm_apply]
    change D.disk (T.param.symm (boundaryPoint z)) = γ (turn.symm z)
    rw [hbz, ← ht_eq]
    by_cases h1 : t < 1 / 3
    · let q : AN.FloerSimplex 2 :=
        ⟨![0, 3 * t], by
          refine ⟨fun i j hij => ?_, fun i => ?_⟩
          · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith only [ht0, h1]
          · fin_cases i <;> simp <;> constructor <;> linarith only [ht0, h1]⟩
      have hq : T.param q = boundaryPoint (turn (t : AN.FloerTime)) := by
        have h := T.first q rfl
        have hval : q.val 1 / 3 = t := by change (3 * t) / 3 = t; ring
        rwa [hval] at h
      rw [← hq, Homeomorph.symm_apply_apply]
      have hedge := D.edge01 q rfl
      have hval : q.val 1 / 3 = t := by change (3 * t) / 3 = t; ring
      rwa [hval] at hedge
    · by_cases h2 : t < 2 / 3
      · let q : AN.FloerSimplex 2 :=
          ⟨![3 * t - 1, 1], by
            refine ⟨fun i j hij => ?_, fun i => ?_⟩
            · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith only [h1, h2]
            · fin_cases i <;> simp <;> constructor <;> linarith only [h1, h2]⟩
        have hq : T.param q = boundaryPoint (turn (t : AN.FloerTime)) := by
          have h := T.second q rfl
          have hval : (1 + q.val 0) / 3 = t := by change (1 + (3 * t - 1)) / 3 = t; ring
          rwa [hval] at h
        rw [← hq, Homeomorph.symm_apply_apply]
        have hedge := D.edge12 q rfl
        have hval : (1 + q.val 0) / 3 = t := by change (1 + (3 * t - 1)) / 3 = t; ring
        rwa [hval] at hedge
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
        have hedge := D.edge20 q rfl
        have hval : 1 - q.val 0 / 3 = t := by change 1 - 3 * (1 - t) / 3 = t; ring
        rwa [hval] at hedge

theorem triangleCap_toCap_chain {X : Type} [TopologicalSpace X] (T : TriangleChart)
    {γ : AN.FloerTime → X} (D : AN.FloerCap γ) :
    (triangleCap T (toCap T D)).chain = D.chain := by
  unfold AN.FloerCap.chain triangleCap toCap
  congr 1
  funext q
  change D.disk (T.param.symm (T.param q)) = D.disk q
  rw [Homeomorph.symm_apply_apply]

end ChainComparison

/-! ### 2. Path-connectedness of intermediate orbits along a Floer trajectory -/

section TrajectoryPath

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

private theorem tendsto_zero_of_tendstoLoopUniformly {U : AN.Cylinder → X}
    {γ : AN.AngleCircle → X} {l : Filter ℝ}
    (h : AN.TendstoLoopUniformly U γ l) :
    Tendsto (fun s : ℝ => U ((0 : AN.AngleCircle), s)) l (𝓝 (γ 0)) := by
  rw [tendsto_nhds]
  intro V hV hγV
  let W : Set (X × AN.AngleCircle) := (V ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({(0 : AN.AngleCircle)}ᶜ))
  have hW_open : IsOpen W :=
    (hV.prod isOpen_univ).union (isOpen_univ.prod isClosed_singleton.isOpen_compl)
  have hW_mem : ∀ t : AN.AngleCircle, (γ t, t) ∈ W := by
    intro t
    by_cases ht : t = 0
    · subst ht; exact Or.inl ⟨hγV, trivial⟩
    · exact Or.inr ⟨trivial, ht⟩
  filter_upwards [h W hW_open hW_mem] with s hs
  rcases hs 0 with ⟨hU, _⟩ | ⟨_, hne⟩
  · exact hU
  · exact absurd rfl hne

private def mainSphereHomeo {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    AN.RiemannSphere ≃ₜ AN.RiemannSphere := by
  let f : AN.RiemannSphere → AN.RiemannSphere := fun x =>
    if x = T.negEnd i then OnePoint.some 0
    else if x = T.posEnd i then OnePoint.infty
    else OnePoint.some (T.cylinder i (T.main i) x).coord
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      dsimp only [f] at hxy
      by_cases hx0 : x = T.negEnd i <;> by_cases hy0 : y = T.negEnd i
      · exact hx0.trans hy0.symm
      · rw [if_pos hx0, if_neg hy0] at hxy
        split_ifs at hxy with hy1
        · exact absurd hxy OnePoint.coe_ne_infty
        · exact absurd (OnePoint.some.inj hxy).symm (AN.Cylinder.coord_ne_zero _)
      · rw [if_neg hx0, if_pos hy0] at hxy
        split_ifs at hxy with hx1
        · exact absurd hxy OnePoint.infty_ne_coe
        · exact absurd (OnePoint.some.inj hxy) (AN.Cylinder.coord_ne_zero _)
      · rw [if_neg hx0, if_neg hy0] at hxy
        by_cases hx1 : x = T.posEnd i <;> by_cases hy1 : y = T.posEnd i
        · exact hx1.trans hy1.symm
        · rw [if_pos hx1, if_neg hy1] at hxy; exact absurd hxy OnePoint.infty_ne_coe
        · rw [if_neg hx1, if_pos hy1] at hxy; exact absurd hxy OnePoint.coe_ne_infty
        · rw [if_neg hx1, if_neg hy1] at hxy
          have hc := AN.Cylinder.coord_injective (OnePoint.some.inj hxy)
          have hsub : (⟨x, hx0, hx1⟩ : {z // z ≠ T.negEnd i ∧ z ≠ T.posEnd i}) = ⟨y, hy0, hy1⟩ :=
            (T.cylinder_main_bijective i).1 hc
          exact congrArg Subtype.val hsub
    · intro w
      induction w using OnePoint.rec with
      | infty =>
        refine ⟨T.posEnd i, ?_⟩
        simp only [f, if_neg (T.negEnd_ne_posEnd i).symm, if_pos rfl]
      | coe z =>
        by_cases hz : z = 0
        · subst hz; exact ⟨T.negEnd i, by simp only [f, if_pos rfl]⟩
        · obtain ⟨⟨x, hx0, hx1⟩, hx⟩ := (T.cylinder_main_bijective i).2 (AN.Cylinder.ofC z)
          refine ⟨x, ?_⟩
          simp only [f, if_neg hx0, if_neg hx1, hx, AN.Cylinder.coord_ofC hz]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x = T.negEnd i
    · subst hx0
      have hval : f (T.negEnd i) = OnePoint.some 0 := by simp only [f, if_pos rfl]
      rw [ContinuousAt, hval, ← tendsto_nhdsWithin_iff_subtype_or_eq]
      have hnorm : Tendsto (fun z => ‖(T.cylinder i (T.main i) z).coord‖)
          (𝓝[≠] T.negEnd i) (𝓝 0) := by
        have hre : ∀ z, ‖(T.cylinder i (T.main i) z).coord‖ =
            Real.exp (T.cylinder i (T.main i) z).2 := by
          intro z
          rcases h : T.cylinder i (T.main i) z with ⟨t, s⟩
          obtain ⟨t', rfl⟩ := Quotient.exists_rep t
          rw [AN.Cylinder.coord_mk, Complex.norm_exp]
          simp
        simp_rw [hre]
        exact Real.tendsto_exp_atBot.comp (T.cylinder_tendsto_neg i)
      have h0 : Tendsto (fun z => (T.cylinder i (T.main i) z).coord)
          (𝓝[≠] T.negEnd i) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      have h1 : Tendsto (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord)
          (𝓝[≠] T.negEnd i) (𝓝 (OnePoint.some 0)) :=
        (OnePoint.continuous_coe.tendsto 0).comp h0
      refine h1.congr' ?_
      have hne_nhds : {T.posEnd i}ᶜ ∈ 𝓝 (T.negEnd i) :=
        isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_nhds] with z hz0 hz1
      simp only [f, if_neg hz0, if_neg hz1]
    · by_cases hx1 : x = T.posEnd i
      · subst hx1
        have hval : f (T.posEnd i) = OnePoint.infty := by
          simp only [f, if_neg (T.negEnd_ne_posEnd i).symm, if_pos rfl]
        rw [ContinuousAt, hval]
        refine continuousWithinAt_compl_self.mp ?_
        have hnorm : Tendsto (fun z => ‖(T.cylinder i (T.main i) z).coord‖)
            (𝓝[≠] T.posEnd i) atTop := by
          have hre : ∀ z, ‖(T.cylinder i (T.main i) z).coord‖ =
              Real.exp (T.cylinder i (T.main i) z).2 := by
            intro z
            rcases h : T.cylinder i (T.main i) z with ⟨t, s⟩
            obtain ⟨t', rfl⟩ := Quotient.exists_rep t
            rw [AN.Cylinder.coord_mk, Complex.norm_exp]
            simp
          simp_rw [hre]
          exact Real.tendsto_exp_atTop.comp (T.cylinder_tendsto_pos i)
        have hcob : Tendsto (fun z => (T.cylinder i (T.main i) z).coord)
            (𝓝[≠] T.posEnd i) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact Filter.tendsto_atTop_norm_imp_cobounded hnorm
        have h1 : Tendsto (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord)
            (𝓝[≠] T.posEnd i) (𝓝 OnePoint.infty) :=
          (OnePoint.tendsto_coe_infty (X := ℂ)).comp hcob
        refine h1.congr' ?_
        have hne_nhds : {T.negEnd i}ᶜ ∈ 𝓝 (T.posEnd i) :=
          isOpen_compl_singleton.mem_nhds (T.negEnd_ne_posEnd i).symm
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_nhds] with z hz1 hz0
        simp only [f, if_neg hz0, if_neg hz1]
      · have hdom_open : IsOpen (AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i)) := by
          simp only [AN.cylinderDomain, if_pos rfl]
          exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hx_dom : x ∈ AN.cylinderDomain T.main T.negEnd T.posEnd i (T.main i) := by
          simp only [AN.cylinderDomain, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or]
          exact ⟨hx0, hx1⟩
        have hcont_coord : ContinuousAt (fun z => (T.cylinder i (T.main i) z).coord) x :=
          ((T.cylinder_holomorphic i (T.main i) (T.main_piece i)).continuousOn.continuousAt
            (hdom_open.mem_nhds hx_dom))
        have h1 : ContinuousAt (fun z => OnePoint.some (T.cylinder i (T.main i) z).coord) x :=
          OnePoint.continuous_coe.continuousAt.comp hcont_coord
        refine h1.congr ?_
        filter_upwards [hdom_open.mem_nhds hx_dom] with z hz
        simp only [AN.cylinderDomain, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hz
        simp only [f, if_neg hz.1, if_neg hz.2]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

private theorem joined_piece_ends {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (t : FloerTrajectory σ γm γp k) (i : Fin k) :
    Joined ((t.building.orbit i.castSucc).loop 0) ((t.building.orbit i.succ).loop 0) := by
  let F := mainSphereHomeo t.tree i
  let r : unitInterval → AN.RiemannSphere := fun s =>
    if (s : ℝ) = 1 then OnePoint.infty
    else OnePoint.some (((s : ℝ) / (1 - (s : ℝ)) : ℝ) : ℂ)
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs1 : (s : ℝ) = 1
    · have hval : r s = OnePoint.infty := by simp only [r, if_pos hs1]
      rw [ContinuousAt, hval]
      refine continuousWithinAt_compl_self.mp ?_
      have hsub_pos : ∀ u : unitInterval, u ≠ s → 0 < 1 - (u : ℝ) := by
        intro u hu
        have hu1 : (u : ℝ) ≤ 1 := u.2.2
        have hne : (u : ℝ) ≠ 1 := fun h => hu (Subtype.ext (h.trans hs1.symm))
        linarith only [hu1, hne]
      have hdiv_top : Tendsto (fun u : unitInterval => (u : ℝ) / (1 - (u : ℝ)))
          (𝓝[≠] s) atTop := by
        have hnum : Tendsto (fun u : unitInterval => (u : ℝ)) (𝓝[≠] s) (𝓝 1) := by
          rw [← hs1]
          exact continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hden : Tendsto (fun u : unitInterval => 1 - (u : ℝ)) (𝓝[≠] s) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : (1 : ℝ) - (s : ℝ) = 0 := by linarith only [hs1]
            rw [← this]
            exact (continuous_const.sub continuous_subtype_val).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu
            exact hsub_pos u hu
        exact Filter.Tendsto.div_atTop hnum (by norm_num) hden
      have hnorm : Tendsto (fun u : unitInterval => ‖(((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ)‖)
          (𝓝[≠] s) atTop := by
        refine hdiv_top.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hnn : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg u.2.1 (hsub_pos u hu).le
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      have hcob : Tendsto (fun u : unitInterval => (((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ))
          (𝓝[≠] s) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact Filter.tendsto_atTop_norm_imp_cobounded hnorm
      refine ((OnePoint.tendsto_coe_infty (X := ℂ)).comp hcob).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hne : (u : ℝ) ≠ 1 := fun h => hu (Subtype.ext (h.trans hs1.symm))
      simp only [r, if_neg hne]
    · have hopen : IsOpen {u : unitInterval | (u : ℝ) ≠ 1} :=
        isOpen_compl_singleton.preimage continuous_subtype_val
      have hcont : ContinuousAt
          (fun u : unitInterval => OnePoint.some (((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ)) s := by
        refine OnePoint.continuous_coe.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.comp ?_)
        exact continuous_subtype_val.continuousAt.div
          (continuous_const.sub continuous_subtype_val).continuousAt (sub_ne_zero.mpr (Ne.symm hs1))
      refine hcont.congr ?_
      filter_upwards [hopen.mem_nhds hs1] with u hu
      simp only [r, if_neg hu]
  have hF_neg : F (t.tree.negEnd i) = OnePoint.some 0 := by
    change (if t.tree.negEnd i = t.tree.negEnd i then OnePoint.some 0 else _) = OnePoint.some 0
    rw [if_pos rfl]
  have hF_pos : F (t.tree.posEnd i) = OnePoint.infty := by
    change (if t.tree.posEnd i = t.tree.negEnd i then _ else if t.tree.posEnd i = t.tree.posEnd i
      then OnePoint.infty else _) = OnePoint.infty
    rw [if_neg (t.tree.negEnd_ne_posEnd i).symm, if_pos rfl]
  have hray_in : ∀ s : unitInterval, (s : ℝ) ≠ 0 → (s : ℝ) ≠ 1 →
      F.symm (r s) ≠ t.tree.negEnd i ∧ F.symm (r s) ≠ t.tree.posEnd i ∧
      t.tree.cylinder i (t.tree.main i) (F.symm (r s)) =
        ((0 : AN.AngleCircle), Real.log ((s : ℝ) / (1 - (s : ℝ)))) := by
    intro s hs0 hs1
    have hpos : 0 < (s : ℝ) / (1 - (s : ℝ)) :=
      div_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (sub_pos.mpr (lt_of_le_of_ne s.2.2 hs1))
    have hne0 : (((s : ℝ) / (1 - (s : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    have hne_neg : F.symm (r s) ≠ t.tree.negEnd i := by
      intro h
      have h' := congrArg F h
      rw [Homeomorph.apply_symm_apply, hF_neg] at h'
      simp only [r, if_neg hs1] at h'
      exact hne0 (OnePoint.some.inj h')
    have hne_pos : F.symm (r s) ≠ t.tree.posEnd i := by
      intro h
      have h' := congrArg F h
      rw [Homeomorph.apply_symm_apply, hF_pos] at h'
      simp only [r, if_neg hs1] at h'
      exact OnePoint.coe_ne_infty h'
    refine ⟨hne_neg, hne_pos, ?_⟩
    have hFapp : F (F.symm (r s)) = r s := F.apply_symm_apply (r s)
    change (if F.symm (r s) = t.tree.negEnd i then _ else if F.symm (r s) = t.tree.posEnd i
      then _ else OnePoint.some (t.tree.cylinder i (t.tree.main i) (F.symm (r s))).coord) = r s
      at hFapp
    rw [if_neg hne_neg, if_neg hne_pos] at hFapp
    simp only [r, if_neg hs1] at hFapp
    apply AN.Cylinder.coord_injective
    rw [OnePoint.some.inj hFapp, AN.Cylinder.coord_mk]
    simp [Complex.exp_ofReal_mul_I, Real.exp_log hpos]
  let γ_path : unitInterval → X := fun s =>
    if (s : ℝ) = 0 then (t.building.orbit i.castSucc).loop 0
    else if (s : ℝ) = 1 then (t.building.orbit i.succ).loop 0
    else t.building.map i (t.tree.main i) (F.symm (r s))
  have hmain_eq : ∀ s : unitInterval, (s : ℝ) ≠ 0 → (s : ℝ) ≠ 1 →
      γ_path s = t.tree.mainCylinderMap t.building.map i
        ((0 : AN.AngleCircle), Real.log ((s : ℝ) / (1 - (s : ℝ)))) := by
    intro s hs0 hs1
    obtain ⟨hne_neg, hne_pos, hcyl⟩ := hray_in s hs0 hs1
    simp only [γ_path, if_neg hs0, if_neg hs1, AN.FloerCylinderTree.mainCylinderMap]
    congr 1
    have hsub : (t.tree.mainEquiv i).symm ((0 : AN.AngleCircle), Real.log ((s : ℝ) / (1 - (s : ℝ)))) =
        ⟨F.symm (r s), hne_neg, hne_pos⟩ :=
      (t.tree.mainEquiv i).injective (by
        rw [Equiv.apply_symm_apply]
        exact hcyl.symm)
    exact congrArg Subtype.val hsub.symm
  have hcont_path : Continuous γ_path := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs0 : (s : ℝ) = 0
    · have hval : γ_path s = (t.building.orbit i.castSucc).loop 0 := by
        simp only [γ_path, if_pos hs0]
      rw [ContinuousAt, hval]
      refine continuousWithinAt_compl_self.mp ?_
      have hlog : Tendsto (fun u : unitInterval => Real.log ((u : ℝ) / (1 - (u : ℝ))))
          (𝓝[≠] s) atBot := by
        have hdiv : Tendsto (fun u : unitInterval => (u : ℝ) / (1 - (u : ℝ)))
            (𝓝[≠] s) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : (0 : ℝ) / (1 - 0) = 0 := by norm_num
            rw [← h0, ← hs0]
            exact (continuous_subtype_val.continuousAt.div
              (continuous_const.sub continuous_subtype_val).continuousAt
              (by linarith only [hs0])).tendsto.mono_left nhdsWithin_le_nhds
          · have hlt1 : {u : unitInterval | (u : ℝ) < 1} ∈ 𝓝 s :=
              (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by linarith only [hs0])
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with u hu hu1
            have hne0 : (u : ℝ) ≠ 0 := fun h => hu (Subtype.ext (h.trans hs0.symm))
            exact div_pos (lt_of_le_of_ne u.2.1 (Ne.symm hne0)) (sub_pos.mpr hu1)
        exact Real.tendsto_log_nhdsGT_zero.comp hdiv
      have hlim := (tendsto_zero_of_tendstoLoopUniformly (t.building.asymptotic_neg i)).comp hlog
      have hloop0 : (t.building.orbit i.castSucc).angleLoop 0 =
          (t.building.orbit i.castSucc).loop 0 := by
        simp [AN.FloerCappedOrbit.angleLoop]
      rw [hloop0] at hlim
      refine hlim.congr' ?_
      have hlt1 : {u : unitInterval | (u : ℝ) < 1} ∈ 𝓝 s :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by linarith only [hs0])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with u hu hu1
      have hne0 : (u : ℝ) ≠ 0 := fun h => hu (Subtype.ext (h.trans hs0.symm))
      exact (hmain_eq u hne0 (ne_of_lt hu1)).symm
    · by_cases hs1 : (s : ℝ) = 1
      · have hval : γ_path s = (t.building.orbit i.succ).loop 0 := by
          simp only [γ_path, if_neg hs0, if_pos hs1]
        rw [ContinuousAt, hval]
        refine continuousWithinAt_compl_self.mp ?_
        have hdiv : Tendsto (fun u : unitInterval => (u : ℝ) / (1 - (u : ℝ)))
            (𝓝[≠] s) atTop := by
          have hnum : Tendsto (fun u : unitInterval => (u : ℝ)) (𝓝[≠] s) (𝓝 1) := by
            rw [← hs1]
            exact continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hden : Tendsto (fun u : unitInterval => 1 - (u : ℝ)) (𝓝[≠] s) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have : (1 : ℝ) - (s : ℝ) = 0 := by linarith only [hs1]
              rw [← this]
              exact (continuous_const.sub continuous_subtype_val).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with u hu
              have hne : (u : ℝ) ≠ 1 := fun h => hu (Subtype.ext (h.trans hs1.symm))
              exact sub_pos.mpr (lt_of_le_of_ne u.2.2 hne)
          exact Filter.Tendsto.div_atTop hnum (by norm_num) hden
        have hlog : Tendsto (fun u : unitInterval => Real.log ((u : ℝ) / (1 - (u : ℝ))))
            (𝓝[≠] s) atTop := Real.tendsto_log_atTop.comp hdiv
        have hlim := (tendsto_zero_of_tendstoLoopUniformly (t.building.asymptotic_pos i)).comp hlog
        have hloop0 : (t.building.orbit i.succ).angleLoop 0 =
            (t.building.orbit i.succ).loop 0 := by
          simp [AN.FloerCappedOrbit.angleLoop]
        rw [hloop0] at hlim
        refine hlim.congr' ?_
        have hgt0 : {u : unitInterval | (0 : ℝ) < (u : ℝ)} ∈ 𝓝 s :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds (by linarith only [hs1])
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgt0] with u hu hu0
        have hne1 : (u : ℝ) ≠ 1 := fun h => hu (Subtype.ext (h.trans hs1.symm))
        exact (hmain_eq u (ne_of_gt hu0) hne1).symm
      · have hopen : IsOpen {u : unitInterval | (u : ℝ) ≠ 0 ∧ (u : ℝ) ≠ 1} :=
          (isOpen_compl_singleton.preimage continuous_subtype_val).inter
            (isOpen_compl_singleton.preimage continuous_subtype_val)
        have hdom_open : IsOpen (AN.cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd i
            (t.tree.main i)) := by
          simp only [AN.cylinderDomain, if_pos rfl]
          exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
        obtain ⟨hne_neg, hne_pos, _⟩ := hray_in s hs0 hs1
        have hx_dom : F.symm (r s) ∈ AN.cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd i
            (t.tree.main i) := by
          simp only [AN.cylinderDomain, if_pos rfl, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or]
          exact ⟨hne_neg, hne_pos⟩
        have hmap_cont : ContinuousAt (t.building.map i (t.tree.main i)) (F.symm (r s)) :=
          (t.building.map_smooth i (t.tree.main i) (t.tree.main_piece i)).continuousOn.continuousAt
            (hdom_open.mem_nhds hx_dom)
        have hcomp : ContinuousAt (fun u : unitInterval =>
            t.building.map i (t.tree.main i) (F.symm (r u))) s :=
          hmap_cont.comp (F.symm.continuous.comp hr_cont).continuousAt
        refine hcomp.congr ?_
        filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with u ⟨hu0, hu1⟩
        simp only [γ_path, if_neg hu0, if_neg hu1]
  refine ⟨⟨⟨γ_path, hcont_path⟩, ?_, ?_⟩⟩
  · simp only [γ_path, unitInterval.coe_zero, if_pos rfl]
  · simp only [γ_path, unitInterval.coe_one, if_neg one_ne_zero, if_pos rfl]

private theorem joined_orbit_of_trajectory {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (t : FloerTrajectory σ γm γp k) (j : Fin (k + 1)) :
    Joined (γm.loop 0) ((t.building.orbit j).loop 0) := by
  have hfirst : (t.building.orbit 0).loop 0 = γm.loop 0 := by
    have h0 := t.building.orbit_first
    have hp := t.line.first
    generalize hv : t.line.vertex 0 = v at h0 hp
    subst hp
    exact congrArg (fun γ : σ.Orbit 0 => γ.loop 0) h0
  rw [← hfirst]
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => exact Joined.refl _
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_lt_succ hj
    exact (ih (Nat.lt_trans hm (Nat.lt_succ_self k))).trans (joined_piece_ends t ⟨m, hm⟩)

end TrajectoryPath

/-! ### 3. Canonical orbit recapping and full `ActionStatement` proof -/

section ActionProof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- Recapping an orbit by `a : capChangeGroup X` is uniquely determined. -/
theorem recapped_unique {H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ γ₁ γ₂ : AN.FloerCappedOrbit M.symp H}
    (h₁ : Recapped a γ γ₁) (h₂ : Recapped a γ γ₂) : γ₁ = γ₂ := by
  rcases γ with ⟨l, hs, ho, c⟩
  rcases γ₁ with ⟨l₁, hs₁, ho₁, c₁⟩
  rcases γ₂ with ⟨l₂, hs₂, ho₂, c₂⟩
  rcases h₁ with ⟨hl₁, D₁, D'₁, hD₁, hD'₁, hsub₁⟩
  rcases h₂ with ⟨hl₂, D₂, D'₂, hD₂, hD'₂, hsub₂⟩
  dsimp only at hl₁ hl₂ hD₁ hD'₁ hD₂ hD'₂
  subst hl₁
  subst hl₂
  have h12 : (QuotientAddGroup.mk D₁.chain :
      AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk D₂.chain :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (AN.FloerCap.toClass_eq_iff D₁ D₂ |>.mp (hD₁.trans hD₂.symm))
  have h12' : (QuotientAddGroup.mk D'₁.chain :
      AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk D'₂.chain := by
    have hq : QuotientAddGroup.mk D'₁.chain - QuotientAddGroup.mk D₁.chain =
        QuotientAddGroup.mk D'₂.chain - QuotientAddGroup.mk D₂.chain :=
      hsub₁.trans hsub₂.symm
    rw [h12] at hq
    exact sub_left_inj.mp hq
  have hcap : c₁ = c₂ := by
    rw [← hD'₁, ← hD'₂]
    exact (AN.FloerCap.toClass_eq_iff D'₁ D'₂).mpr (QuotientAddGroup.eq_iff_sub_mem.mp h12')
  subst hcap
  rfl

/-- Given a reference recapping `hm : Recapped a γ₀ γ₀'`, any orbit `γ` in the same path component
as `γ₀.loop 0` admits a recapped orbit `γ'` with `Recapped a γ γ'`. -/
theorem exists_recapped_of_joined (hCov : CoverStatement M)
    {H₀ H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ₀ γ₀' : AN.FloerCappedOrbit M.symp H₀} (hm : Recapped a γ₀ γ₀')
    (γ : AN.FloerCappedOrbit M.symp H) (hjoin : Joined (γ₀.loop 0) (γ.loop 0)) :
    ∃ γ' : AN.FloerCappedOrbit M.symp H, Recapped a γ γ' := by
  let T : TriangleChart := canonicalTriangleChart
  let D : DiskChain := recapDiskChain T
  let x₀ : X := γ₀.loop 0
  have hTri : TriangleStatement X := triangleStatement_proved X
  let mkCapped : ∀ {H' : X → AN.FloerTime → ℝ} (ω : AN.FloerCappedOrbit M.symp H'),
      Joined x₀ (ω.loop 0) → CappedLoop D M x₀ := fun ω hj =>
    let Dω := Classical.choose ω.boundsDisk
    let l : NullLoop M x₀ :=
      { loop := fun z => ω.loop (turn.symm z)
        smooth := by
          have h := ω.smooth
          convert h using 1
          funext s
          rw [Homeomorph.symm_apply_apply]
        bounds := ⟨toCap T Dω⟩
        component := by
          simpa only [Homeomorph.symm_apply_apply] using hj }
    ⟨l, capClass D (toCap T Dω)⟩
  obtain ⟨hLoop0, D₀, D₀', hD₀, hD₀', hsub₀⟩ := hm
  obtain ⟨Dγ, hDγ⟩ := γ.boundsDisk
  let l₀ : NullLoop M x₀ :=
    { loop := fun z => γ₀.loop (turn.symm z)
      smooth := by
        have h := γ₀.smooth
        convert h using 1
        funext s
        rw [Homeomorph.symm_apply_apply]
      bounds := ⟨toCap T D₀⟩
      component := by
        simpa only [Homeomorph.symm_apply_apply] using Joined.refl x₀ }
  let u₀ : Cap l₀.loop := toCap T D₀
  let D₀'_cast : AN.FloerCap γ₀.loop := hLoop0 ▸ D₀'
  have hD₀'_chain : D₀'_cast.chain = D₀'.chain := by
    cases hLoop0; rfl
  let u₀' : Cap l₀.loop := toCap T D₀'_cast
  let p₀ : CappedLoop D M x₀ := ⟨l₀, capClass D u₀⟩
  let p₀' : CappedLoop D M x₀ := ⟨l₀, capClass D u₀'⟩
  obtain ⟨_, _, actCov, hRec, _, _, _, _, hTrans, _⟩ := hCov D x₀
  obtain ⟨g, hg, _⟩ := (hTrans p₀ p₀').mp rfl
  obtain ⟨l_eq, v₀, v₀', hp₀, hp₀', hg_eq⟩ := (hRec g p₀ p₀').mp hg
  have hbase_eq : l_eq = l₀ := congrArg CappedLoop.base hp₀.symm
  subst hbase_eq
  have hv₀_eq : capClass D v₀ = capClass D u₀ := by
    have := congrArg CappedLoop.cap hp₀.symm
    simpa only [p₀] using this
  have hv₀'_eq : capClass D v₀' = capClass D u₀' := by
    have := congrArg CappedLoop.cap hp₀'.symm
    simpa only [p₀'] using this
  have hglued_g : gluedClass D u₀' u₀ = g.val := by
    rw [← hg_eq]
    have h1 : gluedClass D v₀' u₀' = 0 := (sameCap_iff D v₀' u₀').mp hv₀'_eq
    have h2 : gluedClass D v₀ u₀ = 0 := (sameCap_iff D v₀ u₀).mp hv₀_eq
    have hadd : ∀ (a b c : Cap l₀.loop),
        gluedClass D a c = gluedClass D a b + gluedClass D b c := by
      intro a b c
      unfold gluedClass relClass
      rw [← map_add]
      congr 1
      apply Subtype.ext
      change diskChain D a - diskChain D c =
        (diskChain D a - diskChain D b) + (diskChain D b - diskChain D c)
      abel
    have hsub_u : gluedClass D v₀' u₀ = gluedClass D v₀' v₀ + gluedClass D v₀ u₀ := hadd v₀' v₀ u₀
    have hsub_u' : gluedClass D v₀' u₀ = gluedClass D v₀' u₀' + gluedClass D u₀' u₀ := hadd v₀' u₀' u₀
    rw [h2, add_zero] at hsub_u
    rw [h1, zero_add] at hsub_u'
    exact hsub_u'.symm.trans hsub_u
  let lγ : NullLoop M x₀ :=
    { loop := fun z => γ.loop (turn.symm z)
      smooth := by
        have h := γ.smooth
        convert h using 1
        funext s
        rw [Homeomorph.symm_apply_apply]
      bounds := ⟨toCap T Dγ⟩
      component := by
        simpa only [Homeomorph.symm_apply_apply] using hjoin }
  let uγ : Cap lγ.loop := toCap T Dγ
  let pγ : CappedLoop D M x₀ := ⟨lγ, capClass D uγ⟩
  obtain ⟨lγ', w, w', hpγ, _, hgw⟩ := (hRec g pγ (actCov g pγ)).mp rfl
  have hlγ_eq : lγ' = lγ := congrArg CappedLoop.base hpγ.symm
  subst hlγ_eq
  have hw_eq : capClass D w = capClass D uγ := by
    have := congrArg CappedLoop.cap hpγ.symm
    simpa only [pγ] using this
  have hglued_eq : gluedClass D w' w = gluedClass D u₀' u₀ := hgw.trans hglued_g.symm
  have hchain_eq := (gluedClass_eq_iff_floerCap_sub_eq T u₀ u₀' w w').mp hglued_eq
  have htri_u₀ : (triangleCap T u₀).chain = D₀.chain := triangleCap_toCap_chain T D₀
  have htri_u₀' : (triangleCap T u₀').chain = D₀'.chain :=
    (triangleCap_toCap_chain T D₀'_cast).trans hD₀'_chain
  rw [htri_u₀, htri_u₀', hsub₀] at hchain_eq
  have hloop_γ : (fun t : AN.FloerTime => lγ.loop (turn t)) = γ.loop := by
    funext t
    simp only [lγ, Homeomorph.symm_apply_apply]
  let Dw : AN.FloerCap γ.loop := hloop_γ ▸ (triangleCap T w)
  let Dw' : AN.FloerCap γ.loop := hloop_γ ▸ (triangleCap T w')
  have hDw_chain : Dw.chain = (triangleCap T w).chain := by
    generalize_proofs h
    cases h
    rfl
  have hDw'_chain : Dw'.chain = (triangleCap T w').chain := by
    generalize_proofs h
    cases h
    rfl
  have hDw_class : Dw.toClass = γ.cap := by
    rw [← hDγ]
    have hsame : gluedClass D w uγ = 0 := (sameCap_iff D w uγ).mp hw_eq
    have htc := (hTri.2 D lγ.loop w uγ T T).mpr hsame
    rw [AN.FloerCap.toClass_eq_iff] at htc ⊢
    rw [hDw_chain, ← triangleCap_toCap_chain T Dγ]
    exact htc
  refine ⟨⟨γ.loop, γ.smooth, γ.ode, Dw'.toClass⟩, rfl, Dw, Dw', hDw_class, rfl, ?_⟩
  rw [hDw_chain, hDw'_chain]
  exact hchain_eq

/-- Chosen recapped orbit for `γ` when `Joined (γ₀.loop 0) (γ.loop 0)`. -/
private def recapOrbit (hCov : CoverStatement M)
    {H₀ H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ₀ γ₀' : AN.FloerCappedOrbit M.symp H₀} (hm : Recapped a γ₀ γ₀')
    (γ : AN.FloerCappedOrbit M.symp H) (hjoin : Joined (γ₀.loop 0) (γ.loop 0)) :
    AN.FloerCappedOrbit M.symp H :=
  Classical.choose (exists_recapped_of_joined hCov hm γ hjoin)

private theorem recapOrbit_spec (hCov : CoverStatement M)
    {H₀ H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ₀ γ₀' : AN.FloerCappedOrbit M.symp H₀} (hm : Recapped a γ₀ γ₀')
    (γ : AN.FloerCappedOrbit M.symp H) (hjoin : Joined (γ₀.loop 0) (γ.loop 0)) :
    Recapped a γ (recapOrbit hCov hm γ hjoin) :=
  Classical.choose_spec (exists_recapped_of_joined hCov hm γ hjoin)

private theorem recapOrbit_heq (hCov : CoverStatement M)
    {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} (hm : Recapped a γm γm')
    {v₁ v₂ : Fin (n + 1)} (hv : v₁ = v₂)
    {γ₁ : σ.Orbit v₁} {γ₂ : σ.Orbit v₂} (hγ : HEq γ₁ γ₂)
    (hj₁ : Joined (γm.loop 0) (γ₁.loop 0)) (hj₂ : Joined (γm.loop 0) (γ₂.loop 0)) :
    HEq (recapOrbit hCov hm γ₁ hj₁) (recapOrbit hCov hm γ₂ hj₂) := by
  subst hv
  cases eq_of_heq hγ
  exact heq_of_eq (recapped_unique (recapOrbit_spec hCov hm γ₁ hj₁) (recapOrbit_spec hCov hm γ₁ hj₂))

/-- Recapping every intermediate orbit of a Floer trajectory `t : FloerTrajectory σ γm γp k`
while keeping `tree`, `line`, and `map` completely unchanged. -/
private def recapTraj (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    (t : FloerTrajectory σ γm γp k) : FloerTrajectory σ γm' γp' k where
  tree := t.tree
  line := t.line
  building :=
    { orbit := fun j => recapOrbit hCov hm (t.building.orbit j) (joined_orbit_of_trajectory t j)
      orbit_first := by
        have h0 := t.building.orbit_first
        have hspec := recapOrbit_spec hCov hm (t.building.orbit 0) (joined_orbit_of_trajectory t 0)
        have hf := t.line.first
        generalize hv : t.line.vertex 0 = v at h0 hspec hf ⊢
        subst hf
        exact recapped_unique (h0 ▸ hspec) hm
      orbit_last := by
        have hl := t.building.orbit_last
        have hspec := recapOrbit_spec hCov hm (t.building.orbit (Fin.last k))
          (joined_orbit_of_trajectory t (Fin.last k))
        have hlf := t.line.last
        generalize hv : t.line.vertex (Fin.last k) = v at hl hspec hlf ⊢
        subst hlf
        exact recapped_unique (hl ▸ hspec) hp
      map := t.building.map
      map_smooth := t.building.map_smooth
      map_node := t.building.map_node
      asymptotic_neg := fun i => by
        have hloop : (recapOrbit hCov hm (t.building.orbit i.castSucc)
            (joined_orbit_of_trajectory t i.castSucc)).angleLoop =
            (t.building.orbit i.castSucc).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop
          rw [(recapOrbit_spec hCov hm (t.building.orbit i.castSucc)
            (joined_orbit_of_trajectory t i.castSucc)).1]
        rw [hloop]
        exact t.building.asymptotic_neg i
      asymptotic_pos := fun i => by
        have hloop : (recapOrbit hCov hm (t.building.orbit i.succ)
            (joined_orbit_of_trajectory t i.succ)).angleLoop =
            (t.building.orbit i.succ).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop
          rw [(recapOrbit_spec hCov hm (t.building.orbit i.succ)
            (joined_orbit_of_trajectory t i.succ)).1]
        rw [hloop]
        exact t.building.asymptotic_pos i
      finite_energy := t.building.finite_energy
      homology := fun i D₀' D₁' hD₀' hD₁' => by
        have hspec0 := recapOrbit_spec hCov hm (t.building.orbit i.castSucc)
          (joined_orbit_of_trajectory t i.castSucc)
        have hspec1 := recapOrbit_spec hCov hm (t.building.orbit i.succ)
          (joined_orbit_of_trajectory t i.succ)
        obtain ⟨hl0, D₀, E₀', hD₀, hE₀', hsub0⟩ := hspec0
        obtain ⟨hl1, D₁, E₁', hD₁, hE₁', hsub1⟩ := hspec1
        have hloop0 : (recapOrbit hCov hm (t.building.orbit i.castSucc)
            (joined_orbit_of_trajectory t i.castSucc)).angleLoop =
            (t.building.orbit i.castSucc).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop; rw [hl0]
        have hloop1 : (recapOrbit hCov hm (t.building.orbit i.succ)
            (joined_orbit_of_trajectory t i.succ)).angleLoop =
            (t.building.orbit i.succ).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop; rw [hl1]
        rw [hloop0, hloop1]
        have horig := t.building.homology i D₀ D₁ hD₀ hD₁
        have h0_eq : (QuotientAddGroup.mk D₀'.chain :
            AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk E₀'.chain :=
          QuotientAddGroup.eq_iff_sub_mem.mpr
            ((AN.FloerCap.toClass_eq_iff D₀' E₀').mp (hD₀'.trans hE₀'.symm))
        have h1_eq : (QuotientAddGroup.mk D₁'.chain :
            AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk E₁'.chain :=
          QuotientAddGroup.eq_iff_sub_mem.mpr
            ((AN.FloerCap.toClass_eq_iff D₁' E₁').mp (hD₁'.trans hE₁'.symm))
        rw [← QuotientAddGroup.eq_zero_iff]
        simp only [QuotientAddGroup.mk_sub]
        rw [h0_eq, h1_eq]
        have hdiff :
            (QuotientAddGroup.mk E₁'.chain - QuotientAddGroup.mk E₀'.chain -
              QuotientAddGroup.mk (t.tree.pieceChain t.building.map
                (t.building.orbit i.castSucc).angleLoop (t.building.orbit i.succ).angleLoop i) :
              AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) =
            (QuotientAddGroup.mk E₁'.chain - QuotientAddGroup.mk D₁.chain) -
              (QuotientAddGroup.mk E₀'.chain - QuotientAddGroup.mk D₀.chain) +
              (QuotientAddGroup.mk D₁.chain - QuotientAddGroup.mk D₀.chain -
                QuotientAddGroup.mk (t.tree.pieceChain t.building.map
                  (t.building.orbit i.castSucc).angleLoop (t.building.orbit i.succ).angleLoop i)) := by
          abel
        rw [hdiff, hsub1, hsub0, sub_self, zero_add]
        have horig_q : (QuotientAddGroup.mk (D₁.chain - D₀.chain -
            t.tree.pieceChain t.building.map (t.building.orbit i.castSucc).angleLoop
              (t.building.orbit i.succ).angleLoop i) :
            AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = 0 :=
          QuotientAddGroup.eq_zero_iff.mpr horig
        simpa only [QuotientAddGroup.mk_sub] using horig_q }
  equation := t.equation

private def recapTraj_match (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    (t : FloerTrajectory σ γm γp k) :
    FloerTrajectory.Match (σ := σ) (σ' := σ) (· = ·) (· = ·)
      (fun x y => ∃ h : x.1 = y.1, Recapped a x.2 (h ▸ y.2))
      t (recapTraj hCov hm hp t) where
  branch := Equiv.refl _
  mob _ := Equiv.refl _
  shift _ := 0
  piece_eq _ := rfl
  main_eq _ := rfl
  mob_holomorphic _ := mdifferentiable_id
  mob_symm_holomorphic _ := mdifferentiable_id
  negEnd_eq _ := rfl
  posEnd_eq _ := rfl
  glue _ _ hrel := hrel
  glue_symm _ _ hrel := hrel
  cylinder_eq _ _ _ _ _ := by simp [recapTraj]
  line_rel _ _ := by simp [recapTraj]
  vertex_rel _ := rfl
  map_eq _ _ _ _ _ := rfl
  orbit_rel j := ⟨rfl, recapOrbit_spec hCov hm (t.building.orbit j) (joined_orbit_of_trajectory t j)⟩

private def recapIso (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    {t₁ t₂ : FloerTrajectory σ γm γp k} (iso : FloerTrajectory.Iso t₁ t₂) :
    FloerTrajectory.Iso (recapTraj hCov hm hp t₁) (recapTraj hCov hm hp t₂) where
  branch := iso.branch
  mob := iso.mob
  shift := iso.shift
  piece_eq := iso.piece_eq
  main_eq := iso.main_eq
  mob_holomorphic := iso.mob_holomorphic
  mob_symm_holomorphic := iso.mob_symm_holomorphic
  negEnd_eq := iso.negEnd_eq
  posEnd_eq := iso.posEnd_eq
  glue := iso.glue
  glue_symm := iso.glue_symm
  cylinder_eq := iso.cylinder_eq
  line_rel := iso.line_rel
  vertex_rel := iso.vertex_rel
  map_eq := iso.map_eq
  orbit_rel j := recapOrbit_heq hCov hm (iso.vertex_rel j).symm (iso.orbit_rel j) _ _

private def unrecapAut (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    {t : FloerTrajectory σ γm γp k}
    (iso : FloerTrajectory.Aut (recapTraj hCov hm hp t)) : FloerTrajectory.Aut t where
  branch := iso.branch
  mob := iso.mob
  shift := iso.shift
  piece_eq := iso.piece_eq
  main_eq := iso.main_eq
  mob_holomorphic := iso.mob_holomorphic
  mob_symm_holomorphic := iso.mob_symm_holomorphic
  negEnd_eq := iso.negEnd_eq
  posEnd_eq := iso.posEnd_eq
  glue := iso.glue
  glue_symm := iso.glue_symm
  cylinder_eq := iso.cylinder_eq
  line_rel := iso.line_rel
  vertex_rel := iso.vertex_rel
  map_eq := iso.map_eq
  orbit_rel _ := HEq.rfl

private theorem recapTraj_isStable (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    {t : FloerTrajectory σ γm γp k} (ht : t.IsStable) :
    (recapTraj hCov hm hp t).IsStable := by
  haveI : Finite (FloerTrajectory.Aut t) := ht
  refine Finite.of_injective (unrecapAut hCov hm hp) ?_
  intro i₁ i₂ heq
  cases i₁
  cases i₂
  simp only [unrecapAut, FloerTrajectory.Match.mk.injEq] at heq ⊢
  exact heq

private def actionModuliMap (hCov : CoverStatement M) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp') :
    FloerModuli σ γm γp → FloerModuli σ γm' γp' :=
  Quot.lift
    (fun s : StableTrajectory σ γm γp =>
      StableTrajectory.mk (recapTraj hCov hm hp s.1.2) (recapTraj_isStable hCov hm hp s.2))
    (fun s₁ s₂ hrel => by
      obtain ⟨hk, ⟨iso⟩⟩ := hrel
      rcases s₁ with ⟨⟨k₁, t₁⟩, ht₁⟩
      rcases s₂ with ⟨⟨k₂, t₂⟩, ht₂⟩
      dsimp only at hk
      subst hk
      exact Quot.sound ⟨rfl, ⟨recapIso hCov hm hp iso⟩⟩)

/-- Complete proof of `ActionStatement` given `CoverStatement M` and topological uniqueness of
`PointedClasses 0 (2 + r)` (`r ≥ 1`). -/
theorem actionStatement_proved
    (hCov : CoverStatement M)
    (hUniq : ∀ (C₁ C₂ : DM.CurveMetrics) (A₁ A₂ : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₁ (A₁ 0 (2 + r) h)) →
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₂ (A₂ 0 (2 + r) h)) →
      GW.ContinuousFibres C₁ → GW.ContinuousFibres C₂ →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C₁.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C₂.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n)
    (a : capChangeGroup X) (γm γm' : σ.Orbit 0) (γp γp' : σ.Orbit (Fin.last n))
    (hm : Recapped a γm γm') (hp : Recapped a γp γp') :
    ActionStatement σ a γm γm' γp γp' hm hp := by
  refine ⟨actionModuliMap hCov hm hp, ?_, ?_⟩
  · intro k t ht
    exact ⟨recapTraj hCov hm hp t, recapTraj_isStable hCov hm hp ht, rfl,
      ⟨recapTraj_match hCov hm hp t⟩⟩
  · intro D D' hB hB'
    obtain ⟨A, hA, hFib⟩ := hB.universal
    obtain ⟨A', hA', hFib'⟩ := hB'.universal
    have hcompP : ∀ r : ℕ, 0 < r →
        @CompactSpace (DM.PointedClasses 0 (2 + r))
          (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact (hA r hsr).2.2.1
    have hpts : ∀ r : ℕ, 0 < r →
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (D'.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact hUniq D.curves D'.curves A A' hA hA' hFib hFib' r hsr
    have htop_eq : gromovTopology (σ := σ) (γm := γm') (γp := γp') D' =
        gromovTopology (σ := σ) (γm := γm') (γp := γp') D :=
      (gromovTopology_eq_of_points_top_eq M D D' hcompP hpts).symm
    rw [htop_eq]
    refine @continuous_def _ _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)
      (gromovTopology (σ := σ) (γm := γm') (γp := γp') D) _ |>.mpr fun V hV => ?_
    rw [floerGromovOpen_iff] at hV ⊢
    intro s hs r L hL
    let s' : StableTrajectory σ γm' γp' :=
      ⟨⟨s.1.1, recapTraj hCov hm hp s.1.2⟩, recapTraj_isStable hCov hm hp s.2⟩
    have hs' : Quot.mk _ s' ∈ V := hs
    obtain ⟨ε, hε, hsub⟩ := hV s' hs' r L hL
    refine ⟨ε, hε, ?_⟩
    rintro x ⟨b, hb, K, hclose⟩
    change actionModuliMap hCov hm hp x ∈ V
    apply hsub
    refine ⟨⟨⟨b.1.1, recapTraj hCov hm hp b.1.2⟩, recapTraj_isStable hCov hm hp b.2⟩, ?_, K, hclose⟩
    rw [← hb]
    rfl

end ActionProof

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.ActionMap
end
