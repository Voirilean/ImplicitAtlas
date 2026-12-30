import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

set_option synthInstance.maxHeartbeats 200000

/-!
# Boundary-cancelling `DiskChain` and chain-level recapping equivalence

Constructs `recapDiskChain T : DiskChain` from a `TriangleChart T` whose boundary filler cancels
identically in every difference `diskChain D v - diskChain D u`, establishing the chain-level
equivalence `gluedClass_eq_iff_floerCap_sub_eq` between glued `GW.H₂ X` sphere classes and
differences in `AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X`, together with the inverse cap
conversion `toCap`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison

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

private def constSimplex (n : ℕ) (x : CappingDisk) : Simplex n CappingDisk :=
  ContinuousMap.const _ x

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
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (turn.symm z)
    have hbz : boundaryPoint z = boundaryPoint (turn (t : AN.FloerTime)) := by
      rw [ht_eq, Homeomorph.apply_symm_apply]
    change D.disk (T.param.symm (boundaryPoint z)) = γ (turn.symm z)
    rw [hbz, ← ht_eq]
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
      have hedge := D.edge01 q rfl
      have hval : q.val 1 / 3 = t := by change (3 * t) / 3 = t; ring
      rwa [hval] at hedge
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

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison
end
