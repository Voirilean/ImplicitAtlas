import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.ComplexLinear
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.ConjTransport
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic

/-!
# Direct sums of Fredholm operators with a complex-linear partner

Given Banach spaces `W, Y` with continuous complex structures `cW, cY`, any Fredholm operator
`A : W →L[ℝ] Y` and any `ℂ`-linear Fredholm operator `B : W →L[ℝ] Y`:
- `prodOp A B : W × W →L[ℝ] Y × Y` is Fredholm with `ker(A ⊕ B) ≃ ker A × ker B` and
  `coker(A ⊕ B) ≃ coker A × coker B`.
- Pairing any real frames of `ker A, coker A` with the canonical complex frames of `ker B, coker B`
  defines a canonical, frame-independent orientation isomorphism
  `addComplexOrient : fredholmOrientation A ≃ₗ[ℤ] fredholmOrientation (prodOp A B)`.
- Product `Centre` charts `prodCentre cA cB` satisfy a positive-scalar comparison with `cA.scale`
  for all `A ∈ cA.domain` and all `ℂ`-linear `B ∈ cB.domain`, simultaneously proving:
  1. `pathTransport_prodOp_left`: transport along `t ↦ p t ⊕ B` (fixed `ℂ`-linear `B`) is
     conjugated to `pathTransport h p` by `addComplexOrient`;
  2. `pathTransport_prodOp_right_complex`: transport along `t ↦ D ⊕ q t` (fixed `D`, `ℂ`-linear
     path `q`) equals `(addComplexOrient D (q 0)).symm.trans (addComplexOrient D (q 1))`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

section ProdOp

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Direct sum `A ⊕ B : W × W →L[ℝ] Y × Y`. -/
def prodOp (A B : W →L[ℝ] Y) : (W × W) →L[ℝ] (Y × Y) :=
  A.prodMap B

@[simp] theorem prodOp_apply (A B : W →L[ℝ] Y) (p : W × W) :
    prodOp A B p = (A p.1, B p.2) := rfl

theorem continuous_clm_prod {T A B C : Type*} [TopologicalSpace T]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : T → (A →L[ℝ] B)} {g : T → (A →L[ℝ] C)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => (f t).prod (g t)) := by
  have heq : (fun t => (f t).prod (g t)) =
      fun t => (ContinuousLinearMap.inl ℝ B C).comp (f t) +
        (ContinuousLinearMap.inr ℝ B C).comp (g t) := by
    funext t; ext a <;> simp
  rw [heq]
  exact (continuous_const.clm_comp hf).add (continuous_const.clm_comp hg)

theorem continuous_prodOp_left (B : W →L[ℝ] Y) :
    Continuous (fun A : W →L[ℝ] Y => prodOp A B) := by
  have h : (fun A : W →L[ℝ] Y => prodOp A B) =
      fun A => (A.comp (ContinuousLinearMap.fst ℝ W W)).prod
        (B.comp (ContinuousLinearMap.snd ℝ W W)) := by
    funext A; ext p <;> rfl
  rw [h]
  exact continuous_clm_prod (Continuous.clm_comp continuous_id continuous_const) continuous_const

theorem continuous_prodOp_right (A : W →L[ℝ] Y) :
    Continuous (fun B : W →L[ℝ] Y => prodOp A B) := by
  have h : (fun B : W →L[ℝ] Y => prodOp A B) =
      fun B => (A.comp (ContinuousLinearMap.fst ℝ W W)).prod
        (B.comp (ContinuousLinearMap.snd ℝ W W)) := by
    funext B; ext p <;> rfl
  rw [h]
  exact continuous_clm_prod continuous_const (Continuous.clm_comp continuous_id continuous_const)

/-- Canonical identification `ker A × ker B ≃ₗ[ℝ] ker (A ⊕ B)`. -/
def kerProdEquiv (A B : W →L[ℝ] Y) :
    (operatorKernel A × operatorKernel B) ≃ₗ[ℝ] operatorKernel (prodOp A B) where
  toFun p := ⟨(p.1.val, p.2.val), Prod.ext p.1.property p.2.property⟩
  invFun z := (⟨z.val.1, congrArg Prod.fst z.property⟩, ⟨z.val.2, congrArg Prod.snd z.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical identification `coker A × coker B ≃ₗ[ℝ] coker (A ⊕ B)`. -/
def cokerProdEquiv (A B : W →L[ℝ] Y) :
    (operatorCokernel A × operatorCokernel B) ≃ₗ[ℝ] operatorCokernel (prodOp A B) :=
  LinearEquiv.ofLinear
    ((Submodule.liftQ (LinearMap.range A.toLinearMap)
        ((LinearMap.range (prodOp A B).toLinearMap).mkQ.comp (LinearMap.inl ℝ Y Y))
        (by
          rintro _ ⟨w, rfl⟩
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨(w, 0), Prod.ext rfl (map_zero B)⟩)).coprod
      (Submodule.liftQ (LinearMap.range B.toLinearMap)
        ((LinearMap.range (prodOp A B).toLinearMap).mkQ.comp (LinearMap.inr ℝ Y Y))
        (by
          rintro _ ⟨w, rfl⟩
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inr_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨(0, w), Prod.ext (map_zero A) rfl⟩)))
    (Submodule.liftQ (LinearMap.range (prodOp A B).toLinearMap)
      ((LinearMap.range A.toLinearMap).mkQ.prodMap (LinearMap.range B.toLinearMap).mkQ)
      (by
        rintro _ ⟨⟨w₁, w₂⟩, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Submodule.mkQ_apply,
          Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
        exact ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩))
    (by
      apply Submodule.linearMap_qext
      apply LinearMap.ext; rintro ⟨y₁, y₂⟩
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.prodMap_apply, LinearMap.coprod_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, LinearMap.id_apply, ← Submodule.Quotient.mk_add, Prod.mk_add_mk,
        add_zero, zero_add])
    (by
      apply LinearMap.ext; rintro ⟨q₁, q₂⟩
      obtain ⟨y₁, rfl⟩ := (LinearMap.range A.toLinearMap).mkQ_surjective q₁
      obtain ⟨y₂, rfl⟩ := (LinearMap.range B.toLinearMap).mkQ_surjective q₂
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, Submodule.liftQ_apply,
        LinearMap.inl_apply, LinearMap.inr_apply, Submodule.mkQ_apply,
        ← Submodule.Quotient.mk_add, Prod.mk_add_mk, add_zero, zero_add,
        LinearMap.prodMap_apply, LinearMap.id_apply])

theorem cokerProdEquiv_apply (A B : W →L[ℝ] Y) (y₁ y₂ : Y) :
    cokerProdEquiv A B ((LinearMap.range A.toLinearMap).mkQ y₁,
      (LinearMap.range B.toLinearMap).mkQ y₂) =
      (LinearMap.range (prodOp A B).toLinearMap).mkQ (y₁, y₂) := by
  simp only [cokerProdEquiv, LinearEquiv.ofLinear_apply, LinearMap.coprod_apply,
    Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    Submodule.mkQ_apply, ← Submodule.Quotient.mk_add, Prod.mk_add_mk, add_zero, zero_add]

theorem fredholmCondition_prodOp {A B : W →L[ℝ] Y}
    (hA : fredholmCondition A) (hB : fredholmCondition B) :
    fredholmCondition (prodOp A B) := by
  have hrange : Set.range (prodOp A B) = Set.range A ×ˢ Set.range B := by
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_range, Set.mem_prod, prodOp_apply]
    constructor
    · rintro ⟨⟨w₁, w₂⟩, h⟩
      exact ⟨⟨w₁, congrArg Prod.fst h⟩, ⟨w₂, congrArg Prod.snd h⟩⟩
    · rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩
      exact ⟨(w₁, w₂), Prod.ext h₁ h₂⟩
  letI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  letI : FiniteDimensional ℝ (operatorKernel B) := hB.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  letI : FiniteDimensional ℝ (operatorCokernel B) := hB.2.2
  refine ⟨?_, Module.Finite.equiv (kerProdEquiv A B), Module.Finite.equiv (cokerProdEquiv A B)⟩
  rw [hrange]
  exact hA.1.prod hB.1

end ProdOp

/-! ### Canonical direct-sum orientation with a `ℂ`-linear partner -/

section AddComplexPartner

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Determinant-line isomorphism `determinantModel A ≃ₗ[ℝ] determinantModel (prodOp A B)` built
from arbitrary frames `(aA, cA)` of `(ker A, coker A)` and the canonical complex frames of
`(ker B, coker B)`. -/
def addComplexDet (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (A B : W →L[ℝ] Y) (hA : fredholmCondition A) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (aA : DetFrame.Frame (operatorKernel A)) (cA : DetFrame.Frame (operatorCokernel A)) :
    determinantModel A ≃ₗ[ℝ] determinantModel (prodOp A B) := by
  letI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  letI : FiniteDimensional ℝ (operatorKernel B) := hBf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  let aB := (cW.kernel cY B hB).canonicalFrame
  let cB := (cW.cokernel cY B hB).canonicalFrame
  exact (coord aA cA).trans
    (coord (append aA aB (kerProdEquiv A B)) (append cA cB (cokerProdEquiv A B))).symm

/-- `addComplexDet` is completely independent of the chosen frames `(aA, cA)`. -/
theorem addComplexDet_frameIndependent (cW : ContinuousComplexStruct W)
    (cY : ContinuousComplexStruct Y) (A B : W →L[ℝ] Y)
    (hA : fredholmCondition A) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (aA aA' : DetFrame.Frame (operatorKernel A))
    (cA cA' : DetFrame.Frame (operatorCokernel A)) :
    addComplexDet cW cY A B hA hBf hB aA cA = addComplexDet cW cY A B hA hBf hB aA' cA' := by
  letI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  letI : FiniteDimensional ℝ (operatorKernel B) := hBf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  letI : FiniteDimensional ℝ (operatorKernel (prodOp A B)) := (fredholmCondition_prodOp hA hBf).2.1
  letI : FiniteDimensional ℝ (operatorCokernel (prodOp A B)) := (fredholmCondition_prodOp hA hBf).2.2
  let aB := (cW.kernel cY B hB).canonicalFrame
  let cB := (cW.cokernel cY B hB).canonicalFrame
  apply LinearEquiv.ext
  intro x
  apply (coord (append aA' aB (kerProdEquiv A B)) (append cA' cB (cokerProdEquiv A B))).injective
  simp only [addComplexDet, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [coord_frameChange (append aA aB (kerProdEquiv A B)) (append aA' aB (kerProdEquiv A B))
    (append cA cB (cokerProdEquiv A B)) (append cA' cB (cokerProdEquiv A B)),
    LinearEquiv.apply_symm_apply, coord_frameChange aA aA' cA cA']
  have h1 : (append aA' aB (kerProdEquiv A B)).det (append aA aB (kerProdEquiv A B)) =
      aA'.det aA := by
    rw [det_append_eq]
    have hcomp : (kerProdEquiv A B).symm.toLinearMap ∘ₗ (kerProdEquiv A B).toLinearMap =
        LinearMap.id := LinearMap.ext fun p => (kerProdEquiv A B).symm_apply_apply p
    rw [hcomp, LinearMap.det_id, Basis.det_self, one_mul, mul_one]
  have h2 : (append cA cB (cokerProdEquiv A B)).det (append cA' cB (cokerProdEquiv A B)) =
      cA.det cA' := by
    rw [det_append_eq]
    have hcomp : (cokerProdEquiv A B).symm.toLinearMap ∘ₗ (cokerProdEquiv A B).toLinearMap =
        LinearMap.id := LinearMap.ext fun p => (cokerProdEquiv A B).symm_apply_apply p
    rw [hcomp, LinearMap.det_id, Basis.det_self, one_mul, mul_one]
  rw [h1, h2]
  exact (LinearEquiv.apply_symm_apply _ _).symm

/-- Canonical orientation comparison `fredholmOrientation A ≃ₗ[ℤ] fredholmOrientation (A ⊕ B)`
for a `ℂ`-linear Fredholm partner `B`. -/
def addComplexOrient (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (A B : W →L[ℝ] Y) (hA : fredholmCondition A) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w)) :
    fredholmOrientation A ≃ₗ[ℤ] fredholmOrientation (prodOp A B) := by
  letI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  exact orientationTransport (addComplexDet cW cY A B hA hBf hB
    (Module.finBasis ℝ (operatorKernel A)) (Module.finBasis ℝ (operatorCokernel A)))

private theorem push_apply {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (b : DetFrame.Frame U) (e : U ≃ₗ[ℝ] V) (i : Fin (Module.finrank ℝ V)) :
    DetFrame.push b e i = e (b ((finCongr e.finrank_eq).symm i)) := by
  simp [DetFrame.push]

set_option maxHeartbeats 800000 in
/-- `addComplexOrient` intertwines conjugation on the left factor. -/
theorem addComplexOrient_conj_left (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (A B : W →L[ℝ] Y) (hA : fredholmCondition A) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (e : W ≃L[ℝ] W) (f : Y ≃L[ℝ] Y) :
    let hAB := fredholmCondition_prodOp hA hBf
    let cgA := conjOfEquiv A e f hA
    let cgAB := conjOfEquiv (prodOp A B) (e.prod (ContinuousLinearEquiv.refl ℝ W))
      (f.prod (ContinuousLinearEquiv.refl ℝ Y)) hAB
    have heq : conjugated (prodOp A B) (e.prod (ContinuousLinearEquiv.refl ℝ W))
        (f.prod (ContinuousLinearEquiv.refl ℝ Y)) = prodOp (conjugated A e f) B := by
      ext <;> rfl
    (cgA.orientation A e f hA).trans (addComplexOrient cW cY (conjugated A e f) B cgA.fredholm hBf hB) =
      (addComplexOrient cW cY A B hA hBf hB).trans
        ((cgAB.orientation (prodOp A B) _ _ hAB).trans (orientCast heq)) := by
  intro hAB cgA cgAB heq
  letI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  letI : FiniteDimensional ℝ (operatorKernel B) := hBf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  letI : FiniteDimensional ℝ (operatorKernel (conjugated A e f)) := cgA.fredholm.2.1
  letI : FiniteDimensional ℝ (operatorCokernel (conjugated A e f)) := cgA.fredholm.2.2
  let aA := Module.finBasis ℝ (operatorKernel A)
  let cA := Module.finBasis ℝ (operatorCokernel A)
  let aB := (cW.kernel cY B hB).canonicalFrame
  let cB := (cW.cokernel cY B hB).canonicalFrame
  unfold addComplexOrient
  rw [addComplexDet_frameIndependent cW cY (conjugated A e f) B cgA.fredholm hBf hB
      (Module.finBasis ℝ _) (DetFrame.push aA cgA.ker) (Module.finBasis ℝ _) (DetFrame.push cA cgA.coker),
    frameIndependent (prodOp A B) _ _ cgAB hAB
      (append aA aB (kerProdEquiv A B)) (append cA cB (cokerProdEquiv A B)),
    frameIndependent A e f cgA hA aA cA]
  change (orientationTransport (DetFrame.transport aA cA cgA.ker cgA.coker)).trans
      (orientationTransport (addComplexDet cW cY (conjugated A e f) B cgA.fredholm hBf hB
        (DetFrame.push aA cgA.ker) (DetFrame.push cA cgA.coker))) =
    ((orientationTransport (addComplexDet cW cY A B hA hBf hB aA cA)).trans
      (orientationTransport (DetFrame.transport (append aA aB (kerProdEquiv A B))
        (append cA cB (cokerProdEquiv A B)) cgAB.ker cgAB.coker))).trans (orientCast heq)
  rw [← orientationTransport_trans, ← orientationTransport_trans]
  -- Both sides transport `(aA, cA) ↦ (append (push aA cgA.ker) aB, append (push cA cgA.coker) cB)`
  have hstep : ∀ (D' : (W × W) →L[ℝ] (Y × Y)) (hD' : D' = prodOp (conjugated A e f) B)
      (u : operatorKernel (prodOp A B) ≃ₗ[ℝ] operatorKernel D')
      (v : operatorCokernel (prodOp A B) ≃ₗ[ℝ] operatorCokernel D')
      (hu : ∀ p : operatorKernel A × operatorKernel B,
        (u (kerProdEquiv A B p)).val = (e p.1.val, p.2.val))
      (hv : ∀ y₁ y₂ : Y, v ((LinearMap.range (prodOp A B).toLinearMap).mkQ (y₁, y₂)) =
        (LinearMap.range D'.toLinearMap).mkQ (f y₁, y₂)),
      orientationTransport
        ((DetFrame.transport aA cA cgA.ker cgA.coker).trans
          (addComplexDet cW cY (conjugated A e f) B cgA.fredholm hBf hB
            (DetFrame.push aA cgA.ker) (DetFrame.push cA cgA.coker))) =
      (orientationTransport
        ((addComplexDet cW cY A B hA hBf hB aA cA).trans
          (DetFrame.transport (append aA aB (kerProdEquiv A B)) (append cA cB (cokerProdEquiv A B))
            u v))).trans (orientCast hD') := by
    rintro _ rfl u v hu hv
    simp only [orientCast_refl, LinearEquiv.trans_refl]
    congr 1
    apply LinearEquiv.ext
    intro x
    apply (coord (append (DetFrame.push aA cgA.ker) aB (kerProdEquiv (conjugated A e f) B))
      (append (DetFrame.push cA cgA.coker) cB (cokerProdEquiv (conjugated A e f) B))).injective
    have hK : DetFrame.push (append aA aB (kerProdEquiv A B)) u =
        append (DetFrame.push aA cgA.ker) aB (kerProdEquiv (conjugated A e f) B) := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex (kerProdEquiv (conjugated A e f) B)).surjective i
      rw [append_apply]
      have hidx : (finCongr u.finrank_eq).symm (appendIndex (kerProdEquiv (conjugated A e f) B) s) =
          appendIndex (kerProdEquiv A B) (Equiv.sumCongr (finCongr cgA.ker.finrank_eq).symm (Equiv.refl _) s) := by
        apply Fin.ext
        rcases s with j | k
        · rfl
        · change Module.finrank ℝ (operatorKernel (conjugated A e f)) + k.val =
            Module.finrank ℝ (operatorKernel A) + k.val
          rw [cgA.ker.finrank_eq]
      rw [push_apply, hidx, append_apply]
      apply Subtype.ext
      rcases s with j | k
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, prod_inl, hu, push_apply]
        change (e (aA ((finCongr cgA.ker.finrank_eq).symm j)).val, (0 : W)) =
          ((cgA.ker (aA ((finCongr cgA.ker.finrank_eq).symm j))).val, (0 : W))
        rw [cgA.ker_apply]
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, prod_inr, hu]
        change (e (0 : W), (aB k).val) = ((0 : W), (aB k).val)
        rw [map_zero]
    have hC : DetFrame.push (append cA cB (cokerProdEquiv A B)) v =
        append (DetFrame.push cA cgA.coker) cB (cokerProdEquiv (conjugated A e f) B) := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex (cokerProdEquiv (conjugated A e f) B)).surjective i
      rw [append_apply]
      have hidx : (finCongr v.finrank_eq).symm (appendIndex (cokerProdEquiv (conjugated A e f) B) s) =
          appendIndex (cokerProdEquiv A B) (Equiv.sumCongr (finCongr cgA.coker.finrank_eq).symm (Equiv.refl _) s) := by
        apply Fin.ext
        rcases s with j | k
        · rfl
        · change Module.finrank ℝ (operatorCokernel (conjugated A e f)) + k.val =
            Module.finrank ℝ (operatorCokernel A) + k.val
          rw [cgA.coker.finrank_eq]
      rw [push_apply, hidx, append_apply]
      rcases s with j | k
      · simp only [Equiv.sumCongr_apply, Sum.map_inl, prod_inl]
        obtain ⟨y₁, hy₁⟩ := (LinearMap.range A.toLinearMap).mkQ_surjective
          (cA ((finCongr cgA.coker.finrank_eq).symm j))
        have hz : (0 : operatorCokernel B) = (LinearMap.range B.toLinearMap).mkQ 0 := rfl
        rw [← hy₁, hz, cokerProdEquiv_apply, hv, push_apply, ← hy₁, cgA.coker_apply,
          cokerProdEquiv_apply]
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, prod_inr]
        obtain ⟨y₂, hy₂⟩ := (LinearMap.range B.toLinearMap).mkQ_surjective (cB k)
        have hz : (0 : operatorCokernel A) = (LinearMap.range A.toLinearMap).mkQ 0 := rfl
        rw [← hy₂, hz, cokerProdEquiv_apply, hv, map_zero, ← cokerProdEquiv_apply]
        rfl
    simp only [LinearEquiv.trans_apply, addComplexDet, DetFrame.transport]
    rw [← hK, ← hC]
    simp only [LinearEquiv.apply_symm_apply]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  exact hstep _ heq cgAB.ker cgAB.coker
    (fun p => cgAB.ker_apply (kerProdEquiv A B p))
    (fun y₁ y₂ => cgAB.coker_apply (y₁, y₂))

set_option maxHeartbeats 800000 in
/-- For a `ℂ`-linear conjugation `(e, f)` on the right factor `B`, `(id ⊕ e, id ⊕ f)` intertwines
`addComplexOrient A B` with `addComplexOrient A (conjugated B e f)`. -/
theorem addComplexOrient_conj_right_complex (cW : ContinuousComplexStruct W)
    (cY : ContinuousComplexStruct Y) (A B : W →L[ℝ] Y)
    (hA : fredholmCondition A) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (e : W ≃L[ℝ] W) (f : Y ≃L[ℝ] Y)
    (he : ∀ w, e (cW.J w) = cW.J (e w)) (hf : ∀ y, f (cY.J y) = cY.J (f y)) :
    let hAB := fredholmCondition_prodOp hA hBf
    let cgB := conjOfEquiv B e f hBf
    let cgAB := conjOfEquiv (prodOp A B) ((ContinuousLinearEquiv.refl ℝ W).prod e)
      ((ContinuousLinearEquiv.refl ℝ Y).prod f) hAB
    have hB' : ∀ w, conjugated B e f (cW.J w) = cY.J (conjugated B e f w) := fun w => by
      have hes : e.symm (cW.J w) = cW.J (e.symm w) := by
        apply e.injective
        rw [e.apply_symm_apply, he, e.apply_symm_apply]
      change f (B (e.symm (cW.J w))) = cY.J (f (B (e.symm w)))
      rw [hes, hB, hf]
    have heq : conjugated (prodOp A B) ((ContinuousLinearEquiv.refl ℝ W).prod e)
        ((ContinuousLinearEquiv.refl ℝ Y).prod f) = prodOp A (conjugated B e f) := by
      ext <;> rfl
    (addComplexOrient cW cY A B hA hBf hB).trans
        ((cgAB.orientation (prodOp A B) _ _ hAB).trans (orientCast heq)) =
      addComplexOrient cW cY A (conjugated B e f) hA cgB.fredholm hB' := by
  intro hAB cgB cgAB hB' heq
  letI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  letI : FiniteDimensional ℝ (operatorKernel B) := hBf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  letI : FiniteDimensional ℝ (operatorKernel (conjugated B e f)) := cgB.fredholm.2.1
  letI : FiniteDimensional ℝ (operatorCokernel (conjugated B e f)) := cgB.fredholm.2.2
  let aA := Module.finBasis ℝ (operatorKernel A)
  let cA := Module.finBasis ℝ (operatorCokernel A)
  let aB := (cW.kernel cY B hB).canonicalFrame
  let cB := (cW.cokernel cY B hB).canonicalFrame
  let aB' := (cW.kernel cY (conjugated B e f) hB').canonicalFrame
  let cB' := (cW.cokernel cY (conjugated B e f) hB').canonicalFrame
  have hkerJ : ∀ x : operatorKernel B,
      cgB.ker ((cW.kernel cY B hB).J x) = (cW.kernel cY (conjugated B e f) hB').J (cgB.ker x) := by
    intro x
    apply Subtype.ext
    rw [cgB.ker_apply]
    exact he x.val
  have hcokerJ : ∀ q : operatorCokernel B,
      cgB.coker ((cW.cokernel cY B hB).J q) =
        (cW.cokernel cY (conjugated B e f) hB').J (cgB.coker q) := by
    intro q
    obtain ⟨y, rfl⟩ := (LinearMap.range B.toLinearMap).mkQ_surjective q
    change cgB.coker ((LinearMap.range B.toLinearMap).mkQ (cY.J y)) =
      (LinearMap.range (conjugated B e f).toLinearMap).mkQ (cY.J (f y))
    rw [cgB.coker_apply, hf]
  have hposK : 0 < aB'.det (DetFrame.push aB cgB.ker) :=
    (cW.kernel cY B hB).canonicalFrame_push_det_pos (cW.kernel cY (conjugated B e f) hB') cgB.ker hkerJ
  have hposC : 0 < cB'.det (DetFrame.push cB cgB.coker) :=
    (cW.cokernel cY B hB).canonicalFrame_push_det_pos (cW.cokernel cY (conjugated B e f) hB') cgB.coker hcokerJ
  have hposC' : 0 < (DetFrame.push cB cgB.coker).det cB' := by
    have hmul := det_frame_swap (DetFrame.push cB cgB.coker) cB'
    exact pos_of_mul_pos_left (hmul ▸ zero_lt_one) hposC.le
  unfold addComplexOrient
  rw [frameIndependent (prodOp A B) _ _ cgAB hAB
      (append aA aB (kerProdEquiv A B)) (append cA cB (cokerProdEquiv A B))]
  change ((orientationTransport (addComplexDet cW cY A B hA hBf hB aA cA)).trans
      (orientationTransport (DetFrame.transport (append aA aB (kerProdEquiv A B))
        (append cA cB (cokerProdEquiv A B)) cgAB.ker cgAB.coker))).trans (orientCast heq) =
    orientationTransport (addComplexDet cW cY A (conjugated B e f) hA cgB.fredholm hB' aA cA)
  rw [← orientationTransport_trans]
  have hstep : ∀ (D' : (W × W) →L[ℝ] (Y × Y)) (hD' : D' = prodOp A (conjugated B e f))
      (u : operatorKernel (prodOp A B) ≃ₗ[ℝ] operatorKernel D')
      (v : operatorCokernel (prodOp A B) ≃ₗ[ℝ] operatorCokernel D')
      (hu : ∀ p : operatorKernel A × operatorKernel B,
        (u (kerProdEquiv A B p)).val = (p.1.val, e p.2.val))
      (hv : ∀ y₁ y₂ : Y, v ((LinearMap.range (prodOp A B).toLinearMap).mkQ (y₁, y₂)) =
        (LinearMap.range D'.toLinearMap).mkQ (y₁, f y₂)),
      (orientationTransport
        ((addComplexDet cW cY A B hA hBf hB aA cA).trans
          (DetFrame.transport (append aA aB (kerProdEquiv A B)) (append cA cB (cokerProdEquiv A B))
            u v))).trans (orientCast hD') =
      orientationTransport (addComplexDet cW cY A (conjugated B e f) hA cgB.fredholm hB' aA cA) := by
    rintro _ rfl u v hu hv
    simp only [orientCast_refl, LinearEquiv.trans_refl]
    -- Show the two `determinantModel` equivalences differ by a positive scalar!
    refine orientationTransport_eq_of_pos_smul _ _
      (aB'.det (DetFrame.push aB cgB.ker) * (DetFrame.push cB cgB.coker).det cB')⁻¹
      (inv_pos.mpr (mul_pos hposK hposC')) fun x => ?_
    letI : FiniteDimensional ℝ (operatorKernel (prodOp A (conjugated B e f))) :=
      (fredholmCondition_prodOp hA cgB.fredholm).2.1
    letI : FiniteDimensional ℝ (operatorCokernel (prodOp A (conjugated B e f))) :=
      (fredholmCondition_prodOp hA cgB.fredholm).2.2
    have hK : DetFrame.push (append aA aB (kerProdEquiv A B)) u =
        append aA (DetFrame.push aB cgB.ker) (kerProdEquiv A (conjugated B e f)) := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex (kerProdEquiv A (conjugated B e f))).surjective i
      rw [append_apply]
      have hidx : (finCongr u.finrank_eq).symm (appendIndex (kerProdEquiv A (conjugated B e f)) s) =
          appendIndex (kerProdEquiv A B) (Equiv.sumCongr (Equiv.refl _) (finCongr cgB.ker.finrank_eq).symm s) := by
        apply Fin.ext
        rcases s with j | k <;> rfl
      rw [push_apply, hidx, append_apply]
      apply Subtype.ext
      rcases s with j | k
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, prod_inl, hu]
        change ((aA j).val, e (0 : W)) = ((aA j).val, (0 : W))
        rw [map_zero]
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, prod_inr, hu, push_apply]
        change ((0 : W), e (aB ((finCongr cgB.ker.finrank_eq).symm k)).val) =
          ((0 : W), (cgB.ker (aB ((finCongr cgB.ker.finrank_eq).symm k))).val)
        rw [cgB.ker_apply]
    have hC : DetFrame.push (append cA cB (cokerProdEquiv A B)) v =
        append cA (DetFrame.push cB cgB.coker) (cokerProdEquiv A (conjugated B e f)) := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex (cokerProdEquiv A (conjugated B e f))).surjective i
      rw [append_apply]
      have hidx : (finCongr v.finrank_eq).symm (appendIndex (cokerProdEquiv A (conjugated B e f)) s) =
          appendIndex (cokerProdEquiv A B) (Equiv.sumCongr (Equiv.refl _) (finCongr cgB.coker.finrank_eq).symm s) := by
        apply Fin.ext
        rcases s with j | k <;> rfl
      rw [push_apply, hidx, append_apply]
      rcases s with j | k
      · simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, prod_inl]
        obtain ⟨y₁, hy₁⟩ := (LinearMap.range A.toLinearMap).mkQ_surjective (cA j)
        have hz : (0 : operatorCokernel B) = (LinearMap.range B.toLinearMap).mkQ 0 := rfl
        rw [← hy₁, hz, cokerProdEquiv_apply, hv, map_zero, ← cokerProdEquiv_apply]
        rfl
      · simp only [Equiv.sumCongr_apply, Sum.map_inr, prod_inr]
        obtain ⟨y₂, hy₂⟩ := (LinearMap.range B.toLinearMap).mkQ_surjective
          (cB ((finCongr cgB.coker.finrank_eq).symm k))
        have hz : (0 : operatorCokernel A) = (LinearMap.range A.toLinearMap).mkQ 0 := rfl
        rw [← hy₂, hz, cokerProdEquiv_apply, hv, push_apply, ← hy₂, cgB.coker_apply,
          cokerProdEquiv_apply]
    apply (coord (append aA aB' (kerProdEquiv A (conjugated B e f)))
      (append cA cB' (cokerProdEquiv A (conjugated B e f)))).injective
    rw [map_smul]
    simp only [LinearEquiv.trans_apply, addComplexDet, DetFrame.transport]
    rw [LinearEquiv.apply_symm_apply, coord_frameChange
      (DetFrame.push (append aA aB (kerProdEquiv A B)) u)
      (append aA aB' (kerProdEquiv A (conjugated B e f)))
      (DetFrame.push (append cA cB (cokerProdEquiv A B)) v)
      (append cA cB' (cokerProdEquiv A (conjugated B e f))),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hK, hC]
    have hdK : (append aA aB' (kerProdEquiv A (conjugated B e f))).det
        (append aA (DetFrame.push aB cgB.ker) (kerProdEquiv A (conjugated B e f))) =
        aB'.det (DetFrame.push aB cgB.ker) := by
      rw [det_append_eq]
      have hcomp : (kerProdEquiv A (conjugated B e f)).symm.toLinearMap ∘ₗ
          (kerProdEquiv A (conjugated B e f)).toLinearMap = LinearMap.id :=
        LinearMap.ext fun p => (kerProdEquiv A (conjugated B e f)).symm_apply_apply p
      rw [hcomp, LinearMap.det_id, Basis.det_self, one_mul, one_mul]
    have hdC : (append cA (DetFrame.push cB cgB.coker) (cokerProdEquiv A (conjugated B e f))).det
        (append cA cB' (cokerProdEquiv A (conjugated B e f))) =
        (DetFrame.push cB cgB.coker).det cB' := by
      rw [det_append_eq]
      have hcomp : (cokerProdEquiv A (conjugated B e f)).symm.toLinearMap ∘ₗ
          (cokerProdEquiv A (conjugated B e f)).toLinearMap = LinearMap.id :=
        LinearMap.ext fun p => (cokerProdEquiv A (conjugated B e f)).symm_apply_apply p
      rw [hcomp, LinearMap.det_id, Basis.det_self, one_mul, one_mul]
    rw [hdK, hdC, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (mul_pos hposK hposC').ne', one_mul]
  exact hstep _ heq cgAB.ker cgAB.coker
    (fun p => cgAB.ker_apply (kerProdEquiv A B p))
    (fun y₁ y₂ => cgAB.coker_apply (y₁, y₂))

end AddComplexPartner

/-! ### Product `Centre` charts with a `ℂ`-linear second factor -/

section ProdCentre

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A `Centre` chart for a `ℂ`-linear Fredholm operator `B` whose auxiliary space, stabilization
map, right inverse, and frames are all compatible with the complex structures. -/
structure ComplexCentre (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (B : W →L[ℝ] Y) (hBf : fredholmCondition B) (hB : ∀ w, B (cW.J w) = cY.J (B w)) where
  m : ℕ
  aux : Aux (2 * m) →ₗ[ℝ] Y
  aux_J : ∀ a, aux ((ContinuousComplexStruct.auxComplex m).J a) = cY.J (aux a)
  right : Y →L[ℝ] Aux (2 * m) × W
  split : SplitBy (augmented B aux) right
  right_J : ∀ y, right (cY.J y) = ((ContinuousComplexStruct.auxComplex m).prod cW).J (right y)

def ComplexCentre.toCentre {cW : ContinuousComplexStruct W} {cY : ContinuousComplexStruct Y}
    {B : W →L[ℝ] Y} {hBf : fredholmCondition B} {hB : ∀ w, B (cW.J w) = cY.J (B w)}
    (cb : ComplexCentre cW cY B hBf hB) : Centre B := by
  letI := stabilized_finite B cb.aux hBf
  exact
    { dim := 2 * cb.m
      aux := cb.aux
      right := cb.right
      split := cb.split
      basisK := (cW.stabKernel cY cb.m B cb.aux hB cb.aux_J).canonicalFrame
      basisF := (ContinuousComplexStruct.auxComplex cb.m).toAlg.canonicalFrame }

theorem exists_complexCentre (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (B : W →L[ℝ] Y) (hBf : fredholmCondition B) (hB : ∀ w, B (cW.J w) = cY.J (B w)) :
    Nonempty (ComplexCentre cW cY B hBf hB) := by
  obtain ⟨m, L, hL, hs⟩ := cW.exists_complex_stabilization cY B hBf hB
  obtain ⟨Q, hQ, hQJ⟩ := cW.exists_complex_right_inverse cY m B L hBf hB hL hs
  exact ⟨⟨m, L, hL, Q, hQ, hQJ⟩⟩

/-- Canonical continuous linear equivalence `Aux n₁ × Aux n₂ ≃L[ℝ] Aux (n₁ + n₂)`. -/
def auxSumEquiv (n₁ n₂ : ℕ) : (Aux n₁ × Aux n₂) ≃L[ℝ] Aux (n₁ + n₂) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun f := (fun i => f (finSumFinEquiv (Sum.inl i)), fun j => f (finSumFinEquiv (Sum.inr j)))
  left_inv p := Prod.ext
    (funext fun i => by simp)
    (funext fun j => by simp)
  right_inv f := funext fun i => by
    cases h : finSumFinEquiv.symm i with
    | inl j =>
      have hi : i = finSumFinEquiv (Sum.inl j) := finSumFinEquiv.symm_apply_eq.mp h
      simp [hi]
    | inr k =>
      have hi : i = finSumFinEquiv (Sum.inr k) := finSumFinEquiv.symm_apply_eq.mp h
      simp [hi]
  map_add' _ _ := funext fun i => by
    rcases h : finSumFinEquiv.symm i with j | k <;>
      simp only [h, Pi.add_apply, Prod.fst_add, Prod.snd_add, Sum.elim_inl, Sum.elim_inr]
  map_smul' _ _ := funext fun i => by
    rcases h : finSumFinEquiv.symm i with j | k <;>
      simp only [h, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Sum.elim_inl, Sum.elim_inr,
        RingHom.id_apply]
  continuous_toFun := continuous_pi fun i => by
    rcases h : finSumFinEquiv.symm i with j | k
    · simpa only [h, Sum.elim_inl] using (continuous_apply j).comp (continuous_fst (X := Aux n₁) (Y := Aux n₂))
    · simpa only [h, Sum.elim_inr] using (continuous_apply k).comp (continuous_snd (X := Aux n₁) (Y := Aux n₂))
  continuous_invFun := (continuous_pi fun i => continuous_apply _).prod_mk
    (continuous_pi fun j => continuous_apply _)

@[simp] theorem auxSumEquiv_symm_fst {n₁ n₂ : ℕ} (a : Aux n₁) (b : Aux n₂) :
    ((auxSumEquiv n₁ n₂).symm (auxSumEquiv n₁ n₂ (a, b))).1 = a :=
  congrArg Prod.fst ((auxSumEquiv n₁ n₂).symm_apply_apply (a, b))

@[simp] theorem auxSumEquiv_symm_snd {n₁ n₂ : ℕ} (a : Aux n₁) (b : Aux n₂) :
    ((auxSumEquiv n₁ n₂).symm (auxSumEquiv n₁ n₂ (a, b))).2 = b :=
  congrArg Prod.snd ((auxSumEquiv n₁ n₂).symm_apply_apply (a, b))

/-- Stabilization map `Aux (n₁ + n₂) →ₗ[ℝ] Y × Y` built from `L₁ : Aux n₁ →ₗ[ℝ] Y` and
`L₂ : Aux n₂ →ₗ[ℝ] Y`. -/
def prodAux {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y) (L₂ : Aux n₂ →ₗ[ℝ] Y) :
    Aux (n₁ + n₂) →ₗ[ℝ] (Y × Y) :=
  (L₁.prodMap L₂).comp (auxSumEquiv n₁ n₂).symm.toLinearEquiv.toLinearMap

/-- Canonical equivalence `stabilizedKernel A L₁ × stabilizedKernel B L₂ ≃ₗ[ℝ] stabilizedKernel (A ⊕ B) (L₁ ⊕ L₂)`. -/
def stabKerProdEquiv {n₁ n₂ : ℕ} (A B : W →L[ℝ] Y)
    (L₁ : Aux n₁ →ₗ[ℝ] Y) (L₂ : Aux n₂ →ₗ[ℝ] Y) :
    (stabilizedKernel A L₁ × stabilizedKernel B L₂) ≃ₗ[ℝ]
      stabilizedKernel (prodOp A B) (prodAux L₁ L₂) where
  toFun p := ⟨(auxSumEquiv n₁ n₂ (p.1.val.1, p.2.val.1), (p.1.val.2, p.2.val.2)), by
    change (L₁ ((auxSumEquiv n₁ n₂).symm (auxSumEquiv n₁ n₂ (p.1.val.1, p.2.val.1))).1,
        L₂ ((auxSumEquiv n₁ n₂).symm (auxSumEquiv n₁ n₂ (p.1.val.1, p.2.val.1))).2) +
      (A p.1.val.2, B p.2.val.2) = (0, 0)
    rw [auxSumEquiv_symm_fst, auxSumEquiv_symm_snd]
    exact Prod.ext p.1.property p.2.property⟩
  invFun z :=
    let ab := (auxSumEquiv n₁ n₂).symm z.val.1
    (⟨(ab.1, z.val.2.1), congrArg Prod.fst z.property⟩,
     ⟨(ab.2, z.val.2.2), congrArg Prod.snd z.property⟩)
  left_inv p := Prod.ext
    (Subtype.ext (Prod.ext (auxSumEquiv_symm_fst _ _) rfl))
    (Subtype.ext (Prod.ext (auxSumEquiv_symm_snd _ _) rfl))
  right_inv z := Subtype.ext (Prod.ext ((auxSumEquiv n₁ n₂).apply_symm_apply z.val.1) rfl)
  map_add' p q := Subtype.ext (Prod.ext (map_add (auxSumEquiv n₁ n₂) (p.1.val.1, p.2.val.1) (q.1.val.1, q.2.val.1)) rfl)
  map_smul' r p := Subtype.ext (Prod.ext (map_smul (auxSumEquiv n₁ n₂) r (p.1.val.1, p.2.val.1)) rfl)

/-- Re-grouping isomorphism `(Aux n₁ × W) × (Aux n₂ × W) ≃L[ℝ] Aux (n₁ + n₂) × (W × W)`. -/
def prodStabDomEquiv (n₁ n₂ : ℕ) :
    ((Aux n₁ × W) × (Aux n₂ × W)) ≃L[ℝ] (Aux (n₁ + n₂) × (W × W)) where
  toFun p := (auxSumEquiv n₁ n₂ (p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := (((auxSumEquiv n₁ n₂).symm q.1).1, q.2.1) |> fun a =>
    (a, (((auxSumEquiv n₁ n₂).symm q.1).2, q.2.2))
  left_inv p := Prod.ext
    (Prod.ext (auxSumEquiv_symm_fst _ _) rfl)
    (Prod.ext (auxSumEquiv_symm_snd _ _) rfl)
  right_inv q := Prod.ext ((auxSumEquiv n₁ n₂).apply_symm_apply q.1) rfl
  map_add' p q := Prod.ext (map_add (auxSumEquiv n₁ n₂) (p.1.1, p.2.1) (q.1.1, q.2.1)) rfl
  map_smul' r p := Prod.ext (map_smul (auxSumEquiv n₁ n₂) r (p.1.1, p.2.1)) rfl
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ((continuous_snd.comp continuous_fst).prod_mk (continuous_snd.comp continuous_snd))
    exact (auxSumEquiv n₁ n₂).continuous.comp
      ((continuous_fst.comp continuous_fst).prod_mk (continuous_fst.comp continuous_snd))
  continuous_invFun := by
    have hs : Continuous (fun q : Aux (n₁ + n₂) × (W × W) => (auxSumEquiv n₁ n₂).symm q.1) :=
      (auxSumEquiv n₁ n₂).symm.continuous.comp continuous_fst
    exact ((continuous_fst.comp hs).prod_mk (continuous_fst.comp continuous_snd)).prod_mk
      ((continuous_snd.comp hs).prod_mk (continuous_snd.comp continuous_snd))

/-- Product `Centre` chart `cA ⊕ cB` on `prodOp A₀ B₀`. -/
def prodCentre {A₀ B₀ : W →L[ℝ] Y} (cA : Centre A₀) (cB : Centre B₀)
    (hA₀ : fredholmCondition A₀) (hB₀ : fredholmCondition B₀) :
    Centre (prodOp A₀ B₀) := by
  letI := stabilized_finite A₀ cA.aux hA₀
  letI := stabilized_finite B₀ cB.aux hB₀
  exact
    { dim := cA.dim + cB.dim
      aux := prodAux cA.aux cB.aux
      right := (prodStabDomEquiv cA.dim cB.dim).toContinuousLinearMap.comp (cA.right.prodMap cB.right)
      split := fun ⟨y₁, y₂⟩ => by
        change (cA.aux ((auxSumEquiv cA.dim cB.dim).symm (auxSumEquiv cA.dim cB.dim
            ((cA.right y₁).1, (cB.right y₂).1))).1,
          cB.aux ((auxSumEquiv cA.dim cB.dim).symm (auxSumEquiv cA.dim cB.dim
            ((cA.right y₁).1, (cB.right y₂).1))).2) +
          (A₀ (cA.right y₁).2, B₀ (cB.right y₂).2) = (y₁, y₂)
        rw [auxSumEquiv_symm_fst, auxSumEquiv_symm_snd]
        exact Prod.ext (cA.split y₁) (cB.split y₂)
      basisK := append cA.basisK cB.basisK (stabKerProdEquiv A₀ B₀ cA.aux cB.aux)
      basisF := append cA.basisF cB.basisF (auxSumEquiv cA.dim cB.dim).toLinearEquiv }

theorem prodCentre_comp_right {A₀ B₀ A B : W →L[ℝ] Y} (cA : Centre A₀) (cB : Centre B₀)
    (hA₀ : fredholmCondition A₀) (hB₀ : fredholmCondition B₀) :
    (augmented (prodOp A B) (prodCentre cA cB hA₀ hB₀).aux).comp
        (prodCentre cA cB hA₀ hB₀).right =
      ((augmented A cA.aux).comp cA.right).prodMap ((augmented B cB.aux).comp cB.right) := by
  apply ContinuousLinearMap.ext
  rintro ⟨y₁, y₂⟩
  apply Prod.ext
  · change cA.aux ((auxSumEquiv cA.dim cB.dim).symm (auxSumEquiv cA.dim cB.dim
      ((cA.right y₁).1, (cB.right y₂).1))).1 + A (cA.right y₁).2 = cA.aux (cA.right y₁).1 + A (cA.right y₁).2
    rw [auxSumEquiv_symm_fst]
  · change cB.aux ((auxSumEquiv cA.dim cB.dim).symm (auxSumEquiv cA.dim cB.dim
      ((cA.right y₁).1, (cB.right y₂).1))).2 + B (cB.right y₂).2 = cB.aux (cB.right y₂).1 + B (cB.right y₂).2
    rw [auxSumEquiv_symm_snd]

theorem prodCentre_mem {A₀ B₀ A B : W →L[ℝ] Y} (cA : Centre A₀) (cB : Centre B₀)
    (hA₀ : fredholmCondition A₀) (hB₀ : fredholmCondition B₀)
    (hA : A ∈ cA.domain) (hB : B ∈ cB.domain) :
    prodOp A B ∈ (prodCentre cA cB hA₀ hB₀).domain := by
  obtain ⟨eA, heA⟩ := hA
  obtain ⟨eB, heB⟩ := hB
  refine ⟨eA.prod eB, ?_⟩
  rw [prodCentre_comp_right, heA, heB]
  apply ContinuousLinearMap.ext; rintro ⟨y₁, y₂⟩; rfl

theorem prodCentre_correct {A₀ B₀ A B : W →L[ℝ] Y} (cA : Centre A₀) (cB : Centre B₀)
    (hA₀ : fredholmCondition A₀) (hB₀ : fredholmCondition B₀)
    (hA : A ∈ cA.domain) (hB : B ∈ cB.domain) :
    correct (augmented (prodOp A B) (prodCentre cA cB hA₀ hB₀).aux)
        (prodCentre cA cB hA₀ hB₀).right =
      (prodStabDomEquiv cA.dim cB.dim).toContinuousLinearMap.comp
        ((correct (augmented A cA.aux) cA.right).prodMap
          (correct (augmented B cB.aux) cB.right)) := by
  obtain ⟨eA, heA⟩ := hA
  obtain ⟨eB, heB⟩ := hB
  have heAB : (augmented (prodOp A B) (prodCentre cA cB hA₀ hB₀).aux).comp
      (prodCentre cA cB hA₀ hB₀).right = (eA.prod eB).toContinuousLinearMap := by
    rw [prodCentre_comp_right, heA, heB]
    apply ContinuousLinearMap.ext; rintro ⟨y₁, y₂⟩; rfl
  apply ContinuousLinearMap.ext
  rintro ⟨y₁, y₂⟩
  rw [correct, correct, correct, heAB, heA, heB,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearMap.inverse_equiv]
  rfl

theorem prodCentre_move {A₀ B₀ A B : W →L[ℝ] Y} (cA : Centre A₀) (cB : Centre B₀)
    (hA₀ : fredholmCondition A₀) (hB₀ : fredholmCondition B₀)
    (hA : A ∈ cA.domain) (hB : B ∈ cB.domain)
    (p : stabilizedKernel A₀ cA.aux × stabilizedKernel B₀ cB.aux) :
    (prodCentre cA cB hA₀ hB₀).move (prodCentre_mem cA cB hA₀ hB₀ hA hB)
      (stabKerProdEquiv A₀ B₀ cA.aux cB.aux p) =
      stabKerProdEquiv A B cA.aux cB.aux (cA.move hA p.1, cB.move hB p.2) := by
  apply Subtype.ext
  change project (augmented (prodOp A B) (prodCentre cA cB hA₀ hB₀).aux)
      (correct (augmented (prodOp A B) (prodCentre cA cB hA₀ hB₀).aux) (prodCentre cA cB hA₀ hB₀).right)
      (auxSumEquiv cA.dim cB.dim (p.1.val.1, p.2.val.1), (p.1.val.2, p.2.val.2)) = _
  rw [project_apply, prodCentre_correct cA cB hA₀ hB₀ hA hB]
  have haug : augmented (prodOp A B) (prodCentre cA cB hA₀ hB₀).aux
      (auxSumEquiv cA.dim cB.dim (p.1.val.1, p.2.val.1), (p.1.val.2, p.2.val.2)) =
      (augmented A cA.aux p.1.val, augmented B cB.aux p.2.val) := by
    change (cA.aux ((auxSumEquiv cA.dim cB.dim).symm (auxSumEquiv cA.dim cB.dim (p.1.val.1, p.2.val.1))).1,
        cB.aux ((auxSumEquiv cA.dim cB.dim).symm (auxSumEquiv cA.dim cB.dim (p.1.val.1, p.2.val.1))).2) +
      (A p.1.val.2, B p.2.val.2) = _
    rw [auxSumEquiv_symm_fst, auxSumEquiv_symm_snd]
    rfl
  rw [haug]
  refine Prod.ext ?_ rfl
  change auxSumEquiv cA.dim cB.dim (p.1.val.1, p.2.val.1) -
      auxSumEquiv cA.dim cB.dim ((correct (augmented A cA.aux) cA.right (augmented A cA.aux p.1.val)).1,
        (correct (augmented B cB.aux) cB.right (augmented B cB.aux p.2.val)).1) =
      auxSumEquiv cA.dim cB.dim ((p.1.val - correct (augmented A cA.aux) cA.right (augmented A cA.aux p.1.val)).1,
        (p.2.val - correct (augmented B cB.aux) cB.right (augmented B cB.aux p.2.val)).1)
  rw [← map_sub]
  rfl

/-- For a `ComplexCentre`, `cb.toCentre.move hB'` is `ℂ`-linear whenever `B'` is `ℂ`-linear. -/
theorem complexCentre_move_J {cW : ContinuousComplexStruct W} {cY : ContinuousComplexStruct Y}
    {B₀ B : W →L[ℝ] Y} {hB₀f : fredholmCondition B₀} {hB₀ : ∀ w, B₀ (cW.J w) = cY.J (B₀ w)}
    (cb : ComplexCentre cW cY B₀ hB₀f hB₀)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    (hmem : B ∈ cb.toCentre.domain) (x : stabilizedKernel B₀ cb.aux) :
    cb.toCentre.move hmem ((cW.stabKernel cY cb.m B₀ cb.aux hB₀ cb.aux_J).J x) =
      (cW.stabKernel cY cb.m B cb.aux hB cb.aux_J).J (cb.toCentre.move hmem x) := by
  obtain ⟨e, he⟩ := hmem
  have hAugJ : ∀ z, augmented B cb.aux (((ContinuousComplexStruct.auxComplex cb.m).prod cW).J z) =
      cY.J (augmented B cb.aux z) := fun z => by
    change cb.aux ((ContinuousComplexStruct.auxComplex cb.m).J z.1) + B (cW.J z.2) =
      cY.J (cb.aux z.1 + B z.2)
    rw [cb.aux_J, hB, map_add]
  have he' : (augmented B cb.aux).comp cb.right = e.toContinuousLinearMap := he
  have heJ : ∀ y, e (cY.J y) = cY.J (e y) := fun y => by
    have h1 := DFunLike.congr_fun he' (cY.J y)
    have h2 := DFunLike.congr_fun he' y
    change augmented B cb.aux (cb.right (cY.J y)) = e (cY.J y) at h1
    change augmented B cb.aux (cb.right y) = e y at h2
    rw [← h1, cb.right_J, hAugJ, h2]
  have hesJ : ∀ y, e.symm (cY.J y) = cY.J (e.symm y) := fun y => by
    apply e.injective
    rw [e.apply_symm_apply, heJ, e.apply_symm_apply]
  have hcorrJ : ∀ y, correct (augmented B cb.aux) cb.right (cY.J y) =
      ((ContinuousComplexStruct.auxComplex cb.m).prod cW).J
        (correct (augmented B cb.aux) cb.right y) := fun y => by
    change cb.right (((augmented B cb.aux).comp cb.right).inverse (cY.J y)) =
      ((ContinuousComplexStruct.auxComplex cb.m).prod cW).J
        (cb.right (((augmented B cb.aux).comp cb.right).inverse y))
    rw [he', ContinuousLinearMap.inverse_equiv]
    change cb.right (e.symm (cY.J y)) =
      ((ContinuousComplexStruct.auxComplex cb.m).prod cW).J (cb.right (e.symm y))
    rw [hesJ, cb.right_J]
  apply Subtype.ext
  change project (augmented B cb.aux) (correct (augmented B cb.aux) cb.right)
      (((ContinuousComplexStruct.auxComplex cb.m).prod cW).J x.val) =
    ((ContinuousComplexStruct.auxComplex cb.m).prod cW).J
      (project (augmented B cb.aux) (correct (augmented B cb.aux) cb.right) x.val)
  rw [project_apply, project_apply, hAugJ, hcorrJ, map_sub]

private def linEquivProd {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂]
    (e₁ : A₁ ≃ₗ[ℝ] B₁) (e₂ : A₂ ≃ₗ[ℝ] B₂) : (A₁ × A₂) ≃ₗ[ℝ] (B₁ × B₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)
  map_smul' r p := Prod.ext (map_smul e₁ r p.1) (map_smul e₂ r p.2)

@[simp] private theorem linEquivProd_apply {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂]
    (e₁ : A₁ ≃ₗ[ℝ] B₁) (e₂ : A₂ ≃ₗ[ℝ] B₂) (p : A₁ × A₂) :
    linEquivProd e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

set_option maxHeartbeats 1600000 in
/-- **Master product-chart scale comparison**: for any `A ∈ cA.domain` and any `ℂ`-linear
`B ∈ cb.toCentre.domain`, `(prodCentre cA cb.toCentre).scale` agrees with `cA.scale` on
`addComplexDet A B` up to a strictly positive real scalar. -/
theorem prodCentre_scale_pos (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    {A₀ B₀ A B : W →L[ℝ] Y}
    (cA : Centre A₀) (hA₀ : fredholmCondition A₀)
    {hB₀f : fredholmCondition B₀} {hB₀ : ∀ w, B₀ (cW.J w) = cY.J (B₀ w)}
    (cb : ComplexCentre cW cY B₀ hB₀f hB₀)
    (hA_mem : A ∈ cA.domain) (hB_mem : B ∈ cb.toCentre.domain)
    (hAf : fredholmCondition A) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w)) :
    letI : FiniteDimensional ℝ (operatorKernel A) := hAf.2.1
    letI : FiniteDimensional ℝ (operatorCokernel A) := hAf.2.2
    ∃ s : ℝ, 0 < s ∧ ∀ x : determinantModel A,
      (prodCentre cA cb.toCentre hA₀ hB₀f).scale
          (prodCentre_mem cA cb.toCentre hA₀ hB₀f hA_mem hB_mem)
          (fredholmCondition_prodOp hAf hBf)
          (addComplexDet cW cY A B hAf hBf hB
            (Module.finBasis ℝ (operatorKernel A)) (Module.finBasis ℝ (operatorCokernel A)) x) =
        s * cA.scale hA_mem hAf x := by
  letI : FiniteDimensional ℝ (operatorKernel A) := hAf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hAf.2.2
  letI : FiniteDimensional ℝ (operatorKernel B) := hBf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  letI := stabilized_finite A cA.aux hAf
  letI := stabilized_finite B cb.aux hBf
  letI := stabilized_finite A₀ cA.aux hA₀
  letI := stabilized_finite B₀ cb.aux hB₀f
  letI : FiniteDimensional ℝ (stabilizedKernel B cb.toCentre.aux) := stabilized_finite B cb.aux hBf
  letI : FiniteDimensional ℝ (stabilizedKernel B₀ cb.toCentre.aux) := stabilized_finite B₀ cb.aux hB₀f
  letI := stabilized_finite (prodOp A B) (prodAux cA.aux cb.aux) (fredholmCondition_prodOp hAf hBf)
  letI : FiniteDimensional ℝ (operatorKernel (prodOp A B)) := (fredholmCondition_prodOp hAf hBf).2.1
  letI : FiniteDimensional ℝ (operatorCokernel (prodOp A B)) := (fredholmCondition_prodOp hAf hBf).2.2
  let cP := prodCentre cA cb.toCentre hA₀ hB₀f
  have hP_mem := prodCentre_mem cA cb.toCentre hA₀ hB₀f hA_mem hB_mem
  have hP_f := fredholmCondition_prodOp hAf hBf
  -- Choose frames and lifts for `A` and `ℂ`-linear frames and lifts for `B`
  let aA := Module.finBasis ℝ (operatorKernel A)
  let cA' := Module.finBasis ℝ (operatorCokernel A)
  let bA := Module.finBasis ℝ (stabilizationImage A cA.aux)
  let sA := projectionLift A cA.aux
  let tA := boundaryLift A cA.aux hA_mem.split.onto
  let cKerB := cW.kernel cY B hB
  let cCokerB := cW.cokernel cY B hB
  let cImgB := cW.stabImage cY cb.m B cb.aux hB cb.aux_J
  let cStabB := cW.stabKernel cY cb.m B cb.aux hB cb.aux_J
  let cAuxB := (ContinuousComplexStruct.auxComplex cb.m).toAlg
  let aB := cKerB.canonicalFrame
  let cB' := cCokerB.canonicalFrame
  let bB := cImgB.canonicalFrame
  obtain ⟨sB, hsBJ⟩ := cStabB.averageLift cImgB (projectImage B cb.aux) (fun _ => rfl)
    (projectionLift B cb.aux)
  obtain ⟨tB, htBJ⟩ := cAuxB.averageLift cCokerB (stabilizationBoundary B cb.aux)
    (fun a => by
      change (LinearMap.range B.toLinearMap).mkQ (cb.aux ((ContinuousComplexStruct.auxComplex cb.m).J a)) =
        cCokerB.J ((LinearMap.range B.toLinearMap).mkQ (cb.aux a))
      rw [cb.aux_J]; rfl)
    (boundaryLift B cb.aux hB_mem.split.onto)
  -- Product `stabilizationImage` equivalence
  let imgProdEquiv : (stabilizationImage A cA.aux × stabilizationImage B cb.aux) ≃ₗ[ℝ]
      stabilizationImage (prodOp A B) (prodAux cA.aux cb.aux) :=
    { toFun := fun p => ⟨auxSumEquiv cA.dim (2 * cb.m) (p.1.val, p.2.val), by
        obtain ⟨k₁, hk₁⟩ := p.1.property
        obtain ⟨k₂, hk₂⟩ := p.2.property
        refine ⟨stabKerProdEquiv A B cA.aux cb.aux (k₁, k₂), ?_⟩
        change auxSumEquiv cA.dim (2 * cb.m)
          (stabilizationProjection A cA.aux k₁, stabilizationProjection B cb.aux k₂) = _
        rw [hk₁, hk₂]⟩
      invFun := fun z =>
        let ab := (auxSumEquiv cA.dim (2 * cb.m)).symm z.val
        (⟨ab.1, by
            obtain ⟨k, hk⟩ := z.property
            refine ⟨((stabKerProdEquiv A B cA.aux cb.aux).symm k).1, ?_⟩
            change ((auxSumEquiv cA.dim (2 * cb.m)).symm
              (stabilizationProjection (prodOp A B) (prodAux cA.aux cb.aux) k)).1 = ab.1
            rw [hk]⟩,
         ⟨ab.2, by
            obtain ⟨k, hk⟩ := z.property
            refine ⟨((stabKerProdEquiv A B cA.aux cb.aux).symm k).2, ?_⟩
            change ((auxSumEquiv cA.dim (2 * cb.m)).symm
              (stabilizationProjection (prodOp A B) (prodAux cA.aux cb.aux) k)).2 = ab.2
            rw [hk]⟩)
      left_inv := fun p => Prod.ext
        (Subtype.ext (auxSumEquiv_symm_fst _ _))
        (Subtype.ext (auxSumEquiv_symm_snd _ _))
      right_inv := fun z => Subtype.ext ((auxSumEquiv cA.dim (2 * cb.m)).apply_symm_apply z.val)
      map_add' := fun p q => Subtype.ext (map_add (auxSumEquiv cA.dim (2 * cb.m)) (p.1.val, p.2.val) (q.1.val, q.2.val))
      map_smul' := fun r p => Subtype.ext (map_smul (auxSumEquiv cA.dim (2 * cb.m)) r (p.1.val, p.2.val)) }
  -- Product lifts `sP` and `tP`
  let sP : DetFrame.Lift (projectImage (prodOp A B) (prodAux cA.aux cb.aux)) :=
    ⟨(stabKerProdEquiv A B cA.aux cb.aux).toLinearMap ∘ₗ
      (sA.val.prodMap sB.val) ∘ₗ imgProdEquiv.symm.toLinearMap, by
      apply LinearMap.ext; intro z; apply Subtype.ext
      change auxSumEquiv cA.dim (2 * cb.m)
        ((sA.val (imgProdEquiv.symm z).1).val.1, (sB.val (imgProdEquiv.symm z).2).val.1) = z.val
      have h1 : (sA.val (imgProdEquiv.symm z).1).val.1 = (imgProdEquiv.symm z).1.val :=
        congrArg Subtype.val (LinearMap.congr_fun sA.property _)
      have h2 : (sB.val (imgProdEquiv.symm z).2).val.1 = (imgProdEquiv.symm z).2.val :=
        congrArg Subtype.val (LinearMap.congr_fun sB.property _)
      rw [h1, h2]
      exact (auxSumEquiv cA.dim (2 * cb.m)).apply_symm_apply z.val⟩
  let tP : DetFrame.Lift (stabilizationBoundary (prodOp A B) (prodAux cA.aux cb.aux)) :=
    ⟨(auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv.toLinearMap ∘ₗ
      (tA.val.prodMap tB.val) ∘ₗ (cokerProdEquiv A B).symm.toLinearMap, by
      apply LinearMap.ext; intro q
      obtain ⟨⟨q₁, q₂⟩, rfl⟩ := (cokerProdEquiv A B).surjective q
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change (LinearMap.range (prodOp A B).toLinearMap).mkQ
        (cA.aux ((auxSumEquiv cA.dim (2 * cb.m)).symm (auxSumEquiv cA.dim (2 * cb.m)
          (tA.val q₁, tB.val q₂))).1,
         cb.aux ((auxSumEquiv cA.dim (2 * cb.m)).symm (auxSumEquiv cA.dim (2 * cb.m)
          (tA.val q₁, tB.val q₂))).2) = cokerProdEquiv A B (q₁, q₂)
      rw [auxSumEquiv_symm_fst, auxSumEquiv_symm_snd, ← cokerProdEquiv_apply]
      congr 1
      exact Prod.ext (LinearMap.congr_fun tA.property q₁) (LinearMap.congr_fun tB.property q₂)⟩
  -- Key positivity facts on the `B` factor!
  have hksB_J : ∀ p, kernelSplit B cb.aux sB ((cImgB.prod cKerB).J p) =
      cStabB.J (kernelSplit B cb.aux sB p) := by
    intro ⟨b, a⟩
    change sB.val (cImgB.J b) + stabilizationInclusion B cb.aux (cKerB.J a) =
      cStabB.J (sB.val b + stabilizationInclusion B cb.aux a)
    rw [hsBJ, map_add]
    congr 1
    apply Subtype.ext
    exact Prod.ext (map_zero (ContinuousComplexStruct.auxComplex cb.m).J).symm rfl
  have hasB_J : ∀ p, auxiliarySplit B cb.aux tB ((cImgB.prod cCokerB).J p) =
      cAuxB.J (auxiliarySplit B cb.aux tB p) := by
    intro ⟨b, c⟩
    change tB.val (cCokerB.J c) + (cImgB.J b).val = cAuxB.J (tB.val c + b.val)
    rw [htBJ, map_add]
    rfl
  have hpos_K1 : 0 < cStabB.canonicalFrame.det (append bB aB (kernelSplit B cb.aux sB)) :=
    cImgB.append_canonicalFrame_det_pos cKerB cStabB (kernelSplit B cb.aux sB) hksB_J
  have hpos_K2 : 0 < cStabB.canonicalFrame.det
      (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)) :=
    (cW.stabKernel cY cb.m B₀ cb.aux hB₀ cb.aux_J).canonicalFrame_push_det_pos cStabB
      (cb.toCentre.move hB_mem) (complexCentre_move_J cb hB hB_mem)
  have hpos_K : 0 < (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det
      (append bB aB (kernelSplit B cb.aux sB)) := by
    have hmul_k := det_frame_mul (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem))
      cStabB.canonicalFrame (append bB aB (kernelSplit B cb.aux sB))
    have hinv : 0 < (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det
        cStabB.canonicalFrame := by
      have hmul := det_frame_swap (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem))
        cStabB.canonicalFrame
      exact pos_of_mul_pos_left (hmul ▸ zero_lt_one) hpos_K2.le
    calc (0 : ℝ) < (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det
            cStabB.canonicalFrame *
          cStabB.canonicalFrame.det (append bB aB (kernelSplit B cb.aux sB)) :=
        mul_pos hinv hpos_K1
      _ = (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det
            (append bB aB (kernelSplit B cb.aux sB)) := hmul_k.symm
  have hpos_F1 : 0 < cAuxB.canonicalFrame.det (append bB cB' (auxiliarySplit B cb.aux tB)) :=
    cImgB.append_canonicalFrame_det_pos cCokerB cAuxB (auxiliarySplit B cb.aux tB) hasB_J
  have hpos_F : 0 < (append bB cB' (auxiliarySplit B cb.aux tB)).det cb.toCentre.basisF := by
    have hmul := det_frame_swap (append bB cB' (auxiliarySplit B cb.aux tB)) cAuxB.canonicalFrame
    exact pos_of_mul_pos_left (hmul ▸ zero_lt_one) hpos_F1.le
  -- Now compare `cP.scale` and `cA.scale` using `chartChoices_spec` and `det_append_middle_swap`!
  refine ⟨(DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det
      (append bB aB (kernelSplit B cb.aux sB)) *
      (append bB cB' (auxiliarySplit B cb.aux tB)).det cb.toCentre.basisF,
    mul_pos hpos_K hpos_F, fun x => ?_⟩
  let kA := append bA aA (kernelSplit A cA.aux sA)
  let fA := append bA cA' (auxiliarySplit A cA.aux tA)
  let kB := append bB aB (kernelSplit B cb.aux sB)
  let fB := append bB cB' (auxiliarySplit B cb.aux tB)
  let bP := append bA bB imgProdEquiv
  let aP := append aA aB (kerProdEquiv A B)
  let cP' := append cA' cB' (cokerProdEquiv A B)
  let kP := append bP aP (kernelSplit (prodOp A B) (prodAux cA.aux cb.aux) sP)
  let fP := append bP cP' (auxiliarySplit (prodOp A B) (prodAux cA.aux cb.aux) tP)
  -- Adapted coordinates of `addComplexDet x` equal adapted coordinates of `x`!
  have hadaptP : coord kP fP (stabilizationChart (prodOp A B) (prodAux cA.aux cb.aux) hP_f hP_mem.split.onto
      (addComplexDet cW cY A B hAf hBf hB aA cA' x)) = coord aA cA' x := by
    rw [chartChoices_spec (prodOp A B) (prodAux cA.aux cb.aux) hP_f hP_mem.split.onto aP bP cP' sP tP,
      adaptedChart_coordinate]
    simp only [addComplexDet, aP, cP', aB, cB', LinearEquiv.trans_apply]
    exact LinearEquiv.apply_symm_apply _ _
  have hadaptA : coord kA fA (stabilizationChart A cA.aux hAf hA_mem.split.onto x) = coord aA cA' x := by
    rw [chartChoices_spec A cA.aux hAf hA_mem.split.onto aA bA cA' sA tA,
      adaptedChart_coordinate]
  -- Push of product centre basis equals append of pushed bases
  have hpushP : DetFrame.push cP.basisK (cP.move hP_mem) =
      append (DetFrame.push cA.basisK (cA.move hA_mem))
        (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem))
        (stabKerProdEquiv A B cA.aux cb.aux) := by
    refine Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨s, rfl⟩ := (appendIndex (stabKerProdEquiv A B cA.aux cb.aux)).surjective i
    have happ_rhs := append_apply (DetFrame.push cA.basisK (cA.move hA_mem))
      (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem))
      (stabKerProdEquiv A B cA.aux cb.aux) s
    apply Eq.trans _ happ_rhs.symm
    have hidx : (finCongr (cP.move hP_mem).finrank_eq).symm
        (appendIndex (stabKerProdEquiv A B cA.aux cb.aux) s) =
        appendIndex (stabKerProdEquiv A₀ B₀ cA.aux cb.aux)
          (Equiv.sumCongr (finCongr (cA.move hA_mem).finrank_eq).symm
            (finCongr (cb.toCentre.move hB_mem).finrank_eq).symm s) := by
      apply Fin.ext
      rcases s with j | k
      · rfl
      · change Module.finrank ℝ (stabilizedKernel A cA.aux) + k.val =
          Module.finrank ℝ (stabilizedKernel A₀ cA.aux) + k.val
        rw [(cA.move hA_mem).finrank_eq]
    rw [push_apply]
    have happ_lhs := append_apply cA.basisK cb.toCentre.basisK (stabKerProdEquiv A₀ B₀ cA.aux cb.aux)
      (Equiv.sumCongr (finCongr (cA.move hA_mem).finrank_eq).symm
        (finCongr (cb.toCentre.move hB_mem).finrank_eq).symm s)
    calc cP.move hP_mem (cP.basisK ((finCongr (cP.move hP_mem).finrank_eq).symm
            (appendIndex (stabKerProdEquiv A B cA.aux cb.aux) s)))
        = cP.move hP_mem (cP.basisK (appendIndex (stabKerProdEquiv A₀ B₀ cA.aux cb.aux)
            (Equiv.sumCongr (finCongr (cA.move hA_mem).finrank_eq).symm
              (finCongr (cb.toCentre.move hB_mem).finrank_eq).symm s))) :=
          congrArg (cP.move hP_mem) (congrArg cP.basisK hidx)
      _ = cP.move hP_mem (stabKerProdEquiv A₀ B₀ cA.aux cb.aux
            ((cA.basisK.prod cb.toCentre.basisK)
              (Equiv.sumCongr (finCongr (cA.move hA_mem).finrank_eq).symm
                (finCongr (cb.toCentre.move hB_mem).finrank_eq).symm s))) :=
          congrArg (cP.move hP_mem) happ_lhs
      _ = stabKerProdEquiv A B cA.aux cb.aux
            (((DetFrame.push cA.basisK (cA.move hA_mem)).prod
              (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem))) s) := by
          have hm := prodCentre_move cA cb.toCentre hA₀ hB₀f hA_mem hB_mem
            ((cA.basisK.prod cb.toCentre.basisK)
              (Equiv.sumCongr (finCongr (cA.move hA_mem).finrank_eq).symm
                (finCongr (cb.toCentre.move hB_mem).finrank_eq).symm s))
          refine hm.trans ?_
          rcases s with j | k
          · simp only [Equiv.sumCongr_apply, Sum.map_inl, prod_inl, map_zero, push_apply]; rfl
          · simp only [Equiv.sumCongr_apply, Sum.map_inr, prod_inr, map_zero, push_apply]; rfl
  -- Compare `kP` with `append kA kB (stabKerProdEquiv A B)` using `det_append_middle_swap`!
  have hdet_kP : (append kA kB (stabKerProdEquiv A B cA.aux cb.aux)).det kP = 1 := by
    let eK : ((stabilizationImage A cA.aux × stabilizationImage B cb.aux) ×
        (operatorKernel A × operatorKernel B)) ≃ₗ[ℝ]
        stabilizedKernel (prodOp A B) (prodAux cA.aux cb.aux) :=
      (linEquivProd imgProdEquiv (kerProdEquiv A B)).trans
        (kernelSplit (prodOp A B) (prodAux cA.aux cb.aux) sP)
    have hcommK : ∀ b₁ a₁ b₂ a₂,
        stabKerProdEquiv A B cA.aux cb.aux
          (kernelSplit A cA.aux sA (b₁, a₁), kernelSplit B cb.aux sB (b₂, a₂)) =
        eK ((b₁, b₂), (a₁, a₂)) := by
      intro b₁ a₁ b₂ a₂
      apply Subtype.ext
      change (auxSumEquiv cA.dim (2 * cb.m) ((sA.val b₁).val.1 + 0, (sB.val b₂).val.1 + 0),
          ((sA.val b₁).val.2 + a₁.val, (sB.val b₂).val.2 + a₂.val)) =
        (auxSumEquiv cA.dim (2 * cb.m)
            ((sA.val ((imgProdEquiv.symm (imgProdEquiv (b₁, b₂))).1)).val.1,
             (sB.val ((imgProdEquiv.symm (imgProdEquiv (b₁, b₂))).2)).val.1),
          ((sA.val ((imgProdEquiv.symm (imgProdEquiv (b₁, b₂))).1)).val.2,
           (sB.val ((imgProdEquiv.symm (imgProdEquiv (b₁, b₂))).2)).val.2)) +
        (0, (a₁.val, a₂.val))
      rw [imgProdEquiv.symm_apply_apply]
      simp only [add_zero, Prod.mk_add_mk]
    have hkP_eq : kP = append (append bA bB (LinearEquiv.refl ℝ _))
        (append aA aB (LinearEquiv.refl ℝ _)) eK := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex eK).surjective i
      rw [append_apply]
      have hi : appendIndex eK s =
          appendIndex (kernelSplit (prodOp A B) (prodAux cA.aux cb.aux) sP)
            (Equiv.sumCongr (finCongr imgProdEquiv.finrank_eq) (finCongr (kerProdEquiv A B).finrank_eq) s) := by
        apply Fin.ext
        rcases s with j | k
        · rfl
        · change Module.finrank ℝ (stabilizationImage A cA.aux × stabilizationImage B cb.aux) + k.val =
            Module.finrank ℝ (stabilizationImage (prodOp A B) (prodAux cA.aux cb.aux)) + k.val
          rw [imgProdEquiv.finrank_eq]
      rw [show kP (appendIndex eK s) = kP _ from congrArg kP hi, append_apply]
      rcases s with j | k
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective j
        simp only [Equiv.sumCongr_apply, Sum.map_inl, prod_inl]
        have ht : finCongr imgProdEquiv.finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex imgProdEquiv t := Fin.ext rfl
        rw [ht, append_apply, append_apply]
        simp only [eK, linEquivProd_apply, LinearEquiv.trans_apply, LinearEquiv.refl_apply, map_zero]
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective k
        simp only [Equiv.sumCongr_apply, Sum.map_inr, prod_inr]
        have ht : finCongr (kerProdEquiv A B).finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex (kerProdEquiv A B) t := Fin.ext rfl
        rw [ht, append_apply, append_apply]
        simp only [eK, linEquivProd_apply, LinearEquiv.trans_apply, LinearEquiv.refl_apply, map_zero]
    have hkAB_eq : append kA kB (stabKerProdEquiv A B cA.aux cb.aux) =
        append (append bA aA (LinearEquiv.refl ℝ _)) (append bB aB (LinearEquiv.refl ℝ _))
          ((middleSwap _ _ _ _).trans eK) := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex ((middleSwap _ _ _ _).trans eK)).surjective i
      rw [append_apply]
      have hi : appendIndex ((middleSwap _ _ _ _).trans eK) s =
          appendIndex (stabKerProdEquiv A B cA.aux cb.aux)
            (Equiv.sumCongr (finCongr (kernelSplit A cA.aux sA).finrank_eq)
              (finCongr (kernelSplit B cb.aux sB).finrank_eq) s) := by
        apply Fin.ext
        rcases s with j | k
        · rfl
        · change Module.finrank ℝ (stabilizationImage A cA.aux × operatorKernel A) + k.val =
            Module.finrank ℝ (stabilizedKernel A cA.aux) + k.val
          rw [(kernelSplit A cA.aux sA).finrank_eq]
      rw [hi, append_apply]
      rcases s with j | k
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective j
        simp only [Equiv.sumCongr_apply, Sum.map_inl, prod_inl]
        have ht : finCongr (kernelSplit A cA.aux sA).finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex (kernelSplit A cA.aux sA) t := Fin.ext rfl
        rw [ht, append_apply, append_apply, ← map_zero (kernelSplit B cb.aux sB)]
        rcases t with r | r
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inl]
          exact hcommK (bA r) 0 0 0
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inr]
          exact hcommK 0 (aA r) 0 0
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective k
        simp only [Equiv.sumCongr_apply, Sum.map_inr, prod_inr]
        have ht : finCongr (kernelSplit B cb.aux sB).finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex (kernelSplit B cb.aux sB) t := Fin.ext rfl
        rw [ht, append_apply, append_apply, ← map_zero (kernelSplit A cA.aux sA)]
        rcases t with r | r
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inl]
          exact hcommK 0 0 (bB r) 0
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inr]
          exact hcommK 0 0 0 (aB r)
    rw [hkP_eq, hkAB_eq, det_append_middle_swap]
    exact (cImgB.finrank_even.mul_right _).neg_one_pow
  -- Compare `fP` with `append fA fB (auxSumEquiv)` using `det_append_middle_swap`!
  have hdet_fP : fP.det (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv) = 1 := by
    let eF : ((stabilizationImage A cA.aux × stabilizationImage B cb.aux) ×
        (operatorCokernel A × operatorCokernel B)) ≃ₗ[ℝ] Aux (cA.dim + 2 * cb.m) :=
      (linEquivProd imgProdEquiv (cokerProdEquiv A B)).trans
        (auxiliarySplit (prodOp A B) (prodAux cA.aux cb.aux) tP)
    have hcommF : ∀ b₁ c₁ b₂ c₂,
        auxSumEquiv cA.dim (2 * cb.m)
          (auxiliarySplit A cA.aux tA (b₁, c₁), auxiliarySplit B cb.aux tB (b₂, c₂)) =
        eF ((b₁, b₂), (c₁, c₂)) := by
      intro b₁ c₁ b₂ c₂
      change auxSumEquiv cA.dim (2 * cb.m) (tA.val c₁ + b₁.val, tB.val c₂ + b₂.val) =
        auxSumEquiv cA.dim (2 * cb.m)
          (tA.val (((cokerProdEquiv A B).symm (cokerProdEquiv A B (c₁, c₂))).1),
           tB.val (((cokerProdEquiv A B).symm (cokerProdEquiv A B (c₁, c₂))).2)) +
        auxSumEquiv cA.dim (2 * cb.m) (b₁.val, b₂.val)
      rw [(cokerProdEquiv A B).symm_apply_apply, ← map_add]
      rfl
    have hfP_eq : fP = append (append bA bB (LinearEquiv.refl ℝ _))
        (append cA' cB' (LinearEquiv.refl ℝ _)) eF := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex eF).surjective i
      rw [append_apply]
      have hi : appendIndex eF s =
          appendIndex (auxiliarySplit (prodOp A B) (prodAux cA.aux cb.aux) tP)
            (Equiv.sumCongr (finCongr imgProdEquiv.finrank_eq) (finCongr (cokerProdEquiv A B).finrank_eq) s) := by
        apply Fin.ext
        rcases s with j | k
        · rfl
        · change Module.finrank ℝ (stabilizationImage A cA.aux × stabilizationImage B cb.aux) + k.val =
            Module.finrank ℝ (stabilizationImage (prodOp A B) (prodAux cA.aux cb.aux)) + k.val
          rw [imgProdEquiv.finrank_eq]
      rw [show fP (appendIndex eF s) = fP _ from congrArg fP hi, append_apply]
      rcases s with j | k
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective j
        simp only [Equiv.sumCongr_apply, Sum.map_inl, prod_inl]
        have ht : finCongr imgProdEquiv.finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex imgProdEquiv t := Fin.ext rfl
        rw [ht, append_apply, append_apply]
        simp only [eF, linEquivProd_apply, LinearEquiv.trans_apply, LinearEquiv.refl_apply, map_zero]
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective k
        simp only [Equiv.sumCongr_apply, Sum.map_inr, prod_inr]
        have ht : finCongr (cokerProdEquiv A B).finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex (cokerProdEquiv A B) t := Fin.ext rfl
        rw [ht, append_apply, append_apply]
        simp only [eF, linEquivProd_apply, LinearEquiv.trans_apply, LinearEquiv.refl_apply, map_zero]
    have hfAB_eq : append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv =
        append (append bA cA' (LinearEquiv.refl ℝ _)) (append bB cB' (LinearEquiv.refl ℝ _))
          ((middleSwap _ _ _ _).trans eF) := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨s, rfl⟩ := (appendIndex ((middleSwap _ _ _ _).trans eF)).surjective i
      rw [append_apply]
      have hi : appendIndex ((middleSwap _ _ _ _).trans eF) s =
          appendIndex (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv
            (Equiv.sumCongr (finCongr (auxiliarySplit A cA.aux tA).finrank_eq)
              (finCongr (auxiliarySplit B cb.aux tB).finrank_eq) s) := by
        apply Fin.ext
        rcases s with j | k
        · rfl
        · change Module.finrank ℝ (stabilizationImage A cA.aux × operatorCokernel A) + k.val =
            Module.finrank ℝ (Aux cA.dim) + k.val
          rw [(auxiliarySplit A cA.aux tA).finrank_eq]
      rw [hi, append_apply]
      rcases s with j | k
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective j
        simp only [Equiv.sumCongr_apply, Sum.map_inl, prod_inl]
        have ht : finCongr (auxiliarySplit A cA.aux tA).finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex (auxiliarySplit A cA.aux tA) t := Fin.ext rfl
        rw [ht, append_apply, append_apply, ← map_zero (auxiliarySplit B cb.aux tB)]
        rcases t with r | r
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inl]
          exact hcommF (bA r) 0 0 0
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inr]
          exact hcommF 0 (cA' r) 0 0
      · obtain ⟨t, rfl⟩ := (appendIndex (LinearEquiv.refl ℝ _)).surjective k
        simp only [Equiv.sumCongr_apply, Sum.map_inr, prod_inr]
        have ht : finCongr (auxiliarySplit B cb.aux tB).finrank_eq (appendIndex (LinearEquiv.refl ℝ _) t) =
            appendIndex (auxiliarySplit B cb.aux tB) t := Fin.ext rfl
        rw [ht, append_apply, append_apply, ← map_zero (auxiliarySplit A cA.aux tA)]
        rcases t with r | r
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inl]
          exact hcommF 0 0 (bB r) 0
        · simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply, prod_inr]
          exact hcommF 0 0 0 (cB' r)
    have hsw := det_append_middle_swap bA bB cA' cB' eF
    rw [← hfP_eq, ← hfAB_eq] at hsw
    have h1 : (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv).det fP = 1 :=
      hsw.trans (cImgB.finrank_even.mul_right _).neg_one_pow
    have hmul := det_frame_swap fP (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv)
    rw [h1, mul_one] at hmul
    exact hmul
  -- Combine all determinant factors via `coord_frameChange`!
  have hcfP := coord_frameChange kP (DetFrame.push cP.basisK (cP.move hP_mem)) fP cP.basisF
    (stabilizationChart (prodOp A B) (prodAux cA.aux cb.aux) hP_f hP_mem.split.onto
      (addComplexDet cW cY A B hAf hBf hB aA cA' x))
  have hcfA := coord_frameChange kA (DetFrame.push cA.basisK (cA.move hA_mem)) fA cA.basisF
    (stabilizationChart A cA.aux hAf hA_mem.split.onto x)
  have hdetK_prod :
      (append (DetFrame.push cA.basisK (cA.move hA_mem))
        (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem))
        (stabKerProdEquiv A B cA.aux cb.aux)).det
      (append kA kB (stabKerProdEquiv A B cA.aux cb.aux)) =
      (DetFrame.push cA.basisK (cA.move hA_mem)).det kA *
        (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det kB := by
    rw [det_append_eq]
    have hcomp : (stabKerProdEquiv A B cA.aux cb.aux).symm.toLinearMap ∘ₗ
        (stabKerProdEquiv A B cA.aux cb.aux).toLinearMap = LinearMap.id :=
      LinearMap.ext fun p => (stabKerProdEquiv A B cA.aux cb.aux).symm_apply_apply p
    rw [hcomp, LinearMap.det_id, one_mul]
    rfl
  have hdetF_prod :
      (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv).det cP.basisF =
      fA.det cA.basisF * fB.det cb.toCentre.basisF := by
    change (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv).det
      (append cA.basisF cb.toCentre.basisF (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv) = _
    rw [det_append_eq]
    have hcomp : (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv.symm.toLinearMap ∘ₗ
        (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext fun p => (auxSumEquiv cA.dim (2 * cb.m)).symm_apply_apply p
    rw [hcomp, LinearMap.det_id, one_mul]
    rfl
  have hdetK_full : (DetFrame.push cP.basisK (cP.move hP_mem)).det kP =
      (DetFrame.push cA.basisK (cA.move hA_mem)).det kA *
        (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det kB := by
    calc (DetFrame.push cP.basisK (cP.move hP_mem)).det kP
        = (DetFrame.push cP.basisK (cP.move hP_mem)).det (append kA kB (stabKerProdEquiv A B cA.aux cb.aux)) *
            (append kA kB (stabKerProdEquiv A B cA.aux cb.aux)).det kP :=
          det_frame_mul (DetFrame.push cP.basisK (cP.move hP_mem))
            (append kA kB (stabKerProdEquiv A B cA.aux cb.aux)) kP
      _ = (DetFrame.push cP.basisK (cP.move hP_mem)).det (append kA kB (stabKerProdEquiv A B cA.aux cb.aux)) := by
          rw [hdet_kP, mul_one]
      _ = (append (DetFrame.push cA.basisK (cA.move hA_mem))
            (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem))
            (stabKerProdEquiv A B cA.aux cb.aux)).det
          (append kA kB (stabKerProdEquiv A B cA.aux cb.aux)) :=
          congrArg (fun b : DetFrame.Frame (stabilizedKernel (prodOp A B) (prodAux cA.aux cb.aux)) =>
            b.det (append kA kB (stabKerProdEquiv A B cA.aux cb.aux))) hpushP
      _ = (DetFrame.push cA.basisK (cA.move hA_mem)).det kA *
            (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det kB := hdetK_prod
  have hdetF_full : fP.det cP.basisF = fA.det cA.basisF * fB.det cb.toCentre.basisF := by
    calc fP.det cP.basisF
        = fP.det (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv) *
            (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv).det cP.basisF :=
          det_frame_mul fP (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv) cP.basisF
      _ = (append fA fB (auxSumEquiv cA.dim (2 * cb.m)).toLinearEquiv).det cP.basisF := by
          rw [hdet_fP, one_mul]
      _ = fA.det cA.basisF * fB.det cb.toCentre.basisF := hdetF_prod
  have hcA_scale_eq : cA.scale hA_mem hAf x =
      coord (DetFrame.push cA.basisK (cA.move hA_mem)) cA.basisF
        (stabilizationChart A cA.aux hAf hA_mem.split.onto x) := rfl
  calc (prodCentre cA cb.toCentre hA₀ hB₀f).scale hP_mem hP_f
          (addComplexDet cW cY A B hAf hBf hB aA cA' x)
      = ((DetFrame.push cP.basisK (cP.move hP_mem)).det kP * fP.det cP.basisF) •
          coord kP fP (stabilizationChart (prodOp A B) (prodAux cA.aux cb.aux) hP_f hP_mem.split.onto
            (addComplexDet cW cY A B hAf hBf hB aA cA' x)) := hcfP
    _ = ((DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det kB * fB.det cb.toCentre.basisF) *
          (((DetFrame.push cA.basisK (cA.move hA_mem)).det kA * fA.det cA.basisF) •
            coord kA fA (stabilizationChart A cA.aux hAf hA_mem.split.onto x)) := by
          rw [hdetK_full, hdetF_full, hadaptP, hadaptA, smul_eq_mul, smul_eq_mul]; ring
    _ = ((DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det kB * fB.det cb.toCentre.basisF) *
          coord (DetFrame.push cA.basisK (cA.move hA_mem)) cA.basisF
            (stabilizationChart A cA.aux hAf hA_mem.split.onto x) := congrArg (_ * ·) hcfA.symm
    _ = ((DetFrame.push cb.toCentre.basisK (cb.toCentre.move hB_mem)).det kB * fB.det cb.toCentre.basisF) *
          cA.scale hA_mem hAf x := congrArg (_ * ·) hcA_scale_eq.symm

private theorem integer_orientationTransport
    {A₁ A₂ : Type} [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    (e : A₁ ≃ₗ[ℝ] A₂) (sc₁ : A₁ ≃ₗ[ℝ] ℝ) (sc₂ : A₂ ≃ₗ[ℝ] ℝ)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ x, sc₂ (e x) = s * sc₁ x)
    (x : integralOrientation A₁) :
    orientationEvalEquiv (Module.finrank_self ℝ) (1 : ℝ) one_ne_zero
        (orientationTransport sc₂ (orientationTransport e x)) =
      orientationEvalEquiv (Module.finrank_self ℝ) (1 : ℝ) one_ne_zero
        (orientationTransport sc₁ x) := by
  simp only [orientationEvalEquiv_apply, orientationTransport_apply]
  have hvec : e.symm (sc₂.symm 1) = s⁻¹ • sc₁.symm 1 := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, map_smul]
    apply sc₂.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hscale, LinearEquiv.apply_symm_apply, smul_eq_mul]
    field_simp [hs.ne']
  rw [hvec, x.property.1 _ _ (inv_pos.mpr hs)]

private theorem integer_eq_of_scale_pos_prod
    {A₀ A : W →L[ℝ] Y} {B₀ B : (W × W) →L[ℝ] (Y × Y)}
    (cA : Centre A₀) (cP : Centre B₀)
    (hA : A ∈ cA.domain) (hAf : fredholmCondition A)
    (hB : B ∈ cP.domain) (hBf : fredholmCondition B)
    (tr : determinantModel A ≃ₗ[ℝ] determinantModel B)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ x, cP.scale hB hBf (tr x) = s * cA.scale hA hAf x)
    (v : fredholmOrientation A) :
    cP.integer hB hBf (orientationTransport tr v) = cA.integer hA hAf v := by
  unfold Centre.integer
  simp only [LinearEquiv.trans_apply]
  exact integer_orientationTransport tr (cA.scale hA hAf) (cP.scale hB hBf) s hs hscale v

private theorem integralPoint_snd_eq
    {A₀ : W →L[ℝ] Y} {B₀ : (W × W) →L[ℝ] (Y × Y)}
    (cA : Centre A₀) (cP : Centre B₀)
    (a : Locus W Y) (ha : a.val ∈ cA.domain)
    (b : Locus (W × W) (Y × Y)) (hb : b.val ∈ cP.domain)
    (tr : determinantModel a.val ≃ₗ[ℝ] determinantModel b.val)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ x, cP.scale hb b.property (tr x) = s * cA.scale ha a.property x)
    (n : ℤ) :
    orientationTransport tr ((cA.integer ha a.property).symm n) =
      (cP.integer hb b.property).symm n := by
  apply (cP.integer hb b.property).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (integer_eq_of_scale_pos_prod cA cP ha a.property hb b.property tr s hs hscale _).trans
    (LinearEquiv.apply_symm_apply (cA.integer ha a.property) n)

private theorem integralPoint_cast_eq
    {A₀ : W →L[ℝ] Y} {B₀ : (W × W) →L[ℝ] (Y × Y)}
    (cA : Centre A₀) (cP : Centre B₀)
    (a : Locus W Y) (ha : a.val ∈ cA.domain)
    (b : Locus (W × W) (Y × Y)) (b' : (W × W) →L[ℝ] (Y × Y))
    (heq : b.val = b') (hb' : b' ∈ cP.domain) (hb'f : fredholmCondition b')
    (hb : b.val ∈ cP.domain)
    (tr : determinantModel a.val ≃ₗ[ℝ] determinantModel b')
    (s : ℝ) (hs : 0 < s) (hscale : ∀ x, cP.scale hb' hb'f (tr x) = s * cA.scale ha a.property x)
    (v : fredholmOrientation a.val) :
    orientCast heq.symm (orientationTransport tr v) =
      (cP.integer hb b.property).symm (cA.integer ha a.property v) := by
  apply (cP.integer hb b.property).injective
  rw [LinearEquiv.apply_symm_apply]
  have hcast : ∀ (M : (W × W) →L[ℝ] (Y × Y)) (hM : M ∈ cP.domain) (hMf : fredholmCondition M)
      (h : M = b') (w : fredholmOrientation b'),
      cP.integer hM hMf (orientCast h.symm w) = cP.integer hb' hb'f w := by
    rintro _ hM hMf rfl w; rfl
  rw [hcast b.val hb b.property heq]
  exact integer_eq_of_scale_pos_prod cA cP ha a.property hb' hb'f tr s hs hscale v

set_option maxHeartbeats 800000 in
/-- **Left-moving direct-sum transport**: along `t ↦ p t ⊕ B` for fixed `ℂ`-linear Fredholm `B`,
`pathTransport` is conjugated to `pathTransport h p` by `addComplexOrient`. -/
theorem pathTransport_prodOp_left (cW : ContinuousComplexStruct W) (cY : ContinuousComplexStruct Y)
    (h : PathLifting) (B : W →L[ℝ] Y) (hBf : fredholmCondition B)
    (hB : ∀ w, B (cW.J w) = cY.J (B w))
    {a b : Locus W Y} (p : Path a b)
    (a' b' : Locus (W × W) (Y × Y)) (q : Path a' b')
    (hq : ∀ t, (q t).val = prodOp (p t).val B) :
    pathTransport h q =
      (orientCast (show a'.val = prodOp a.val B by rw [← q.source, ← p.source]; exact hq 0)).trans
        ((addComplexOrient cW cY a.val B a.property hBf hB).symm.trans
          ((pathTransport h p).trans
            ((addComplexOrient cW cY b.val B b.property hBf hB).trans
              (orientCast (show prodOp b.val B = b'.val by rw [← q.target, ← p.target]; exact (hq 1).symm))))) := by
  obtain ⟨_, _, hChart, _⟩ := determinantFamilyAnalysis
  obtain ⟨cb⟩ := exists_complexCentre cW cY B hBf hB
  let mapLocus : Locus W Y → Locus (W × W) (Y × Y) :=
    fun z => ⟨prodOp z.val B, fredholmCondition_prodOp z.property hBf⟩
  have hmapLocus : Continuous mapLocus :=
    ((continuous_prodOp_left B).comp continuous_subtype_val).subtype_mk _
  let mapTotal : IntegralTotal W Y → IntegralTotal (W × W) (Y × Y) :=
    fun z => ⟨mapLocus z.1, addComplexOrient cW cY z.1.val B z.1.property hBf hB z.2⟩
  have hmapTotal : @Continuous (IntegralTotal W Y) (IntegralTotal (W × W) (Y × Y))
      (integralTopology W Y) (integralTopology (W × W) (Y × Y)) mapTotal := by
    letI : TopologicalSpace (IntegralTotal W Y) := integralTopology W Y
    letI : TopologicalSpace (IntegralTotal (W × W) (Y × Y)) := integralTopology (W × W) (Y × Y)
    rw [continuous_iff_le_induced]
    refine iSup_le fun a₀ => iSup_le fun cA => ?_
    rw [← continuous_iff_le_induced, continuous_coinduced_dom]
    let cP := prodCentre cA cb.toCentre a₀.property hBf
    have hci : @Continuous _ _ inferInstance (integralTopology (W × W) (Y × Y)) cP.integralPoint :=
      continuous_iff_coinduced_le.mpr (le_iSup₂_of_le (mapLocus a₀) cP le_rfl)
    let g : cA.patch × ℤ → cP.patch × ℤ := fun z =>
      (⟨mapLocus z.1.val, prodCentre_mem cA cb.toCentre a₀.property hBf z.1.property cb.split.canCorrect⟩, z.2)
    have hg : Continuous g :=
      ((hmapLocus.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prod_mk
        continuous_snd
    have hcomp : mapTotal ∘ cA.integralPoint = cP.integralPoint ∘ g := by
      funext ⟨⟨z, hz⟩, n⟩
      simp only [Function.comp_apply, mapTotal, Centre.integralPoint, g]
      refine Sigma.ext rfl (heq_of_eq ?_)
      obtain ⟨s, hs, hscale⟩ := prodCentre_scale_pos cW cY cA a₀.property cb hz
        cb.split.canCorrect z.property hBf hB
      letI : FiniteDimensional ℝ (operatorKernel z.val) := z.property.2.1
      letI : FiniteDimensional ℝ (operatorCokernel z.val) := z.property.2.2
      exact integralPoint_snd_eq cA cP z hz (mapLocus z)
        (prodCentre_mem cA cb.toCentre a₀.property hBf hz cb.split.canCorrect)
        (addComplexDet cW cY z.val B z.property hBf hB
          (Module.finBasis ℝ (operatorKernel z.val)) (Module.finBasis ℝ (operatorCokernel z.val)))
        s hs hscale n
    rw [hcomp]
    exact hci.comp hg
  have hq0 : a'.val = prodOp a.val B := by rw [← q.source, ← p.source]; exact hq 0
  have hq1 : prodOp b.val B = b'.val := by rw [← q.target, ← p.target]; exact (hq 1).symm
  have heq_cast : ∀ {A₁ A₂ : (W × W) →L[ℝ] (Y × Y)} (h12 : A₁ = A₂) (x : fredholmOrientation A₁),
      HEq (orientCast h12 x) x := by rintro _ _ rfl x; rfl
  apply LinearEquiv.ext
  intro v0
  set v : fredholmOrientation a.val :=
    (addComplexOrient cW cY a.val B a.property hBf hB).symm (orientCast hq0 v0) with hv
  letI : TopologicalSpace (IntegralTotal W Y) := integralTopology W Y
  letI : TopologicalSpace (IntegralTotal (W × W) (Y × Y)) := integralTopology (W × W) (Y × Y)
  obtain ⟨u, hu, hproj, h0, h1⟩ :=
    (pathTransport_spec h p v (pathTransport h p v)).mpr rfl
  apply (pathTransport_spec h q v0 _).mp
  have hcast : ∀ t, mapLocus (u t).1 = q t := fun t => Subtype.ext (by
    change prodOp (u t).1.val B = (q t).val
    rw [hproj t, hq t])
  let w : Interval → IntegralTotal (W × W) (Y × Y) := fun t => mapTotal (u t)
  refine ⟨w, hmapTotal.comp hu, hcast, ?_, ?_⟩
  · have h0' : w 0 = mapTotal ⟨a, v⟩ := congrArg mapTotal h0
    rw [h0']
    refine Sigma.ext (Subtype.ext hq0.symm) ?_
    change HEq (addComplexOrient cW cY a.val B a.property hBf hB v) v0
    rw [hv, LinearEquiv.apply_symm_apply]
    exact heq_cast hq0 v0
  · have h1' : w 1 = mapTotal ⟨b, pathTransport h p v⟩ := congrArg mapTotal h1
    rw [h1']
    refine Sigma.ext (Subtype.ext hq1) ?_
    change HEq (addComplexOrient cW cY b.val B b.property hBf hB (pathTransport h p v)) _
    exact (heq_cast hq1 (addComplexOrient cW cY b.val B b.property hBf hB (pathTransport h p v))).symm

set_option maxHeartbeats 800000 in
/-- **Right-moving direct-sum transport (complex-linear path)**: along `t ↦ D ⊕ q t` for fixed
Fredholm `D` and a continuous path `q` of `ℂ`-linear Fredholm operators, `pathTransport` agrees
with `addComplexOrient` at the endpoints. -/
theorem pathTransport_prodOp_right_complex (cW : ContinuousComplexStruct W)
    (cY : ContinuousComplexStruct Y) (h : PathLifting)
    (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    {b₀ b₁ : Locus W Y} (q : Path b₀ b₁)
    (hqJ : ∀ t w, (q t).val (cW.J w) = cY.J ((q t).val w))
    (a' b' : Locus (W × W) (Y × Y)) (r : Path a' b')
    (hr : ∀ t, (r t).val = prodOp D (q t).val) :
    pathTransport h r =
      (orientCast (show a'.val = prodOp D b₀.val by rw [← r.source, ← q.source]; exact hr 0)).trans
        ((addComplexOrient cW cY D b₀.val hD b₀.property
            (by rw [← q.source]; exact hqJ 0)).symm.trans
          ((addComplexOrient cW cY D b₁.val hD b₁.property
              (by rw [← q.target]; exact hqJ 1)).trans
            (orientCast (show prodOp D b₁.val = b'.val by rw [← r.target, ← q.target]; exact (hr 1).symm)))) := by
  obtain ⟨_, _, hChart, _⟩ := determinantFamilyAnalysis
  obtain ⟨cD⟩ := (hChart W Y).1 ⟨D, hD⟩
  have hqJ0 : ∀ w, b₀.val (cW.J w) = cY.J (b₀.val w) := by rw [← q.source]; exact hqJ 0
  have hqJ1 : ∀ w, b₁.val (cW.J w) = cY.J (b₁.val w) := by rw [← q.target]; exact hqJ 1
  have hr0 : a'.val = prodOp D b₀.val := by rw [← r.source, ← q.source]; exact hr 0
  have hr1 : prodOp D b₁.val = b'.val := by rw [← r.target, ← q.target]; exact (hr 1).symm
  have heq_cast : ∀ {A₁ A₂ : (W × W) →L[ℝ] (Y × Y)} (h12 : A₁ = A₂) (x : fredholmOrientation A₁),
      HEq (orientCast h12 x) x := by rintro _ _ rfl x; rfl
  apply LinearEquiv.ext
  intro v0
  set v : fredholmOrientation D :=
    (addComplexOrient cW cY D b₀.val hD b₀.property hqJ0).symm (orientCast hr0 v0) with hv
  letI : TopologicalSpace (IntegralTotal (W × W) (Y × Y)) := integralTopology (W × W) (Y × Y)
  let u : Interval → IntegralTotal (W × W) (Y × Y) := fun t =>
    ⟨r t, orientCast (hr t).symm (addComplexOrient cW cY D (q t).val hD (q t).property (hqJ t) v)⟩
  have hu0 : u 0 = ⟨a', v0⟩ := by
    refine Sigma.ext r.source ?_
    change HEq (orientCast (hr 0).symm (addComplexOrient cW cY D (q 0).val hD (q 0).property (hqJ 0) v)) v0
    have hstep : ∀ (x : Locus W Y) (hx : x = b₀) (hJ : ∀ w, x.val (cW.J w) = cY.J (x.val w)),
        HEq (addComplexOrient cW cY D x.val hD x.property hJ v)
          (addComplexOrient cW cY D b₀.val hD b₀.property hqJ0 v) := by
      rintro _ rfl hJ; rfl
    refine (heq_cast (hr 0).symm _).trans ((hstep (q 0) q.source (hqJ 0)).trans ?_)
    rw [hv, LinearEquiv.apply_symm_apply]
    exact heq_cast hr0 v0
  have hu1 : u 1 = ⟨b', ((orientCast hr0).trans
      ((addComplexOrient cW cY D b₀.val hD b₀.property hqJ0).symm.trans
        ((addComplexOrient cW cY D b₁.val hD b₁.property hqJ1).trans
          (orientCast hr1)))) v0⟩ := by
    refine Sigma.ext r.target ?_
    change HEq (orientCast (hr 1).symm (addComplexOrient cW cY D (q 1).val hD (q 1).property (hqJ 1) v)) _
    have hstep : ∀ (x : Locus W Y) (hx : x = b₁) (hJ : ∀ w, x.val (cW.J w) = cY.J (x.val w)),
        HEq (addComplexOrient cW cY D x.val hD x.property hJ v)
          (addComplexOrient cW cY D b₁.val hD b₁.property hqJ1 v) := by
      rintro _ rfl hJ; rfl
    refine (heq_cast (hr 1).symm _).trans ((hstep (q 1) q.target (hqJ 1)).trans ?_)
    exact (heq_cast hr1 (addComplexOrient cW cY D b₁.val hD b₁.property hqJ1 v)).symm
  apply (pathTransport_spec h r v0 _).mp
  refine ⟨u, ?_, fun _ => rfl, hu0, hu1⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨cb⟩ := exists_complexCentre cW cY (q t₀).val (q t₀).property (hqJ t₀)
  let cP := prodCentre cD cb.toCentre hD (q t₀).property
  have hopenB : IsOpen cb.toCentre.patch := ((hChart W Y).2.1 (q t₀) cb.toCentre).2.1
  have hmemB₀ : q t₀ ∈ cb.toCentre.patch := cb.split.canCorrect
  have hnhds : ∀ᶠ t in 𝓝 t₀, q t ∈ cb.toCentre.patch :=
    q.continuous.continuousAt.preimage_mem_nhds (hopenB.mem_nhds hmemB₀)
  set z₀ : ℤ := cD.integer cD.split.canCorrect hD v with hz₀
  classical
  let pt_in : Interval → cP.patch := fun t =>
    if ht : q t ∈ cb.toCentre.patch then
      ⟨r t, by
        show (r t).val ∈ cP.domain
        rw [hr t]
        exact prodCentre_mem cD cb.toCentre hD (q t₀).property cD.split.canCorrect ht⟩
    else
      ⟨r t₀, by
        show (r t₀).val ∈ cP.domain
        rw [hr t₀]
        exact prodCentre_mem cD cb.toCentre hD (q t₀).property cD.split.canCorrect hmemB₀⟩
  have hconst : ∀ᶠ t in 𝓝 t₀, u t = cP.integralPoint (pt_in t, z₀) := by
    filter_upwards [hnhds] with t ht
    simp only [pt_in, ht, ↓reduceDIte]
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hPmem : prodOp D (q t).val ∈ cP.domain :=
      prodCentre_mem cD cb.toCentre hD (q t₀).property cD.split.canCorrect ht
    obtain ⟨s, hs, hscale⟩ := prodCentre_scale_pos cW cY cD hD cb cD.split.canCorrect ht
      hD (q t).property (hqJ t)
    letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
    letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
    exact integralPoint_cast_eq cD cP ⟨D, hD⟩ cD.split.canCorrect (r t) (prodOp D (q t).val)
      (hr t) hPmem (fredholmCondition_prodOp hD (q t).property) (by show (r t).val ∈ cP.domain; rw [hr t]; exact hPmem)
      (addComplexDet cW cY D (q t).val hD (q t).property (hqJ t)
        (Module.finBasis ℝ (operatorKernel D)) (Module.finBasis ℝ (operatorCokernel D)))
      s hs hscale v
  have hpt_cont : ContinuousAt pt_in t₀ := by
    refine continuousAt_subtype_mk (r.continuous.continuousAt.congr ?_)
    filter_upwards [hnhds] with t ht
    simp only [pt_in, ht, ↓reduceDIte]
  have hci : Continuous cP.integralPoint :=
    continuous_iff_coinduced_le.mpr (le_iSup₂_of_le ⟨prodOp D (q t₀).val, fredholmCondition_prodOp hD (q t₀).property⟩ cP le_rfl)
  exact (hci.continuousAt.comp (hpt_cont.prod continuousAt_const)).congr
    (hconst.mono fun t ht => ht.symm)

end ProdCentre

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end

