import ImplicitAtlas.Specs.Full.HF.MFNovikovCalculation
import ImplicitAtlas.Specs.Full.MC.MorseSingularComparison

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup D x)
  {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {E₀ : EquivariantFlowCategoryDiagram Z.toSemiBase P (Multiplicative (capChangeGroup X))}
  {A₀ : EquivariantCornerAtlas E₀}
  {orient : CornerAtlas.EquivariantCoherentOrientation E₀ A₀}
  (V : HF08MFModel (hfCapGrading D x c a capIso) (hfCapGraded D x c a capIso) E₀ A₀ orient)
  {I : Type} [Fintype I] {J : MC.CompatibleJ M} {f : X → ℝ}
  (obj : I → X × capChangeGroup X) (T : Descents J f obj)

abbrev hfFixedIndex := MC.vertexIndex E f obj

/-- The rigid Morse complex is at the constant-cap lift and the index is that
of f, not of -f. The Floer trajectory p→q under positive gradient is compared
to the descending trajectory q→p under f (time reversal). -/
structure HF08FixedMorseReadout where
  critical : I ≃ ↥(MC.criticalLocus E f)
  critical_base : ∀ i, (obj i).1 = (critical i).val
  same_lift : ∀ i, (obj i).2 = 0
  labels : ∀ v, P.gen v ≃ I × sphereGroup D x
  grade : ∀ v p, P.grade v p =
    MC.vertexIndex E f obj (labels v p).1 + 2*c (labels v p).2
  recap : ∀ v g p, labels v (E₀.gen.act v g p) =
    ((labels v p).1, capIso g.toAdd + (labels v p).2)
  regular : IsEverywhereRegular A₀.toCornerAtlas
  finiteZero : ∀ t : FlowTriple P, t.vdim = 0 → Finite ↥(E₀.X.obj t)
  eval : ∀ t (h : E₀.X.Supp t)
    (y : CornerSpace E₀.toFlowCategoryDiagram t (FModule.Strata.top E₀.X t h)),
    ↥((orient.O t (FModule.Strata.top E₀.X t h)).fiber y) ≃ₗ[ℤ] ℤ
  /-- For a rigid zero-simplex at equal cap, the underlying fixed points
  and the ordinary signed MC04 descent points are in actual bijection. -/
  rigid : ∀ (t : FlowTriple P) (_ : t.n = 0) (_ : t.vdim = 0)
    (_ : (labels _ t.p).2 = (labels _ t.q).2),
    ∃ h : MC.vertexIndex E f obj (labels _ t.q).1 - MC.vertexIndex E f obj (labels _ t.p).1 = 1,
      ∃ b : ↥(E₀.X.obj t) ≃ T.data.space (labels _ t.p).1 (labels _ t.q).1 h,
      ∀ x hSupp, orientWeight E₀ orient (fun t h y => (eval t h y).toLinearMap) t hSupp x =
        T.data.sign _ _ h (b x)
  different_cap : ∀ (t : FlowTriple P) (_ : t.n = 0)
    (_ : (labels _ t.p).2 ≠ (labels _ t.q).2), IsEmpty ↥(E₀.X.obj t)
  matrix : ∀ (ρ : (EQ.mfResolutionSemiBase V.F).cell 0)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex 0).vertex (topStdSimplex 0)))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex 0).lastVertex (topStdSimplex 0))),
    HF08MFMatrixEntry ρ (topStdSimplex 0) p q =
      if h : (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
          (Generators.pullback ρ.toSemiMap.toHom P).action _ q then
        (hfZeroRegularCount orient eval finiteZero
          (FlowTriple.along ρ.toSemiMap.toHom ⟨0,topStdSimplex 0,p,q,Or.inr h⟩) : ℚ)
      else 0
  coordinates : ∀ v : (EQ.mfResolutionSemiBase V.F).cell 0,
    HF08MorseVertexCoordinates D x c a capIso T.data (V.Ht.vertexDg v)
  coordinate_actual : ∀ (v : (EQ.mfResolutionSemiBase V.F).cell 0)
    (z : (V.Ht.vertexDg v).toGradedModule.carrier) i (g : Multiplicative (sphereGroup D x)),
    ((coordinates v).coordinates z i).val g =
      (V.carrier v z).val ((labels (v.toSemiMap.app 0 (topStdSimplex 0))).symm (i,g.toAdd))
  /-- MC04's integral comparison, rationalization and base change refer to
  this same ordinary signed complex. -/
  computation : Computation M T.data

variable (W : HF08FixedMorseReadout D x c a capIso V obj T)

/-- The actual finite rigid point bijection and determinant sign equality
identify the zero-dimensional virtual coefficient with the MC04 count.
No finiteness hypothesis on positive-dimensional spaces is used. -/
theorem hfFixedSignedCount (t : FlowTriple P) (hn : t.n = 0) (hzero : t.vdim = 0)
    (hsame : (W.labels _ t.p).2 = (W.labels _ t.q).2) (hsupp : E₀.X.Supp t) :
    hfZeroRegularCount orient W.eval W.finiteZero t =
      MC.morseCoefficient T.data (W.labels _ t.p).1 (W.labels _ t.q).1 := by
  obtain ⟨h,b,hb⟩ := W.rigid t hn hzero hsame
  letI : Finite ↥(E₀.X.obj t) := W.finiteZero t hzero
  letI : Fintype ↥(E₀.X.obj t) := Fintype.ofFinite _
  rw [hfZeroRegularCount, dif_pos hzero, dif_pos hsupp, MC.morseCoefficient, dif_pos h]
  unfold MC.signedCount
  exact Fintype.sum_equiv b _ _ (fun ξ => hb ξ hsupp)

theorem hfFixedDifferentCap (t : FlowTriple P) (hn : t.n = 0)
    (hneq : (W.labels _ t.p).2 ≠ (W.labels _ t.q).2) :
    hfZeroRegularCount orient W.eval W.finiteZero t = 0 := by
  by_cases hzero : t.vdim = 0
  · by_cases hs : E₀.X.Supp t
    · rw [hfZeroRegularCount, dif_pos hzero, dif_pos hs]
      letI : IsEmpty ↥(E₀.X.obj t) := W.different_cap t hn hneq
      exact Finset.sum_eq_zero fun y _ => isEmptyElim y
    · simp [hfZeroRegularCount, hzero, hs]
  · exact hfZeroRegularCount_nonzero_dim orient W.eval W.finiteZero t hzero

end ImplicitAtlas.Full.HF
end
