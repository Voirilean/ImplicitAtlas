/-
! The gluing analysis of Pardon, "Implicit atlases and virtual fundamental chains"
(arXiv 1309.2370v6), Appendix B.1.1, B.12.1, B.13 and C.13: the full statement
`ImplicitAtlas.Full.AN.GluingAnalysis` (seven conjuncts).

Assembly of the machine-checked pieces already in the main line:

* conjunct (1), B.1.1 (i): regular sets are manifolds — `regularSetIsManifold`
  (`Impl/Full/AN/TerminalAnalysis/RegularSetManifold.lean`, #676), which uses the corrected
  `TopologicalSubmersionAt` (open embedding, not a homeomorphism onto a product);
* conjunct (2), B.1.1 (ii)–(iii), B.12.1: the gluing germ yields a product-projected chart and
  the chart has dimension `n + m` — the germ statement *is* `projectedChart (gluingGerm …)`, and the
  actual projection is recovered from the identity `b (g t) = a t` by `congrArg Prod.snd`; the
  dimension/local-Euclidean conclusion then follows from `productProjectedChart_local`;
* conjuncts (3)–(5), C.13.1–3: `simplexOrientationLines` (PRB03) and `simplexBoundaryLaws`
  (PRB04).

The two genuine obligations of B.13 / C.13 are proved here:

* conjunct (6), `GluingOrientationIdentification`: the orientation line of the gluing target
  `gwOrientationTarget E N ℓ = o_E ⊗ (o_N^∨)^{⊗ ℓ}` is a rank-one ℤ-line (`vectorOrientationEquiv`,
  `dualLineEquiv`, `dualTensorPowerEquiv`), hence any two rank-one lines `oReg`, `oK` are identified
  with it through their own trivializations;
* conjunct (7): for a Fredholm operator `D` the determinant line `fredholmOrientation D` has rank one
  over ℤ (`determinantModel D` has dimension one, `determinantModel_rank`, and the frame vector of
  B.13 is nonzero, `determinantFrameVector_volume`), and a finite-dimensional stabilization exists
  (`exists_stabilization`).

Nothing here is stronger than the paper: no hypothesis is added to any conjunct.
-/
import ImplicitAtlas.Impl.Full.AN.TerminalAnalysis.RegularSetManifold
import ImplicitAtlas.Impl.Full.AN.TerminalAnalysis.SimplexBoundaryLaws
import ImplicitAtlas.Specs.Full.EL.IntegralOrientation
import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Specs.Full.MC.MorseOrientationSign

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

open scoped TensorProduct
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.MC.MorseOrientation
  ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredGluing

noncomputable section

/-! ### Conjunct (2): the gluing germ gives a product-projected chart -/

/-- B.1.1 (iii), B.12.1: `GluingGermStatement` is literally `projectedChart (gluingGerm …)` for the
projections `sourceGluingProjection` and `moduliGluingProjection`; the `E/E′`-components are the
second factors (`sourceModuliCoefficient`, `moduliCoefficient`), so the commutation `b (g t) = a t`
projects by `congrArg Prod.snd`. The product structure of the source projection is the hypothesis. -/
theorem gluingGermGivesChart {P W Y U E M : Type} [TopologicalSpace P] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] (f : P → GluingFiber) (F₀ : W → Y)
    (pre : ∀ p, BasedDirections F₀ → (f p).X) (T : ∀ p, (f p).H →L[ℝ] (f p).X)
    (r : GluingReadout f U E) (E' : Submodule ℝ E) (coef : W →L[ℝ] E) (realize : P × U × E → M)
    (view : M → P × U × E) (p₀ : P) (x₀ : M) (atPoint : M → GluingFiber)
    (component : ∀ x, (atPoint x).X →L[ℝ] E) (n m : ℕ) :
    GluingGermGivesChart f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m := by
  intro hGerm hSrc
  obtain ⟨hgx, U, hU, hqU, hImg, hreg, hπ, G, hG⟩ := hGerm
  refine ⟨⟨hgx, U, hU, hqU, hImg, hreg, ?_, G, hG⟩, hSrc⟩
  intro t ht
  exact congrArg Prod.snd (hπ t ht)

/-- B.1.1 (ii)–(iii) at a regular point covered by the gluing chart: the chart has dimension
`n + m` and the projection is a submersion (`productProjectedChart_local`). The identification of
`n + m` with `gwRegularDimension` (Riemann–Roch for the linearized operator, GW06 / HF05) is an
input and is not needed for the local statement. -/
theorem gluingChartDimension {P W Y U E M : Type} [TopologicalSpace P] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] (f : P → GluingFiber) (F₀ : W → Y)
    (pre : ∀ p, BasedDirections F₀ → (f p).X) (T : ∀ p, (f p).H →L[ℝ] (f p).X)
    (r : GluingReadout f U E) (E' : Submodule ℝ E) (coef : W →L[ℝ] E) (realize : P × U × E → M)
    (view : M → P × U × E) (p₀ : P) (x₀ : M) (atPoint : M → GluingFiber)
    (component : ∀ x, (atPoint x).X →L[ℝ] E) (n m : ℕ) (mg dX cE dE ℓ : ℤ) :
    GluingChartDimension f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m mg dX cE dE ℓ := by
  intro hGerm hSrc _
  exact productProjectedChart_local
    (gluingGermGivesChart f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m hGerm hSrc)

/-! ### Conjunct (6), B.13 / C.13: the orientation line of the gluing target -/

/-- The dual of a rank-one ℤ-line is rank one: evaluation against the generator `e.symm 1`. -/
def dualLineEquiv {A : Type} [AddCommGroup A] [Module ℤ A] (e : A ≃ₗ[ℤ] ℤ) :
    Module.Dual ℤ A ≃ₗ[ℤ] ℤ :=
  e.dualMap.symm.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ)

/-- The orientation line `o_V = det(V)^∨ ⊗ det(V)` of a finite-dimensional real vector space is a
rank-one ℤ-line: evaluation on any nonzero vector of the determinant space (`orientationEvalEquiv`),
here the top form `det(basis)` transferred back through `DetFrame.eval`. -/
def vectorOrientationEquiv (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (vectorOrientation V).carrier ≃ₗ[ℤ] ℤ := by
  haveI : FiniteDimensional ℝ (topRealForms V) :=
    (DetFrame.eval (Module.finBasis ℝ V)).symm.finiteDimensional
  exact orientationEvalEquiv (DetFrame.forms_rank V)
    ((DetFrame.eval (Module.finBasis ℝ V)).symm (1 : ℝ))
    (by
      intro h
      have h1 := (DetFrame.eval (Module.finBasis ℝ V)).apply_symm_apply (1 : ℝ)
      rw [h, map_zero] at h1
      exact zero_ne_one h1)

/-- Iterated dual tensor powers of a rank-one line are rank one (C.13: `o^∨ ⊗ o ≅ ℤ`). -/
def dualTensorPowerEquiv {L : OrientationLine} (e : L.carrier ≃ₗ[ℤ] ℤ) :
    (ℓ : ℕ) → (dualTensorPower L ℓ).carrier ≃ₗ[ℤ] ℤ
  | 0 => LinearEquiv.refl ℤ ℤ
  | ℓ + 1 => tensorCoord (dualLineEquiv e) (dualTensorPowerEquiv e ℓ)

/-- B.13, C.13: the orientation line of the gluing target
`gwOrientationTarget E N ℓ = o_E ⊗ (o_N^∨)^{⊗ ℓ}` is a rank-one ℤ-line, and two rank-one lines
`oReg` (the regular set) and `oK` (the kernel) are both identified with it, hence with each other. -/
theorem gluingOrientationIdentification (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] (ℓ : ℕ) (oReg oK : OrientationLine) :
    GluingOrientationIdentification E N ℓ oReg oK := by
  intro hReg hK
  obtain ⟨eReg⟩ := hReg
  obtain ⟨eK⟩ := hK
  have eT : (gwOrientationTarget E N ℓ).carrier ≃ₗ[ℤ] ℤ :=
    tensorCoord (vectorOrientationEquiv E) (dualTensorPowerEquiv (vectorOrientationEquiv N) ℓ)
  exact ⟨⟨eT⟩, ⟨eReg.trans eK.symm⟩, ⟨eK.trans eT.symm⟩⟩

/-! ### Conjunct (7), B.13 / C.13: Fredholm operators -/

/-- The determinant line `fredholmOrientation D = (det ker D)^∨ ⊗ det coker D` of a Fredholm
operator is a rank-one ℤ-line: `determinantModel D` has dimension one and the frame vector of
`determinantFrameVector` is nonzero since it evaluates to `1` on the adapted frames. -/
theorem fredholmOrientation_isLine {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) (hD : fredholmCondition D) :
    Nonempty (fredholmOrientation D ≃ₗ[ℤ] ℤ) := by
  haveI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  haveI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  haveI : FiniteDimensional ℝ (determinantModel D) :=
    (DetFrame.coord (Module.finBasis ℝ (operatorKernel D))
      (Module.finBasis ℝ (operatorCokernel D))).symm.finiteDimensional
  refine ⟨orientationEvalEquiv (determinantModel_rank D hD)
    (determinantFrameVector D (Module.finBasis ℝ (operatorKernel D))
      (Module.finBasis ℝ (operatorCokernel D))) ?_⟩
  intro h
  have h1 := determinantFrameVector_volume D (Module.finBasis ℝ (operatorKernel D))
    (Module.finBasis ℝ (operatorCokernel D))
  rw [h] at h1
  simp at h1

/-- C.13.2–5: a Fredholm operator admits a finite-dimensional stabilization onto `Y`. -/
theorem fredholmOrientation_stabilization {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) (hD : fredholmCondition D) :
    Nonempty (FredholmStabilization D) := by
  obtain ⟨F, hF, hM, hFD, L, hs⟩ := exists_stabilization D hD
  exact ⟨{ carrier := F, group := hF, module := hM, finite := hFD, map := L, surjective := hs }⟩

/-! ### The full statement -/

/-- All seven conjuncts of `AN.GluingAnalysis` (B.1.1 (i)–(iv), B.12.1, B.13, C.13). -/
theorem proved : ImplicitAtlas.Full.AN.GluingAnalysis := by
  refine ⟨regularSetIsManifold, ?_, simplexOrientationLines, simplexBoundaryLaws.1,
    simplexBoundaryLaws.2, ?_, ?_⟩
  · intro P W Y U E M _ _ _ _ _ _ _ _ _ f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m
    exact ⟨gluingGermGivesChart f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m,
      fun mg dX cE dE ℓ =>
        gluingChartDimension f F₀ pre T r E' coef realize view p₀ x₀ atPoint component n m
          mg dX cE dE ℓ⟩
  · intro E _ _ _ N _ _ _ ℓ oReg oK
    exact gluingOrientationIdentification E N ℓ oReg oK
  · intro W Y _ _ _ _ D hD
    exact ⟨fredholmOrientation_isLine D hD, fredholmOrientation_stabilization D hD⟩

end

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredGluing

/- The locked acceptance target names the result `RecoveredGluing.proved` from inside the
namespace `ImplicitAtlas.Full.XP`; this is the same term. -/
namespace ImplicitAtlas.Full.XP

theorem RecoveredGluing.proved : ImplicitAtlas.Full.AN.GluingAnalysis :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredGluing.proved

end ImplicitAtlas.Full.XP
