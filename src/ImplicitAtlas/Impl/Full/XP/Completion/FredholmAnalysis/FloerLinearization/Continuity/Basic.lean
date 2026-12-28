import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerLinearizationContinuitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic

/-!
# Continuity and Fredholmness of the linearized Floer operator under local trivializations

Parent reduction for `XT3_FA2_FLOER_LIN_CONT`: combines the existence of a geometric local
trivialization (`Trivialization`), norm continuity (`Norms`), operator-norm continuity
(`Operator`), and `FloerDerivative.onModels` (existence and Fredholmness on arbitrary models),
transporting the Fredholm condition across continuous linear equivalences.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity

open Filter Topology ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

/-- Conjugating a Fredholm operator by continuous linear equivalences preserves `fredholmCondition`. -/
theorem fredholmCondition_conj {W Y Ws Ys : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Ws] [NormedSpace ℝ Ws]
    [NormedAddCommGroup Ys] [NormedSpace ℝ Ys]
    (e : W ≃L[ℝ] Ws) (f : Y ≃L[ℝ] Ys) (A : Ws →L[ℝ] Ys)
    (hA : fredholmCondition A) :
    fredholmCondition (((f.symm : Ys →L[ℝ] Y).comp (A.comp (e : W →L[ℝ] Ws)))) := by
  let B : W →L[ℝ] Y := (f.symm : Ys →L[ℝ] Y).comp (A.comp (e : W →L[ℝ] Ws))
  let φ : LinearMap.ker A.toLinearMap →ₗ[ℝ] LinearMap.ker B.toLinearMap :=
    { toFun := fun v => ⟨e.symm v.1, by
        change f.symm (A (e (e.symm v.1))) = 0
        rw [e.apply_symm_apply]
        have hv : A v.1 = 0 := v.2
        rw [hv, map_zero]⟩
      map_add' := fun u v => Subtype.ext (map_add e.symm u.1 v.1)
      map_smul' := fun r u => Subtype.ext (map_smul e.symm r u.1) }
  have hker : Module.Finite ℝ (LinearMap.ker B.toLinearMap) := by
    haveI : Module.Finite ℝ (LinearMap.ker A.toLinearMap) := hA.2.1
    refine Module.Finite.of_surjective φ ?_
    intro u
    have hu : f.symm (A (e u.1)) = 0 := u.2
    have hAu : A (e u.1) = 0 := by
      have := congrArg f hu
      simpa using this
    refine ⟨⟨e u.1, hAu⟩, Subtype.ext ?_⟩
    simp [φ]
  have hrange : Set.range B = f.symm '' Set.range A := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨A (e w), ⟨e w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨ws, rfl⟩, rfl⟩
      refine ⟨e.symm ws, ?_⟩
      change f.symm (A (e (e.symm ws))) = f.symm (A ws)
      rw [e.apply_symm_apply]
  have hclosed : IsClosed (Set.range B) := by
    rw [hrange]
    exact f.symm.toHomeomorph.isClosedMap _ hA.1
  have hle : LinearMap.range A.toLinearMap ≤
      Submodule.comap f.symm.toLinearMap (LinearMap.range B.toLinearMap) := by
    rintro _ ⟨ws, rfl⟩
    refine ⟨e.symm ws, ?_⟩
    change f.symm (A (e (e.symm ws))) = f.symm (A ws)
    rw [e.apply_symm_apply]
  let q : (Ys ⧸ LinearMap.range A.toLinearMap) →ₗ[ℝ]
      (Y ⧸ LinearMap.range B.toLinearMap) :=
    Submodule.liftQ (LinearMap.range A.toLinearMap)
      ((Submodule.mkQ (LinearMap.range B.toLinearMap)).comp f.symm.toLinearMap)
      (by
        intro ys hys
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hle hys)
  have hcoker : Module.Finite ℝ (Y ⧸ LinearMap.range B.toLinearMap) := by
    haveI : Module.Finite ℝ (Ys ⧸ LinearMap.range A.toLinearMap) := hA.2.2
    refine Module.Finite.of_surjective q ?_
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨Submodule.Quotient.mk (f y), ?_⟩
    change Submodule.Quotient.mk (f.symm (f y)) = Submodule.Quotient.mk y
    rw [f.symm_apply_apply]
  exact ⟨hclosed, hker, hcoker⟩

theorem proved : FloerLinearizationContinuity := by
  intro T p q k δ x₀
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  obtain ⟨U, hU, hx₀, ⟨g⟩⟩ := Trivialization.proved T p q k δ x₀
  have hNorms : g.toTrivialization.NormsContinuous :=
    Norms.proved T p q k δ x₀ U hU hx₀ g
  have hEx : ∀ x : U, ∃ A : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x,
      IsFloerLinearizationOn (g.toTrivialization.srcModel x)
        (g.toTrivialization.tgtModel x) A ∧ fredholmCondition A := by
    intro x
    obtain ⟨_, _, A, hA, hFred⟩ :=
      FloerDerivative.onModels x.1.1 (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
    exact ⟨A, hA, hFred⟩
  choose D hD hFred using hEx
  have hCont : Continuous (fun x : U => g.toTrivialization.pull D x) :=
    Operator.proved T p q k δ x₀ U hU hx₀ g D hD
  refine ⟨U, g.W, g.Y, g.normedW, g.spaceW, g.normedY, g.spaceY,
    hU, hx₀, g.completeW, g.completeY, g.toTrivialization, hNorms, D, hD, hCont, ?_⟩
  intro x
  exact fredholmCondition_conj (g.toTrivialization.srcIso x) (g.toTrivialization.tgtIso x)
    (D x) (hFred x)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
end
