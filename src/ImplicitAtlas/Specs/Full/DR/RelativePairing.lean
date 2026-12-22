import ImplicitAtlas.Impl.Full.DR.RelativePairing.Restriction
import ImplicitAtlas.Impl.Full.DR.RelativePairing.Triangle
import ImplicitAtlas.Specs.Full.SA.SteenrodChains

/-!
Pardon, A.9.11–12 and §5.4. Algebraic target of the partition comparison.
The propositions below are obligations, including existence of resolutions, coefficient
charts and comparing roofs. The geometric construction of the comparison belongs to SA05.
-/
open CategoryTheory TopologicalSpace HomologicalComplex CochainComplex
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.DR

variable {R : Type} [CommRing R]

/-- A common resolution of two arrows by quasi-isomorphisms. Both legs induce maps
of the actual SA04 triangles, commuting also with the connecting maps. -/
def triangleRoof {X Y A B : Cochains R} (i : Y ⟶ X) (j : B ⟶ A) {Z : Cochains R}
    (cmp : mappingCone j ≅ Z) : Prop :=
  ∃ (V U : Cochains R) (k : V ⟶ U) (l : V ⟶ Y) (r : V ⟶ B) (a : U ⟶ X) (b : U ⟶ A)
    (h : k ≫ a = l ≫ i) (g : k ≫ b = r ≫ j),
      HA.isQuasiIso l ∧ HA.isQuasiIso r ∧ HA.isQuasiIso a ∧ HA.isQuasiIso b ∧
      HA.isQuasiIso (SA.relativeConeMap R k i l a h) ∧
      HA.isQuasiIso (SA.relativeConeMap R k j r b g) ∧
      ∀ d : ℤ,
        (∃ e : SA.relativeSteenrodH R i d ≅ Z.homology (-d),
          SA.relativeSteenrodMap R k i l a h d ≫ e.hom =
          SA.relativeSteenrodMap R k j r b g d ≫ homologyMap cmp.hom (-d)) ∧
        (SA.steenrodToRelative R k d ≫ SA.relativeSteenrodMap R k i l a h d =
          homologyMap a (-d) ≫ SA.steenrodToRelative R i d) ∧
        (SA.steenrodToRelative R k d ≫ SA.relativeSteenrodMap R k j r b g d =
          homologyMap b (-d) ≫ SA.steenrodToRelative R j d) ∧
        (SA.relativeSteenrodMap R k i l a h d ≫ SA.steenrodConnecting R i d =
          SA.steenrodConnecting R k d ≫ homologyMap l (-(d-1))) ∧
        (SA.relativeSteenrodMap R k j r b g d ≫ SA.steenrodConnecting R j d =
          SA.steenrodConnecting R k d ≫ homologyMap r (-(d-1)))

section Compact
variable {X : Type} [TopologicalSpace X] {F : HA.OnCompacts R X}
variable (p : ClosedPair F)

/-- The lift must take a germ on the trace to the same ambient germ. The first condition
specifies the inverse-image identification on each ambient section. The second requires
the vertex maps to be those identifications in the local coordinates. -/
def traceOnGerms (A : SA.AdaptedPartition R X) (B : SA.AdaptedPartition R ↥p.Y)
    (src : A.Refines →o B.Refines) (L : SA.LocalLift R B A p.incl src) : Prop :=
  ∃ e : ∀ y : ↥p.Y, HA.openStalk B.coeff.presheaf y ≅ HA.openStalk A.coeff.presheaf y.val,
    (∀ (U : Opens X) (s : A.coeff.presheaf.obj U),
      let V : Opens ↥p.Y := ⟨p.incl ⁻¹' U.1, U.2.preimage p.incl.continuous⟩
      ∃ t : B.coeff.presheaf.obj V, ∀ y (hy : y ∈ V),
        (e y).hom (SA.nerveGerm B.coeff.presheaf V y hy t) =
          SA.nerveGerm A.coeff.presheaf U y.val hy s) ∧
    ∀ (Q : A.Refines) (v : ↥(src Q).val.parts) (y : ↥p.Y) (hy : y ∈ v.val),
      ((B.chart (B.key (src Q) v)).coord y (B.incl (src Q) v (subset_closure hy))).hom ≫
          (L.push Q).app v =
        (e y).hom ≫ ((A.chart (A.key Q ((L.arrow Q).vertex v))).coord y.val
          (A.incl Q _ (subset_closure (L.over Q v hy)))).hom

variable [CompactSpace X] [T2Space X]

/-- A.9.11–12: the coefficient is Hom(F,M), including on the closed subspace.
All comparing objects are existential. The roof is on arrows before taking homology. -/
def compactDuality (M : ModuleCat.{0} R) : Prop :=
  letI : CompactSpace ↥p.Y := isCompact_iff_compactSpace.mp p.closed.isCompact
  ∃ (A : SA.AdaptedPartition R X) (B : SA.AdaptedPartition R ↥p.Y)
    (src : A.Refines →o B.Refines) (L : SA.LocalLift R B A p.incl src),
    A.coeff.presheaf = dualOpenM F M ∧ B.coeff.presheaf = dualOpenM p.source M ∧
    traceOnGerms p A B src L ∧
    ∃ (P : ArrowResolution (closedRestriction p))
      (t : mappingCone (dualArrow P.lift M) ≅ dualCone P.lift M)
      (e : dualCone P.lift M ≅ relativeRHom P M),
      identifiesCone P.lift M t ∧ coneComparison P.lift M e ∧
      triangleRoof (L.pushforward R) (dualArrow P.lift M) (t ≪≫ e)

def compactPairStatement (R : Type) [CommRing R] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.OnCompacts R X),
      frameExistence F ∧ frameComparison F ∧
      (∀ (S T : Set X) (a : Frame F S) (b : Frame F T) (M : ModuleCat.{0} R),
        a.evalCompat b M) ∧
      ∀ M : ModuleCat.{0} R,
        dualStalkStatement F M ∧
        ∀ p : ClosedPair F, closedDualComparison p M ∧ compactDuality p M

end Compact

/-- §5.4 Remark 5.4.1 is restricted to fields. -/
def fieldDuality : Prop :=
  ∀ (K : Type) [Field K] (C : Cochains K) (P : Model C) (M : ModuleCat.{0} K) (d : ℤ),
    Function.Bijective (projectDerivedDual P M d)

/-- Tensor the representative, including its equivalence relation. No flatness or
commutation of arbitrary cohomology with tensor product is required. -/
def relativeScalars (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ {C D : Cochains R} (u : C ⟶ D) (P : ArrowResolution u) (d : ℤ)
    (M : ModuleCat.{0} R) (a b : P.fiberModel.source.X d →ₗ[R] M),
    let V := P.fiberModel.source
    let W := extendComplex S V
    (dualCycle V M d a → dualCycle W (extendTerm S M) d (a.baseChange S)) ∧
    (dualBoundary V M d (a-b) →
      dualBoundary W (extendTerm S M) d (a.baseChange S - b.baseChange S)) ∧
    ∀ (s : S) (x : V.X d), (a.baseChange S) (s ⊗ₜ[R] x) = s ⊗ₜ[R] a x

theorem relativeScalars_proof (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    relativeScalars R S := by
  intro C D u P d M a b
  let V := P.fiberModel.source
  refine ⟨?_, ?_, fun s x => LinearMap.baseChange_tmul a s x⟩
  · intro h x
    change a.baseChange S ((extendComplex S V).d (d-1) d x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | tmul s z =>
      rw [extendComplex_d_tmul, LinearMap.baseChange_tmul, h z, TensorProduct.tmul_zero]
  · rintro ⟨c,h⟩
    refine ⟨c.baseChange S, ?_⟩
    intro x
    change ((a.baseChange S - b.baseChange S) : S ⊗[R] V.X d →ₗ[S] S ⊗[R] M) x =
      c.baseChange S ((extendComplex S V).d d (d+1) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | tmul s z =>
      rw [extendComplex_d_tmul, LinearMap.sub_apply, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_sub]
      exact congrArg (fun m : M => s ⊗ₜ[R] m) (h z)

def resolutionStatements (R : Type) [CommRing R] : Prop :=
  ShiftKProjectiveStatement R ∧ ShiftQuasiIsoStatement R ∧ ShiftKHomStatement R ∧
  KProjectiveAllShiftsStatement R ∧ ModelExistsStatement R ∧ KProjectiveQuasiIsoStatement R ∧
  ModelComparisonStatement R ∧ DerivedCompositionStatement R ∧ DerivedFunctorialityStatement R ∧
  BoundedAboveProjectiveStatement R ∧ FreeFiltrationKProjectiveStatement.{0} R

/-- XP03's no-argument conjunction. SA05 supplies the functorial common-refinement
construction of the roof and the specific normalized virtual class. -/
def DerivedPairings : Prop :=
  fieldDuality ∧ ∀ (R : Type) [CommRing R],
    resolutionStatements R ∧ DerivedHomStatements R ∧
    (∀ (S : Type) [CommRing S] [Algebra R S],
      ExtensionOfScalarsStatement R S ∧ relativeScalars R S) ∧
    compactPairStatement R ∧ dualTriangleStatement R ∧ triangleNaturality R ∧ pairNaturality R

end ImplicitAtlas.Full.DR
end
