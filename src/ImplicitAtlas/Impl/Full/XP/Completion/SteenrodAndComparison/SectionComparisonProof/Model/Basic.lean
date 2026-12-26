import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.Kappa
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Sections

/-!
# The section model comparison

Pardon, arXiv:1309.2370v6, §5.4.2 and Proposition 5.3.4, coefficient part.  The canonical frames
give a global generator of the orientation coefficients of the zero set (`Frame.proved`); it
trivializes the local Steenrod model of the section atlas.

* `kappaIso` (file `Flat`) is the degreewise isomorphism with the constant-coefficient model, and
  `kappa_push` (file `Kappa`) is its naturality along the boundary.
* `kappaRel` is a map of the relative groups compatible with the absolute to relative maps.
* `sectionModel` packages them as a `SectionModelComparison`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Bundle

open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem factor_of_ker {V W U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup U] [Module ℚ U] (i : V →ₗ[ℚ] W) (g : V →ₗ[ℚ] U)
    (h : LinearMap.ker i ≤ LinearMap.ker g) : ∃ G : W →ₗ[ℚ] U, G ∘ₗ i = g := by
  obtain ⟨G, hG⟩ := LinearMap.exists_extend
    ((Submodule.liftQ (LinearMap.ker i) g h) ∘ₗ i.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, LinearMap.ext fun v => ?_⟩
  have h1 : i.quotKerEquivRange.symm ⟨i v, v, rfl⟩ = Submodule.Quotient.mk v := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  have h2 := LinearMap.congr_fun hG ⟨i v, v, rfl⟩
  change G (i v) = Submodule.liftQ (LinearMap.ker i) g h
    (i.quotKerEquivRange.symm ⟨i v, v, rfl⟩) at h2
  rw [h1] at h2
  exact h2

section Pair
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : ImplicitAtlas.Full.HA.CompactModule ℚ X}
  (p : ImplicitAtlas.Full.DR.ClosedPair F) [CompactSpace ↥p.Y]
  (S : DualSetup F (ModuleCat.of ℚ ℚ))
  (a : F.obj (ImplicitAtlas.Full.VA.fullSupport X))
  (T : PairSetup p S) (hgen : IsGenerator a)

theorem exists_kappaRel (k : ℤ) :
    ∃ G : relativeSteenrodH ℚ (T.lift.pushforward ℚ) k ⟶
        relativeSteenrodH ℚ (steenrodPush ℚ p.incl) k,
      (kappaIso S a hgen k).hom ≫ steenrodToRelative ℚ (steenrodPush ℚ p.incl) k =
        steenrodToRelative ℚ (T.lift.pushforward ℚ) k ≫ G := by
  obtain ⟨z1, ex1⟩ := steenrod_exact_absolute ℚ (T.lift.pushforward ℚ) k
  obtain ⟨z2, -⟩ := steenrod_exact_absolute ℚ (steenrodPush ℚ p.incl) k
  have h : LinearMap.ker (steenrodToRelative ℚ (T.lift.pushforward ℚ) k).hom ≤
      LinearMap.ker ((kappaIso S a hgen k).hom ≫
        steenrodToRelative ℚ (steenrodPush ℚ p.incl) k).hom := by
    intro x hx
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex1 x hx
    have e : HomologicalComplex.homologyMap (T.lift.pushforward ℚ) (-k) ≫
        (kappaIso S a hgen k).hom ≫ steenrodToRelative ℚ (steenrodPush ℚ p.incl) k = 0 := by
      rw [← Category.assoc, kappa_push p S a T hgen, Category.assoc, z2, Limits.comp_zero]
    have e' := ConcreteCategory.congr_hom e y
    change ((kappaIso S a hgen k).hom ≫ steenrodToRelative ℚ (steenrodPush ℚ p.incl) k)
      (HomologicalComplex.homologyMap (T.lift.pushforward ℚ) (-k) y) = 0 at e'
    rw [show HomologicalComplex.homologyMap (T.lift.pushforward ℚ) (-k) y = x from hy] at e'
    exact e'
  obtain ⟨G, hG⟩ := factor_of_ker _ _ h
  refine ⟨ModuleCat.ofHom G, ?_⟩
  apply ModuleCat.hom_ext
  exact hG.symm

/-- A map of relative groups compatible with the comparison. -/
def kappaRel (k : ℤ) :
    relativeSteenrodH ℚ (T.lift.pushforward ℚ) k ⟶
      relativeSteenrodH ℚ (steenrodPush ℚ p.incl) k :=
  Classical.choose (exists_kappaRel p S a T hgen k)

theorem kappaRel_toRelative (k : ℤ) :
    (kappaIso S a hgen k).hom ≫ steenrodToRelative ℚ (steenrodPush ℚ p.incl) k =
      steenrodToRelative ℚ (T.lift.pushforward ℚ) k ≫ kappaRel p S a T hgen k :=
  Classical.choose_spec (exists_kappaRel p S a T hgen k)

end Pair

/-! ## The section atlas -/

section Section
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] [Fintype ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (A : SectionDataAtlas s ι) [CompactSpace ↥A.toGA.boundary]
  (h : GA.UnitsAt A.toGA.lab ℚ) (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ)

/-- A section of the orientation coefficients whose value generates every fibre of the orientation
system is a generator. -/
theorem isGenerator_of_valueAt
    (a : (ImplicitAtlas.Full.VA.orientationSections O (∅ : Set ↥(VFC.zeros s))).obj
      (ImplicitAtlas.Full.VA.fullSupport ↥(VFC.zeros s)))
    (ha : ∀ x : ↥(VFC.zeros s), Function.Bijective (fun c : ℚ => c •
      (ImplicitAtlas.Full.VA.valueAt O ∅ (ImplicitAtlas.Full.VA.fullSupport ↥(VFC.zeros s)) x
        (Set.mem_univ x)).hom a)) :
    IsGenerator (F := ImplicitAtlas.Full.VA.orientationSections O
      (∅ : Set ↥(VFC.zeros s))) a := by
  intro x
  have hb := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.vanishingIncl_empty_bijective
    O ({x} : Set ↥(VFC.zeros s))
  refine (Function.Bijective.of_comp_iff' hb _).mp ?_
  refine (congrArg Function.Bijective (funext fun c => ?_)).mp (ha x)
  change c • _ = _
  exact (map_smul (ImplicitAtlas.Full.HA.aroundStalkMap
    (ImplicitAtlas.Full.VA.vanishingIncl O ∅) {x}).hom c _).symm

/-- **The section model comparison** built from a global generator of the orientation
coefficients. -/
def sectionModel (I : VirtualInput A.toGA ℚ h O) (W : VirtualResolution I)
    (a : (ImplicitAtlas.Full.VA.orientationSections O (∅ : Set ↥(VFC.zeros s))).obj
      (ImplicitAtlas.Full.VA.fullSupport ↥(VFC.zeros s)))
    (hgen : IsGenerator (F := ImplicitAtlas.Full.VA.orientationSections O
      (∅ : Set ↥(VFC.zeros s))) a) :
    SectionModelComparison s A h O I W :=
  haveI : CompactSpace ↥I.pair.Y := inferInstanceAs (CompactSpace ↥A.toGA.boundary)
  { κ := fun k => (kappaIso W.S a hgen k).hom
    κrel := fun k => kappaRel I.pair W.S a W.T hgen k
    iso := fun k => Iso.isIso_hom _
    toRelative := fun k => kappaRel_toRelative I.pair W.S a W.T hgen k }

end Section

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
    ∀ d : ℕ, d + r = n →
        ∀ (l : HA.RelativeShuffleLeibniz ℚ) (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
          (θ : FibreComparison ℚ s O') (e : GA.OrientationIdentification A.toGA ℚ O'),
          IsStalkComparison ℚ s O' θ → IsCanonicalSectionFrame ℚ s A l O' θ e →
            GA.CompatibleIdentification A.toGA ℚ O' e →
            ∀ (h' : GA.UnitsAt A.toGA.lab ℚ) (I' : VirtualInput A.toGA ℚ h' O') (hI : I'.e = e)
              (W : VirtualResolution I'),
              Nonempty (SectionModelComparison s A h' O' I' W) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor _ _ d _ l O' θ e hθ _ _ h' I' _ W
  obtain ⟨a, ha⟩ := Frame.proved B n r E oB oE s hor O' θ hθ
  exact ⟨sectionModel s A h' O' I' W a (isGenerator_of_valueAt s O' a fun x => (ha x).1)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
end
