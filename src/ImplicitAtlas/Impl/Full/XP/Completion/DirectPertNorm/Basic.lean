import ImplicitAtlas.Specs.Full.XP.PerturbationSteps
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.Basic
import ImplicitAtlas.Impl.Full.SA.PullOrientationComp
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.BoundaryKept

/-!
# The normalised section model comparison

Pardon, arXiv:1309.2370v6, §5.4.2.  `Frame.proved` gives a global generator `a` of the orientation
coefficients of the zero set, compatible with the two given orientations; `Model.sectionModel`
trivializes the local Steenrod model by `a`.  Here the four normalisation items are read off:
the germs of `a` are oriented generators, the flat refinements are cofinal (so restriction to them
is a monomorphism on homology), the levelwise trivialization is given on generators by evaluation
on the germ of `a`, and `κ` is compatible with it.
-/

noncomputable section

open CategoryTheory TopologicalSpace Bundle

open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.DirectPertNorm

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.XP
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof

section Constant

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : ImplicitAtlas.Full.HA.CompactModule ℚ X}
  (S : DualSetup F (ModuleCat.of ℚ ℚ))
  (a : F.obj (ImplicitAtlas.Full.VA.fullSupport X))

/-- Evaluation on the germ of a generator of a generator of the flat local system. -/
theorem push_triv (T : Model.FlatRefines S a) (p : ℕ) (σ : nerveFaces T.val.val p)
    (m : ↥((S.B.transport T.val).fiber (transportMin σ))) (x : X)
    (hx : x ∈ closure (transportMin σ).val) :
    LocalModels.constantLevel ℚ (Model.constRef T.val.val) p
        (transportPush ℚ (Model.trivMap S a T) p
          (DirectSum.lof ℚ (nerveFaces T.val.val p)
            (fun U => ↥((S.B.transport T.val).fiber (transportMin U))) σ m)) =
      modelCoordinate S (fun y => Model.germAt a y) T.val (transportMin σ) x hx m •
        Finsupp.single σ 1 := by
  letI := nerveOrder T.val.val
  have hinj : Set.InjOn (NerveArrow.identity T.val.val).vertex (σ.val : Set ↥T.val.val.parts) :=
    Set.injOn_id _
  have hk := transportPush_kept ℚ (Model.trivMap S a T) p 1 σ m hinj
  rw [one_smul, one_mul] at hk
  have himg : (NerveArrow.identity T.val.val).imageFace σ hinj = σ :=
    Subtype.ext Finset.image_id
  have hc : transportPushCoefficient ℚ (Model.trivMap S a T) σ hinj m =
      Model.valueCoeff S a T.val (transportMin σ) m := by
    unfold transportPushCoefficient
    rw [LinearMap.comp_apply]
    exact LocalModels.constantEdge ℚ (Model.constRef T.val.val) _ _ _ _
  have hsign : pullSign (NerveArrow.identity T.val.val).vertex σ.val = 1 :=
    pullSign_identity _
  rw [hk, hc, hsign, Int.cast_one, one_smul]
  erw [LocalModels.constantLevel_lof ℚ (Model.constRef T.val.val) p _
    (Model.valueCoeff S a T.val (transportMin σ) m)]
  rw [himg, Model.valueCoeff_eq T.property (transportMin σ) x hx, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  rfl

theorem levelHom_constant (hgen : Model.IsGenerator a) :
    IsConstantModelMap S (fun y => Model.germAt a y) (Model.levelHom S a hgen) := by
  intro T p σ m x hx
  cases p with
  | zero =>
      change LocalModels.constantLevel ℚ (Model.constRef T.val.val) 0
          ((transportChainMap ℚ (Model.trivMap S a ⟨T.val, T.property⟩)).f 0
            (DirectSum.lof ℚ (nerveFaces T.val.val 0)
              (fun U => ↥((S.B.transport T.val).fiber (transportMin U))) σ m)) = _
      rw [transportChainMap_f_zero]
      exact push_triv S a ⟨T.val, T.property⟩ 0 σ m x hx
  | succ q =>
      change LocalModels.constantLevel ℚ (Model.constRef T.val.val) (q + 1)
          ((transportChainMap ℚ (Model.trivMap S a ⟨T.val, T.property⟩)).f (Int.negSucc q)
            (DirectSum.lof ℚ (nerveFaces T.val.val (q + 1))
              (fun U => ↥((S.B.transport T.val).fiber (transportMin U))) σ m)) = _
      rw [transportChainMap_f ℚ]
      exact push_triv S a ⟨T.val, T.property⟩ (q + 1) σ m x hx

end Constant

theorem proved : ImplicitAtlas.Full.XP.NormalisedComparisonExists := by
  intro B _ _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s _ d _ m A _ _ l O θ e hθ _ _ _ h I _ W
  obtain ⟨a, ha⟩ := SectionComparisonProof.Frame.proved B n r E oB oE s hor O θ hθ
  have hgen := Model.isGenerator_of_valueAt s O a fun x => (ha x).1
  refine ⟨Model.sectionModel s A h O I W a hgen, fun x => Model.germAt a x, ?_, ?_,
    Model.levelHom W.S a hgen, levelHom_constant W.S a hgen, ?_⟩
  · intro x
    have key : (VA.valueAt O ∅ ⟨{x}, isCompact_singleton⟩ x (Set.mem_singleton x)).hom
          (Model.germAt a x) =
        (VA.valueAt O ∅ (VA.fullSupport _) x (Set.mem_univ x)).hom a :=
      congrArg (HA.aroundStalkMap (VA.vanishingIncl O ∅) {x}).hom
        (ConcreteCategory.congr_hom
          ((VA.orientationSections O ∅).res_comp (VA.fullSupport _) (DR.pointK x) (DR.pointK x)
            (Set.subset_univ _) le_rfl) a)
    obtain ⟨ε, h1, h2⟩ := (ha x).2
    refine ⟨ε, θ x ((VA.valueAt O ∅ ⟨{x}, isCompact_singleton⟩ x (Set.mem_singleton x)).hom
      (Model.germAt a x)) ε, h1, ?_, rfl⟩
    rw [key]
    exact h2
  · intro k
    exact @IsIso.mono_of_iso _ _ _ _ _ (Model.constToFlat_isIso W.S a (-k))
  · intro k
    exact Model.kappaIso_hom_comp W.S a hgen k

end ImplicitAtlas.Impl.Full.XP.Completion.DirectPertNorm

end
