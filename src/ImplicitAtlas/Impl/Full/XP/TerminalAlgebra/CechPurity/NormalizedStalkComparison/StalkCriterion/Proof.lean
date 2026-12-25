import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConeInvariance.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Proof

/-!
# The stalk criterion for objectwise quasi-isomorphisms

Pardon, Corollary A.4.19: a morphism of homotopy `K`-sheaves which vanish in low degrees is an
objectwise quasi-isomorphism if and only if it is a quasi-isomorphism on every stalk.

The nontrivial direction restricts to a compact set `K`, where the canonical map to Čech
cohomology is bijective (Proposition A.4.14) and the map induced on Čech cohomology is bijective
(stalkwise invariance, A.4.17).
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech

namespace ImplicitAtlas.Full.HA.CompactCech.StalkCriterionAux

section Augment

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F G : KComplex R X} (u : KArrow F G) {n : ℕ} (C : CompactCover X n)

/-- Column `0` of the square relating the augmentations and the coefficient map, at an internal
degree identified by `e : q = i`. -/
theorem zero_col (q i : ℤ) (e : q = i) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q)
    (T : {T : Finset (Fin n) // T.card = 0 + 1}) :
    (u.app (C.overlap T.val)).f i
        ((cast (congrArg (CechColumn C F 0) e)
          (show CechColumn C F 0 q from fun S =>
            (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S.val) (Set.subset_univ _)).f q x)) T) =
      (cast (congrArg (CechColumn C G 0) e)
        (show CechColumn C G 0 q from fun S =>
          (G.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S.val) (Set.subset_univ _)).f q
            ((u.app ⟨Set.univ, isCompact_univ⟩).f q x))) T := by
  subst e
  simp only [cast_eq]
  exact (CoeffMapAux.app_res u _ _ _ _ _).symm

/-- The augmentations are natural in the coefficient complex. -/
theorem augmentation_coeff :
    cechAugmentation C F ≫ cechCoeffMap C u =
      u.app ⟨Set.univ, isCompact_univ⟩ ≫ cechAugmentation C G := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show (cechCoeffMap C u).f q ((cechAugmentation C F).f q x) =
    (cechAugmentation C G).f q ((u.app ⟨Set.univ, isCompact_univ⟩).f q x)
  funext p
  cases p with
  | zero =>
    funext T
    rw [cechCoeffMap_apply, cechAugmentation_zero C F q x,
      cechAugmentation_zero C G q ((u.app ⟨Set.univ, isCompact_univ⟩).f q x)]
    exact zero_col u C q (q - ((0 : ℕ) : ℤ)) (by omega) x T
  | succ p =>
    funext T
    rw [cechCoeffMap_apply, cechAugmentation_succ C F q x p,
      cechAugmentation_succ C G q ((u.app ⟨Set.univ, isCompact_univ⟩).f q x) p]
    exact map_zero _

/-- The canonical map to Čech cohomology is natural in the coefficient complex. -/
theorem augment_coeff (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    coefficient u q (augment F q x) =
      augment G q (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q x) := by
  rw [cechAugmentH_cover F (trivialCover X) q x,
    cechAugmentH_cover G (trivialCover X) q, cechHMap_in]
  refine congrArg (fun z => (refinementRelations G q).mkQ (coverIn G q (trivialCover X) z)) ?_
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, augmentation_coeff,
    HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]

end Augment

section Restrict

variable {R X : Type} [CommRing R] [TopologicalSpace X] {F G : KComplex R X}

/-- Restriction of a morphism of `K`-presheaves to a subspace. -/
def restrictArrow (u : KArrow F G) (S : Set X) : KArrow (restrictK F S) (restrictK G S) where
  app L := u.app (ambientK S L)
  naturality _ _ h := u.naturality _ _ (Set.image_mono h)

theorem restrict_lower {F : KComplex R X} (hF : lowerVanishing F) (S : Set X) :
    lowerVanishing (restrictK F S) := by
  obtain ⟨N, hN⟩ := hF
  exact ⟨N, fun L i hi => hN (ambientK S L) i hi⟩

theorem restrict_stalk (u : KArrow F G) (hu : stalkQuasiIso u) (S : Set X) :
    stalkQuasiIso (restrictArrow u S) := by
  intro x q
  have e : ambientK S ⟨{x}, isCompact_singleton⟩ =
      (⟨{x.1}, isCompact_singleton⟩ : KSet X) :=
    Subtype.ext Set.image_singleton
  show Function.Bijective (HomologicalComplex.homologyMap
    (u.app (ambientK S ⟨{x}, isCompact_singleton⟩)) q)
  rw [e]
  exact hu x.1 q

end Restrict

/-- Pardon, Corollary A.4.19. -/
theorem criterion :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      QuasiIsoOnStalksStatement R X := by
  intro R _ X _ _ _ F G hF hG hlF hlG u
  constructor
  · intro h x q
    exact h ⟨{x}, isCompact_singleton⟩ q
  · intro hu K q
    haveI : CompactSpace K.1 := isCompact_iff_compactSpace.mp K.2
    have hF' : homK (restrictK F K.1) :=
      ((ImplicitAtlas.Full.XP.descent_proved (R := R) (X := X)).2.2.2.2.2.1 F K.1).1 hF
    have hG' : homK (restrictK G K.1) :=
      ((ImplicitAtlas.Full.XP.descent_proved (R := R) (X := X)).2.2.2.2.2.1 G K.1).1 hG
    have haF := (ImplicitAtlas.Full.XP.cech_norm_self R K.1).1 (restrictK F K.1) hF'.1 hF'.2.1 q
    have haG := (ImplicitAtlas.Full.XP.cech_norm_self R K.1).1 (restrictK G K.1) hG'.1 hG'.2.1 q
    have hc := ImplicitAtlas.Full.XP.cech_norm_stalkwise R K.1
      (restrictK F K.1) (restrictK G K.1) hF'.1 hG'.1
      hF'.2.2 hG'.2.2 (restrict_lower hlF K.1) (restrict_lower hlG K.1)
      (restrictArrow u K.1) (restrict_stalk u hu K.1) q
    have hcomp : Function.Bijective
        ((augment (restrictK G K.1) q) ∘
          (HomologicalComplex.homologyMap
            ((restrictArrow u K.1).app ⟨Set.univ, isCompact_univ⟩) q)) := by
      have e : (augment (restrictK G K.1) q) ∘
          (HomologicalComplex.homologyMap
            ((restrictArrow u K.1).app ⟨Set.univ, isCompact_univ⟩) q) =
          (coefficient (restrictArrow u K.1) q) ∘ (augment (restrictK F K.1) q) :=
        funext fun x => (augment_coeff (restrictArrow u K.1) q x).symm
      rw [e]
      exact hc.comp haF
    have key := (Function.Bijective.of_comp_iff' haG _).mp hcomp
    have eK : ambientK K.1 ⟨Set.univ, isCompact_univ⟩ = K :=
      Subtype.ext (show Subtype.val '' (Set.univ : Set K.1) = K.1 by
        rw [Set.image_univ, Subtype.range_coe])
    change Function.Bijective (HomologicalComplex.homologyMap
      (u.app (ambientK K.1 ⟨Set.univ, isCompact_univ⟩)) q) at key
    rw [eK] at key
    exact key

end ImplicitAtlas.Full.HA.CompactCech.StalkCriterionAux

namespace ImplicitAtlas.Full.XP

/-- Pardon, Corollary A.4.19. -/
theorem cech_norm_stalk_criterion :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      ImplicitAtlas.Full.HA.CompactCech.QuasiIsoOnStalksStatement R X :=
  ImplicitAtlas.Full.HA.CompactCech.StalkCriterionAux.criterion

end ImplicitAtlas.Full.XP
