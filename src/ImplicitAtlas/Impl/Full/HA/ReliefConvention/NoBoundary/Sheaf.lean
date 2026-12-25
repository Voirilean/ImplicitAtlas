import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison

/-! Pardon A.6.6: `i_! G ≅ j_! j^* i_* G` and its transport to `α(f_! i^* -)`. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary

variable {R : Type} [CommRing R]

variable {M : Type} [TopologicalSpace M]

/-! ## The sheaf `j_! j^* j_* G` for an open embedding `j` -/

section Sheaf

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem res_bij (G : OpenModule R Z) {A B : Opens Z} (h : B ≤ A) (h' : A ≤ B) :
    Function.Bijective (G.res A B h) := by
  have e1 : ∀ s, G.res B A h' (G.res A B h s) = s := fun s => by
    have t : G.res B A h' (G.res A B h s) = G.res A A le_rfl s :=
      ConcreteCategory.congr_hom (G.res_comp A B A h h') s
    exact t.trans (ConcreteCategory.congr_hom (G.res_id A) s)
  have e2 : ∀ s, G.res A B h (G.res B A h' s) = s := fun s => by
    have t : G.res A B h (G.res B A h' s) = G.res B B le_rfl s :=
      ConcreteCategory.congr_hom (G.res_comp B A B h' h) s
    exact t.trans (ConcreteCategory.congr_hom (G.res_id B) s)
  exact ⟨Function.LeftInverse.injective e1, Function.RightInverse.surjective e2⟩

variable (i : C(Z, Y)) (hi : Topology.IsOpenEmbedding i) (G : OpenModule R Z)
  (hG : OpenSheafCondition G) (U : Opens Y) (hU : (U : Set Y) = Set.range i)

/-- Restriction of a section of `i_* G` to the open subspace `U`. -/
def sec (V : Opens Y) : (directOpen i G).obj V ⟶
    (restrictOpen (directOpen i G) U).obj (Opens.comap (openInclusion U) V) :=
  restrictOpenSection (directOpen i G) U (Opens.comap (openInclusion U) V) V
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx)

include hG hU in
theorem sec_bij (V : Opens Y) : Function.Bijective (sec i G U V) := by
  have hj : Topology.IsOpenEmbedding (openInclusion U) := U.2.isOpenEmbedding_subtypeVal
  let W : Opens U := Opens.comap (openInclusion U) V
  let V' : Opens Y := ⟨openInclusion U '' W.1, hj.isOpenMap W.1 W.2⟩
  have hle : V' ≤ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have h' : Opens.comap i V ≤ Opens.comap i V' := by
    intro z hz
    have hz' : i z ∈ U := by
      change i z ∈ (U : Set Y)
      rw [hU]
      exact ⟨z, rfl⟩
    exact ⟨⟨i z, hz'⟩, hz, rfl⟩
  have h1 : sec i G U V = (directOpen i G).res V V' hle ≫
      restrictOpenSection (directOpen i G) U W V' subset_rfl :=
    (restrictOpenSection_representative (directOpen i G) U W hle subset_rfl).symm
  rw [h1]
  change Function.Bijective (fun x => restrictOpenSection (directOpen i G) U W V' subset_rfl
    ((directOpen i G).res V V' hle x))
  have b1 : Function.Bijective (restrictOpenSection (directOpen i G) U W V' subset_rfl) :=
    ImplicitAtlas.Full.HA.Impl.OpenEmbeddingSections.inverseOpenSection_bijective hj
      (openSheafCondition_directOpen i hG) W
  have b2 : Function.Bijective ((directOpen i G).res V V' hle) :=
    res_bij G (A := Opens.comap i V) (B := Opens.comap i V') (fun z hz => hle hz) h'
  exact b1.comp b2

theorem sec_res {V V' : Opens Y} (h : V' ≤ V) (s : (directOpen i G).obj V) :
    (restrictOpen (directOpen i G) U).res (Opens.comap (openInclusion U) V)
        (Opens.comap (openInclusion U) V') (fun _ hx => h hx) (sec i G U V s) =
      sec i G U V' ((directOpen i G).res V V' h s) := by
  have a := ConcreteCategory.congr_hom (restrictOpenSection_res (directOpen i G) U
    (W := Opens.comap (openInclusion U) V) (W' := Opens.comap (openInclusion U) V')
    (fun _ hx => h hx) V (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx)) s
  have b := ConcreteCategory.congr_hom (restrictOpenSection_representative (directOpen i G) U
    (Opens.comap (openInclusion U) V') h (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx)) s
  exact a.trans b.symm

include hG hU in
theorem zero_iff (V : Opens Y) (s : (directOpen i G).obj V) :
    zeroNearOutside (openInclusion U) (restrictOpen (directOpen i G) U) V (sec i G U V s) ↔
      zeroNearOutside i G V s := by
  have hr : Set.range (openInclusion U) = Set.range i := by
    rw [← hU]
    exact Subtype.range_coe
  unfold zeroNearOutside
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  rw [hr]
  refine forall_congr' fun _ => exists_congr fun V' => exists_congr fun _ => exists_congr fun h => ?_
  change (restrictOpen (directOpen i G) U).res (Opens.comap (openInclusion U) V)
      (Opens.comap (openInclusion U) V') (fun _ hx => h hx) (sec i G U V s) = 0 ↔
    (directOpen i G).res V V' h s = 0
  rw [sec_res]
  constructor
  · intro e
    exact (sec_bij i G hG U hU V').injective (e.trans (map_zero _).symm)
  · intro e
    rw [e, map_zero]

/-- `i_! G ≅ j_! j^* i_* G` when `U` is the image of the open embedding `i`. -/
def extIso (hj : Topology.IsOpenEmbedding (openInclusion U)) :
    (extensionByZero i hi G).diagram ≅
      (extensionByZero (openInclusion U) hj (restrictOpen (directOpen i G) U)).diagram :=
  NatIso.ofComponents (fun V => (LinearEquiv.ofBijective
      (LinearMap.codRestrict
        (extensionSubmodule (openInclusion U) (restrictOpen (directOpen i G) U) V.unop)
        ((sec i G U V.unop).hom.comp (extensionSubmodule i G V.unop).subtype)
        (fun s => (zero_iff i G hG U hU V.unop s.1).mpr s.2))
      ⟨fun a b h => Subtype.ext
          ((sec_bij i G hG U hU V.unop).injective (congrArg Subtype.val h)),
        fun t => by
          obtain ⟨s, hs⟩ := (sec_bij i G hG U hU V.unop).surjective t.1
          refine ⟨⟨s, (zero_iff i G hG U hU V.unop s).mp ?_⟩, Subtype.ext hs⟩
          rw [hs]
          exact t.2⟩).toModuleIso)
    (fun {V V'} f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      exact (sec_res i G U (leOfHom f.unop) s.1).symm)

end Sheaf

/-- Transport of an isomorphism of sheaves on `M` to `α(f_! i^* -)` on `X⁺`. -/
def transportIso (X : Set M) {A B : OpenModule R M} (e : A.diagram ≅ B.diagram) :
    (alphaToCompact (extensionByZero (onePointInclusion ↥X)
      (onePointInclusion_isOpenEmbedding ↥X) (inverseOpen (subsetInclusion X) A))).diagram ≅
    (alphaToCompact (extensionByZero (onePointInclusion ↥X)
      (onePointInclusion_isOpenEmbedding ↥X) (inverseOpen (subsetInclusion X) B))).diagram where
  hom := alphaToCompactMap (extensionByZeroMap (onePointInclusion ↥X)
    (onePointInclusion_isOpenEmbedding ↥X) (inverseOpenMap (subsetInclusion X) e.hom))
  inv := alphaToCompactMap (extensionByZeroMap (onePointInclusion ↥X)
    (onePointInclusion_isOpenEmbedding ↥X) (inverseOpenMap (subsetInclusion X) e.inv))
  hom_inv_id := by
    rw [← alphaToCompactMap_comp, ← extensionByZeroMap_comp, ← inverseOpenMap_comp,
      e.hom_inv_id, inverseOpenMap_id, extensionByZeroMap_id, alphaToCompactMap_id]
  inv_hom_id := by
    rw [← alphaToCompactMap_comp, ← extensionByZeroMap_comp, ← inverseOpenMap_comp,
      e.inv_hom_id, inverseOpenMap_id, extensionByZeroMap_id, alphaToCompactMap_id]

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary
