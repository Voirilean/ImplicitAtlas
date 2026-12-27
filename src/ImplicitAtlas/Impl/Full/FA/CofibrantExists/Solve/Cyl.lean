import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

/-!
Pardon (7.4.7): the mapping cylinder is functorial in commutative squares.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists.Solve

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.FA

variable {R : Type} [CommRing R]

section

variable {K L K' L' K'' L'' : SuperComplex R}

/-- The map of mapping cylinders induced by a commutative square. -/
def cylMap {g : K ⟶ L} {g' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ g' = g ≫ b) :
    mappingCylinder g ⟶ mappingCylinder g' where
  f i := ModuleCat.ofHom (LinearMap.prodMap (a.f (i + 1)).hom
    (LinearMap.prodMap (a.f i).hom (b.f i).hom))
  comm' := by
    rintro i _ rfl
    rw [mappingCylinder_d, mappingCylinder_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show cylD g' i ((a.f (i + 1)).hom x.1, (a.f i).hom x.2.1, (b.f i).hom x.2.2) =
      ((a.f (i + 1 + 1)).hom (cylD g i x).1, (a.f (i + 1)).hom (cylD g i x).2.1,
        (b.f (i + 1)).hom (cylD g i x).2.2)
    have key : (g'.f (i + 1)).hom ((a.f (i + 1)).hom x.1) =
        (b.f (i + 1)).hom ((g.f (i + 1)).hom x.1) := by
      have := congrArg (fun φ : K ⟶ L' => (φ.f (i + 1)).hom x.1) h
      simpa using this
    rw [cylD_apply, cylD_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show -(lmap (K'.d (i + 1) (i + 1 + 1)) ((a.f (i + 1)).hom x.1)) =
        (a.f (i + 1 + 1)).hom (-(lmap (K.d (i + 1) (i + 1 + 1)) x.1))
      rw [map_neg]
      exact congrArg Neg.neg (hom_comm a (i + 1) x.1)
    · show lmap (K'.d i (i + 1)) ((a.f i).hom x.2.1) - (a.f (i + 1)).hom x.1 =
        (a.f (i + 1)).hom (lmap (K.d i (i + 1)) x.2.1 - x.1)
      rw [map_sub]
      exact congrArg (fun z => z - (a.f (i + 1)).hom x.1) (hom_comm a i x.2.1)
    · show lmap (L'.d i (i + 1)) ((b.f i).hom x.2.2) +
          lmap (g'.f (i + 1)) ((a.f (i + 1)).hom x.1) =
        (b.f (i + 1)).hom (lmap (L.d i (i + 1)) x.2.2 + lmap (g.f (i + 1)) x.1)
      rw [map_add]
      exact congrArg₂ (· + ·) (hom_comm b i x.2.2) key

variable {g : K ⟶ L} {g' : K' ⟶ L'} {g'' : K'' ⟶ L''}

theorem cylIncl_cylMap (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ g' = g ≫ b) :
    cylIncl g ≫ cylMap a b h = a ≫ cylIncl g' := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  show ((a.f (i + 1)).hom 0, (a.f i).hom x, (b.f i).hom 0) = (0, (a.f i).hom x, 0)
  rw [map_zero, map_zero]

theorem cylMap_cylProj (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ g' = g ≫ b) :
    cylMap a b h ≫ cylProj g' = cylProj g ≫ b := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  show (b.f i).hom x.2.2 + (g'.f i).hom ((a.f i).hom x.2.1) =
    (b.f i).hom (x.2.2 + (g.f i).hom x.2.1)
  have key : (g'.f i).hom ((a.f i).hom x.2.1) = (b.f i).hom ((g.f i).hom x.2.1) := by
    have := congrArg (fun φ : K ⟶ L' => (φ.f i).hom x.2.1) h
    simpa using this
  rw [map_add, key]

theorem cylMap_id (h : 𝟙 K ≫ g = g ≫ 𝟙 L) : cylMap (𝟙 K) (𝟙 L) h = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rfl

theorem cylMap_comp (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ g' = g ≫ b) (a' : K' ⟶ K'')
    (b' : L' ⟶ L'') (h' : a' ≫ g'' = g' ≫ b') (h'' : (a ≫ a') ≫ g'' = g ≫ (b ≫ b')) :
    cylMap a b h ≫ cylMap a' b' h' = cylMap (a ≫ a') (b ≫ b') h'' := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rfl

theorem cylMap_congr {a a' : K ⟶ K'} {b b' : L ⟶ L'} (ha : a = a') (hb : b = b')
    (h : a ≫ g' = g ≫ b) (h' : a' ≫ g' = g ≫ b') : cylMap a b h = cylMap a' b' h' := by
  subst ha hb
  rfl

theorem isIso_cylMap (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ g' = g ≫ b) [IsIso a] [IsIso b] :
    IsIso (cylMap a b h) := by
  have h' : inv a ≫ g = g' ≫ inv b := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨cylMap (inv a) (inv b) h', ?_, ?_⟩
  · rw [cylMap_comp a b h (inv a) (inv b) h' (by rw [IsIso.hom_inv_id, IsIso.hom_inv_id,
        Category.id_comp, Category.comp_id])]
    exact (cylMap_congr (IsIso.hom_inv_id a) (IsIso.hom_inv_id b) _
      (by rw [Category.id_comp, Category.comp_id])).trans (cylMap_id _)
  · rw [cylMap_comp (inv a) (inv b) h' a b h (by rw [IsIso.inv_hom_id, IsIso.inv_hom_id,
        Category.id_comp, Category.comp_id])]
    exact (cylMap_congr (IsIso.inv_hom_id a) (IsIso.inv_hom_id b) _
      (by rw [Category.id_comp, Category.comp_id])).trans (cylMap_id _)

end

end ImplicitAtlas.Full.FA.CofibrantExists.Solve
end
