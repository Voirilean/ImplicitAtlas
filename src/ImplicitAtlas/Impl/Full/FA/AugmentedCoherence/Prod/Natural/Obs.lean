import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.ObsSquare
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)

theorem leftSeeds (u : D.X.Strata X) (v : D.X.Strata Y) :
    Preserves R (A.atlas X u).atlas.lab (A.atlas T (prodStratum D.X d u v)).atlas.lab
      (data.seedAt X u) (data.seedAt T (prodStratum D.X d u v))
      (prodIdx A.index d u v ∘ Sum.inl) := by
  have h := data.ident.prod_isRestrictionOfProd d u v
  refine ⟨h.1.comp Sum.inl_injective,h.2.1,?_⟩
  intro c
  exact (data.seedAt_heq T (prodStratum D.X d u v) (prodIdx A.index d u v (.inl c))).trans
    ((base_cast data (c.1.1.triple_ofLeft d).symm c.2).2.trans (data.seedAt_heq X u c).symm)

theorem rightSeeds (u : D.X.Strata X) (v : D.X.Strata Y) :
    Preserves R (A.atlas Y v).atlas.lab (A.atlas T (prodStratum D.X d u v)).atlas.lab
      (data.seedAt Y v) (data.seedAt T (prodStratum D.X d u v))
      (prodIdx A.index d u v ∘ Sum.inr) := by
  have h := data.ident.prod_isRestrictionOfProd d u v
  refine ⟨h.1.comp Sum.inr_injective,h.2.2.1,?_⟩
  intro c
  exact (data.seedAt_heq T (prodStratum D.X d u v) (prodIdx A.index d u v (.inr c))).trans
    ((base_cast data (c.1.1.triple_ofRight d).symm c.2).2.trans (data.seedAt_heq Y v c).symm)

theorem restrSeeds (W : FlowTriple P) {u v : D.X.Strata W} (h : u ≤ v) :
    Preserves R (A.atlas W v).atlas.lab (A.atlas W u).atlas.lab
      (data.seedAt W v) (data.seedAt W u) (restrIdx A.index h) :=
  ⟨restrIdx_injective W h,restr_label data W h,restr_seed data W h⟩

omit [∀ t, Finite (A.index t)] in
theorem idx_square {u v : D.X.Strata X} {u' v' : D.X.Strata Y} (h : u ≤ v) (h' : u' ≤ v')
    (c : cornerIndex D A.index X v ⊕ cornerIndex D A.index Y v') :
    prodIdx A.index d u u' (Sum.map (restrIdx A.index h) (restrIdx A.index h') c) =
      restrIdx A.index (prodStratum_mono D.X d h h') (prodIdx A.index d v v' c) := by
  cases c <;> rfl

open ActObs

theorem prodQ_cross (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    RepresentsCross R (A.atlas X u).atlas.lab (A.atlas Y v).atlas.lab
      (pin.atlas (le_refl u) (le_refl v)).lab (prodQ pin u v) := by
  refine representsCross R (chiL pin u v) (chiR pin u v) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro c x
    exact heq_indexLabel_iso (show labelAt (A.atlas X u).atlas.lab c.val =
      labelAt ((pin.atlas (le_refl u) (le_refl v)).lab.restrict (Set.range Sum.inl))
        ((univInlEquiv _ _) c).val from by rw [prod_lab]; rfl) x
  · intro c x
    exact heq_indexLabel_iso (show labelAt (A.atlas Y v).atlas.lab c.val =
      labelAt (pin.atlas (le_refl u) (le_refl v)).lab
        ((univInrEquiv _ _) c).val from by rw [prod_lab]; rfl) x

/-- Naturality of the obstruction product, Pardon Definition 7.3.3. -/
theorem obstruction (pin : ProductInput data d) : ObsProdCoherent data pin := by
  refine ⟨fun {u v u' v'} h h' => ?_⟩
  rw [obsProdApp_eq, obsProdApp_eq, Category.assoc]
  exact blockSquare R _ _ _ _ (leftSeeds data d u u') (rightSeeds data d u u')
    (restrSeeds data T (prodStratum_mono D.X d h h'))
    (data.ident.prod_isRestrictionOfProd d u u').1 (idx_square (A := A) d h h')
    (isAdded_restr data X h) (isAdded_restr data Y h') (prodQ_cross data d pin u u')
    (isAdded_prodW pin u u') (prodQ_cross data d pin v v') (isAdded_prodW pin v v')
    (isAdded_restr data T (prodStratum_mono D.X d h h'))
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
