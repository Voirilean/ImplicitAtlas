import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.ProductFlags
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.VertexSquare
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
variable (pin : ProductInput data d) {a b c e : D.X.Strata X} {a' b' c' e' : D.X.Strata Y}
  (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b)
  (h' : a' ≤ b') (i' : c' ≤ e') (l' : a' ≤ c') (r' : e' ≤ b')
    {p q : ℕ} (σ : HA.BarFlag (Finset (cornerIndex D A.index X b)) p)
    (τ : HA.BarFlag (Finset (cornerIndex D A.index Y b')) q)

theorem route_comm (π : HA.LatticePath p q) :
    routeT data d pin i i' (enlFlag (restrMap data X (l.trans i) r) σ)
      (enlFlag (restrMap data Y (l'.trans i') r') τ) π =
    enlFlag (restrMap data T (prodStratum_mono D.X d (l.trans i) (l'.trans i'))
      (prodStratum_mono D.X d r r')) (routeT data d pin h h' σ τ π) :=
  DFunLike.ext _ _ fun j => joint_comm data d pin h h' i l r i' l' r'
    (σ (π.pos j).1) (τ (π.pos j).2)

theorem flags_square (m k n : ℤ) (hm : m+k=n)
    (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (m-a.codim+p))
    (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (k-a'.codim+q)) :
    ((prodComp pin i i').f n).hom (HA.tensorIn (relTerm data X i) (relTerm data Y i') n m k hm
      (((relMap data X h i l r).f m).hom (insertFlag data X h σ (m-a.codim) x) ⊗ₜ[R]
       ((relMap data Y h' i' l' r').f k).hom (insertFlag data Y h' τ (k-a'.codim) y))) =
    ((relMap data T (prodStratum_mono D.X d h h') (prodStratum_mono D.X d i i')
      (prodStratum_mono D.X d l l') (prodStratum_mono D.X d r r')).f (n-(-1))).hom
      (((prodComp pin h h').f n).hom (HA.tensorIn (relTerm data X h) (relTerm data Y h') n m k hm
        (insertFlag data X h σ (m-a.codim) x ⊗ₜ[R] insertFlag data Y h' τ (k-a'.codim) y))) := by
  rw [rel_on_flag data X h i l r σ m x,rel_on_flag data Y h' i' l' r' τ k y,
    product_flags data d pin i i',product_flags data d pin h h']
  unfold pathSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_smul]
  refine congrArg (fun z : (relTerm data T (prodStratum_mono D.X d i i')).X (n-(-1)) =>
    (-1:R)^π.invCount • z) ?_
  unfold landing
  have hs := prodStratum_mono D.X d h h'
  have hi := prodStratum_mono D.X d i i'
  have hl := prodStratum_mono D.X d l l'
  have hr := prodStratum_mono D.X d r r'
  have hIJ := joint_mono data d pin h h' (σ.monotone (Fin.zero_le (Fin.last p))) (τ.monotone (Fin.zero_le (Fin.last q)))
  rw [rel_place data T hs hi hl hr (routeT data d pin h h' σ τ π) (routeT_lo data d pin h h' σ τ π)
    (routeT_hi data d pin h h' σ τ π) hIJ (n-(-1)),step_smul]
  refine place_congr _ _ _ _ _ _ _ _ _ (route_comm data d pin h i l r h' i' l' r' σ τ π) _ _ ?_
  exact vertex_square data d pin h i l r h' i' l' r' (σ.monotone (Fin.zero_le (Fin.last p)))
    (τ.monotone (Fin.zero_le (Fin.last q))) m k p q
    (n-(-1)-(prodStratum D.X d a a').codim+(p+q:ℕ))
    (n-(-1)-(prodStratum D.X d c c').codim+(p+q:ℕ))
    (by rw [codim_prodStratum]; omega) (by rw [codim_prodStratum]; omega) (by omega) x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
