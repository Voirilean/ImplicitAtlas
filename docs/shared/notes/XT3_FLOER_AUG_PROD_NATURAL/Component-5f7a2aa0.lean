import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.ExteriorFlag
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Vertex
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 70000
variable (R : Type) [CommRing R]

section
theorem sum_image {ι V W : Type} [Fintype ι] [AddCommMonoid V] [AddCommMonoid W]
    [Module R V] [Module R W] (f : V →ₗ[R] W) (s : ι → R) (u : ι → V) (v : ι → W)
    {x : V} (h : x = ∑ i, s i • u i) (hu : ∀ i, f (u i) = v i) :
    f x = ∑ i, s i • v i := by
  rw [h,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,hu]

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {S : Set κ} [Fintype ↥S]
  {g : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S g))

theorem grow_place (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom z=0)
    {p : ℕ} (σ : HA.BarFlag (Finset ι) p) {I J : Finset ι} (hi : σ 0=I)
    (hj : σ (Fin.last p)=J) (hij : I ⊆ J) (n : ℤ) (x : (partialCx R P I J).X (n+p)) :
    ((faceComponent P Q hP hQ S g (adjoinUnits Q R S g hQ) φ z hz).f n).hom
      (place P hP σ hi hj n x) =
    place Q hQ (enlFlag φ σ) (congrArg (enlI φ) hi) (congrArg (enlI φ) hj) n
      (enlMap R φ z I J hij (n+p) x) := by
  subst I J
  exact enl_flag R φ z hP hQ hz p n σ x
end
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
variable (pin : ProductInput data d) {a b : D.X.Strata X} {a' b' : D.X.Strata Y}
    (h : a ≤ b) (h' : a' ≤ b')
    {p q : ℕ} (σ : HA.BarFlag (Finset (cornerIndex D A.index X b)) p)
    (τ : HA.BarFlag (Finset (cornerIndex D A.index Y b')) q)

abbrev routeT (π : HA.LatticePath p q) := enlFlag (pin.ident h h') (route σ τ π)

theorem routeT_lo (π : HA.LatticePath p q) :
    routeT data d pin h h' σ τ π 0 = joint data d pin h h' (σ 0) (τ 0) :=
  congrArg (enlI (pin.ident h h')) (route_lo σ τ π)

theorem routeT_hi (π : HA.LatticePath p q) :
    routeT data d pin h h' σ τ π (Fin.last (p+q)) =
      joint data d pin h h' (σ (Fin.last p)) (τ (Fin.last q)) :=
  congrArg (enlI (pin.ident h h')) (route_hi σ τ π)

abbrev landing (π : HA.LatticePath p q) (n : ℤ) :=
  place (closedA data T (prodStratum_mono D.X d h h'))
    (data.units T (prodStratum D.X d b b')) (routeT data d pin h h' σ τ π)
    (routeT_lo data d pin h h' σ τ π) (routeT_hi data d pin h h' σ τ π) n

abbrev enlargement :=
  faceComponent (pin.atlas h h') (closedA data T (prodStratum_mono D.X d h h'))
    (pin.units h h') (data.units T (prodStratum D.X d b b'))
    (Set.range (prodIdx A.index d b b')) (pin.valid h h')
    (fun a => data.units T (prodStratum D.X d b b') a.val) (pin.ident h h')
    (pin.cycle b b').val (pin.cycle b b').closed

abbrev exterior := fullArrow (pin.exterior h h')

theorem component_flags (i j n : ℤ) (hij : i+j=n)
    (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (i+p))
    (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (j+q)) :
    ((enlargement data d pin h h').f n).hom (((exterior data d pin h h').f n).hom
      (HA.tensorIn (relV data X h) (relV data Y h') n i j hij (insertFlag data X h σ i x ⊗ₜ[R] insertFlag data Y h' τ j y))) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      landing data d pin h h' σ τ π n
        (vertex data d pin h h' (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))
          (i+p) (j+q) (n+(p+q:ℕ)) (by omega) x y) := by
  let w := pp R (pin.exterior h h') (σ 0) (σ (Fin.last p)) (τ 0) (τ (Fin.last q))
    (i+p) (j+q) (n+(p+q:ℕ)) (by omega) x y
  refine sum_image R ((enlargement data d pin h h').f n).hom
    (fun π : HA.LatticePath p q =>
      HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount)
    (fun π => place (pin.atlas h h') (pin.units h h') (route σ τ π)
      (route_lo σ τ π) (route_hi σ τ π) n w)
    (fun π => landing data d pin h h' σ τ π n
      (vertex data d pin h h' (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))
        (i+p) (j+q) (n+(p+q:ℕ)) (by omega) x y))
    (ext_flags σ τ (pin.exterior h h') i j n hij x y) ?_
  intro π
  exact grow_place R (pin.ident h h') (pin.units h h') (data.units T (prodStratum D.X d b b'))
    (pin.cycle b b').val (pin.cycle b b').closed (route σ τ π) (route_lo σ τ π)
    (route_hi σ τ π) (productIndex_mono (σ.monotone (Fin.zero_le _))
      (τ.monotone (Fin.zero_le _))) n w
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
