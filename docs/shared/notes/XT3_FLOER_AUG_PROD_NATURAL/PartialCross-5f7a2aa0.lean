import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Support
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc
  (rv rin rin_rv rv_rin)
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}

variable {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e}
  {P : GA.Atlas (X × Y) (ι ⊕ κ) (d+e)}
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
  (ext : RelativeExteriorProduct A B P hA hB hP)

private theorem convert_signed {C D E : Type} [SMul R E] (F G : C → D → E)
    (he : ∀ x y, F x y = G x y) {a a' : C} {b b' : D} {u u' : E} {s s' : R}
    (ha : a=a') (hb : b=b') (hu : u=u') (hs : s'=s) (h : u = s • F a b) :
    u' = s' • G a' b' := by
  rw [← hu,← ha,← hb,hs,← he,h]

theorem partial_formula (I J : Finset ι) (K L : Finset κ) :
    ∃ g : crossPair A B P I J K L,
      Combines A.lab B.lab P.lab g.obs ∧
      IsProductDeformMap A B P ext.chart g.obs I J K L g.f ∧
      ∀ (i j n : ℤ) (h : i+j=n) (p q : ℕ) (hi : d+(rank A.lab : ℤ)-p=i)
        (hj : e+(rank B.lab : ℤ)-q=j) (hn : d+e+(rank P.lab : ℤ)-(p+q : ℕ)=n)
        (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j),
        pcv R P (productIndex I K) (productIndex J L) n (p+q) hn (pp R ext I J K L i j n h x y) =
          HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) •
            g.mul R rfl (pcv R A I J i p hi x) (pcv R B K L j q hj y) := by
  obtain ⟨Φ,ψ,hψ,hd,hΦ,hm,H⟩ := at_full R ext I J K L
  let f := ext.partialProduct I J K L (fullSupport X) (fullSupport Y) ≫
    eqToHom (congrArg (partialRel P R (productIndex I K) (productIndex J L)).obj
      productSupport_fullSupport)
  let g : crossPair A B P I J K L := ⟨ψ,hψ,Φ⟩
  refine ⟨g,⟨fun x y a => hΦ.1 (x,y) a,fun x y b => hΦ.2 (x,y) b⟩,hm,?_⟩
  intro i j n hij p q hi hj hn x y
  have hxy := H p q
    (rv R (d+(rank A.lab:ℤ)) (twistedChains A R I J (fullSupport X)) i p hi.symm x)
    (rv R (e+(rank B.lab:ℤ)) (twistedChains B R K L (fullSupport Y)) j q hj.symm y)
    n i j hi.symm hj.symm hij hn.symm
  rw [rin_rv,rin_rv] at hxy
  have hs : HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) =
      HA.shiftSign R ((d+(rank A.lab : ℤ))*(e+(rank B.lab : ℤ)-q)+(rank A.lab : ℤ)*e) :=
    congrArg (fun k => HA.shiftSign R ((d+(rank A.lab : ℤ))*k+(rank A.lab : ℤ)*e)) hj.symm
  exact convert_signed R
    (C := Chains R (based A.lab (baseOf A I J)) p)
    (D := Chains R (based B.lab (baseOf B K L)) q)
    (E := Chains R (based P.lab (baseOf P (productIndex I K) (productIndex J L))) (p+q))
    (fun x y => TensorProduct.map ((pairMap R _ _ ψ hψ).f (p+q)).hom' LinearMap.id
      (TwistedShuffle.tensorPair
        (relativeShuffle R (supp A I J (fullSupport X))ᶜ (supp B K L (fullSupport Y))ᶜ p q)
        (prodDual R Φ _ _ _ hd (finrank_obstruction _ _) (finrank_obstruction _ _)) x y))
    (fun x y => g.mul R rfl x y) (pair_formula R g p q)
    (rv_pcv R A I J i p hi.symm x) (rv_pcv R B K L j q hj.symm y)
    (rv_pcv R P (productIndex I K) (productIndex J L) n (p+q) hn.symm
      ((f.f n) (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y))))
    hs hxy
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
