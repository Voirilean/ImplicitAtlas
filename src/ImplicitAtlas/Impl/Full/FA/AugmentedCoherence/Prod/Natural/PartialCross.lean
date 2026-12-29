import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.CrossEval
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 70000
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

theorem from_cross (I J : Finset ι) (K L : Finset κ)
    (f : HA.tensorCx (partialCx R A I J) (partialCx R B K L) ⟶
      partialCx R P (productIndex I K) (productIndex J L))
    (hf : CrossAt R ext I J K L f) :
    ∃ g : crossPair A B P I J K L,
      Combines A.lab B.lab P.lab g.obs ∧
      IsProductDeformMap A B P ext.chart g.obs I J K L g.f ∧
      ∀ (i j n : ℤ) (h : i+j=n) (p q : ℕ) (hi : d+(rank A.lab : ℤ)-p=i)
        (hj : e+(rank B.lab : ℤ)-q=j) (hn : d+e+(rank P.lab : ℤ)-(p+q : ℕ)=n)
        (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j),
        pcv R P (productIndex I K) (productIndex J L) n (p+q) hn ((f.f n).hom (HA.tensorIn (partialCx R A I J) (partialCx R B K L) n i j h (x ⊗ₜ[R] y))) =
          HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) •
            g.mul R rfl (pcv R A I J i p hi x) (pcv R B K L j q hj y) := by
  obtain ⟨g,hg,hm,H⟩ := hf
  refine ⟨g,hg,hm,?_⟩
  intro i j n hij p q hi hj hn x y
  have hs : HA.shiftSign R ((d+(rank A.lab : ℤ))*j+(rank A.lab : ℤ)*e) =
      HA.shiftSign R ((d+(rank A.lab : ℤ))*(e+(rank B.lab : ℤ)-q)+(rank A.lab : ℤ)*e) :=
    congrArg (fun k => HA.shiftSign R ((d+(rank A.lab : ℤ))*k+(rank A.lab : ℤ)*e)) hj.symm
  rw [hs, ←rv_pcv R P (productIndex I K) (productIndex J L) n (p+q) hn.symm,
      ←rv_pcv R A I J i p hi.symm x, ←rv_pcv R B K L j q hj.symm y,
      ←pair_formula R g p q]
  exact H i j n hij p q hi hj hn x y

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
  exact from_cross R ext I J K L _ (cross_eval R ext I J K L)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
