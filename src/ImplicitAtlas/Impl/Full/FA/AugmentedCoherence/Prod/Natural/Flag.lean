import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Step
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
open StratumTotal
variable (t : FlowTriple P) {a b c e : D.X.Strata t}

abbrev diagram (h : a ≤ b) := relDiagram (closedA data t h) R (data.units t b) (fullSupport _)

abbrev insertFlag (h : a ≤ b) {p : ℕ} (σ : HA.BarFlag (Finset (cornerIndex D A.index t b)) p)
    (n : ℤ) (x : (partialCx R (closedA data t h) (σ 0) (σ (Fin.last p))).X (n+p)) :
    (relV data t h).X n :=
  HA.flagSumIn (diagram data t h) p n (HA.flagIn (diagram data t h) p (n+p) σ x)

theorem push_on_flag (i : c ≤ e) (l : a ≤ c) {p : ℕ}
    (σ : HA.BarFlag (Finset (cornerIndex D A.index t e)) p)
    (n : ℤ) (x : (partialCx R (closedA data t (l.trans i)) (σ 0) (σ (Fin.last p))).X
      (n-a.codim+p)) :
    ((pushMap data t l i).f n).hom (insertFlag data t (l.trans i) σ (n-a.codim) x) =
      insertFlag data t i σ (n-c.codim)
        (pushComp (A.atlas t e) (data.valid t e) R (fullSupport _)
          (s := ⟨a,l.trans i⟩) (t := ⟨c,i⟩) l _ (codim_dim t l i) _ _
          (n-a.codim+p) (n-c.codim+p) (by omega) x) := by
  by_cases h : a = c
  · subst c
    rw [pushMap_self,push_self]
    rfl
  rw [pushMap_of_ne data t l i h]
  exact flagShift_in (F := diagram data t (l.trans i)) (G := diagram data t i)
    ((a.codim:ℤ)-c.codim)
    (fun I J _ => pushComp (A.atlas t e) (data.valid t e) R (fullSupport _)
      (s := ⟨a,l.trans i⟩) (t := ⟨c,i⟩) l _ (codim_dim t l i) I J)
    (n-a.codim) (n-c.codim) (by omega) p σ x

theorem rel_on_flag (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b)
    {p : ℕ} (σ : HA.BarFlag (Finset (cornerIndex D A.index t b)) p)
    (n : ℤ) (x : (partialCx R (closedA data t h) (σ 0) (σ (Fin.last p))).X (n-a.codim+p)) :
    ((relMap data t h i l r).f n).hom (insertFlag data t h σ (n-a.codim) x) =
      insertFlag data t i (enlFlag (restrMap data t (l.trans i) r) σ) (n-c.codim)
        (step data t i l r (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))
          (n-a.codim+p) (n-c.codim+p) (by omega) x) := by
  have he := enl_flag R (restrMap data t (l.trans i) r) (data.restrCycle t e b r).val
    (data.units t b) (data.units t e) (data.restrCycle t e b r).closed p (n-a.codim) σ x
  exact (congrArg ((pushMap data t l i).f n).hom he).trans
    (push_on_flag data t i l (enlFlag (restrMap data t (l.trans i) r) σ) n _)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
