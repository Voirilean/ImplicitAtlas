import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Incl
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
open StratumTotal

section
variable (t : FlowTriple P) {a b c e : D.X.Strata t}
  (i : c ≤ e) (l : a ≤ c) (r : e ≤ b)

abbrev atPair {a b : D.X.Strata t} (h : a ≤ b)
    (I J : Finset (cornerIndex D A.index t b)) :=
  based (A.atlas t b).atlas.lab (baseOf (closedA data t h) I J)

abbrev down {a e b : D.X.Strata t} (h : a ≤ e) (r : e ≤ b)
    (I : Finset (cornerIndex D A.index t b)) :=
  enlI (restrMap data t h r) I

abbrev openUp (I J : Finset (cornerIndex D A.index t e)) :=
  inclusion (A.atlas t e) (data.valid t e) (s := ⟨a,l.trans i⟩) (t := ⟨c,i⟩) l I J

def stepPair (I J : Finset (cornerIndex D A.index t b)) (h : I ⊆ J) :
    Pairing (atPair data t ((l.trans i).trans r) I J)
      (newPair (A.atlas t e).atlas.lab (restrIdx A.index r))
      (atPair data t i (down data t (l.trans i) r I) (down data t (l.trans i) r J)) :=
  post (grow (restrMap data t (l.trans i) r) I J h) (openUp data t i l _ _)

theorem step_extends (I J : Finset (cornerIndex D A.index t b)) (h : I ⊆ J) :
    Extends (restrIdx A.index r) (A.atlas t b).atlas.lab (A.atlas t e).atlas.lab
      (stepPair data t i l r I J h).obs :=
  ⟨obsCoords_old data t r,fun x z k m => obsCoords_new data t r x z k ((extra_mem _ k).1 m) m⟩

theorem step_time (I J : Finset (cornerIndex D A.index t b)) (h : I ⊆ J)
    (x : (atPair data t ((l.trans i).trans r) I J).X)
    (z : GA.E (A.atlas t e).atlas.lab (extra (restrIdx A.index r))) :
    ZeroExtend (restrIdx A.index r) x.val.2.1 ((stepPair data t i l r I J h).f (x,z)).val.2.1 :=
  ⟨grow_time (restrMap data t (l.trans i) r) (fun _ => rfl) I J h x z,
    grow_zero (restrMap data t (l.trans i) r) I J h x z⟩

def step (I J : Finset (cornerIndex D A.index t b)) (h : I ⊆ J) (m m' : ℤ)
    (em : m'=m+((a.codim:ℤ)-c.codim))
    (x : (partialCx R (closedA data t ((l.trans i).trans r)) I J).X m) :
    (partialCx R (closedA data t i) (down data t (l.trans i) r I)
      (down data t (l.trans i) r J)).X m' :=
  pushComp (A.atlas t e) (data.valid t e) R (fullSupport _)
    (s := ⟨a,l.trans i⟩) (t := ⟨c,i⟩) l _ (codim_dim t l i) _ _ m m' em
    (enlMap R (restrMap data t (l.trans i) r) (data.restrCycle t e b r).val I J h m x)

theorem step_pcv (I J : Finset (cornerIndex D A.index t b)) (h : I ⊆ J) (m m' : ℤ)
    (em : m'=m+((a.codim:ℤ)-c.codim)) (p p' : ℕ)
    (hp : (A.atlas t b).baseStrata.dim ⟨a,(l.trans i).trans r⟩ +
      (rank (A.atlas t b).atlas.lab:ℤ)-p=m)
    (hp' : (A.atlas t e).baseStrata.dim ⟨c,i⟩ + (rank (A.atlas t e).atlas.lab:ℤ)-p'=m')
    (ep : p+added (A.atlas t e).atlas.lab (restrIdx A.index r)=p')
    (x : (partialCx R (closedA data t ((l.trans i).trans r)) I J).X m) :
    pcv R (closedA data t i) (down data t (l.trans i) r I) (down data t (l.trans i) r J)
      m' p' hp' (step data t i l r I J h m m' em x) =
      (stepPair data t i l r I J h).mul R ep
        (pcv R (closedA data t ((l.trans i).trans r)) I J m p hp x)
        (seedTop R (A.atlas t e).atlas.lab (data.seedAt t e) (extra (restrIdx A.index r))) := by
  have hmid : (A.atlas t e).baseStrata.dim ⟨a,l.trans i⟩ +
      (rank (A.atlas t e).atlas.lab:ℤ)-p'=m := by
    rw [codim_dim t l i] at hp'
    omega
  let φ := restrMap data t (l.trans i) r
  have mid := grow_pcv R φ (data.seedAt t e) I J h m p p' hp hmid ep x
  exact (push_pcv R (A.atlas t e) (data.valid t e) (s := ⟨a,l.trans i⟩) (t := ⟨c,i⟩)
    l _ (codim_dim t l i) (enlI φ I) (enlI φ J) m m' em p' hmid hp'
    (enlMap R φ (data.restrCycle t e b r).val I J h m x)).trans
    ((congrArg ((openUp data t i l (enlI φ I) (enlI φ J)).map R (A.atlas t e).atlas.lab p')
      mid).trans (post_mul R (grow φ I J h) (openUp data t i l _ _) ep _ _))
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
