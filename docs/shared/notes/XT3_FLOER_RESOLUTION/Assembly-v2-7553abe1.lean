import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Push
import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Augment
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Act.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugLambdaSigned.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Main
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionData

/-! Pardon §7.5, existence over a given map of semisimplicial sets. -/
noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace ImplicitAtlas.Full.FA.ResolutionExistence
open ResolutionPullback SystemLift
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

open CategoryTheory MonoidalCategory
variable {R : Type} [CommRing R]

theorem restriction (B : ∀ t, Set (A.index t)) (hB : ∀ t, Good A t (B t))
    (t : FlowTriple P) (s : E.X.Strata t) :
    IsRestriction ((smallA A B hB).atlas t s).atlas.toPre (A.atlas t s).atlas.toPre
      (inc A B t s) (fun x y => x = y) (hc A B hB t s) := by
  convert subR A B hB t s using 1
  funext x y
  exact propext eq_comm

theorem bar (B : ∀ t, Set (A.index t)) (hB : ∀ t, Good A t (B t))
    (hu : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) [∀ t, Finite ↥(B t)]
    (g : H) (t : FlowTriple P) (a : ↥(B t)) (a' : ↥(B (E.gen.triple g t)))
    (he : a'.val = A.barAct g t a.val) :
    (aug A B hB hu).baseLabel _ a' = (aug A B hB hu).baseLabel t a ∧
    HEq ((aug A B hB hu).seed _ a').val ((aug A B hB hu).seed t a).val := by
  have e : lab A B hB _ a' = lab A B hB t a :=
    (seed_congr A rfl (heq_of_eq he) ((hB _).1 _ a'.2) _).trans
      (seed_act A g t ((hB t).1 _ a.2) a.1)
  exact ⟨e, vector_eq R (lab_units A B hu hB _ a') (lab_units A B hu hB t a) e⟩

theorem finite_Q {W : FModule (SuperComplex R) P} (r : W.CofibrantReplacement)
    (hfin : ∀ t, Finite (W.Strata t)) (t : FlowTriple P) : Finite (r.Q.Strata t) := by
  haveI := hfin t
  let i : r.Q.Strata t → W.Strata t := fun s => ⟨s.1, fun j => (r.supp _).mp (s.2 j)⟩
  exact Finite.of_injective i (fun _ _ e => Subtype.ext (congrArg (fun s : W.Strata t => s.1) e))

/-- Definition 7.5.3 (i)–(vi), with the signed pair and equivariant lift on the same subatlas. -/
theorem overMap (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    {n : ℕ} (f : SemiMap (SemiBase.stdSimplex n) Z)
    (hu : ∀ t s, GA.UnitsAt ((ResolutionPullback.atlas A f.toHom).atlas t s).atlas.lab R) :
    ∃ ρ : ResolutionData E A ω R n, ρ.toSemiMap = f := by
  let F := ResolutionPullback.diagram E f.toHom
  let Atl := ResolutionPullback.atlas A f.toHom
  let O := ResolutionPullback.orientation ω f.toHom
  obtain ⟨B, fin, hB, hinv⟩ := equivariant_cover Atl
  let S := smallA Atl B hB
  let e : ∀ t, S.index t ≃ ↥(B t) := fun _ => Equiv.refl _
  letI hfinS : ∀ t, Finite (S.index t) := Resolution.subAtlasBFinite fin e
  letI : ∀ t, Finite ↥(B t) := hfinS
  let data := aug Atl B hB hu
  have hbar := bar Atl B hB hu
  obtain ⟨coh,oc,pc,faces,prods,relF,relIso,bdF,bdIso,obsF,obsIso,bdArrow,sS,
    hvirt,hobs,harrow,hstar,hcof,hrs,hos,hfin⟩ := AugmentedCoherence.exists_fmodules data
  obtain ⟨relA,obsA,hrPin,hoPin,hr1,hrMul,hrFace,hrProd,ho1,hoMul,hoFace,hoProd,hSact⟩ :=
    @AugmentedCoherence.act _ _ H _ F Atl B hinv S hfinS e (hc Atl B hB) (restriction Atl B hB)
      (fun _ _ _ _ => rfl) R _ data
      (fun t s u h I y hy _ => rH Atl B t s u h I ⟨y,hy⟩)
      (fun {_ _} d s I y => fH Atl B d s I y)
      (fun {_ _ _} d s u I J y => pH Atl B d s u I J y)
      hbar coh oc pc @faces @prods
      relF relIso bdF bdIso obsF obsIso sS hvirt hobs hstar
  obtain ⟨c,mu,coneIso,hi,hmu,hd,hpair,hcone,hvan⟩ :=
    @AugmentedCoherence.chainSystemSigned _ _ H _ F Atl B hinv O S hfinS e (hc Atl B hB) (restriction Atl B hB)
      (fun _ _ _ _ => rfl) R _ data
      (fun t s u h I y hy _ => rH Atl B t s u h I ⟨y,hy⟩)
      (fun {_ _} d s I y => fH Atl B d s I y)
      (fun {_ _ _} d s u I J y => pH Atl B d s u I J y)
      hbar coh oc pc @faces @prods
      relF relIso bdF bdIso bdArrow relA hvirt harrow hrs hrPin hr1 hrMul hrFace hrProd
  obtain ⟨r,act,h1,hmul,hface,hprod,hπ⟩ :=
    CofibrantExists.exists_equivariant F.gen obsF hcof hfin obsA ho1 hoMul hoFace hoProd
  obtain ⟨lift,hlift,hliftInv⟩ :=
    SystemLift.exists_lift F.gen r.Q obsF r.π r.surj r.qis (finite_Q r hfin)
      (push sS c) act obsA h1 hmul hface hprod hπ (push_inv F.gen sS c relA obsA hSact hi)
      (parity Atl O sS c hrs hvan)
  obtain ⟨K,isoK,fc,fm,hK,hKprod,hKface,hfc,hcycle,hone,hfm⟩ :=
    @AugmentedCoherence.fundamental _ _ H _ F Atl B hinv S hfinS e (hc Atl B hB) (restriction Atl B hB)
      (fun _ _ _ _ => rfl) R _ data
      (fun t s u h I y hy _ => rH Atl B t s u h I ⟨y,hy⟩)
      (fun {_ _} d s I y => fH Atl B d s I y)
      (fun {_ _ _} d s u I J y => pH Atl B d s u I J y)
      hbar coh oc pc @faces @prods
      obsF obsIso obsA r act hobs hos hcof hoPin h1 hmul hπ hface hprod
  refine ⟨⟨⟨⟨f,B,fin,hinv⟩,S,e,hc Atl B hB,restriction Atl B hB,(fun _ _ _ _ => rfl),
    (fun _ _ => HEq.rfl),data,coh,oc,pc,
    (fun t s u h I y hy _ => rH Atl B t s u h I ⟨y,hy⟩),
    (fun {_ _} d s I y => fH Atl B d s I y),
    (fun {_ _ _} d s u I J y => pH Atl B d s u I J y),
    (fun a => data.baseLabel a.1 a.2),
    (fun t s a ha => all_agree Atl t s a ((hB _).1 _ ha)),
    (fun g a => (hbar g a.1 a.2 (Resolution.actB Atl B hinv g a).2 rfl).1),
    (fun a => data.seed a.1 a.2),
    (fun g a => (hbar g a.1 a.2 (Resolution.actB Atl B hinv g a).2 rfl).2),
    (fun _ _ => rfl),(fun _ _ => HEq.rfl),relF,relIso,hrs,c,relA,hr1,hrMul,hrPin,hi,
    bdF,bdIso,bdArrow,harrow,@faces,@prods,hvirt,mu,hmu,hd,coneIso,hpair,hcone⟩,
    obsF,obsIso,hobs,hos,hfin,r,sS,hstar,lift,hlift,act,h1,hmul,hface,hprod,?_,hliftInv,
    K,isoK,hK,hKprod,hKface,fc,hfc,hcycle,fm,hone,hfm⟩,rfl⟩
  intro g t
  obtain ⟨φ,hφ,nat,he⟩ := hoPin g t
  refine ⟨φ,hφ,nat,?_⟩
  rw [← he, ← Category.assoc, hπ, Category.assoc]

end ImplicitAtlas.Full.FA.ResolutionExistence
end
