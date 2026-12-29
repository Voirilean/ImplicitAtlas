import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellFace
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct DirectSum
open HA VA.ExteriorDual CycleProduct Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
variable {T X Y : FlowTriple P}

namespace Cell

variable (w : Cell data T)
def trivialObs : (V w.B.lab × GA.E w.B.lab (extra id)) ≃L[ℝ] V w.B.lab :=
  (idAdded data T w.B.t).choose

theorem trivialObs_eq (x : V w.B.lab) (y : GA.E w.B.lab (extra id)) :
    w.trivialObs (x,y)=x := by
  funext a
  exact eq_of_heq ((idAdded data T w.B.t).choose_spec.1 x y a.val)

theorem emptyVal (y : GA.E w.B.lab (extra id)) : y=0 := by
  funext i
  exact False.elim (Finset.eq_empty_iff_forall_not_mem.mp (emptyExtra (μ:=w.B.idx)) _ i.property)

def neutral : Pairing w.pair (newPair w.B.lab id) w.pair where
  f := ⟨Prod.fst,continuous_fst⟩
  hf := by
    rintro ⟨x,y⟩ (hp|hp)
    · exact hp.1
    · exact False.elim (hp.2 (w.emptyVal y))
  obs := w.trivialObs

theorem neutral_mul {p : ℕ} (e : p+added w.B.lab id=p) (x : Chains R w.pair p) :
    w.neutral.mul R e x (seedTop R w.B.lab w.B.seed (extra id)) = x := by
  have h := emptyExtra (μ:=w.B.idx)
  have u := gten_castUnit R (E:=V w.B.lab) (E₁:=V w.B.lab)
    (finrank_empty w.B.lab (extra id) h) (added w.B.lab id) (dim_empty w.B.lab (extra id) h)
    w.neutral.f w.neutral.hf (ContinuousMap.id _) (fun _ => rfl) (Set.mapsTo_id _)
    w.trivialObs (ContinuousLinearEquiv.refl ℝ _) (fun v => w.trivialObs_eq v _)
    e w.neutral.dim w.pair.rank (finrank_obstruction _ _) x
  rw [pairMap_id,dualTr_id R _ (fun _ => rfl)] at u
  unfold seedTop
  rw [cycleProd_empty R w.B.lab w.B.seed _ h, topVal_unitV]
  refine u.trans ?_
  change TensorProduct.map (LinearMap.id (R:=R)) LinearMap.id x=x
  rw [TensorProduct.map_id]; rfl

theorem idAdds : Adds w w id w.neutral (𝟙 _) := by
  refine ⟨rfl,id_preserves R w.B.seed,?_,?_,?_,?_⟩
  · exact ⟨(idAdded data T w.B.t).choose_spec.1,(idAdded data T w.B.t).choose_spec.2.1⟩
  · exact fun x e => (w.trivialObs_eq x.val.1 e).symm
  · exact fun x _ => ⟨fun _ => rfl,fun c hc => False.elim (hc ⟨c,rfl⟩)⟩
  · intro m p n hp hn e x
    have hnp : n=p := by omega
    cases hnp
    exact (w.neutral_mul e (w.pc m _ hp x)).symm
end Cell
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
