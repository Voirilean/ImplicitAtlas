import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Compat
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.PointPPlus
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.Base

/-! Pardon (7.2.1) and Definition 7.5.3 (iii). All occurrences of a seed
carry its label from the top stratum, even when a slot is repeated. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace ImplicitAtlas.Full.FA.ResolutionExistence
open ResolutionPullback SystemLift
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

open FModule.Strata ResolutionPullback.Atlas FlowFactors
open CofibrantExists.Solve

def topIdx (t : FlowTriple P) (ht : E.X.Supp t) (a : A.index t) :
    CIdx A t (top E.X t ht) :=
  ⟨⟨(FlowFactors.top t).slot (Fin.last 0), top E.X t ht, le_rfl, Fin.last 0, rfl⟩,
    cast (congrArg A.index (top_factor t (Fin.last 0)).symm) a⟩

def seedLabel (t : FlowTriple P) (ht : E.X.Supp t) (a : A.index t) : IndexLabel :=
  labelAt (A.atlas t (top E.X t ht)).atlas.lab (topIdx A t ht a)

theorem seed_congr {u v : FlowTriple P} (e : u = v) {a : A.index u} {b : A.index v}
    (ha : HEq a b) (hu : E.X.Supp u) (hv : E.X.Supp v) :
    seedLabel A u hu a = seedLabel A v hv b := by
  subst e
  cases ha
  rfl

def Agrees (t : FlowTriple P) (s : E.X.Strata t) (a : CIdx A t s) : Prop :=
  ∀ ha : E.X.Supp a.1.1.triple, labelAt (A.atlas t s).atlas.lab a =
    seedLabel A a.1.1.triple ha a.2

theorem top_agrees (t : FlowTriple P) (ht : E.X.Supp t) (a : CIdx A t (top E.X t ht)) :
    Agrees A t _ a := by
  intro ha
  let b := cast (congrArg A.index (top_triple A t ht a)) a.2
  have eb : HEq b a.2 := cast_heq _ _
  have ea : a = topIdx A t ht b := cornerIndex_ext _ _ (top_slot A t ht a)
    (eb.symm.trans (cast_heq _ b).symm)
  exact (congrArg (labelAt (A.atlas t (top E.X t ht)).atlas.lab) ea).trans
    (seed_congr A (top_triple A t ht a).symm eb ht ha)

theorem seed_act (g : H) (t : FlowTriple P) (ht : E.X.Supp t) (a : A.index t) :
    seedLabel A _ (E.suppAct g t ht) (A.barAct g t a) = seedLabel A t ht a := by
  let i := topIdx A t ht a
  have ha : HEq i.2 a := cast_heq _ _
  obtain ⟨hs, he⟩ := A.lift_spec g t (top E.X t ht) i
  have hh := he.trans (bar_congr A g (top_triple A t ht i) ha)
  have key : ∀ (s : E.X.Strata (E.gen.triple g t)), s = top E.X _ (E.suppAct g t ht) →
      ∀ j : CIdx A _ s, HEq j.2 (A.barAct g t a) →
        labelAt (A.atlas _ s).atlas.lab j =
          seedLabel A _ (E.suppAct g t ht) (A.barAct g t a) := by
    rintro _ rfl j hj
    exact congrArg (labelAt _) (cornerIndex_ext j (topIdx A _ _ _) (top_slot A _ _ j)
      (hj.trans (cast_heq _ _).symm))
  exact (key _ (act_top A g t ht) _ hh).symm.trans ((A.chartAct_isRestriction g t _).2.1 i)

theorem step_agrees {t u : FlowTriple P} {s : E.X.Strata t} {v : E.X.Strata u}
    (f : CIdx A u v → CIdx A t s)
    (hf : ∀ c, labelAt (A.atlas t s).atlas.lab (f c) = labelAt (A.atlas u v).atlas.lab c)
    (x : CornerSlot u) (hx : x.OccursAbove E.X v)
    (ih : ∀ c : CIdx A u v, c.1.1 = x → Agrees A u v c)
    (a : CIdx A t s) (ht : x.triple = a.1.1.triple)
    (hs : ∀ b : A.index x.triple, (f ⟨⟨x,hx⟩, b⟩).1.1 = a.1.1)
    (he : ∀ b : A.index x.triple, HEq (f ⟨⟨x,hx⟩, b⟩).2 b) : Agrees A t s a := by
  let b := cast (congrArg A.index ht.symm) a.2
  let c : CIdx A u v := ⟨⟨x,hx⟩,b⟩
  have eb : HEq b a.2 := cast_heq _ _
  have ec : f c = a := cornerIndex_ext _ _ (hs b) ((he b).trans eb)
  intro ha
  have hb : E.X.Supp x.triple := ht.symm ▸ ha
  exact (congrArg (labelAt _) ec.symm).trans
    ((hf c).trans ((ih c rfl hb).trans (seed_congr A ht eb hb ha)))

theorem slot_agrees (n : ℕ) (t : FlowTriple P) (s : E.X.Strata t) (hn : s.1.codim = n)
    (i : Fin s.1.m) (a : CIdx A t s) (ha : a.1.1 = s.1.slot i) : Agrees A t s a := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases htop : s.1 = FlowFactors.top t
    · have ht := (nonempty_iff E.X t).mp ⟨s⟩
      have e : s = top E.X t ht := Subtype.ext htop
      subst s
      exact top_agrees A t ht a
    rcases AugmentedCoherence.AugFund.exists_codim_one s.1 htop with
      ⟨X,Y,d,hd⟩ | ⟨X,d,hd⟩
    · obtain ⟨γ⟩ := (FlowFactors.le_def _ _).mp hd
      have hfac : ∀ i, E.X.Supp ((LiftData.Pc d).factor i) := fun j =>
        FModule.Supp.of_factors E.X _ (γ.intervalBlock j).word rfl (fun k => by
          rw [(γ.intervalBlock j).factors k]; exact s.2 _)
      have hX : E.X.Supp X := LiftData.Pf0 d ▸ hfac _
      have hY : E.X.Supp Y := LiftData.Pf1 d ▸ hfac _
      obtain ⟨k,q,hl,hr,rfl,rfl⟩ := d
      let d : ProdDatum t _ _ := ⟨k,q,hl,hr,rfl,rfl⟩
      obtain ⟨u,v,rfl⟩ := AugBoundaryProd.Positive.EZ.exists_prodStratum_of_le E.X d s hX hY hd
      change (concat t k q hl hr u.1 v.1).codim = n at hn
      rw [FreeResolution.codim_concat] at hn
      change Fin (u.1.m + v.1.m) at i
      by_cases hi : i.val < u.1.m
      · let j : Fin u.1.m := ⟨i.val,hi⟩
        have ex : a.1.1 = (u.1.slot j).ofLeft d :=
          ha.trans (slot_concat_left t k q hl hr u.1 v.1 i j rfl)
        exact step_agrees A (fun c => prodIdx A.index d u v (.inl c))
          (A.identification.prod_isRestrictionOfProd d u v).2.1 (u.1.slot j)
          ⟨u,le_rfl,j,rfl⟩ (ih _ (by omega : u.1.codim < n) _ u rfl j) a
          ((CornerSlot.triple_ofLeft d _).symm.trans (congrArg CornerSlot.triple ex.symm))
          (fun _ => ex.symm) (fun _ => cast_heq _ _)
      · let j : Fin v.1.m := ⟨i.val - u.1.m, by omega⟩
        have ex : a.1.1 = (v.1.slot j).ofRight d :=
          ha.trans (slot_concat_right t k q hl hr u.1 v.1 i j (by dsimp [j]; omega))
        exact step_agrees A (fun c => prodIdx A.index d u v (.inr c))
          (A.identification.prod_isRestrictionOfProd d u v).2.2.1 (v.1.slot j)
          ⟨v,le_rfl,j,rfl⟩ (ih _ (by omega : v.1.codim < n) _ v rfl j) a
          ((CornerSlot.triple_ofRight d _).symm.trans (congrArg CornerSlot.triple ex.symm))
          (fun _ => ex.symm) (fun _ => cast_heq _ _)
    · obtain ⟨γ⟩ := (FlowFactors.le_def _ _).mp hd
      have hfac : ∀ i, E.X.Supp ((LiftData.Fc d).factor i) := fun j =>
        FModule.Supp.of_factors E.X _ (γ.intervalBlock j).word rfl (fun k => by
          rw [(γ.intervalBlock j).factors k]; exact s.2 _)
      have hX : E.X.Supp X := LiftData.Ff d ▸ hfac _
      obtain ⟨k,h0,hk,rfl⟩ := d
      let d : FaceDatum t _ := ⟨k,h0,hk,rfl⟩
      obtain ⟨u,rfl⟩ := AugBoundaryFace.exists_faceStratum_eq E.X d hX s hd
      change (insertVertex t k h0 hk u.1).codim = n at hn
      rw [FreeResolution.codim_insertVertex] at hn
      have ex : a.1.1 = (u.1.slot i).ofFace d :=
        ha.trans (slot_insertVertex t k h0 hk u.1 i)
      exact step_agrees A (faceIdx A.index d u)
        (A.identification.face_isRestriction d u).2.1 (u.1.slot i)
        ⟨u,le_rfl,i,rfl⟩ (ih _ (by omega : u.1.codim < n) _ u rfl i) a
        ((CornerSlot.triple_ofFace d _).symm.trans (congrArg CornerSlot.triple ex.symm))
        (fun _ => ex.symm) (fun _ => cast_heq _ _)

theorem all_agree (t : FlowTriple P) (s : E.X.Strata t) (a : CIdx A t s) : Agrees A t s a := by
  obtain ⟨u, hu, i, hi⟩ := a.1.2
  let b : CIdx A t u := ⟨⟨a.1.1,u,le_rfl,i,hi⟩,a.2⟩
  exact fun ht => ((A.identification.restr_isRestriction t s u hu).2.1 b).trans
    (slot_agrees A _ t u rfl i b hi.symm ht)

end ImplicitAtlas.Full.FA.ResolutionExistence
end
