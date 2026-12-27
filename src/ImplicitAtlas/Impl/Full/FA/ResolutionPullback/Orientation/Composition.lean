import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Identification

/-!
The pullback of orientations is compatible with composition along faces of simplices
(Pardon, arXiv:1309.2370v6, Section 7.5).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Orient

open CategoryTheory TopologicalSpace FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

section Ext

variable {H : Type} [Group H] {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y}

theorem orientation_ext {F F' : EquivariantFlowCategoryDiagram Y Q H} (hF : F = F')
    {B : EquivariantCornerAtlas F} {B' : EquivariantCornerAtlas F'} (hB : HEq B B')
    (o : EquivariantCoherentOrientation F B) (o' : EquivariantCoherentOrientation F' B')
    (hcore : HEq o.toCoherentOrientationCore o'.toCoherentOrientationCore)
    (hθ : ∀ (γ : H) (t : FlowTriple Q) (h : F.X.Supp t)
      (x : CornerSpace F.toFlowCategoryDiagram t (FModule.Strata.top F.X t h))
      (h' : F'.X.Supp t)
      (x' : CornerSpace F'.toFlowCategoryDiagram t (FModule.Strata.top F'.X t h'))
      (v : ↥((o.O t (FModule.Strata.top F.X t h)).fiber x))
      (v' : ↥((o'.O t (FModule.Strata.top F'.X t h')).fiber x')),
      HEq x.val x'.val → HEq v v' → HEq (o.θ γ t h x v) (o'.θ γ t h' x' v')) :
    HEq o o' := by
  subst hF
  obtain rfl := eq_of_heq hB
  obtain ⟨⟨⟨core, ident, pinned, cont⟩, θ, inv⟩, hid, tp⟩ := o
  obtain ⟨⟨⟨core', ident', pinned', cont'⟩, θ', inv'⟩, hid', tp'⟩ := o'
  obtain rfl : core = core' := eq_of_heq hcore
  obtain rfl : ident = ident' := hid.trans hid'.symm
  obtain rfl : θ = θ' := by
    funext γ t h x
    refine LinearEquiv.ext fun v => ?_
    exact eq_of_heq (hθ γ t h x h x v v HEq.rfl HEq.rfl)
  rfl

end Ext

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}

theorem pfib_congr (c : CoherentOrientationCore A.toCornerAtlas) {Y : SemiBase.{0}}
    (f : SemiBase.Hom Y Z) {t t' : FlowTriple (Generators.pullback f P)} (ht : t = t')
    {s : (diagram E f).X.Strata t} {s' : (diagram E f).X.Strata t'} (hs : HEq s s')
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t s)
    (y : CornerSpace (diagram E f).toFlowCategoryDiagram t' s') (hxy : HEq x.val y.val)
    (v : ↥((pO c f t s).fiber x)) (w : ↥((pO c f t' s').fiber y)) (hvw : HEq v w) :
    HEq (pfib c f t s x v) (pfib c f t' s' y w) := by
  subst ht
  obtain rfl := eq_of_heq hs
  obtain rfl : x = y := Subtype.ext (eq_of_heq hxy)
  obtain rfl := eq_of_heq hvw
  rfl

theorem pullbackFiber_heq_iff (c : CoherentOrientationCore A.toCornerAtlas) {T : FlowTriple P}
    {S1 S2 : E.X.Strata T} (hS : S1 = S2) {W : Type} [TopologicalSpace W] {p1 p2 : W → Prop}
    (hp : p1 = p2) (g1 : {w // p1 w} ≃ₜ CornerSpace E.toFlowCategoryDiagram T S1)
    (g2 : {w // p2 w} ≃ₜ CornerSpace E.toFlowCategoryDiagram T S2)
    (hg : ∀ a b, a.val = b.val → (g1 a).val = (g2 b).val) (a : {w // p1 w}) (b : {w // p2 w})
    (hab : a.val = b.val)
    (v1 : ↥((TransportOrient.pullbackOrientation g1 (c.O T S1)).fiber a))
    (v2 : ↥((TransportOrient.pullbackOrientation g2 (c.O T S2)).fiber b)) :
    HEq (TransportOrient.pullbackFiber g1 (c.O T S1) a v1)
      (TransportOrient.pullbackFiber g2 (c.O T S2) b v2) ↔ HEq v1 v2 := by
  subst hS
  subst hp
  obtain rfl : g1 = g2 := Homeomorph.ext fun a => Subtype.ext (hg a a rfl)
  obtain rfl : a = b := Subtype.ext hab
  rw [heq_iff_eq, heq_iff_eq]
  exact (TransportOrient.pullbackFiber g1 (c.O T S1) a).injective.eq_iff

theorem theta_apply_heq (ω : CornerAtlas.EquivariantCoherentOrientation E A) (γ : H)
    (T : FlowTriple P) (h h' : E.X.Supp T)
    (x : CornerSpace E.toFlowCategoryDiagram T (FModule.Strata.top E.X T h))
    (y : CornerSpace E.toFlowCategoryDiagram T (FModule.Strata.top E.X T h'))
    (hxy : x.val = y.val) (v : ↥((ω.O T (FModule.Strata.top E.X T h)).fiber x))
    (w : ↥((ω.O T (FModule.Strata.top E.X T h')).fiber y)) (hvw : HEq v w) :
    HEq (ω.θ γ T h x v) (ω.θ γ T h' y w) := by
  obtain rfl : x = y := Subtype.ext hxy
  obtain rfl := eq_of_heq hvw
  rfl

variable (ω : CornerAtlas.EquivariantCoherentOrientation E A) {m k : ℕ}
variable (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
variable (hg : StrictMono g)

theorem theta_comp (γ : H)
    (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P)))
    (h : (diagram (diagram E f) (faceHom g hg)).X.Supp t)
    (x : CornerSpace (diagram (diagram E f) (faceHom g hg)).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram (diagram E f) (faceHom g hg)).X t h))
    (h' : (diagram E (SemiBase.Hom.comp f (faceHom g hg))).X.Supp t)
    (x' : CornerSpace (diagram E (SemiBase.Hom.comp f (faceHom g hg))).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E (SemiBase.Hom.comp f (faceHom g hg))).X t h'))
    (hx : HEq x.val x'.val)
    (v : ↥((pO (orientationCore ω.toCoherentOrientationCore f) (faceHom g hg) t
      (FModule.Strata.top (diagram (diagram E f) (faceHom g hg)).X t h)).fiber x))
    (v' : ↥((pO ω.toCoherentOrientationCore (SemiBase.Hom.comp f (faceHom g hg)) t
      (FModule.Strata.top (diagram E (SemiBase.Hom.comp f (faceHom g hg))).X t h')).fiber x'))
    (hv : HEq v v') :
    HEq (thetaPb (orientation ω f) (faceHom g hg) γ t h x v)
      (thetaPb ω (SemiBase.Hom.comp f (faceHom g hg)) γ t h' x' v') := by
  let c := ω.toCoherentOrientationCore
  let δ := faceHom g hg
  let c₁ := orientationCore c f
  -- the first pullback, along `δ`
  have hE1 : (diagram E f).X.Supp (t.along δ) := suppAlong (E := diagram E f) δ t h
  let x1 : CornerSpace (diagram E f).toFlowCategoryDiagram (t.along δ)
      (FModule.Strata.top (diagram E f).X _ hE1) := ⟨x.val, FModule.Strata.le_top _ _ _ _⟩
  have hk : kappa (diagram E f) δ t (FModule.Strata.top (diagram (diagram E f) δ).X t h) =
      FModule.Strata.top (diagram E f).X _ hE1 := kappa_top (E := diagram E f) δ t h
  let v1 := theta c₁ δ t (FModule.Strata.top (diagram (diagram E f) δ).X t h) rfl
    (heq_of_eq hk) x x1 HEq.rfl v
  have hv1 : HEq (pfib c₁ δ t _ x v) v1 := (theta_heq _ _ _ _ _ _ _ _ _ v).symm
  let z : CornerSpace (diagram (diagram E f) δ).toFlowCategoryDiagram
      ((genAction (diagram E f) δ).triple γ t)
      (FModule.Strata.top (diagram (diagram E f) δ).X _
        ((diagram (diagram E f) δ).suppAct γ t h)) :=
    ⟨(diagram (diagram E f) δ).act γ t x.val, by
      show ((diagram (diagram E f) δ).stratification
          ((diagram (diagram E f) δ).gen.triple γ t)).level
          ((diagram (diagram E f) δ).act γ t x.val) ≤
        FModule.Strata.top (diagram (diagram E f) δ).X ((diagram (diagram E f) δ).gen.triple γ t)
          ((diagram (diagram E f) δ).suppAct γ t h)
      rw [(diagram (diagram E f) δ).strataAct_level]
      exact FModule.Strata.le_top _ _ _ _⟩
  let u1 := thetaPb (orientation ω f) δ γ t h x v
  have L1 : HEq (pfib c₁ δ ((genAction (diagram E f) δ).triple γ t) _ z u1)
      (thetaPb ω f γ (t.along δ) hE1 x1 v1) :=
    thetaPb_pfib (orientation ω f) δ γ t h x v hE1 x1 v1 HEq.rfl hv1 z rfl u1 HEq.rfl
  -- the second pullback, along `f`
  have hE2 : E.X.Supp ((t.along δ).along f) := suppAlong f (t.along δ) hE1
  let x2 : CornerSpace E.toFlowCategoryDiagram ((t.along δ).along f)
      (FModule.Strata.top E.X _ hE2) := ⟨x.val, FModule.Strata.le_top _ _ _ _⟩
  let v2 := theta c f (t.along δ) (FModule.Strata.top (diagram E f).X _ hE1) rfl
    (heq_of_eq (kappa_top f (t.along δ) hE1)) x1 x2 HEq.rfl v1
  have hv2 : HEq (pfib c f (t.along δ) _ x1 v1) v2 := (theta_heq _ _ _ _ _ _ _ _ _ v1).symm
  let z1 : CornerSpace (diagram E f).toFlowCategoryDiagram
      ((genAction E f).triple γ (t.along δ))
      (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct γ (t.along δ) hE1)) :=
    ⟨(diagram E f).act γ (t.along δ) x1.val, by
      show ((diagram E f).stratification ((diagram E f).gen.triple γ (t.along δ))).level
          ((diagram E f).act γ (t.along δ) x1.val) ≤
        FModule.Strata.top (diagram E f).X ((diagram E f).gen.triple γ (t.along δ))
          ((diagram E f).suppAct γ (t.along δ) hE1)
      rw [(diagram E f).strataAct_level]
      exact FModule.Strata.le_top _ _ _ _⟩
  let u1' := thetaPb ω f γ (t.along δ) hE1 x1 v1
  have L2 : HEq (pfib c f ((genAction E f).triple γ (t.along δ)) _ z1 u1')
      (ω.θ γ ((t.along δ).along f) hE2 x2 v2) :=
    thetaPb_pfib ω f γ (t.along δ) hE1 x1 v1 hE2 x2 v2 HEq.rfl hv2 z1 rfl u1' HEq.rfl
  -- the pullback along the composite
  have hE3 : E.X.Supp (t.along (SemiBase.Hom.comp f δ)) :=
    suppAlong (SemiBase.Hom.comp f δ) t h'
  let x3 : CornerSpace E.toFlowCategoryDiagram (t.along (SemiBase.Hom.comp f δ))
      (FModule.Strata.top E.X _ hE3) := ⟨x'.val, FModule.Strata.le_top _ _ _ _⟩
  let v3 := theta c (SemiBase.Hom.comp f δ) t
    (FModule.Strata.top (diagram E (SemiBase.Hom.comp f δ)).X t h') rfl
    (heq_of_eq (kappa_top (SemiBase.Hom.comp f δ) t h')) x' x3 HEq.rfl v'
  have hv3 : HEq (pfib c (SemiBase.Hom.comp f δ) t _ x' v') v3 :=
    (theta_heq _ _ _ _ _ _ _ _ _ v').symm
  let z' : CornerSpace (diagram E (SemiBase.Hom.comp f δ)).toFlowCategoryDiagram
      ((genAction E (SemiBase.Hom.comp f δ)).triple γ t)
      (FModule.Strata.top (diagram E (SemiBase.Hom.comp f δ)).X _
        ((diagram E (SemiBase.Hom.comp f δ)).suppAct γ t h')) :=
    ⟨(diagram E (SemiBase.Hom.comp f δ)).act γ t x'.val, by
      show ((diagram E (SemiBase.Hom.comp f δ)).stratification
          ((diagram E (SemiBase.Hom.comp f δ)).gen.triple γ t)).level
          ((diagram E (SemiBase.Hom.comp f δ)).act γ t x'.val) ≤
        FModule.Strata.top (diagram E (SemiBase.Hom.comp f δ)).X
          ((diagram E (SemiBase.Hom.comp f δ)).gen.triple γ t)
          ((diagram E (SemiBase.Hom.comp f δ)).suppAct γ t h')
      rw [(diagram E (SemiBase.Hom.comp f δ)).strataAct_level]
      exact FModule.Strata.le_top _ _ _ _⟩
  let u2 := thetaPb ω (SemiBase.Hom.comp f δ) γ t h' x' v'
  have R : HEq (pfib c (SemiBase.Hom.comp f δ) ((genAction E (SemiBase.Hom.comp f δ)).triple γ t)
      _ z' u2) (ω.θ γ (t.along (SemiBase.Hom.comp f δ)) hE3 x3 v3) :=
    thetaPb_pfib ω (SemiBase.Hom.comp f δ) γ t h' x' v' hE3 x3 v3 HEq.rfl hv3 z' rfl u2 HEq.rfl
  -- the two readings of `v` in `ω` agree
  have hv23 : HEq v2 v3 := by
    refine hv2.symm.trans (HEq.trans ?_ hv3)
    have e1 : HEq (pfib c f (t.along δ) _ x1 v1)
        (pfib c f (t.along δ) _ (Atlas.cornerHomeo (diagram E f) δ t _ x) (pfib c₁ δ t _ x v)) :=
      pfib_congr c f rfl (heq_of_eq hk.symm) x1 _ HEq.rfl v1 _ hv1.symm
    refine e1.trans ?_
    refine (heq_of_eq (TransportOrient.pullbackFiber_trans
      (Atlas.cornerHomeo (diagram E f) δ t (FModule.Strata.top (diagram (diagram E f) δ).X t h))
      (Atlas.cornerHomeo E f (t.along δ) (kappa (diagram E f) δ t
        (FModule.Strata.top (diagram (diagram E f) δ).X t h)))
      (c.O ((t.along δ).along f) (kappa E f (t.along δ) (kappa (diagram E f) δ t
        (FModule.Strata.top (diagram (diagram E f) δ).X t h)))) x v).symm).trans ?_
    have hS : kappa E f (t.along δ) (kappa (diagram E f) δ t
          (FModule.Strata.top (diagram (diagram E f) δ).X t h)) =
        kappa E (SemiBase.Hom.comp f δ) t
          (FModule.Strata.top (diagram E (SemiBase.Hom.comp f δ)).X t h') := by
      rw [hk, kappa_top f (t.along δ) hE1, kappa_top (SemiBase.Hom.comp f δ) t h']
      rfl
    refine (pullbackFiber_heq_iff c hS ?_
      ((Atlas.cornerHomeo (diagram E f) δ t
          (FModule.Strata.top (diagram (diagram E f) δ).X t h)).trans
        (Atlas.cornerHomeo E f (t.along δ) (kappa (diagram E f) δ t
          (FModule.Strata.top (diagram (diagram E f) δ).X t h))))
      (Atlas.cornerHomeo E (SemiBase.Hom.comp f δ) t
        (FModule.Strata.top (diagram E (SemiBase.Hom.comp f δ)).X t h'))
      (fun a b hab => hab) x x' (eq_of_heq hx) v v').2 hv
    funext w
    exact propext ⟨fun _ => FModule.Strata.le_top _ _ _ _, fun _ => FModule.Strata.le_top _ _ _ _⟩
  have hθ : HEq (ω.θ γ ((t.along δ).along f) hE2 x2 v2)
      (ω.θ γ (t.along (SemiBase.Hom.comp f δ)) hE3 x3 v3) :=
    theta_apply_heq ω γ ((t.along δ).along f) hE2 hE3 x2 x3 (eq_of_heq hx) v2 v3 hv23
  have LR := L2.trans (hθ.trans R.symm)
  -- undo the two identifications of the fibres at `γ x`
  have hz : HEq z.val z'.val :=
    (pullAct_heq (diagram E f) δ γ t x.val).trans
      ((pullAct_heq E f γ (t.along δ) x.val).trans
        ((heq_of_eq (congrArg _ (eq_of_heq hx))).trans
          (pullAct_heq E (SemiBase.Hom.comp f δ) γ t x'.val).symm))
  have ht : (genAction E f).triple γ (t.along δ) =
      ((genAction (diagram E f) δ).triple γ t).along δ := triple_along (diagram E f) δ γ t ▸ rfl
  have L3 : HEq (pfib c f ((genAction E f).triple γ (t.along δ)) _ z1 u1')
      (pfib c f (((genAction (diagram E f) δ).triple γ t).along δ) _
        (Atlas.cornerHomeo (diagram E f) δ _ _ z) (pfib c₁ δ _ _ z u1)) := by
    refine pfib_congr c f ht ?_ z1 _ ?_ u1' _ L1.symm
    · refine (top_heq (diagram E f).X ht _ (suppAlong (E := diagram E f) δ _
        ((diagram (diagram E f) δ).suppAct γ t h))).trans (heq_of_eq ?_)
      exact (kappa_top (E := diagram E f) δ _ _).symm
    · exact (pullAct_heq E f γ (t.along δ) x.val).trans
        ((pullAct_heq (diagram E f) δ γ t x.val).trans
          (pullAct_heq E f γ (t.along δ) x.val)).symm
  have LR' := L3.symm.trans LR
  have LR'' := (heq_of_eq (TransportOrient.pullbackFiber_trans
    (Atlas.cornerHomeo (diagram E f) δ _ (FModule.Strata.top (diagram (diagram E f) δ).X _
      ((diagram (diagram E f) δ).suppAct γ t h)))
    (Atlas.cornerHomeo E f _ (kappa (diagram E f) δ _ (FModule.Strata.top
      (diagram (diagram E f) δ).X _ ((diagram (diagram E f) δ).suppAct γ t h))))
    (c.O _ _) z u1)).trans LR'
  have hS' : kappa E f (((genAction (diagram E f) δ).triple γ t).along δ)
        (kappa (diagram E f) δ ((genAction (diagram E f) δ).triple γ t)
          (FModule.Strata.top (diagram (diagram E f) δ).X _
            ((diagram (diagram E f) δ).suppAct γ t h))) =
      kappa E (SemiBase.Hom.comp f δ) ((genAction E (SemiBase.Hom.comp f δ)).triple γ t)
        (FModule.Strata.top (diagram E (SemiBase.Hom.comp f δ)).X _
          ((diagram E (SemiBase.Hom.comp f δ)).suppAct γ t h')) := by
    rw [kappa_top (E := diagram E f) δ, kappa_top f, kappa_top (SemiBase.Hom.comp f δ)]
    rfl
  refine (pullbackFiber_heq_iff c hS' ?_
    ((Atlas.cornerHomeo (diagram E f) δ _ (FModule.Strata.top (diagram (diagram E f) δ).X _
        ((diagram (diagram E f) δ).suppAct γ t h))).trans
      (Atlas.cornerHomeo E f _ (kappa (diagram E f) δ _ (FModule.Strata.top
        (diagram (diagram E f) δ).X _ ((diagram (diagram E f) δ).suppAct γ t h)))))
    (Atlas.cornerHomeo E (SemiBase.Hom.comp f δ) _ (FModule.Strata.top
      (diagram E (SemiBase.Hom.comp f δ)).X _
      ((diagram E (SemiBase.Hom.comp f δ)).suppAct γ t h')))
    (fun a b hab => hab) z z' (eq_of_heq hz) u1 u2).1 LR''
  funext w
  exact propext ⟨fun _ => FModule.Strata.le_top _ _ _ _, fun _ => FModule.Strata.le_top _ _ _ _⟩

theorem orientation_comp :
    HEq (orientation (orientation ω f) (faceHom g hg))
      (orientation ω (SemiBase.Hom.comp f (faceHom g hg))) :=
  orientation_ext (diagram_comp E f g hg) (Atlas.atlas_comp A f g hg) _ _
    (core_comp ω.toCoherentOrientationCore f g hg)
    (fun γ t h x h' x' v v' hx hv => theta_comp ω f g hg γ t h x h' x' hx v v' hv)

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
