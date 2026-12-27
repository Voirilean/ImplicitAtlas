import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Equivariant

/-!
The canonical (literal) pullback of equivariant corner atlases and its compatibility with the
composition with face inclusions (Pardon, arXiv:1309.2370v6, Remark 7.5.4 and
Definitions 7.2.1, 7.2.4, 7.2.6).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

open FlowFactors ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

theorem cornerIdentification_ext {Z' : SemiBase.{0}} {P' : Generators.{0, 0} Z'}
    {D : FlowCategoryDiagram Z' P'} {C : CornerAtlas D} (I₁ I₂ : CornerIdentification C)
    (h1 : ∀ t s s' h I y, I₁.restr t s s' h I y = I₂.restr t s s' h I y)
    (h2 : ∀ (T X : FlowTriple P') (d : FaceDatum T X) s I y,
      I₁.face d s I y = I₂.face d s I y)
    (h3 : ∀ (T A' B : FlowTriple P') (d : ProdDatum T A' B) sA sB I J y,
      I₁.prod d sA sB I J y = I₂.prod d sA sB I J y) : I₁ = I₂ := by
  have e1 : I₁.restr = I₂.restr := by
    funext t s s' h I
    exact Homeomorph.ext (h1 t s s' h I)
  have e2 : @CornerIdentification.face _ _ _ _ I₁ = @CornerIdentification.face _ _ _ _ I₂ := by
    funext T X d s I
    exact Homeomorph.ext (h2 T X d s I)
  have e3 : @CornerIdentification.prod _ _ _ _ I₁ = @CornerIdentification.prod _ _ _ _ I₂ := by
    funext T A' B d sA sB I J
    exact Homeomorph.ext (h3 T A' B d sA sB I J)
  cases I₁
  cases I₂
  subst e1 e2 e3
  rfl

/-- An equivariant corner atlas on (a diagram equal to) `h*E` whose data are literally those of
`A` is the pullback atlas `h*A`. -/
theorem atlas_unique {Y : SemiBase.{0}} (h : SemiBase.Hom Y Z)
    (E'' : EquivariantFlowCategoryDiagram Y (Generators.pullback h P) H)
    (hE : E'' = diagram E h) (B : EquivariantCornerAtlas E'')
    (κ : ∀ t : FlowTriple (Generators.pullback h P), E''.X.Strata t ≃o E.X.Strata (t.along h))
    (hκ : ∀ t s, (κ t s).1 = alongF h s.1)
    (c : ∀ (t : FlowTriple (Generators.pullback h P)) (s : E''.X.Strata t),
      CornerSpace E''.toFlowCategoryDiagram t s ≃ₜ
        CornerSpace E.toFlowCategoryDiagram (t.along h) (κ t s))
    (hc : ∀ t s x, HEq x.1 (c t s x).1)
    (φ : ∀ (t : FlowTriple (Generators.pullback h P)) (s : E''.X.Strata t),
      CornerStrata E''.toFlowCategoryDiagram t s ≃o
        CornerStrata E.toFlowCategoryDiagram (t.along h) (κ t s))
    (hφ : ∀ t s u, (φ t s u).1 = κ t u.1)
    (r : ∀ (t : FlowTriple (Generators.pullback h P)) (s : E''.X.Strata t),
      cornerIndex E''.toFlowCategoryDiagram B.index t s ≃
        cornerIndex E.toFlowCategoryDiagram A.index (t.along h) (κ t s))
    (hr1 : ∀ t s a, (r t s a).1.1 = toSlot h a.1.1) (hr2 : ∀ t s a, HEq (r t s a).2 a.2)
    (hidx : B.index = index A h)
    (d : ∀ t s, cornerDim E''.toFlowCategoryDiagram t s =
      cornerDim E.toFlowCategoryDiagram (t.along h) (κ t s))
    (hatlas : ∀ t s, B.atlas t s = transportAtlas (A.atlas (t.along h) (κ t s)) (c t s) (φ t s)
      (r t s) (fun I => I.image (r t s)) rfl (d t s))
    (hrestr : ∀ t s s' (hs : s ≤ s') I y z, HEq y.1 z.1 →
      HEq (B.identification.restr t s s' hs I y)
        (A.identification.restr (t.along h) (κ t s) (κ t s') ((κ t).monotone hs)
          (I.image (r t s')) z))
    (hface : ∀ (T X : FlowTriple (Generators.pullback h P)) (dd : FaceDatum T X) s I y z,
      HEq y z → HEq (B.identification.face dd s I y)
        (A.identification.face (dd.along h) (κ X s) (I.image (r X s)) z))
    (hprod : ∀ (T A' B' : FlowTriple (Generators.pullback h P)) (dd : ProdDatum T A' B') sA sB I J
      y z, HEq y.1 z.1 → HEq y.2 z.2 → HEq (B.identification.prod dd sA sB I J y)
        (A.identification.prod (dd.along h) (κ A' sA) (κ B' sB) (I.image (r A' sA))
          (J.image (r B' sB)) z))
    (hbar : ∀ (g : H) t (a : B.index t) (a' : A.index (t.along h)), HEq a a' →
      HEq (B.barAct g t a) (A.barAct g (t.along h) a'))
    (hchart : ∀ (g : H) t s I y z, HEq y z → HEq (B.chartAct g t s I y)
      (A.chartAct g (t.along h) (κ t s) (I.image (r t s)) z)) :
    HEq B (atlas A h) := by
  subst hE
  obtain rfl : κ = fun t => kappa E h t := by
    funext t
    apply RelIso.ext
    intro s
    exact Subtype.ext (hκ t s)
  obtain rfl : c = fun t s => cornerHomeo E h t s := by
    funext t s
    refine Homeomorph.ext fun x => ?_
    exact Subtype.ext (eq_of_heq (hc t s x).symm)
  obtain rfl : φ = fun t s => strataEquiv E h t s := by
    funext t s
    apply RelIso.ext
    intro u
    exact Subtype.ext (hφ t s u)
  obtain ⟨⟨idx, atl, hbase⟩, ident, bar, bar1, barm, htr, lft, hlft, cact, cR, cL, c1, cm, cres,
    cface, cprod⟩ := B
  change idx = index A h at hidx
  subst hidx
  obtain rfl : r = fun t s => idxEquiv A h t s := by
    funext t s
    refine Equiv.ext fun a => ?_
    exact cornerIndex_ext _ _ (hr1 t s a) ((hr2 t s a).trans (idxEquiv_heq A h t s a).symm)
  obtain rfl : atl = chartAtlas A h := by
    funext t s
    exact hatlas t s
  obtain rfl : ident = identification A h := by
    refine cornerIdentification_ext _ _ (fun t s s' hs I y => ?_) (fun T X dd s I y => ?_)
      (fun T A' B' dd sA sB I J y => ?_)
    · have e := restrChart_heq A h t s s' hs I y
      refine eq_of_heq ((hrestr t s s' hs I y ⟨chartSpace A h t s' I y.1,
        (restr_level_iff A h t s s' hs I y.1).1 y.2⟩ (chartSpace_heq A h t s' I y.1).symm).trans
        (e.symm.trans (chartSpace_heq A h _ _ _ _)))
    · exact eq_of_heq ((hface T X dd s I y _ (chartSpace_heq A h X s I y).symm).trans
        ((faceChart_heq' A h dd s I y).symm.trans (chartSpace_heq A h _ _ _ _)))
    · exact eq_of_heq ((hprod T A' B' dd sA sB I J y
        (chartSpace A h A' sA I y.1, chartSpace A h B' sB J y.2)
        (chartSpace_heq A h A' sA I y.1).symm (chartSpace_heq A h B' sB J y.2).symm).trans
        ((prodChart_heq' A h dd sA sB I J y).symm.trans (chartSpace_heq A h _ _ _ _)))
  obtain rfl : bar = barAct' A h := by
    funext g t a
    exact eq_of_heq ((hbar g t a a HEq.rfl).trans (barAct_heq A h g t a).symm)
  obtain rfl : lft = lift' A h := by
    funext g t s a
    have h1 : TransSlot (fun z p => (genAction E h).act z g p) a.1.1 (lft g t s a).1.1 :=
      (hlft g t s a).1
    exact cornerIndex_ext _ _ (h1.unique (lift_spec1 A h g t s a))
      ((hlft g t s a).2.trans (lift_spec2 A h g t s a).symm)
  obtain rfl : cact = chartAct' A h := by
    funext g t s I
    refine Homeomorph.ext fun y => ?_
    exact eq_of_heq ((hchart g t s I y _ (chartSpace_heq A h t s I y).symm).trans
      ((chartAct_heq A h g t s I y).symm.trans (chartSpace_heq A h _ _ _ _)))
  rfl

theorem toSlot_comp {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
    {t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))}
    (x : CornerSlot t) :
    toSlot f (toSlot (faceHom g hg) x) =
      toSlot (P := P) (t := t) (SemiBase.Hom.comp f (faceHom g hg)) x :=
  CornerSlot.ext rfl rfl rfl

/-- Pulling back twice, the second time along a face inclusion, is pulling back along the
composite. -/
theorem atlas_comp {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z)
    (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g) :
    HEq (atlas (atlas A f) (faceHom g hg))
      (atlas A (SemiBase.Hom.comp f (faceHom g hg))) := by
  refine atlas_unique A (SemiBase.Hom.comp f (faceHom g hg)) _ (diagram_comp E f g hg)
    (atlas (atlas A f) (faceHom g hg))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) => (kappa (diagram E f) (faceHom g hg) t).trans
      (kappa E f (t.along (faceHom g hg))))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => rfl)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => (cornerHomeo (diagram E f) (faceHom g hg) t s).trans
      (cornerHomeo E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s x => HEq.rfl)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => (strataEquiv (diagram E f) (faceHom g hg) t s).trans
      (strataEquiv E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s u => rfl)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => (idxEquiv (atlas A f) (faceHom g hg) t s).trans
      (idxEquiv A f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s a => ?_)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s a => (idxEquiv_heq A f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)
      (idxEquiv (atlas A f) (faceHom g hg) t s a)).trans
      (idxEquiv_heq (atlas A f) (faceHom g hg) t s a))
    rfl
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => (cornerDim_eq (diagram E f) (faceHom g hg) t s).trans
      (cornerDim_eq E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s => ?_)
    (fun (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s s' hs I y z hyz => ?_)
    (fun (T X : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) dd s I y z hyz => ?_)
    (fun (T A' B' : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) dd sA sB I J y z h1 h2 => ?_)
    (fun gg (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) a a' haa => ?_)
    (fun gg (t : FlowTriple (Generators.pullback (faceHom g hg) (Generators.pullback f P))) s I y z hyz => ?_)
  · exact toSlot_comp f g hg a.1.1
  · exact tatlas_proved.2.2
      (A.atlas ((t.along (faceHom g hg)).along f)
        (kappa E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)))
      (cornerHomeo E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s))
      (strataEquiv E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s))
      (idxEquiv A f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s)) _ rfl
      (cornerDim_eq E f (t.along (faceHom g hg)) (kappa (diagram E f) (faceHom g hg) t s))
      (cornerHomeo (diagram E f) (faceHom g hg) t s)
      (strataEquiv (diagram E f) (faceHom g hg) t s)
      (idxEquiv (atlas A f) (faceHom g hg) t s) _ rfl
      (cornerDim_eq (diagram E f) (faceHom g hg) t s) _ rfl
  · refine (chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).symm.trans
      ((restrChart_heq (atlas A f) (faceHom g hg) t s s' hs I y).trans
      ((chartSpace_heq A f _ _ _ _).symm.trans
      ((restrChart_heq A f _ _ _ _ _ _).trans ?_)))
    exact restr_congr' A rfl HEq.rfl HEq.rfl _ _ (heq_of_eq Finset.image_image)
      ((chartSpace_heq A f _ _ _ _).trans
        ((chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).trans hyz)) _ _
  · refine (chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).symm.trans
      ((faceChart_heq' (atlas A f) (faceHom g hg) dd s I y).trans
      ((chartSpace_heq A f _ _ _ _).symm.trans
      ((faceChart_heq' A f _ _ _ _).trans ?_)))
    exact face_congr' A rfl rfl _ _ rfl HEq.rfl (heq_of_eq Finset.image_image)
      ((chartSpace_heq A f _ _ _ _).trans
        ((chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).trans hyz))
  · refine (chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).symm.trans
      ((prodChart_heq' (atlas A f) (faceHom g hg) dd sA sB I J y).trans
      ((chartSpace_heq A f _ _ _ _).symm.trans
      ((prodChart_heq' A f _ _ _ _ _ _).trans ?_)))
    exact prod_congr' A rfl rfl rfl _ _ HEq.rfl HEq.rfl (heq_of_eq Finset.image_image)
      (heq_of_eq Finset.image_image)
      ((chartSpace_heq A f _ _ _ _).trans
        ((chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).trans h1))
      ((chartSpace_heq A f _ _ _ _).trans
        ((chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).trans h2))
  · exact (barAct_heq (atlas A f) (faceHom g hg) gg t a).trans
      ((barAct_heq A f gg _ _).trans (barAct_base_congr A gg rfl haa))
  · refine (chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).symm.trans
      ((chartAct_heq (atlas A f) (faceHom g hg) gg t s I y).trans
      ((chartSpace_heq A f _ _ _ _).symm.trans
      ((chartAct_heq A f gg _ _ _ _).trans ?_)))
    exact chartAct_congr A gg rfl HEq.rfl (heq_of_eq Finset.image_image)
      ((chartSpace_heq A f _ _ _ _).trans
        ((chartSpace_heq (atlas A f) (faceHom g hg) _ _ _ _).trans hyz))

end ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open Atlas Diagram

/-- The canonical pullback of equivariant corner atlases (Pardon, Remark 7.5.4), with its face
composition law. -/
theorem atlas_proved :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z),
        (∀ t : FlowTriple (Generators.pullback f P),
          (atlas A f).index t = A.index (t.along f)) ∧
        ∀ κ : (∀ t : FlowTriple (Generators.pullback f P),
            (diagram E f).X.Strata t ≃o E.X.Strata (t.along f)),
          (∀ t (s : (diagram E f).X.Strata t), IsPullbackStratum f s.1 (κ t s).1) →
          (∀ t (x : (diagram E f).X.obj t) (x' : E.X.obj (t.along f)),
            HEq x x' → (E.stratification (t.along f)).level x' =
              κ t (((diagram E f).stratification t).level x)) →
          ∃ e : (∀ (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t),
              CornerSpace (diagram E f).toFlowCategoryDiagram t s ≃ₜ
                CornerSpace E.toFlowCategoryDiagram (t.along f) (κ t s)),
            (∀ t s x, HEq x.val (e t s x).val) ∧
          ∃ r : (∀ (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t),
              cornerIndex (diagram E f).toFlowCategoryDiagram (atlas A f).index t s →
                cornerIndex E.toFlowCategoryDiagram A.index (t.along f) (κ t s)),
            (∀ t s, Function.Bijective (r t s)) ∧
            (∀ t s a, IsPullbackSlot f a.1.1 (r t s a).1.1 ∧ HEq (r t s a).2 a.2) ∧
          ∃ h : (∀ (t) (s)
              (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (atlas A f).index t s)),
              ((atlas A f).atlas t s).atlas.charts.space I ≃ₜ
                (A.atlas (t.along f) (κ t s)).atlas.charts.space (I.image (r t s))),
            (∀ t s, IsRestriction ((atlas A f).atlas t s).atlas.toPre
              (A.atlas (t.along f) (κ t s)).atlas.toPre (r t s) (fun x y => HEq x.1 y.1)
              (h t s)) ∧
            (∀ t s I y, ((A.atlas (t.along f) (κ t s)).chartLevel _ (h t s I y)).1 =
              κ t (((atlas A f).atlas t s).chartLevel I y).1) ∧
            (∀ (g : H) t (a : (atlas A f).index t) (a' : A.index (t.along f)),
              HEq a a' → HEq ((atlas A f).barAct g t a) (A.barAct g (t.along f) a')) ∧
            (∀ (g : H) t s I y,
              HEq (h _ ((diagram E f).strataAct g s) _ ((atlas A f).chartAct g t s I y))
                (A.chartAct g (t.along f) (κ t s) (I.image (r t s)) (h t s I y)))) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
          (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        HEq (atlas (atlas A f) δ) (atlas A (SemiBase.Hom.comp f δ))) := by
  intro Z P H _ E A
  refine ⟨fun {Y} f => ⟨fun _ => rfl, fun κ hκ _ => ?_⟩, fun {m k} f g hg => atlas_comp A f g hg⟩
  obtain rfl : κ = fun t => kappa E f t := by
    funext t
    apply RelIso.ext
    intro s
    exact Subtype.ext (eq_alongF_of_isPullbackStratum f s.1 (κ t s).1 (hκ t s))
  refine ⟨fun t s => cornerHomeo E f t s, fun _ _ _ => HEq.rfl,
    fun t s => idxEquiv A f t s, fun t s => (idxEquiv A f t s).bijective,
    fun t s a => ⟨isPullbackSlot_toSlot f a.1.1, idxEquiv_heq A f t s a⟩,
    fun t s I => chartSpace A f t s I, fun t s => ?_,
    fun t s I y => chartSpace_level_val A f t s I y,
    fun g t a a' haa => (barAct_heq A f g t a).trans (barAct_base_congr A g rfl haa),
    fun g t s I y => chartAct_heq A f g t s I y⟩
  have e : (fun (x : CornerSpace (diagram E f).toFlowCategoryDiagram t s)
        (y : CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t s)) => HEq x.1 y.1) =
      fun x y => y = cornerHomeo E f t s x := by
    funext x y
    refine propext ⟨fun h => Subtype.ext (eq_of_heq h).symm, fun h => ?_⟩
    subst h
    exact HEq.rfl
  have key : ∀ R : CornerSpace (diagram E f).toFlowCategoryDiagram t s →
        CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t s) → Prop,
      R = (fun x y => y = cornerHomeo E f t s x) →
      IsRestriction (chartAtlas A f t s).atlas.toPre
        (A.atlas (t.along f) (kappa E f t s)).atlas.toPre (idxEquiv A f t s) R
        (chartSpace A f t s) :=
    fun R h => h ▸ chartSpace_isRestriction A f t s
  exact key _ e

end ImplicitAtlas.Full.FA.ResolutionPullback

end
