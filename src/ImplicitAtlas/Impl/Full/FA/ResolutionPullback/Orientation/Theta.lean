import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Continuous

/-!
The lift of the action of `H` to the pulled back orientation sheaves, its invariance, and the
pinning by the action on the thickenings of `f*A`.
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
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (obsEq phi mapsTo_homeo)

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

section Action

variable {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

include A in
theorem codim_strataAct (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    (E.strataAct g s).codim = s.codim := by
  have h := A.strataAct_translate g t s
  show ((E.strataAct g s).1.m - 1) + ((E.gen.triple g t).n - (E.strataAct g s).1.ell) =
    (s.1.m - 1) + (t.n - s.1.ell)
  rw [h.1, h.2.1]
  rfl

include A in
theorem strataAct_top (g : H) (t : FlowTriple P) (h : E.X.Supp t) :
    E.strataAct g (FModule.Strata.top E.X t h) =
      FModule.Strata.top E.X (E.gen.triple g t) (E.suppAct g t h) := by
  apply Subtype.ext
  apply (FlowFactors.codim_eq_zero_iff _).1
  have h1 := codim_strataAct A g t (FModule.Strata.top E.X t h)
  have h2 : (FModule.Strata.top E.X t h).codim = 0 := FlowFactors.codim_top _
  exact h1.trans h2

theorem vdim_act (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) :
    (ρ.triple g t).vdim = t.vdim := by
  unfold FlowTriple.vdim
  change P.grade _ (ρ.act _ g t.q) - P.grade _ (ρ.act _ g t.p) + (t.n : ℤ) - 1 = _
  rw [ρ.grade_act, ρ.grade_act]
  ring

include A in
theorem cornerDim_act (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    cornerDim E.toFlowCategoryDiagram (E.gen.triple g t) (E.strataAct g s) =
      cornerDim E.toFlowCategoryDiagram t s := by
  unfold cornerDim
  rw [codim_strataAct A, vdim_act]

end Action

variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (ω : CornerAtlas.EquivariantCoherentOrientation E A)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

theorem datum_r_heq (c : CoherentOrientationCore A.toCornerAtlas)
    {t : FlowTriple (Generators.pullback f P)} {s : (diagram E f).X.Strata t}
    {T : FlowTriple P} {S : E.X.Strata T} (D : Datum c f t s T S) (hT : t.along f = T)
    (hS : HEq (kappa E f t s) S)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) t s) :
    HEq (D.r a) (Atlas.idxEquiv A f t s a) := by
  subst hT
  obtain rfl := eq_of_heq hS
  rw [eq_of_heq D.r_heq]

theorem idxCast_heq_self {T T' : FlowTriple P} (ht : T = T') {s : E.X.Strata T}
    {s' : E.X.Strata T'} (hs : HEq s s')
    (a : cornerIndex E.toFlowCategoryDiagram A.index T s) :
    HEq (Atlas.idxCast A ht hs a) a := by
  subst ht
  obtain rfl := eq_of_heq hs
  rfl

/-- The pinning of `θ` of `ω` at the top stratum, stated for any presentation of the strata. -/
theorem theta_value_at (g : H) (T : FlowTriple P) (hT : E.X.Supp T) (S : E.X.Strata T)
    (hS : S = FModule.Strata.top E.X T hT) (S2 : E.X.Strata (E.gen.triple g T))
    (hS2 : S2 = FModule.Strata.top E.X _ (E.suppAct g T hT))
    (x : CornerSpace E.toFlowCategoryDiagram T S)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index T S))
    (y : (A.atlas T S).atlas.Regular I)
    (foot : GA.Foot (A.atlas T S).atlas.transitions ∅ I y.val ((A.atlas T S).atlas.base x))
    (I' : Finset (cornerIndex E.toFlowCategoryDiagram A.index (E.gen.triple g T) S2))
    (hI' : HEq I' (I.image (A.lift g T S)))
    (fm : C((A.atlas T S).atlas.Regular I, (A.atlas (E.gen.triple g T) S2).atlas.Regular I'))
    (fminj : Function.Injective fm)
    (fmc : ∀ y'', HEq (fm y'').val (A.chartAct g T S I y''.val))
    (x' : CornerSpace E.toFlowCategoryDiagram (E.gen.triple g T) S2)
    (hx' : x'.val = E.act g T x.val)
    (foot' : GA.Foot (A.atlas (E.gen.triple g T) S2).atlas.transitions ∅ I' (fm y).val
      ((A.atlas (E.gen.triple g T) S2).atlas.base x'))
    (φ : C(GA.E (A.atlas T S).atlas.lab I, GA.E (A.atlas (E.gen.triple g T) S2).atlas.lab I'))
    (φinj : Function.Injective φ) (φ0 : φ 0 = 0)
    (φc : ∀ (e : GA.E (A.atlas T S).atlas.lab I) (a : ↥I) (b : ↥I'),
      HEq b.val (A.lift g T S a.val) → HEq (φ e b) (e a))
    (v : ↥((ω.O T S).fiber x)) (v' : ↥((ω.O (E.gen.triple g T) S2).fiber x'))
    (hv : ∀ (x0 : CornerSpace E.toFlowCategoryDiagram T (FModule.Strata.top E.X T hT))
      (v0 : ↥((ω.O T (FModule.Strata.top E.X T hT)).fiber x0)),
      HEq x0.val x.val → HEq v0 v → HEq (ω.θ g T hT x0 v0) v')
    (w : ↥(GA.ObsLine (A.atlas T S).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (A.atlas (E.gen.triple g T) S2).atlas.lab I' ℤ))
    (hp : PushesTo φ 0 0 (n := GA.dimE (A.atlas T S).atlas.lab I)
      (m := GA.dimE (A.atlas (E.gen.triple g T) S2).atlas.lab I') w w') :
    GermPush fm y (ω.isOrientation T S I x y foot v w)
      (ω.isOrientation (E.gen.triple g T) S2 I' x' (fm y) foot' v' w') := by
  subst hS hS2
  exact ω.theta_pinned.theta_value g T hT x I y foot I' hI' fm fminj fmc x' hx' foot' φ φinj φ0
    φc v v' (hv x v HEq.rfl HEq.rfl) w w' hp

/-- The lift of the action to the pulled back orientation sheaves. -/
def thetaPb (g : H) (t : FlowTriple (Generators.pullback f P))
    (h : (diagram E f).X.Supp t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E f).X t h)) :
    ↥((pO ω.toCoherentOrientationCore f t (FModule.Strata.top (diagram E f).X t h)).fiber x)
      ≃ₗ[ℤ] ↥((pO ω.toCoherentOrientationCore f ((diagram E f).gen.triple g t)
        (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))).fiber
        ⟨(diagram E f).act g t x.val, by
          show ((diagram E f).stratification ((diagram E f).gen.triple g t)).level
              ((diagram E f).act g t x.val) ≤
            FModule.Strata.top (diagram E f).X ((diagram E f).gen.triple g t)
              ((diagram E f).suppAct g t h)
          rw [(diagram E f).strataAct_level]
          exact FModule.Strata.le_top (diagram E f).X _ _ _⟩) :=
  (theta ω.toCoherentOrientationCore f t _ rfl (heq_of_eq (kappa_top f t h)) x
      ⟨x.val, FModule.Strata.le_top E.X _ _ _⟩ HEq.rfl).trans
    ((ω.θ g (t.along f) (suppAlong f t h) ⟨x.val, FModule.Strata.le_top E.X _ _ _⟩).trans
      (theta ω.toCoherentOrientationCore f ((genAction E f).triple g t)
        (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))
        (triple_along E f g t)
        ((heq_of_eq (kappa_top f _ ((diagram E f).suppAct g t h))).trans
          (top_heq E.X (triple_along E f g t) _ (E.suppAct g _ (suppAlong f t h))))
        ⟨(diagram E f).act g t x.val, _⟩
        ⟨E.act g (t.along f) x.val, by
          show (E.stratification (E.gen.triple g (t.along f))).level
              (E.act g (t.along f) x.val) ≤
            FModule.Strata.top E.X (E.gen.triple g (t.along f)) (E.suppAct g _ (suppAlong f t h))
          rw [E.strataAct_level]
          exact FModule.Strata.le_top E.X _ _ _⟩
        (pullAct_heq E f g t x.val)).symm)

/-- `θ` of the pulled back data is `θ` of `ω` after identifying the fibres. -/
theorem thetaPb_pfib (g : H) (t : FlowTriple (Generators.pullback f P))
    (h : (diagram E f).X.Supp t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E f).X t h))
    (v : ↥((pO ω.toCoherentOrientationCore f t
      (FModule.Strata.top (diagram E f).X t h)).fiber x))
    (hE : E.X.Supp (t.along f))
    (x' : CornerSpace E.toFlowCategoryDiagram (t.along f) (FModule.Strata.top E.X _ hE))
    (v' : ↥((ω.O (t.along f) (FModule.Strata.top E.X _ hE)).fiber x'))
    (hx : HEq x.val x'.val)
    (hv : HEq (pfib ω.toCoherentOrientationCore f t _ x v) v')
    (z : CornerSpace (diagram E f).toFlowCategoryDiagram ((genAction E f).triple g t)
      (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h)))
    (hz : z.val = (diagram E f).act g t x.val)
    (u : ↥((pO ω.toCoherentOrientationCore f ((genAction E f).triple g t)
      (FModule.Strata.top (diagram E f).X _ ((diagram E f).suppAct g t h))).fiber z))
    (hu : HEq u (thetaPb ω f g t h x v)) :
    HEq (pfib ω.toCoherentOrientationCore f ((genAction E f).triple g t) _ z u)
      (ω.θ g (t.along f) hE x' v') := by
  obtain ⟨z, hz'⟩ := z
  dsimp only at hz
  subst hz
  obtain rfl := eq_of_heq hu
  obtain rfl : x' = ⟨x.val, FModule.Strata.le_top E.X _ _ _⟩ := Subtype.ext (eq_of_heq hx).symm
  have hv' : v' = theta ω.toCoherentOrientationCore f t _ rfl (heq_of_eq (kappa_top f t h)) x
      ⟨x.val, FModule.Strata.le_top E.X _ _ _⟩ HEq.rfl v :=
    eq_of_heq (hv.symm.trans (theta_heq ω.toCoherentOrientationCore f t _ rfl
      (heq_of_eq (kappa_top f t h)) x ⟨x.val, FModule.Strata.le_top E.X _ _ _⟩ HEq.rfl v).symm)
  subst hv'
  refine (theta_heq ω.toCoherentOrientationCore f ((genAction E f).triple g t) _
    (triple_along E f g t)
    ((heq_of_eq (kappa_top f _ ((diagram E f).suppAct g t h))).trans
      (top_heq E.X (triple_along E f g t) _ (E.suppAct g _ (suppAlong f t h))))
    ⟨(diagram E f).act g t x.val, hz'⟩
    ⟨E.act g (t.along f) x.val, by
      show (E.stratification (E.gen.triple g (t.along f))).level (E.act g (t.along f) x.val) ≤
        FModule.Strata.top E.X (E.gen.triple g (t.along f)) (E.suppAct g _ (suppAlong f t h))
      rw [E.strataAct_level]
      exact FModule.Strata.le_top E.X _ _ _⟩
    (pullAct_heq E f g t x.val) _).symm.trans (heq_of_eq ?_)
  unfold thetaPb
  simp only [LinearEquiv.trans_apply]
  exact LinearEquiv.apply_symm_apply _ _

theorem thetaPb_omega (g : H) (t : FlowTriple (Generators.pullback f P))
    (h : (diagram E f).X.Supp t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E f).X t h)) :
    thetaPb ω f g t h x (pomega ω.toCoherentOrientationCore f t h x) =
      pomega ω.toCoherentOrientationCore f ((genAction E f).triple g t)
        ((diagram E f).suppAct g t h)
        ⟨(diagram E f).act g t x.val, by
          show ((diagram E f).stratification ((diagram E f).gen.triple g t)).level
              ((diagram E f).act g t x.val) ≤
            FModule.Strata.top (diagram E f).X ((diagram E f).gen.triple g t)
              ((diagram E f).suppAct g t h)
          rw [(diagram E f).strataAct_level]
          exact FModule.Strata.le_top (diagram E f).X _ _ _⟩ := by
  unfold thetaPb
  simp only [LinearEquiv.trans_apply]
  rw [theta_pomega ω.toCoherentOrientationCore f t h rfl (suppAlong f t h)]
  rw [ω.invariant]
  rw [LinearEquiv.symm_apply_eq]
  exact (theta_pomega ω.toCoherentOrientationCore f _ _ (triple_along E f g t)
    (E.suppAct g _ (suppAlong f t h)) _ _ _ _).symm

/-- The pinning of the pulled back `θ` at presentations `s1` and `s2 = g·s1` of the strata. -/
theorem theta_value_pb (g : H) (t : FlowTriple (Generators.pullback f P))
    (hE : E.X.Supp (t.along f)) (s1 : (diagram E f).X.Strata t)
    (hs1 : kappa E f t s1 = FModule.Strata.top E.X (t.along f) hE)
    (s2 : (diagram E f).X.Strata ((genAction E f).triple g t))
    (es : (diagram E f).strataAct g s1 = s2)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t s1)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) t s1))
    (y : (Atlas.chartAtlas A f t s1).atlas.Regular I)
    (foot : GA.Foot (Atlas.chartAtlas A f t s1).atlas.transitions ∅ I y.val
      ((Atlas.chartAtlas A f t s1).atlas.base x))
    (I' : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f)
      ((genAction E f).triple g t) s2))
    (hI' : HEq I' (I.image (Atlas.lift' A f g t s1)))
    (fm : C((Atlas.chartAtlas A f t s1).atlas.Regular I,
      (Atlas.chartAtlas A f ((genAction E f).triple g t) s2).atlas.Regular I'))
    (fminj : Function.Injective fm)
    (fmc : ∀ y'', HEq (fm y'').val (Atlas.chartAct' A f g t s1 I y''.val))
    (x' : CornerSpace (diagram E f).toFlowCategoryDiagram ((genAction E f).triple g t) s2)
    (hx' : x'.val = (diagram E f).act g t x.val)
    (foot' : GA.Foot (Atlas.chartAtlas A f ((genAction E f).triple g t) s2).atlas.transitions ∅
      I' (fm y).val ((Atlas.chartAtlas A f ((genAction E f).triple g t) s2).atlas.base x'))
    (φ : C(GA.E (Atlas.chartAtlas A f t s1).atlas.lab I,
      GA.E (Atlas.chartAtlas A f ((genAction E f).triple g t) s2).atlas.lab I'))
    (φinj : Function.Injective φ) (φ0 : φ 0 = 0)
    (φc : ∀ (e : GA.E (Atlas.chartAtlas A f t s1).atlas.lab I) (a : ↥I) (b : ↥I'),
      HEq b.val (Atlas.lift' A f g t s1 a.val) → HEq (φ e b) (e a))
    (v : ↥((pO ω.toCoherentOrientationCore f t s1).fiber x))
    (v' : ↥((pO ω.toCoherentOrientationCore f ((genAction E f).triple g t) s2).fiber x'))
    (hv : ∀ (x0 : CornerSpace E.toFlowCategoryDiagram (t.along f)
        (FModule.Strata.top E.X (t.along f) hE))
      (v0 : ↥((ω.O (t.along f) (FModule.Strata.top E.X (t.along f) hE)).fiber x0)),
      HEq x0.val x.val → HEq v0 (pfib ω.toCoherentOrientationCore f t s1 x v) →
      HEq (ω.θ g (t.along f) hE x0 v0)
        (pfib ω.toCoherentOrientationCore f ((genAction E f).triple g t) s2 x' v'))
    (w : ↥(GA.ObsLine (Atlas.chartAtlas A f t s1).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (Atlas.chartAtlas A f ((genAction E f).triple g t) s2).atlas.lab I' ℤ))
    (hp : PushesTo φ 0 0 (n := GA.dimE (Atlas.chartAtlas A f t s1).atlas.lab I)
      (m := GA.dimE (Atlas.chartAtlas A f ((genAction E f).triple g t) s2).atlas.lab I') w w') :
    GermPush fm y
      ((orientationCore ω.toCoherentOrientationCore f).isOrientation t s1 I x y foot v w)
      ((orientationCore ω.toCoherentOrientationCore f).isOrientation
        ((genAction E f).triple g t) s2 I' x' (fm y) foot' v' w') := by
  subst es
  obtain rfl := eq_of_heq hI'
  let c := ω.toCoherentOrientationCore
  let D1 := datum c f t s1 (t.along f) (kappa E f t s1) rfl HEq.rfl
  let D2 := datum c f ((genAction E f).triple g t) ((diagram E f).strataAct g s1)
    (E.gen.triple g (t.along f)) (E.strataAct g (kappa E f t s1)) (triple_along E f g t)
    (kappa_pullStrataAct E f g s1)
  have hD2 : E.strataAct g (kappa E f t s1) =
      FModule.Strata.top E.X _ (E.suppAct g _ hE) := by
    rw [hs1]
    exact strataAct_top A g (t.along f) hE
  have hidx : ∀ a, D2.r (Atlas.lift' A f g t s1 a) =
      A.lift g (t.along f) (kappa E f t s1) (D1.r a) := by
    intro a
    apply eq_of_heq
    refine (datum_r_heq f c D2 (triple_along E f g t) (kappa_pullStrataAct E f g s1) _).trans ?_
    rw [Atlas.idx_lift]
    refine (idxCast_heq_self _ _ _).trans ?_
    have h1 : D1.r a = Atlas.idxEquiv A f t s1 a :=
      eq_of_heq (datum_r_heq f c D1 rfl HEq.rfl a)
    rw [h1]
  have hI : (I.image (Atlas.lift' A f g t s1)).image D2.r =
      (I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1)) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun a _ => hidx a
  let L1 := LineIso.ofRestriction D1.hr D1.hd I (I.image D1.r) rfl
  let L2 := LineIso.ofRestriction D2.hr D2.hd (I.image (Atlas.lift' A f g t s1)) _ hI.symm
  have hm1 : ∀ a, a ∈ I ↔ D1.r a ∈ I.image D1.r := TransportOrient.memI I
  have hm2 : ∀ a, a ∈ I.image (Atlas.lift' A f g t s1) ↔
      D2.r a ∈ (I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1)) := by
    intro a
    rw [← hI]
    exact TransportOrient.memI _ a
  let fE : C((A.atlas (t.along f) (kappa E f t s1)).atlas.Regular (I.image D1.r),
      (A.atlas (E.gen.triple g (t.along f)) (E.strataAct g (kappa E f t s1))).atlas.Regular
        ((I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1)))) :=
    ⟨fun z => L2.chi (fm (L1.chi.symm z)),
      L2.chi.continuous.comp (fm.continuous.comp L1.chi.symm.continuous)⟩
  have sq : ∀ z, fE (L1.chi z) = L2.chi (fm z) := fun z => by
    change L2.chi (fm (L1.chi.symm (L1.chi z))) = _
    rw [L1.chi.symm_apply_apply]
  have finj : Function.Injective fE := L2.chi.injective.comp (fminj.comp L1.chi.symm.injective)
  have fcompat : ∀ y'', HEq (fE y'').val
      (A.chartAct g (t.along f) (kappa E f t s1) (I.image D1.r) y''.val) := by
    intro y''
    obtain ⟨z, rfl⟩ := L1.chi.surjective y''
    rw [sq]
    refine (LineIso.ofRestriction_chi D2.hr D2.hd _ _ hI.symm (fm z)).trans ?_
    refine (D2.h_heq _ _).trans ((fmc z).trans ?_)
    refine (Atlas.chartSpace_heq A f _ _ _ _).symm.trans
      ((Atlas.chartAct_heq A f g t s1 I z.val).trans ?_)
    exact Atlas.chartAct_congr A g rfl HEq.rfl
      (heq_of_eq (Finset.image_congr fun a _ =>
        (eq_of_heq (datum_r_heq f c D1 rfl HEq.rfl a)).symm))
      ((Atlas.chartSpace_heq A f t s1 I z.val).trans
        ((D1.h_heq I z.val).symm.trans
          (LineIso.ofRestriction_chi D1.hr D1.hd I _ rfl z).symm))
  have hx'E : (D2.g x').val = E.act g (t.along f) (D1.g x).val := by
    apply eq_of_heq
    refine (D2.g_val x').symm.trans ?_
    rw [hx']
    refine (pullAct_heq E f g t x.val).trans ?_
    exact heq_of_eq (congrArg _ (eq_of_heq (D1.g_val x)))
  have footE := ofRestriction_foot D1.hr D1.hd I (I.image D1.r) rfl x y foot
  have foot'E : GA.Foot (A.atlas (E.gen.triple g (t.along f))
        (E.strataAct g (kappa E f t s1))).atlas.transitions ∅
      ((I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1))) (fE (L1.chi y)).val
      ((A.atlas (E.gen.triple g (t.along f)) (E.strataAct g (kappa E f t s1))).atlas.base
        (D2.g x')) := by
    rw [sq]
    exact ofRestriction_foot D2.hr D2.hd _ _ hI.symm x' (fm y) foot'
  let p1 := phi D1.hr hm1
  let p2 := phi D2.hr hm2
  let φE : C(GA.E (A.atlas (t.along f) (kappa E f t s1)).atlas.lab (I.image D1.r),
      GA.E (A.atlas (E.gen.triple g (t.along f)) (E.strataAct g (kappa E f t s1))).atlas.lab
        ((I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1)))) :=
    ⟨fun u => p2 (φ (p1.symm u)), p2.continuous.comp (φ.continuous.comp p1.symm.continuous)⟩
  have φEinj : Function.Injective φE := p2.injective.comp (φinj.comp p1.symm.injective)
  have p10 : p1 0 = 0 := TransportOrient.phi_zero D1.hr hm1
  have p20 : p2 0 = 0 := TransportOrient.phi_zero D2.hr hm2
  have φE0 : φE 0 = 0 := by
    change p2 (φ (p1.symm 0)) = 0
    rw [← p10, p1.symm_apply_apply, φ0, p20]
  have φEc : ∀ (e : GA.E (A.atlas (t.along f) (kappa E f t s1)).atlas.lab (I.image D1.r))
      (a : ↥(I.image D1.r))
      (b : ↥((I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1)))),
      HEq b.val (A.lift g (t.along f) (kappa E f t s1) a.val) → HEq (φE e b) (e a) := by
    intro e a b hb
    obtain ⟨e0, rfl⟩ := p1.surjective e
    change HEq (p2 (φ (p1.symm (p1 e0))) b) _
    rw [p1.symm_apply_apply]
    obtain ⟨a', ha'⟩ := a
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha'
    have hb' : b.1 = D2.r (Atlas.lift' A f g t s1 a0) := by
      rw [hidx]
      exact eq_of_heq hb
    have hbm : Atlas.lift' A f g t s1 a0 ∈ I.image (Atlas.lift' A f g t s1) :=
      Finset.mem_image_of_mem _ ha0
    have e2 : HEq (p2 (φ e0) b) (p2 (φ e0) ⟨D2.r (Atlas.lift' A f g t s1 a0),
        (hm2 _).1 hbm⟩) := app_index_heq (p2 (φ e0)) _ _ hb'
    refine e2.trans ((phi_heq' D2.hr hm2 (φ e0) ⟨_, hbm⟩ _).trans ?_)
    refine (φc e0 ⟨a0, ha0⟩ ⟨_, hbm⟩ HEq.rfl).trans ?_
    exact (phi_heq' D1.hr hm1 e0 ⟨a0, ha0⟩ _).symm
  let vE := D1.fib x v
  let v'E := D2.fib x' v'
  have hvE : ∀ (x0 : CornerSpace E.toFlowCategoryDiagram (t.along f)
        (FModule.Strata.top E.X (t.along f) hE))
      (v0 : ↥((ω.O (t.along f) (FModule.Strata.top E.X (t.along f) hE)).fiber x0)),
      HEq x0.val (D1.g x).val → HEq v0 vE → HEq (ω.θ g (t.along f) hE x0 v0) v'E :=
    fun x0 v0 h1 h2 => (hv x0 v0 (h1.trans (D1.g_val x).symm)
      (h2.trans (D1.fib_heq x v))).trans (D2.fib_heq x' v').symm
  let wE := obsEq (R := ℤ) D1.hr hm1 w
  let w'E := obsEq (R := ℤ) D2.hr hm2 w'
  have hlift := Atlas.chartAct'_isRestriction A f g t s1
  have hdimE : GA.dimE (A.atlas (E.gen.triple g (t.along f))
        (E.strataAct g (kappa E f t s1))).atlas.lab
        ((I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1))) =
      GA.dimE (A.atlas (t.along f) (kappa E f t s1)).atlas.lab (I.image D1.r) := by
    have h1 := (TransportOrient.dim_eq D1.hr hm1)
    have h2 := (TransportOrient.dim_eq D2.hr hm2)
    have h3 : GA.dimE (Atlas.chartAtlas A f ((genAction E f).triple g t)
          ((diagram E f).strataAct g s1)).atlas.lab (I.image (Atlas.lift' A f g t s1)) =
        GA.dimE (Atlas.chartAtlas A f t s1).atlas.lab I :=
      dimE_image _ _ _ hlift.1 hlift.2.1 I
    exact h2.symm.trans (h3.trans h1)
  have hpush : PushesTo φE 0 0
      (n := GA.dimE (A.atlas (t.along f) (kappa E f t s1)).atlas.lab (I.image D1.r))
      (m := GA.dimE (A.atlas (E.gen.triple g (t.along f))
        (E.strataAct g (kappa E f t s1))).atlas.lab
        ((I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1)))) wE w'E :=
    pushesTo_forward p1 p2 φ φE (fun u => by
        change p2 (φ (p1.symm (p1 u))) = p2 (φ u)
        rw [p1.symm_apply_apply])
      0 0 0 0 p10 p20 φ0
      (TransportOrient.dim_eq D1.hr hm1).symm (TransportOrient.dim_eq D2.hr hm2).symm
      (dimE_image _ _ _ hlift.1 hlift.2.1 I).symm
      w w' wE w'E (TransportOrient.obsEq_heq D1.hr hm1 w) (TransportOrient.obsEq_heq D2.hr hm2 w')
      hp
  have G := theta_value_at ω g (t.along f) hE (kappa E f t s1) hs1
    (E.strataAct g (kappa E f t s1)) hD2 (D1.g x) (I.image D1.r) (L1.chi y) footE
    ((I.image D1.r).image (A.lift g (t.along f) (kappa E f t s1))) HEq.rfl fE finj fcompat
    (D2.g x') hx'E foot'E φE φEinj φE0 φEc vE v'E hvE wE w'E hpush
  obtain ⟨hf1, hv1⟩ := D1.line I (I.image D1.r) rfl hm1 x y foot v w
  obtain ⟨hf2, hv2⟩ := D2.line _ _ hI.symm hm2 x' (fm y) foot' v' w'
  have hdeg : GA.regDim (Atlas.chartAtlas A f t s1).atlas I =
      GA.regDim (Atlas.chartAtlas A f ((genAction E f).triple g t)
        ((diagram E f).strataAct g s1)).atlas (I.image (Atlas.lift' A f g t s1)) := by
    have r1 := regDim_int (Atlas.chartAtlas A f t s1).atlas I y
    have r2 := regDim_int (Atlas.chartAtlas A f ((genAction E f).triple g t)
      ((diagram E f).strataAct g s1)).atlas _ (fm y)
    have h3 : cornerDim (diagram E f).toFlowCategoryDiagram ((genAction E f).triple g t)
          ((diagram E f).strataAct g s1) =
        cornerDim (diagram E f).toFlowCategoryDiagram t s1 :=
      cornerDim_act (ImplicitAtlas.Full.FA.ResolutionPullback.atlas A f) g t s1
    have h4 : ((GA.dimE (Atlas.chartAtlas A f ((genAction E f).triple g t)
          ((diagram E f).strataAct g s1)).atlas.lab (I.image (Atlas.lift' A f g t s1)) : ℕ) : ℤ) =
        (GA.dimE (Atlas.chartAtlas A f t s1).atlas.lab I : ℤ) := by
      exact_mod_cast dimE_image _ _ _ hlift.1 hlift.2.1 I
    omega
  refine germPush_transport L1 L2 fm fE sq hdeg y _ _ _ ?_
    (Eq.mpr (congrArg (fun z => GermPush fE (L1.chi y) z _) hv1) G)
  refine HEq.trans ?_ (heq_of_eq hv2).symm
  exact TransportOrient.identification_congr _ _ rfl rfl _ _ (heq_of_eq (sq y)) _ _ _ _ HEq.rfl
    _ _ HEq.rfl

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
