import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Unique
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Pinned
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Equivariant
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.Basic

/-!
The action of `H` on the orientation data of every corner atlas of Pardon,
arXiv:1309.2370v6, Definition 7.2.4: by uniqueness of virtual orientation data
(Definition 4.1.3) the action on the thickenings induces, on every stratum, an isomorphism of
orientation sheaves which is computed by every chart.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (obsEq phi phi_zero phi_heq
  obsEq_heq dim_eq memI pullbackOrientation pullbackFiber pullbackIdentification)
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

/-! ### The action on the index sets is bijective -/

theorem triple_of_trans (g : H) (t : FlowTriple P) (x : CornerSlot t)
    (y : CornerSlot (E.gen.triple g t))
    (h : TransSlot (fun z p => E.gen.act z g p) x y) :
    y.triple = E.gen.triple g x.triple := by
  obtain ⟨xpos, ⟨xv, xp⟩, ⟨xw, xq⟩, hxp, hxq, hxa⟩ := x
  obtain ⟨ypos, yp, yq, hyp, hyq, hya⟩ := y
  obtain ⟨h1, h2, h3, h4⟩ := h
  change ypos.m = xpos.m at h1
  have e : ypos = xpos := factorPos_ext h1 fun k l hkl => Fin.ext (h2 k l hkl)
  subst e
  change yp = ⟨xv, E.gen.act xv g xp⟩ at h3
  change yq = ⟨xw, E.gen.act xw g xq⟩ at h4
  subst h3 h4
  change xv = Z.vertex (ypos.face t.σ) at hxp
  change xw = Z.lastVertex (ypos.face t.σ) at hxq
  subst hxp hxq
  rfl

theorem strataAct_inv_heq (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    HEq (E.strataAct g⁻¹ (E.strataAct g s)) s := by
  have h1 : HEq (E.strataAct (g⁻¹ * g) s) (E.strataAct g⁻¹ (E.strataAct g s)) := by
    rw [E.strataAct_mul]
    exact cast_heq _ _
  have h2 : ∀ k : H, k = 1 → HEq (E.strataAct k s) s := by
    intro k hk
    subst hk
    rw [E.strataAct_one]
    exact cast_heq _ _
  exact h1.symm.trans (h2 _ (inv_mul_cancel g))

theorem triple_inv (g : H) (t : FlowTriple P) : E.gen.triple g⁻¹ (E.gen.triple g t) = t := by
  rw [← E.gen.triple_mul, inv_mul_cancel, E.gen.triple_one]

theorem lift_surjective (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    Function.Surjective (A.lift g t s) := by
  intro b
  set c := A.lift g⁻¹ (E.gen.triple g t) (E.strataAct g s) b with hc
  set a := idxCast A (triple_inv g t) (strataAct_inv_heq g t s) c with ha
  refine ⟨a, ?_⟩
  have h1 : TransSlot (fun z p => E.gen.act z g p) a.1.1 (A.lift g t s a).1.1 :=
    (A.lift_spec g t s a).1
  have h2 : TransSlot (fun z p => E.gen.act z g⁻¹ p) b.1.1 c.1.1 :=
    (A.lift_spec g⁻¹ (E.gen.triple g t) (E.strataAct g s) b).1
  have h3 : SlotSame c.1.1 a.1.1 := idxCast_same A _ _ c
  have h2' : TransSlot (fun z p => E.gen.act z g⁻¹ p) b.1.1 a.1.1 :=
    TransSlot.congr (act := fun z p => E.gen.act z g⁻¹ p) h2 (SlotSame.refl _) h3
  have hid : TransSlot (fun (z : Z.cell 0) (p : P.gen z) => p) b.1.1 b.1.1 :=
    ⟨rfl, fun k l hkl => by rw [Fin.ext hkl], (Sigma.eta _).symm, (Sigma.eta _).symm⟩
  have hsame : SlotSame b.1.1 (A.lift g t s a).1.1 := by
    refine transSlot_mul (act₁ := fun z p => E.gen.act z g p)
      (act₂ := fun z p => E.gen.act z g⁻¹ p) (act₁₂ := fun z p => p)
      (fun z p => ?_) hid h2' h1
    show p = E.gen.act z g (E.gen.act z g⁻¹ p)
    rw [← E.gen.act_mul, mul_inv_cancel, E.gen.act_one]
  have hslot : (A.lift g t s a).1.1 = b.1.1 := (SlotSame.eq hsame).symm
  have hlab : HEq (A.lift g t s a).2 b.2 := by
    refine (A.lift_spec g t s a).2.trans ?_
    have hac : HEq a.2 c.2 := idxCast_heq A _ _ c
    have hcb : HEq c.2 (A.barAct g⁻¹ b.1.1.triple b.2) :=
      (A.lift_spec g⁻¹ (E.gen.triple g t) (E.strataAct g s) b).2
    have htr : a.1.1.triple = E.gen.triple g⁻¹ b.1.1.triple := by
      have h := triple_of_trans g⁻¹ (E.gen.triple g t) b.1.1 c.1.1 h2
      have e : c.1.1.triple = a.1.1.triple := by
        have key : ∀ (T T' : FlowTriple P) (hT : T = T') (x : CornerSlot T) (x' : CornerSlot T'),
            SlotSame x x' → x.triple = x'.triple := by
          intro T T' hT x x' hxx
          subst hT
          rw [SlotSame.eq hxx]
        exact key _ _ (triple_inv g t) _ _ h3
      rw [← e]
      exact h
    refine (barAct_base_congr A g htr (hac.trans hcb)).trans ?_
    refine (A.barAct_mul g g⁻¹ b.1.1.triple b.2).symm.trans ?_
    have h1' : ∀ k : H, k = 1 → HEq (A.barAct k b.1.1.triple b.2) b.2 := by
      intro k hk
      subst hk
      exact A.barAct_one _ _
    exact h1' _ (mul_inv_cancel g)
  have key : ∀ u v : cornerIndex E.toFlowCategoryDiagram A.index (E.gen.triple g t)
      (E.strataAct g s), u.1.1 = v.1.1 → HEq u.2 v.2 → u = v := by
    rintro ⟨⟨u1, hu⟩, u2⟩ ⟨⟨v1, hv⟩, v2⟩ e1 e2
    change u1 = v1 at e1
    subst e1
    change HEq u2 v2 at e2
    rw [eq_of_heq e2]
  exact key _ _ hslot hlab

/-- The action on the index sets of `A_{≥ s}`. -/
def liftEquiv (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    cornerIndex E.toFlowCategoryDiagram A.index t s ≃
      cornerIndex E.toFlowCategoryDiagram A.index (E.gen.triple g t) (E.strataAct g s) :=
  Equiv.ofBijective (A.lift g t s)
    ⟨(A.chartAct_isRestriction g t s).1, lift_surjective A g t s⟩

/-! ### The action on the closed strata as a homeomorphism -/

theorem act_level (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (x : CornerSpace E.toFlowCategoryDiagram t s) :
    (E.stratification (E.gen.triple g t)).level (E.act g t x.val) ≤ E.strataAct g s := by
  rw [E.strataAct_level]
  exact E.strataAct_mono g x.property

/-- The point of the translated closed stratum. -/
def actPt (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (x : CornerSpace E.toFlowCategoryDiagram t s) :
    CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t) (E.strataAct g s) :=
  ⟨E.act g t x.val, act_level g t s x⟩

def spaceCongr {ι X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι]
    {d : ℤ} (B : GA.Atlas X ι d) {I J : Finset ι} (h : I = J) :
    B.charts.space I ≃ₜ B.charts.space J := by
  subst h
  exact Homeomorph.refl _

theorem spaceCongr_heq {ι X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (B : GA.Atlas X ι d) {I J : Finset ι} (h : I = J)
    (y : B.charts.space I) : HEq (spaceCongr B h y) y := by
  subst h
  rfl

def actHomeo (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    CornerSpace E.toFlowCategoryDiagram t s ≃ₜ
      CornerSpace E.toFlowCategoryDiagram (E.gen.triple g t) (E.strataAct g s) :=
  ((A.atlas t s).atlas.base.trans ((A.chartAct g t s ∅).trans
    (spaceCongr (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas
      (Finset.image_empty (A.lift g t s))))).trans
    (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.base.symm

theorem actHomeo_apply (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (x : CornerSpace E.toFlowCategoryDiagram t s) : actHomeo A g t s x = actPt g t s x := by
  have h := (A.chartAct_isRestriction g t s).2.2.2.2.2.2.2.2.2.2 x (actPt g t s x) rfl
  have e : spaceCongr (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas
      (Finset.image_empty (A.lift g t s))
      (A.chartAct g t s ∅ ((A.atlas t s).atlas.base x)) =
      (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.base (actPt g t s x) :=
    eq_of_heq ((spaceCongr_heq _ _ _).trans h)
  show (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.base.symm _ = _
  refine (congrArg _ e).trans ?_
  exact (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.base.symm_apply_apply _

theorem isRestriction (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    IsRestriction (A.atlas t s).atlas.toPre
      (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.toPre (liftEquiv A g t s)
      (fun x y => y = actHomeo A g t s x) (A.chartAct g t s) := by
  have hr := A.chartAct_isRestriction g t s
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, fun x => ⟨_, rfl⟩,
    fun y => ⟨(actHomeo A g t s).symm y, ((actHomeo A g t s).apply_symm_apply y).symm⟩,
    fun x y hxy => hr.2.2.2.2.2.2.2.2.2.2 x y ?_⟩
  rw [hxy, actHomeo_apply]
  rfl

include A in
theorem stratumDim_act (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    cornerDim E.toFlowCategoryDiagram t s =
      cornerDim E.toFlowCategoryDiagram (E.gen.triple g t) (E.strataAct g s) :=
  (ResolutionPullback.Orient.cornerDim_act A g t s).symm

/-- The additive equivalence underlying a linear one, for whatever module structures it has. -/
def addEquivOfLinear {R M N : Type} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    {_ : Module R M} {_ : Module R N} (f : M ≃ₗ[R] N) : M ≃+ N where
  toFun := f
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
  map_add' := f.map_add

/-! ### The action on the orientation sheaves of every stratum -/

variable (c : CornerAtlas.CoherentOrientationCore A.toCornerAtlas)

theorem exists_fiberAct (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    ∃ φ : (c.O t s).openModule.Hom
        (pullbackOrientation (actHomeo A g t s)
          (c.O (E.gen.triple g t) (E.strataAct g s))).openModule,
      IsIso φ ∧ GA.RespectsOrientation (c.isOrientation t s)
        (pullbackIdentification (isRestriction A g t s) (stratumDim_act A g t s)
          (c.O (E.gen.triple g t) (E.strataAct g s))
          (c.isOrientation (E.gen.triple g t) (E.strataAct g s))) φ :=
  (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.orientationUniqueIsomorphism
    _ _ _ (A.atlas t s).atlas ℤ (c.O t s) _ (c.isOrientation t s) _
    (c.orientationCompatible t s)
    (ResolutionPullback.TransportOrient.compatible_pullback (isRestriction A g t s)
      (stratumDim_act A g t s) _ _
      (c.orientationCompatible (E.gen.triple g t) (E.strataAct g s)))).exists

def fiberHom (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    (c.O t s).openModule.Hom
      (pullbackOrientation (actHomeo A g t s)
        (c.O (E.gen.triple g t) (E.strataAct g s))).openModule :=
  Classical.choose (exists_fiberAct A c g t s)

instance fiberHom_iso (g : H) (t : FlowTriple P) (s : E.X.Strata t) :
    IsIso (fiberHom A c g t s) :=
  (Classical.choose_spec (exists_fiberAct A c g t s)).1

/-- The action on the fibres of the orientation sheaf of the stratum `s`. -/
def fiberAct (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (x : CornerSpace E.toFlowCategoryDiagram t s) :
    (c.O t s).fiber x ≃+
      (c.O (E.gen.triple g t) (E.strataAct g s)).fiber (actHomeo A g t s x) :=
  (addEquivOfLinear (GA.OrientationSystem.fiberIso (fiberHom A c g t s) x).toLinearEquiv).trans
    (addEquivOfLinear (pullbackFiber (R := ℤ) (actHomeo A g t s)
      (c.O (E.gen.triple g t) (E.strataAct g s)) x))

/-- The map of regular loci and of their orientation lines given by the action. -/
def actIso (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s)) :
    ResolutionPullback.Orient.LineIso (A.atlas t s).atlas I
      (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas (I.image (liftEquiv A g t s)) :=
  ResolutionPullback.Orient.LineIso.ofRestriction (isRestriction A g t s) (stratumDim_act A g t s) I
    (I.image (liftEquiv A g t s)) rfl

theorem actIso_chi_val (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s))
    (y : (A.atlas t s).atlas.Regular I) :
    ((actIso A g t s I).chi y).val = A.chartAct g t s I y.val :=
  eq_of_heq (ResolutionPullback.Orient.LineIso.ofRestriction_chi (isRestriction A g t s)
    (stratumDim_act A g t s) I _ rfl y)

/-- The identification of the obstruction spaces given by the action. -/
def actObs (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s)) :
    GA.E (A.atlas t s).atlas.lab I ≃ₜ
      GA.E (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.lab
        (I.image (liftEquiv A g t s)) :=
  phi (isRestriction A g t s) (memI I)

theorem actObs_zero (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s)) : actObs A g t s I 0 = 0 :=
  phi_zero _ _

theorem actObs_heq (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s))
    (w : GA.E (A.atlas t s).atlas.lab I) (a : ↥I)
    (ha : liftEquiv A g t s a.1 ∈ I.image (liftEquiv A g t s)) :
    HEq (actObs A g t s I w ⟨liftEquiv A g t s a.1, ha⟩) (w a) :=
  phi_heq _ _ w a

/-- The identification of the obstruction lines given by the action. -/
def actLine (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s)) :
    GA.ObsLine (A.atlas t s).atlas.lab I ℤ ≃+
      GA.ObsLine (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.lab
        (I.image (liftEquiv A g t s)) ℤ :=
  addEquivOfLinear (obsEq (R := ℤ) (isRestriction A g t s) (memI I))

theorem actLine_pushes (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s))
    (w : GA.ObsLine (A.atlas t s).atlas.lab I ℤ) :
    PushesTo (⟨actObs A g t s I, (actObs A g t s I).continuous⟩ : C(_, _)) 0 0
      (n := GA.dimE (A.atlas t s).atlas.lab I)
      (m := GA.dimE (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.lab
        (I.image (liftEquiv A g t s))) w (actLine A g t s I w) := fun _ =>
  (obsEq_heq (isRestriction A g t s) (memI I) w).symm

/-- The action on the fibres is computed by every chart. -/
theorem actIso_line (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s))
    (x : CornerSpace E.toFlowCategoryDiagram t s) (y : (A.atlas t s).atlas.Regular I)
    (hf : GA.Foot (A.atlas t s).atlas.transitions ∅ I y.val ((A.atlas t s).atlas.base x)) :
    ∃ hf' : GA.Foot (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.transitions ∅
        (I.image (liftEquiv A g t s)) ((actIso A g t s I).chi y).val
        ((A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.base (actHomeo A g t s x)),
      ∀ (v : (c.O t s).fiber x) (w : GA.ObsLine (A.atlas t s).atlas.lab I ℤ),
        (actIso A g t s I).line y (c.isOrientation t s I x y hf v w) =
          c.isOrientation (E.gen.triple g t) (E.strataAct g s) (I.image (liftEquiv A g t s))
            (actHomeo A g t s x) ((actIso A g t s I).chi y) hf' (fiberAct A c g t s x v)
            (actLine A g t s I w) := by
  have key : ∀ (v : (c.O t s).fiber x) (w : GA.ObsLine (A.atlas t s).atlas.lab I ℤ),
      ∃ hf' : GA.Foot (A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.transitions ∅
          (I.image (liftEquiv A g t s)) ((actIso A g t s I).chi y).val
          ((A.atlas (E.gen.triple g t) (E.strataAct g s)).atlas.base (actHomeo A g t s x)),
        (actIso A g t s I).line y (c.isOrientation t s I x y hf v w) =
          c.isOrientation (E.gen.triple g t) (E.strataAct g s) (I.image (liftEquiv A g t s))
            (actHomeo A g t s x) ((actIso A g t s I).chi y) hf' (fiberAct A c g t s x v)
            (actLine A g t s I w) := by
    intro v w
    obtain ⟨hf', e⟩ := ResolutionPullback.Orient.LineIso.ofRestriction_ident
      (isRestriction A g t s) (stratumDim_act A g t s) I (I.image (liftEquiv A g t s)) rfl (memI I)
      (c.O (E.gen.triple g t) (E.strataAct g s))
      (c.isOrientation (E.gen.triple g t) (E.strataAct g s)) x y hf
      (GA.OrientationSystem.fiberMap (O := c.O t s)
        (O' := pullbackOrientation (actHomeo A g t s)
          (c.O (E.gen.triple g t) (E.strataAct g s))) (fiberHom A c g t s) x v) w
    refine ⟨hf', ?_⟩
    have hr := (Classical.choose_spec (exists_fiberAct A c g t s)).2 I x y hf v
    refine Eq.trans ?_ e
    exact congrArg (fun F => (actIso A g t s I).line y (F w)) hr.symm
  obtain ⟨hf', -⟩ := key 0 0
  exact ⟨hf', fun v w => (key v w).2⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
end
