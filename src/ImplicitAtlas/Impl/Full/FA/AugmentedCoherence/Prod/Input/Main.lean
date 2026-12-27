/-
XT3_FLOER_AUG_PROD_INPUT: the product input data of (7.3.6).

Pardon, arXiv:1309.2370v6, Definitions 6.3.1–6.3.2 (product implicit atlas and exterior product)
and 7.2.4 (iii) (the product atlas is a subatlas of the atlas of the glued simplex).  The product
atlas and its exterior product are those of Definitions 6.3.1–6.3.2.  The identification with the
subatlas of `A(σ,p,r)_{≥ u × u'}` on `X_{≤ s × s'}` is the one of Definition 7.2.4 (iii), composed
with the chart identifications of the exterior product; it is the identity on the covering groups
and on the obstruction spaces.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Input.Order
import ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.Projections
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Basic
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset

open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdInput

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Transport of chart data along equalities of index sets -/

section Cast

variable {ι : Type} [DecidableEq ι] {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)

theorem spaceCast_heq {I J : Finset ι} (e : I = J) (x : C.space I) :
    HEq (spaceCast C e x) x := by
  subst e
  rfl

theorem act_heq {I J : Finset ι} (e : I = J) (g : GA.Gamma L I) (g' : GA.Gamma L J)
    (hg : ∀ (b : ι) (hI : b ∈ I) (hJ : b ∈ J), HEq (g ⟨b, hI⟩) (g' ⟨b, hJ⟩))
    (x : C.space I) (x' : C.space J) (hx : HEq x x') : HEq (C.act I g x) (C.act J g' x') := by
  subst e
  cases eq_of_heq hx
  have : g = g' := funext fun b => eq_of_heq (hg b.1 b.2 b.2)
  subst this
  rfl

theorem coord_eq_of_heq {I J : Finset ι} (e : I = J) (b : ι) (hI : b ∈ I) (hJ : b ∈ J)
    (x : C.space I) (x' : C.space J) (hx : HEq x x') :
    C.coord I ⟨b, hI⟩ x = C.coord J ⟨b, hJ⟩ x' := by
  subst e
  cases eq_of_heq hx
  rfl

theorem reg_of_heq {I J : Finset ι} (e : I = J) (x : C.space I) (x' : C.space J) (hx : HEq x x')
    (h : x ∈ C.reg I) : x' ∈ C.reg J := by
  subst e
  cases eq_of_heq hx
  exact h

theorem foot_of_heq (P : GA.Footprints C) {I I' J J' : Finset ι} (eI : I = I') (eJ : J = J')
    (y : C.space J) (x : C.space I) (y' : C.space J') (x' : C.space I') (hy : HEq y y')
    (hx : HEq x x') (h : GA.Foot P I J y x) : GA.Foot P I' J' y' x' := by
  subst eI eJ
  cases eq_of_heq hy
  cases eq_of_heq hx
  exact h

end Cast

/-! ### The index set of a product atlas -/

section Index

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

theorem disjSum_eq_productIndex (I : Finset ι) (J : Finset κ) :
    I.disjSum J = productIndex I J := by
  ext x
  cases x <;> simp [productIndex]

theorem productIndex_toLeft_toRight (I : Finset (ι ⊕ κ)) :
    productIndex I.toLeft I.toRight = I := by
  rw [← disjSum_eq_productIndex]
  exact Finset.toLeft_disjSum_toRight

theorem toLeft_productIndex (I : Finset ι) (J : Finset κ) : (productIndex I J).toLeft = I := by
  rw [← disjSum_eq_productIndex]
  exact Finset.toLeft_disjSum

theorem toRight_productIndex (I : Finset ι) (J : Finset κ) : (productIndex I J).toRight = J := by
  rw [← disjSum_eq_productIndex]
  exact Finset.toRight_disjSum

theorem inl_mem_productIndex {I : Finset ι} {J : Finset κ} {a : ι} (ha : a ∈ I) :
    Sum.inl a ∈ productIndex I J :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)

theorem inr_mem_productIndex {I : Finset ι} {J : Finset κ} {b : κ} (hb : b ∈ J) :
    Sum.inr b ∈ productIndex I J :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)

theorem mem_of_inl_mem_productIndex {I : Finset ι} {J : Finset κ} {a : ι}
    (ha : Sum.inl a ∈ productIndex I J) : a ∈ I := by
  simpa [productIndex] using ha

theorem mem_of_inr_mem_productIndex {I : Finset ι} {J : Finset κ} {b : κ}
    (hb : Sum.inr b ∈ productIndex I J) : b ∈ J := by
  simpa [productIndex] using hb

end Index

/-! ### Identification of a product of closed strata with a subatlas -/

section Abstract

variable {XA XB XC SAt SBt SCt : Type} [TopologicalSpace XA] [CompactSpace XA] [T2Space XA]
  [TopologicalSpace XB] [CompactSpace XB] [T2Space XB] [TopologicalSpace XC] [CompactSpace XC]
  [T2Space XC] [PartialOrder SAt] [Fintype SAt] [PartialOrder SBt] [Fintype SBt] [PartialOrder SCt]
  [Fintype SCt] {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [DecidableEq μ] [Fintype μ] {dA dB dC : ℤ}
  (SA : StratifiedAtlas XA SAt ι dA) (SB : StratifiedAtlas XB SBt κ dB)
  (SC : StratifiedAtlas XC SCt μ dC) (hvA : ClosedStratumValid SA) (hvB : ClosedStratumValid SB)
  (hvC : ClosedStratumValid SC) (sa : SAt) (sb : SBt) (sc : SCt) (f : ι ⊕ κ → μ)
  (r : XA × XB → XC → Prop)
  (h : ∀ (I : Finset ι) (J : Finset κ),
    SA.atlas.charts.space I × SB.atlas.charts.space J ≃ₜ
      SC.atlas.charts.space ((I.disjSum J).image f))
  (hr : IsRestrictionOfProd SA.atlas.toPre SB.atlas.toPre SC.atlas.toPre f r h)
  (hlevel : ∀ (I : Finset ι) (J : Finset κ) (y₁ : (closedAtlas SA hvA sa).charts.space I)
    (y₂ : (closedAtlas SB hvB sb).charts.space J), SC.chartLevel _ (h I J (y₁.1, y₂.1)) ≤ sc)

include hr hlevel in
/-- The image of the two index sets is a subatlas on the closed stratum: the products of the
atlases of the factors cover it. -/
theorem isSubatlas_prod
    (hsurj : ∀ x : XC, SC.baseStrata.level x ≤ sc → ∃ (x₁ : XA) (x₂ : XB),
      SA.baseStrata.level x₁ ≤ sa ∧ SB.baseStrata.level x₂ ≤ sb ∧ r (x₁, x₂) x) :
    GA.IsSubatlas (closedAtlas SC hvC sc) (Set.range f) := by
  intro x
  obtain ⟨x₁, x₂, h1, h2, hx⟩ := hsurj x.1 x.2
  obtain ⟨I, y₁, hy₁, hf₁⟩ := (closedAtlas SA hvA sa).covering ⟨x₁, h1⟩
  obtain ⟨J, y₂, hy₂, hf₂⟩ := (closedAtlas SB hvB sb).covering ⟨x₂, h2⟩
  obtain ⟨-, -, -, -, -, -, -, hreg, -, hfoot, -, -, hbase⟩ := hr
  refine ⟨(I.disjSum J).image f, ?_, ⟨h I J (y₁.1, y₂.1), hlevel I J y₁ y₂⟩, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact ⟨a, rfl⟩
  · exact (hreg I J (y₁.1, y₂.1)).1 ⟨hy₁, hy₂⟩
  · refine (foot_closed SC hvC sc _ _ _ _).2 ?_
    have k1 := (foot_closed SA hvA sa _ _ _ _).1 hf₁
    have k2 := (foot_closed SB hvB sb _ _ _ _).1 hf₂
    have k3 := (hfoot ∅ I ∅ J (y₁.1, y₂.1) (SA.atlas.base x₁, SB.atlas.base x₂)).1 ⟨k1, k2⟩
    have e : ((∅ : Finset ι).disjSum (∅ : Finset κ)).image f = ∅ := by simp
    exact foot_of_heq SC.atlas.charts SC.atlas.transitions e rfl _ _ _ _ HEq.rfl
      (hbase (x₁, x₂) x.1 hx) k3

variable (P : GA.Atlas (↥(closedStratum SA.baseStrata sa) × ↥(closedStratum SB.baseStrata sb))
    (ι ⊕ κ) (SA.baseStrata.dim sa + SB.baseStrata.dim sb))
  (chart : ∀ (I : Finset ι) (J : Finset κ), P.charts.space (productIndex I J) ≃ₜ
    (closedAtlas SA hvA sa).charts.space I × (closedAtlas SB hvB sb).charts.space J)
  (hc : IsProductCharts (closedAtlas SA hvA sa) (closedAtlas SB hvB sb) P chart)

/-- The identification of Definition 7.2.4 (iii) on the thickenings of the product atlas. -/
def core (I : Finset ι) (J : Finset κ) (z : P.charts.space (productIndex I J)) :
    SC.atlas.charts.space ((I.disjSum J).image f) :=
  h I J ((chart I J z).1.1, (chart I J z).2.1)

theorem continuous_core (I : Finset ι) (J : Finset κ) :
    Continuous (core SA SB SC hvA hvB sa sb f h P chart I J) :=
  (h I J).continuous.comp
    ((continuous_subtype_val.comp (continuous_fst.comp (chart I J).continuous)).prod_mk
      (continuous_subtype_val.comp (continuous_snd.comp (chart I J).continuous)))

theorem core_heq {I I' : Finset ι} {J J' : Finset κ} (eI : I = I') (eJ : J = J')
    (z : P.charts.space (productIndex I J)) (z' : P.charts.space (productIndex I' J'))
    (hz : HEq z z') : HEq (core SA SB SC hvA hvB sa sb f h P chart I J z)
      (core SA SB SC hvA hvB sa sb f h P chart I' J' z') := by
  subst eI eJ
  cases eq_of_heq hz
  rfl

theorem image_eq_upSet (hinj : Function.Injective f) (I : Finset (ι ⊕ κ))
    (K : Finset ↥(Set.range f)) (hIK : ∀ a, a ∈ I ↔ Equiv.ofInjective f hinj a ∈ K) :
    (I.toLeft.disjSum I.toRight).image f = GA.upSet (Set.range f) K := by
  rw [Finset.toLeft_disjSum_toRight]
  ext b
  rw [Finset.mem_image, GA.mem_upSet]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, (hIK a).1 ha⟩
  · rintro ⟨⟨a, rfl⟩, hb⟩
    exact ⟨a, (hIK a).2 hb, rfl⟩

variable (hS : GA.RestrictionValid (closedAtlas SC hvC sc) (Set.range f))

include hr hlevel in
/-- The chart maps of the identification. -/
def chartMap (I : Finset (ι ⊕ κ)) (K : Finset ↥(Set.range f))
    (hIK : ∀ a, a ∈ I ↔ Equiv.ofInjective f hr.1 a ∈ K) :
    C(P.charts.space I, ((closedAtlas SC hvC sc).restrict (Set.range f) hS).charts.space K) where
  toFun y :=
    ⟨spaceCast SC.atlas.charts (image_eq_upSet f hr.1 I K hIK)
        (core SA SB SC hvA hvB sa sb f h P chart I.toLeft I.toRight
          (spaceCast P.charts (productIndex_toLeft_toRight I).symm y)),
      (chartLevel_spaceCast SC (image_eq_upSet f hr.1 I K hIK) _).le.trans (hlevel _ _ _ _)⟩
  continuous_toFun :=
    Continuous.subtype_mk ((spaceCast SC.atlas.charts _).continuous.comp
      ((continuous_core SA SB SC hvA hvB sa sb f h P chart _ _).comp
        (spaceCast P.charts _).continuous)) _

theorem chartMap_heq (I : Finset ι) (J : Finset κ) (K : Finset ↥(Set.range f))
    (hIK : ∀ a, a ∈ productIndex I J ↔ Equiv.ofInjective f hr.1 a ∈ K)
    (z : P.charts.space (productIndex I J)) :
    HEq (chartMap SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
        (productIndex I J) K hIK z).1
      (core SA SB SC hvA hvB sa sb f h P chart I J z) :=
  (spaceCast_heq SC.atlas.charts _ _).trans
    (core_heq SA SB SC hvA hvB sa sb f h P chart (toLeft_productIndex I J)
      (toRight_productIndex I J) _ _ (spaceCast_heq P.charts _ _))

include hr hc in
theorem lab_eq (a : ι ⊕ κ) : labelAt P.lab a = labelAt SC.atlas.lab (f a) := by
  rw [hc.lab]
  cases a with
  | inl a => exact (hr.2.1 a).symm
  | inr b => exact (hr.2.2.1 b).symm

/-- The identification is the identity on the covering groups and obstruction spaces. -/
def labelIso : LabelIso P.lab ((closedAtlas SC hvC sc).restrict (Set.range f) hS).lab where
  idx := Equiv.ofInjective f hr.1
  gam a := Classical.choose
    (indexLabel_iso (lab_eq SA SB SC hvA hvB sa sb f r h hr P chart hc a))
  obs a := Classical.choose (Classical.choose_spec
    (indexLabel_iso (lab_eq SA SB SC hvA hvB sa sb f r h hr P chart hc a)))
  obs_act a g v := (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso (lab_eq SA SB SC hvA hvB sa sb f r h hr P chart hc a)))).2.2 g v

theorem labelIso_gam_heq (a : ι ⊕ κ) (g : P.lab.Γ a) :
    HEq ((labelIso SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS).gam a g) g :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso (lab_eq SA SB SC hvA hvB sa sb f r h hr P chart hc a)))).1 g

theorem labelIso_obs_heq (a : ι ⊕ κ) (v : P.lab.E a) :
    HEq ((labelIso SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS).obs a v) v :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso (lab_eq SA SB SC hvA hvB sa sb f r h hr P chart hc a)))).2.1 v

include hr hc hlevel in
/-- **Definitions 6.3.1 and 7.2.4 (iii)**: the product atlas of the closed strata is identified,
as a map of atlases, with the subatlas of the atlas of the closed product stratum. -/
def atlasMap (hdim : SA.baseStrata.dim sa + SB.baseStrata.dim sb = SC.baseStrata.dim sc) :
    AtlasMap P ((closedAtlas SC hvC sc).restrict (Set.range f) hS) where
  __ := labelIso SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS
  dim_eq := hdim
  chart I K hIK := chartMap SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS I K hIK
  chart_act I K hIK g x := by
    obtain ⟨I1, J1, rfl⟩ : ∃ I1 J1, I = productIndex I1 J1 :=
      ⟨I.toLeft, I.toRight, (productIndex_toLeft_toRight I).symm⟩
    have e : (I1.disjSum J1).image f = GA.upSet (Set.range f) K := by
      have := image_eq_upSet f hr.1 (productIndex I1 J1) K hIK
      rwa [toLeft_productIndex, toRight_productIndex] at this
    set ψ := (labelIso SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS).fin
      (productIndex I1 J1) K hIK with hψ
    have hΓl : ∀ a : ι, P.lab.Γ (Sum.inl a) = SA.atlas.lab.Γ a := fun a => by
      rw [hc.lab]
      rfl
    have hΓr : ∀ b : κ, P.lab.Γ (Sum.inr b) = SB.atlas.lab.Γ b := fun b => by
      rw [hc.lab]
      rfl
    let g1 : GA.Gamma (closedAtlas SA hvA sa).lab I1 := fun a =>
      cast (hΓl a.1) (g ⟨Sum.inl a.1, inl_mem_productIndex a.2⟩)
    let g2 : GA.Gamma (closedAtlas SB hvB sb).lab J1 := fun b =>
      cast (hΓr b.1) (g ⟨Sum.inr b.1, inr_mem_productIndex b.2⟩)
    let g' : GA.Gamma SC.atlas.lab ((I1.disjSum J1).image f) := fun b =>
      GA.gammaUp (gamEq ψ g) ⟨b.1, e ▸ b.2⟩
    have hg1 : ∀ a : ↥I1, HEq (g' ⟨f (Sum.inl a.1),
        Finset.mem_image_of_mem f (Finset.inl_mem_disjSum.mpr a.2)⟩) (g1 a) := by
      intro a
      have k := gamEq_apply ψ g ⟨Sum.inl a.1, inl_mem_productIndex a.2⟩
      change HEq (gamEq ψ g (ψ.idx ⟨Sum.inl a.1, inl_mem_productIndex a.2⟩)) (g1 a)
      rw [k]
      exact (labelIso_gam_heq SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS _ _).trans
        (cast_heq _ _).symm
    have hg2 : ∀ b : ↥J1, HEq (g' ⟨f (Sum.inr b.1),
        Finset.mem_image_of_mem f (Finset.inr_mem_disjSum.mpr b.2)⟩) (g2 b) := by
      intro b
      have k := gamEq_apply ψ g ⟨Sum.inr b.1, inr_mem_productIndex b.2⟩
      change HEq (gamEq ψ g (ψ.idx ⟨Sum.inr b.1, inr_mem_productIndex b.2⟩)) (g2 b)
      rw [k]
      exact (labelIso_gam_heq SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS _ _).trans
        (cast_heq _ _).symm
    have hch := hc.act I1 J1 g g1 g2 (fun a ha ha' => (cast_heq _ _).symm)
      (fun b hb hb' => (cast_heq _ _).symm) x
    have key : core SA SB SC hvA hvB sa sb f h P chart I1 J1
          (P.charts.act (productIndex I1 J1) g x) =
        SC.atlas.charts.act ((I1.disjSum J1).image f) g'
          (core SA SB SC hvA hvB sa sb f h P chart I1 J1 x) := by
      unfold core
      rw [hch]
      exact hr.2.2.2.1 I1 J1 g1 g2 g' hg1 hg2 (chart I1 J1 x).1.1 (chart I1 J1 x).2.1
    apply Subtype.ext
    refine eq_of_heq ((chartMap_heq SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
      I1 J1 K hIK _).trans ((heq_of_eq key).trans ?_))
    exact act_heq SC.atlas.charts e g' (GA.gammaUp (gamEq ψ g)) (fun _ _ _ => HEq.rfl) _ _
      (chartMap_heq SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS I1 J1 K hIK x).symm
  chart_coord I K hIK a x := by
    obtain ⟨I1, J1, rfl⟩ : ∃ I1 J1, I = productIndex I1 J1 :=
      ⟨I.toLeft, I.toRight, (productIndex_toLeft_toRight I).symm⟩
    have e : (I1.disjSum J1).image f = GA.upSet (Set.range f) K := by
      have := image_eq_upSet f hr.1 (productIndex I1 J1) K hIK
      rwa [toLeft_productIndex, toRight_productIndex] at this
    obtain ⟨a, ha⟩ := a
    have hmem : f a ∈ (I1.disjSum J1).image f := by
      rw [disjSum_eq_productIndex]
      exact Finset.mem_image_of_mem f ha
    have hmem' : f a ∈ GA.upSet (Set.range f) K := e ▸ hmem
    change SC.atlas.charts.coord (GA.upSet (Set.range f) K) ⟨f a, hmem'⟩
        (chartMap SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
          (productIndex I1 J1) K hIK x).1 =
      (labelIso SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS).obs a
        (P.charts.coord (productIndex I1 J1) ⟨a, ha⟩ x)
    refine (coord_eq_of_heq SC.atlas.charts e.symm (f a) hmem' hmem _
      (core SA SB SC hvA hvB sa sb f h P chart I1 J1 x)
      (chartMap_heq SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
        I1 J1 K hIK x)).trans (eq_of_heq (HEq.trans ?_
      (labelIso_obs_heq SA SB SC hvA hvB hvC sa sb sc f r h hr P chart hc hS a _).symm))
    cases a with
    | inl a =>
      have ha1 : a ∈ I1 := mem_of_inl_mem_productIndex ha
      exact (hr.2.2.2.2.1 I1 J1 ⟨a, ha1⟩ ((chart I1 J1 x).1.1, (chart I1 J1 x).2.1)).trans
        (hc.coord_left I1 J1 x a ha1 ha).symm
    | inr b =>
      have hb1 : b ∈ J1 := mem_of_inr_mem_productIndex ha
      exact (hr.2.2.2.2.2.1 I1 J1 ⟨b, hb1⟩ ((chart I1 J1 x).1.1, (chart I1 J1 x).2.1)).trans
        (hc.coord_right I1 J1 x b hb1 ha).symm
  chart_reg I K hIK x hx := by
    obtain ⟨I1, J1, rfl⟩ : ∃ I1 J1, I = productIndex I1 J1 :=
      ⟨I.toLeft, I.toRight, (productIndex_toLeft_toRight I).symm⟩
    have e : (I1.disjSum J1).image f = GA.upSet (Set.range f) K := by
      have := image_eq_upSet f hr.1 (productIndex I1 J1) K hIK
      rwa [toLeft_productIndex, toRight_productIndex] at this
    have h1 := (hc.reg I1 J1 x).1 hx
    have h2 := (hr.2.2.2.2.2.2.2.1 I1 J1 ((chart I1 J1 x).1.1, (chart I1 J1 x).2.1)).1 h1
    exact reg_of_heq SC.atlas.charts e (core SA SB SC hvA hvB sa sb f h P chart I1 J1 x) _
      (chartMap_heq SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
        I1 J1 K hIK x).symm h2
  chart_foot I K hIK J M hJM y x hf := by
    obtain ⟨I1, J1, rfl⟩ : ∃ I1 J1, I = productIndex I1 J1 :=
      ⟨I.toLeft, I.toRight, (productIndex_toLeft_toRight I).symm⟩
    obtain ⟨I2, J2, rfl⟩ : ∃ I2 J2, J = productIndex I2 J2 :=
      ⟨J.toLeft, J.toRight, (productIndex_toLeft_toRight J).symm⟩
    have eK : (I1.disjSum J1).image f = GA.upSet (Set.range f) K := by
      have := image_eq_upSet f hr.1 (productIndex I1 J1) K hIK
      rwa [toLeft_productIndex, toRight_productIndex] at this
    have eM : (I2.disjSum J2).image f = GA.upSet (Set.range f) M := by
      have := image_eq_upSet f hr.1 (productIndex I2 J2) M hJM
      rwa [toLeft_productIndex, toRight_productIndex] at this
    have h1 := (hc.foot I1 J1 I2 J2 y x).1 hf
    have h2 := (hr.2.2.2.2.2.2.2.2.2.1 I1 I2 J1 J2
      ((chart I2 J2 y).1.1, (chart I2 J2 y).2.1) ((chart I1 J1 x).1.1, (chart I1 J1 x).2.1)).1
      ⟨(foot_closed SA hvA sa _ _ _ _).1 h1.1, (foot_closed SB hvB sb _ _ _ _).1 h1.2⟩
    have h3 := foot_of_heq SC.atlas.charts SC.atlas.transitions eK eM _ _ _ _
      (chartMap_heq SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
        I2 J2 M hJM y).symm
      (chartMap_heq SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
        I1 J1 K hIK x).symm h2
    exact foot_restrict _ (closedAtlas SC hvC sc).transitions (Set.range f) _ _
      ((foot_closed SC hvC sc _ _
        (chartMap SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
          (productIndex I2 J2) M hJM y)
        (chartMap SA SB SC hvA hvB hvC sa sb sc f r h hr hlevel P chart hS
          (productIndex I1 J1) K hIK x)).2 h3)

end Abstract

/-! ### The product input data -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}

/-- The stratum of a product point (Definition 7.1.2 (iii)). -/
theorem level_prodMap {T U V : FlowTriple P} (d : ProdDatum T U V) (x : ↥(D.X.obj U))
    (y : ↥(D.X.obj V)) :
    (D.stratification T).level (D.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (D.X.obj U) (D.X.obj V)).symm (x, y))) =
      prodStratum D.X d ((D.stratification U).level x) ((D.stratification V).level y) := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  have e : D.X.toFModuleData.prodMap ⟨k, q, hl, hr, rfl, rfl⟩ =
      D.X.toFModuleData.prod T k q hl hr := by
    simp [FModuleData.prodMap]
  rw [e]
  exact D.level_prod T k q hl hr x y

/-- **(7.3.6)**: the product atlases `A_{≥ u₁} ⊔ A_{≥ u₂} ⊆ A_{≥ u₁ × u₂}` on the closed strata,
with their exterior products, exist for every augmentation datum. -/
theorem productInput_nonempty {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type}
    [CommRing R] (data : AugmentedFlow.AugmentationData A R) {T U V : FlowTriple P}
    (d : ProdDatum T U V) : Nonempty (AugmentedFlow.ProductInput data d) := by
  have E : ∀ (s u : D.X.Strata U) (s' u' : D.X.Strata V) (h : s ≤ u) (h' : s' ≤ u'), _ :=
    fun s u s' u' h h' => VirtualCycle.productExteriorProduct
      ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.proved
      (closedA data U h) (closedA data V h') R (data.units U u) (data.units V u')
  choose Pa hP hpd _hdef Tx _hT using E
  have hlevel : ∀ (s u : D.X.Strata U) (s' u' : D.X.Strata V) (h : s ≤ u) (h' : s' ≤ u')
      (I : Finset (cornerIndex D A.index U u)) (J : Finset (cornerIndex D A.index V u'))
      (y₁ : (closedA data U h).charts.space I) (y₂ : (closedA data V h').charts.space J),
      (A.atlas T (prodStratum D.X d u u')).chartLevel _
          (data.ident.prod d u u' I J (y₁.1, y₂.1)) ≤
        ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ := by
    intro s u s' u' h h' I J y₁ y₂
    change ((A.atlas T (prodStratum D.X d u u')).chartLevel _
      (data.ident.prod d u u' I J (y₁.1, y₂.1))).1 ≤ prodStratum D.X d s s'
    rw [data.ident.prod_level d u u']
    exact prodStratum_mono D.X d y₁.2 y₂.2
  have hsurj : ∀ (s u : D.X.Strata U) (s' u' : D.X.Strata V) (h : s ≤ u) (h' : s' ≤ u')
      (x : CornerSpace D T (prodStratum D.X d u u')),
      (A.atlas T (prodStratum D.X d u u')).baseStrata.level x ≤
          ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ →
        ∃ (x₁ : CornerSpace D U u) (x₂ : CornerSpace D V u'),
          (A.atlas U u).baseStrata.level x₁ ≤ ⟨s, h⟩ ∧
          (A.atlas V u').baseStrata.level x₂ ≤ ⟨s', h'⟩ ∧
          x.1 = D.X.toFModuleData.prodMap d
            ((TopCat.tensorHomeo (D.X.obj U) (D.X.obj V)).symm (x₁.1, x₂.1)) := by
    intro s u s' u' h h' x hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsur, -⟩ :=
      data.ident.prod_isRestrictionOfProd d u u'
    obtain ⟨⟨x₁, x₂⟩, e⟩ := hsur x
    have hx' : (D.stratification T).level x.1 ≤ prodStratum D.X d s s' := by
      rw [A.baseStrata_eq] at hx
      exact hx
    replace e : x.1 = D.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (D.X.obj U) (D.X.obj V)).symm (x₁.1, x₂.1)) := e
    rw [e, level_prodMap] at hx'
    obtain ⟨k1, k2⟩ := le_of_prodStratum_le d hx'
    refine ⟨x₁, x₂, ?_, ?_, e⟩
    · rw [A.baseStrata_eq]
      exact k1
    · rw [A.baseStrata_eq]
      exact k2
  have hdim : ∀ (s u : D.X.Strata U) (s' u' : D.X.Strata V) (h : s ≤ u) (h' : s' ≤ u'),
      (A.atlas U u).baseStrata.dim ⟨s, h⟩ + (A.atlas V u').baseStrata.dim ⟨s', h'⟩ =
        (A.atlas T (prodStratum D.X d u u')).baseStrata.dim
          ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ := by
    intro s u s' u' h h'
    rw [A.baseStrata_eq, A.baseStrata_eq, A.baseStrata_eq]
    change (D.stratification U).dim s + (D.stratification V).dim s' =
      (D.stratification T).dim (prodStratum D.X d s s')
    rw [D.stratification_dim, D.stratification_dim, D.stratification_dim, codim_prodStratum]
    have v := vdim_prod d
    unfold FlowTriple.vdim at v
    push_cast
    omega
  have hS : ∀ (s u : D.X.Strata U) (s' u' : D.X.Strata V) (h : s ≤ u) (h' : s' ≤ u'),
      GA.RestrictionValid (closedA data T (prodStratum_mono D.X d h h'))
        (Set.range (prodIdx A.index d u u')) := fun s u s' u' h h' =>
    GA.restrictionValid_of_isSubatlas _ (isSubatlas_prod (A.atlas U u) (A.atlas V u')
      (A.atlas T (prodStratum D.X d u u')) (data.valid U u) (data.valid V u')
      (data.valid T (prodStratum D.X d u u')) ⟨s, h⟩ ⟨s', h'⟩
      ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ (prodIdx A.index d u u') _
      (data.ident.prod d u u') (data.ident.prod_isRestrictionOfProd d u u')
      (hlevel s u s' u' h h') (hsurj s u s' u' h h'))
  exact ⟨{
    atlas := fun {s u s' u'} h h' => Pa s u s' u' h h'
    isProduct := fun {s u s' u'} h h' => hpd s u s' u' h h'
    units := fun {s u s' u'} h h' => hP s u s' u' h h'
    exterior := fun {s u s' u'} h h' => Tx s u s' u' h h'
    valid := fun {s u s' u'} h h' => hS s u s' u' h h'
    ident := fun {s u s' u'} h h' => atlasMap (A.atlas U u) (A.atlas V u')
      (A.atlas T (prodStratum D.X d u u')) (data.valid U u) (data.valid V u')
      (data.valid T (prodStratum D.X d u u')) ⟨s, h⟩ ⟨s', h'⟩
      ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ (prodIdx A.index d u u') _
      (data.ident.prod d u u') (data.ident.prod_isRestrictionOfProd d u u')
      (hlevel s u s' u' h h') (Pa s u s' u' h h') (Tx s u s' u' h h').chart
      (Tx s u s' u' h h').isProduct (hS s u s' u' h h') (hdim s u s' u' h h')
    ident_idx := fun _ _ _ => rfl
    ident_chart := fun {s u s' u'} h h' I J K hK z => chartMap_heq (A.atlas U u) (A.atlas V u')
      (A.atlas T (prodStratum D.X d u u')) (data.valid U u) (data.valid V u')
      (data.valid T (prodStratum D.X d u u')) ⟨s, h⟩ ⟨s', h'⟩
      ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ (prodIdx A.index d u u') _
      (data.ident.prod d u u') (data.ident.prod_isRestrictionOfProd d u u')
      (hlevel s u s' u' h h') (Pa s u s' u' h h') (Tx s u s' u' h h').chart
      (hS s u s' u' h h') I J K hK z
    ident_gam := fun {s u s' u'} h h' a g => labelIso_gam_heq (A.atlas U u) (A.atlas V u')
      (A.atlas T (prodStratum D.X d u u')) (data.valid U u) (data.valid V u')
      (data.valid T (prodStratum D.X d u u')) ⟨s, h⟩ ⟨s', h'⟩
      ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ (prodIdx A.index d u u') _
      (data.ident.prod d u u') (data.ident.prod_isRestrictionOfProd d u u')
      (Pa s u s' u' h h') (Tx s u s' u' h h').chart (Tx s u s' u' h h').isProduct
      (hS s u s' u' h h') a g
    ident_obs := fun {s u s' u'} h h' a v => labelIso_obs_heq (A.atlas U u) (A.atlas V u')
      (A.atlas T (prodStratum D.X d u u')) (data.valid U u) (data.valid V u')
      (data.valid T (prodStratum D.X d u u')) ⟨s, h⟩ ⟨s', h'⟩
      ⟨prodStratum D.X d s s', prodStratum_mono D.X d h h'⟩ (prodIdx A.index d u u') _
      (data.ident.prod d u u') (data.ident.prod_isRestrictionOfProd d u u')
      (Pa s u s' u' h h') (Tx s u s' u' h h').chart (Tx s u s' u' h h').isProduct
      (hS s u s' u' h h') a v }⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdInput

end
