/-
FA04 support: the identifications of Definition 7.2.4 as maps of implicit atlases on closed strata.

Pardon, arXiv:1309.2370v6, Definition 7.2.4 (i) identifies the restriction of `A_{≥ t}` to
`X_{≤ s}` with a subatlas of `A_{≥ s}`.  In the FA03 formalization this is `IsRestriction`
between the closed-stratum pre-atlas and the big atlas.  Here it is turned into an `AtlasMap`
from the closed-stratum atlas to the restriction of a closed-stratum atlas to the image of the
index sets, so that the maps (4.2.14) can be composed with it.
-/
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.AtlasTransport

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.VA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Casting the thickenings along equalities of index sets -/

section Cast

variable {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)

/-- `X_I → X_J` for `I = J`. -/
def spaceCast {I J : Finset ι} (e : I = J) : C(C.space I, C.space J) := by
  subst e
  exact ContinuousMap.id _

theorem spaceCast_act {I J : Finset ι} (e : I = J) (g : GA.Gamma L I) (x : C.space I) :
    spaceCast C e (C.act I g x) =
      C.act J (fun b => g ⟨b.val, e.symm ▸ b.property⟩) (spaceCast C e x) := by
  subst e
  rfl

theorem spaceCast_coord {I J : Finset ι} (e : I = J) (b : ι) (hb : b ∈ J) (x : C.space I) :
    C.coord J ⟨b, hb⟩ (spaceCast C e x) = C.coord I ⟨b, e.symm ▸ hb⟩ x := by
  subst e
  rfl

theorem spaceCast_reg {I J : Finset ι} (e : I = J) (x : C.space I) :
    spaceCast C e x ∈ C.reg J ↔ x ∈ C.reg I := by
  subst e
  rfl

theorem spaceCast_foot (P : GA.Footprints C) {I I' J J' : Finset ι} (eI : I = I') (eJ : J = J')
    (y : C.space J) (x : C.space I) (h : GA.Foot P I J y x) :
    GA.Foot P I' J' (spaceCast C eJ y) (spaceCast C eI x) := by
  subst eI eJ
  exact h

/-- A graph of a footprint map between up-closed index sets is one of the restricted atlas. -/
theorem foot_restrict (P : GA.Footprints C) (S : Set ι) {K M : Finset ↥S}
    (y : C.space (GA.upSet S M)) (x : C.space (GA.upSet S K))
    (h : GA.Foot P (GA.upSet S K) (GA.upSet S M) y x) : GA.Foot (P.restrict S) K M y x := by
  obtain ⟨hKM, z, hz⟩ := h
  have hKM' : K ⊆ M := Finset.map_subset_map.1 hKM
  have z' : y ∈ GA.extraZero (C.restrict S) K M := by
    rw [GA.extraZero_restrict]
    exact z
  exact ⟨hKM', z', hz⟩

end Cast

theorem chartLevel_spaceCast {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) {I J : Finset ι} (e : I = J) (w : SA.atlas.charts.space I) :
    SA.chartLevel J (spaceCast SA.atlas.charts e w) = SA.chartLevel I w := by
  subst e
  rfl

/-! ### The label of an index -/

attribute [local instance] IndexLabel.group IndexLabel.normed IndexLabel.normedSpace in
theorem indexLabel_iso {X Y : IndexLabel} (e : X = Y) :
    ∃ (g : X.Γ ≃* Y.Γ) (v : X.E ≃L[ℝ] Y.E),
      (∀ a, HEq (g a) a) ∧ (∀ w, HEq (v w) w) ∧ ∀ a w, Y.ρ (g a) (v w) = v (X.ρ a w) := by
  subst e
  exact ⟨MulEquiv.refl _, ContinuousLinearEquiv.refl ℝ _, fun _ => HEq.rfl, fun _ => HEq.rfl,
    fun _ _ => rfl⟩

/-! ### The identification of closed strata -/

section Restriction

open ImplicitAtlas.Full.VA.StratumTotal

variable {XA XB X0 SAt SBt : Type} [TopologicalSpace XA] [CompactSpace XA] [T2Space XA]
  [TopologicalSpace XB] [CompactSpace XB] [T2Space XB] [TopologicalSpace X0] [PartialOrder SAt]
  [Fintype SAt] [PartialOrder SBt] [Fintype SBt] {ι κ : Type} [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] {dA dB : ℤ}
  (SA : StratifiedAtlas XA SAt ι dA) (SB : StratifiedAtlas XB SBt κ dB)
  (hvA : ClosedStratumValid SA) (hvB : ClosedStratumValid SB) (s : SAt) (s2 : SBt)
  -- an intermediate pre-atlas with the same labels, receiving the closed stratum
  (Q0 : GA.PreAtlas X0 SA.atlas.lab)
  (incl : ∀ I : Finset ι, C((closedAtlas SA hvA s).charts.space I, Q0.charts.space I))
  (hact : ∀ (I : Finset ι) (g : GA.Gamma SA.atlas.lab I) y,
    incl I ((closedAtlas SA hvA s).charts.act I g y) = Q0.charts.act I g (incl I y))
  (hcoord : ∀ (I : Finset ι) (a : I) y,
    Q0.charts.coord I a (incl I y) = (closedAtlas SA hvA s).charts.coord I a y)
  (hreg : ∀ (I : Finset ι) y, y ∈ (closedAtlas SA hvA s).charts.reg I → incl I y ∈ Q0.charts.reg I)
  (hfoot : ∀ (I J : Finset ι) y x, GA.Foot (closedAtlas SA hvA s).transitions I J y x →
    GA.Foot Q0.transitions I J (incl J y) (incl I x))
  -- the identification with a subatlas
  (f : ι → κ) (r : X0 → XB → Prop)
  (h : ∀ I : Finset ι, Q0.charts.space I ≃ₜ SB.atlas.charts.space (I.image f))
  (hr : IsRestriction Q0 SB.atlas.toPre f r h)
  (hlevel : ∀ (I : Finset ι) (y : (closedAtlas SA hvA s).charts.space I),
    SB.chartLevel (I.image f) (h I (incl I y)) ≤ s2)
  (hdim : SA.baseStrata.dim s = SB.baseStrata.dim s2)
  (hS : GA.RestrictionValid (closedAtlas SB hvB s2) (Set.range f))

include hr in
theorem upSet_image_eq (I : Finset ι) (K : Finset ↥(Set.range f))
    (hIK : ∀ a, a ∈ I ↔ Equiv.ofInjective f hr.1 a ∈ K) :
    I.image f = GA.upSet (Set.range f) K := by
  ext b
  rw [Finset.mem_image, GA.mem_upSet]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, (hIK a).1 ha⟩
  · rintro ⟨⟨a, rfl⟩, hb⟩
    exact ⟨a, (hIK a).2 hb, rfl⟩

include hr in
/-- The chart maps of the identification. -/
def restrictChart (I : Finset ι) (K : Finset ↥(Set.range f))
    (hIK : ∀ a, a ∈ I ↔ Equiv.ofInjective f hr.1 a ∈ K) :
    C((closedAtlas SA hvA s).charts.space I,
      ((closedAtlas SB hvB s2).restrict (Set.range f) hS).charts.space K) where
  toFun y :=
    ⟨spaceCast SB.atlas.charts (upSet_image_eq SA SB Q0 f r h hr I K hIK) (h I (incl I y)),
      (chartLevel_spaceCast SB (upSet_image_eq SA SB Q0 f r h hr I K hIK) _).le.trans (hlevel I y)⟩
  continuous_toFun :=
    Continuous.subtype_mk ((spaceCast SB.atlas.charts _).continuous.comp
      ((h I).continuous.comp (incl I).continuous)) _

/-- The label isomorphisms of the identification. -/
def restrictLabel : LabelIso (closedAtlas SA hvA s).lab
    ((closedAtlas SB hvB s2).restrict (Set.range f) hS).lab where
  idx := Equiv.ofInjective f hr.1
  gam a := Classical.choose (indexLabel_iso (hr.2.1 a).symm)
  obs a := Classical.choose (Classical.choose_spec (indexLabel_iso (hr.2.1 a).symm))
  obs_act a g v :=
    (Classical.choose_spec (Classical.choose_spec (indexLabel_iso (hr.2.1 a).symm))).2.2 g v

/-- **Definition 7.2.4** as a map of atlases: the closed stratum `s` of `SA`, seen in `Q0`, is
identified with a subatlas of the closed stratum `s2` of `SB`. -/
def restrictAtlasMap : AtlasMap (closedAtlas SA hvA s)
    ((closedAtlas SB hvB s2).restrict (Set.range f) hS) where
  __ := restrictLabel SA SB hvA hvB s s2 Q0 f r h hr hS
  dim_eq := hdim
  chart I K hIK := restrictChart SA SB hvA hvB s s2 Q0 incl f r h hr hlevel hS I K hIK
  chart_act I K hIK g x := by
    have e := upSet_image_eq SA SB Q0 f r h hr I K hIK
    set g'' := gamEq ((restrictLabel SA SB hvA hvB s s2 Q0 f r h hr hS).fin I K hIK) g with hg''
    let g' : GA.Gamma SB.atlas.lab (I.image f) := fun b =>
      GA.gammaUp g'' ⟨b.val, e ▸ b.property⟩
    have hheq : ∀ a : ↥I, HEq (g' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (g a) := by
      intro a
      have h1 : g' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ =
          Classical.choose (indexLabel_iso (hr.2.1 a.val).symm) (g a) :=
        gamEq_apply ((restrictLabel SA SB hvA hvB s s2 Q0 f r h hr hS).fin I K hIK) g a
      rw [h1]
      exact (Classical.choose_spec (Classical.choose_spec
        (indexLabel_iso (hr.2.1 a.val).symm))).1 (g a)
    have key := hr.2.2.1 I g g' hheq (incl I x)
    rw [← hact] at key
    apply Subtype.ext
    refine (congrArg (spaceCast SB.atlas.charts e) key).trans ?_
    refine (spaceCast_act SB.atlas.charts e g' _).trans ?_
    rfl
  chart_coord I K hIK a x := by
    have e := upSet_image_eq SA SB Q0 f r h hr I K hIK
    have h1 := hr.2.2.2.1 I a (incl I x)
    rw [hcoord] at h1
    have h2 := (Classical.choose_spec (Classical.choose_spec
      (indexLabel_iso (hr.2.1 a.val).symm))).2.1 ((closedAtlas SA hvA s).charts.coord I a x)
    refine eq_of_heq (HEq.trans (heq_of_eq ?_) (h1.trans h2.symm))
    exact spaceCast_coord SB.atlas.charts e (f a.val) _ _
  chart_reg I K hIK x hx := by
    have e := upSet_image_eq SA SB Q0 f r h hr I K hIK
    exact (spaceCast_reg SB.atlas.charts e _).2
      ((hr.2.2.2.2.2.1 I (incl I x)).1 (hreg I x hx))
  chart_foot I K hIK J M hJM y x hf := by
    have h3 := (hr.2.2.2.2.2.2.2.1 I J _ _).1 (hfoot I J y x hf)
    have h4 := spaceCast_foot SB.atlas.charts SB.atlas.transitions
      (upSet_image_eq SA SB Q0 f r h hr I K hIK) (upSet_image_eq SA SB Q0 f r h hr J M hJM) _ _ h3
    exact foot_restrict _ (closedAtlas SB hvB s2).transitions (Set.range f) _ _
      ((foot_closed SB hvB s2 _ _
        (restrictChart SA SB hvA hvB s s2 Q0 incl f r h hr hlevel hS J M hJM y)
        (restrictChart SA SB hvA hvB s s2 Q0 incl f r h hr hlevel hS I K hIK x)).2 h4)

end Restriction

end ImplicitAtlas.Full.FA.AugmentedFlow
end
