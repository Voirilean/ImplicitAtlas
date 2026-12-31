import ImplicitAtlas.Impl.Full.EQ.EQOpenRestriction.Strata
import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Maps

noncomputable section
namespace ImplicitAtlas.Full.EQ.HLift
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4000
open FA FA.ResolutionPullback FA.ResolutionPullback.Atlas FA.ResolutionPullback.Diagram

variable {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : EquivariantFlowCategoryDiagram Z.toSemiBase P H}

def moveBar (ρ : GeneratorAction _ P H) (he : ρ = E.gen)
    (F : FlowTriple P → Type) (hf : F = A.index) :
    ∀ (g : H) t, F t → F (ρ.triple g t) := by
  subst ρ F
  exact A.barAct

theorem moveBar_heq (ρ : GeneratorAction _ P H) (he : ρ = E.gen)
    (F : FlowTriple P → Type) (hf : F = A.index) :
    HEq (moveBar ρ he F hf) A.barAct := by
  subst ρ F
  rfl

theorem moveBar_val (ρ : GeneratorAction _ P H) (he : ρ = E.gen)
    (F : FlowTriple P → Type) (hf : F = A.index) (g : H) {t u : FlowTriple P}
    (ht : t = u) {a : F t} {b : A.index u} (h : HEq a b) :
    HEq (moveBar ρ he F hf g t a) (A.barAct g u b) := by
  subst ρ F u
  obtain rfl := eq_of_heq h
  rfl

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A}
  {A0 : CornerAtlas E0.toFlowCategoryDiagram} {idn0 : CornerIdentification A0}
  (R : ClosedCornerRestriction i V A0 idn0)

abbrev bar := moveBar E0.gen i.gen_eq A0.index R.index_eq

theorem bar_one (t : FlowTriple P) (a : A0.index t) : HEq (bar R 1 t a) a := by
  have aux : ∀ (ρ : GeneratorAction _ P H) (he : ρ = E.gen)
      (F : FlowTriple P → Type) (hf : F = A.index) (x : F t),
      HEq (moveBar ρ he F hf 1 t x) x := by
    rintro _ rfl _ rfl x
    exact A.barAct_one t x
  exact aux _ i.gen_eq _ R.index_eq a

theorem bar_mul (g h : H) (t : FlowTriple P) (a : A0.index t) :
    HEq (bar R (g*h) t a) (bar R g _ (bar R h t a)) := by
  have aux : ∀ (ρ : GeneratorAction _ P H) (he : ρ = E.gen)
      (F : FlowTriple P → Type) (hf : F = A.index) (x : F t),
      HEq (moveBar ρ he F hf (g*h) t x)
        (moveBar ρ he F hf g _ (moveBar ρ he F hf h t x)) := by
    rintro _ rfl _ rfl x
    exact A.barAct_mul g h t x
  exact aux _ i.gen_eq _ R.index_eq a

theorem bar_congr (g : H) {t u : FlowTriple P} (ht : t = u)
    {a : A0.index t} {b : A0.index u} (he : HEq a b) :
    HEq (bar R g t a) (bar R g u b) := by
  subst u
  rw [eq_of_heq he]

def ind (g : H) (t : FlowTriple P) (s : E0.X.Strata t)
    (a : cornerIndex E0.toFlowCategoryDiagram A0.index t s) :
    cornerIndex E0.toFlowCategoryDiagram A0.index (E0.gen.triple g t) (shift i g s) :=
  (R.r _ _).symm (idxCast A (tripleEq i g t) (shift_comm i g s).symm
    (A.lift g t (i.stratum t s) (R.r t s a)))

theorem ind_eq (g : H) (t : FlowTriple P) (s : E0.X.Strata t)
    (a : cornerIndex E0.toFlowCategoryDiagram A0.index t s) :
    R.r _ _ (ind R g t s a) = idxCast A (tripleEq i g t) (shift_comm i g s).symm
      (A.lift g t (i.stratum t s) (R.r t s a)) :=
  Equiv.apply_symm_apply _ _

theorem idx_heq {t u : FlowTriple P} (ht : t = u) {s : E.X.Strata t}
    {v : E.X.Strata u} (hs : HEq s v) (a : cornerIndex E.toFlowCategoryDiagram A.index t s) :
    HEq (idxCast A ht hs a) a := by
  subst u
  obtain rfl := eq_of_heq hs
  rfl

theorem ind_comm (g : H) (t : FlowTriple P) (s : E0.X.Strata t)
    (a : cornerIndex E0.toFlowCategoryDiagram A0.index t s) :
    HEq (R.r _ _ (ind R g t s a)) (A.lift g t (i.stratum t s) (R.r t s a)) :=
  (heq_of_eq (ind_eq R g t s a)).trans (idx_heq _ _ _)

theorem ind_slot (g : H) (t : FlowTriple P) (s : E0.X.Strata t)
    (a : cornerIndex E0.toFlowCategoryDiagram A0.index t s) :
    TransSlot (fun z p => E0.gen.act z g p) a.1.1 (ind R g t s a).1.1 := by
  have h : TransSlot (fun z p => E.gen.act z g p) (R.r t s a).1.1
      (A.lift g t (i.stratum t s) (R.r t s a)).1.1 := (A.lift_spec g _ _ _).1
  have e := TransSlot.congr (act := fun z p => E.gen.act z g p) h (SlotSame.refl _)
    (idxCast_same A (tripleEq i g t) (shift_comm i g s).symm _)
  rw [← ind_eq R g t s a, (R.slot t s a).1, (R.slot _ _ (ind R g t s a)).1] at e
  have ea : (fun z p => E0.gen.act z g p) = fun z p => E.gen.act z g p := by
    rw [i.gen_eq]
  rw [ea]
  exact e

theorem ind_bar (g : H) (t : FlowTriple P) (s : E0.X.Strata t)
    (a : cornerIndex E0.toFlowCategoryDiagram A0.index t s) :
    HEq (ind R g t s a).2 (bar R g a.1.1.triple a.2) := by
  refine (R.slot _ _ _).2.symm.trans ((snd_heq (ind_eq R g t s a)).trans
    ((idxCast_heq _ _ _ _).trans ((A.lift_spec _ _ _ _).2.trans ?_)))
  exact (moveBar_val E0.gen i.gen_eq A0.index R.index_eq g
    (congrArg CornerSlot.triple (R.slot t s a).1.symm) (R.slot t s a).2.symm).symm

theorem image_comm (g : H) (t : FlowTriple P) (s : E0.X.Strata t)
    (I : Finset (cornerIndex E0.toFlowCategoryDiagram A0.index t s)) :
    HEq ((I.image (R.r t s)).image (A.lift g t (i.stratum t s)))
      ((I.image (ind R g t s)).image (R.r _ _)) := by
  rw [Finset.image_image, Finset.image_image]
  refine image_heq' (tripleEq i g t) (shift_comm i g s).symm I _ _ ?_ ?_
  · intro a
    change SlotSame (A.lift g t (i.stratum t s) (R.r t s a)).1.1 (R.r _ _ (ind R g t s a)).1.1
    rw [ind_eq]
    exact idxCast_same A _ _ _
  · intro a
    exact ((snd_heq (ind_eq R g t s a)).trans (idxCast_heq _ _ _ _)).symm

end ImplicitAtlas.Full.EQ.HLift
end


noncomputable section
namespace ImplicitAtlas.Full.EQ.HLift
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4000
open FA FA.ResolutionPullback FA.ResolutionPullback.Atlas FA.ResolutionPullback.Diagram

variable {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : EquivariantFlowCategoryDiagram Z.toSemiBase P H}

section Level
variable {X X₀ S S₀ : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
    {U : VA.StratifiedAtlas X S ι d} {N : VA.StratifiedAtlas X₀ S₀ ι₀ d₀}
    {f : ι₀ ≃ ι} {j : X₀ → X} {W : ∀ I, Set (U.atlas.charts.space I)}
    (p : GA.OpenRestriction U.atlas f N.atlas.toPre j W) (φ : S₀ ↪o S)

theorem cmpLevel (hd : d₀ = d) (hp : N.atlas.toPre.Valid d)
    (h : VA.StratifiedRestriction U f N.atlas.toPre hp j W p φ
      (cast (congrArg (fun n => VA.StratifiedAtlas X₀ S₀ ι₀ n) hd) N)) :
    ∀ I y, φ (N.chartLevel I y) = U.chartLevel _ (p.e I y) := by
  subst d₀
  obtain ⟨ha,hc,_⟩ := h
  exact hc
end Level

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A}
  {A0 : CornerAtlas E0.toFlowCategoryDiagram} {idn0 : CornerIdentification A0}
  (R : ClosedCornerRestriction i V A0 idn0)

theorem levels (t : FlowTriple P) (s : E0.X.Strata t) (I)
    (y : (A0.atlas t s).atlas.charts.space I) :
    i.stratum t ((A0.atlas t s).chartLevel I y).1 =
      ((A.atlas t (i.stratum t s)).chartLevel _ ((R.geo t s).e I y)).1 := by
  obtain ⟨hd,hp,h⟩ := R.strat t s
  exact congrArg Subtype.val (cmpLevel (U := A.atlas _ _) (N := A0.atlas t s)
    (f := R.r t s) (R.geo t s) (i.cornerPhi t s) hd hp h I y)

def branch (t : FlowTriple P) (s : E0.X.Strata t) :
    OpenCorner.Branch (A0.atlas t s).atlas.toPre (A.atlas t (i.stratum t s)).atlas.toPre
      (R.r t s) (i.cornerJ t s) :=
  OpenCorner.plain (A := A.atlas t _) (N := A0.atlas t s) (f := R.r t s) (R.geo t s)

theorem atRange (t : FlowTriple P) (s : E0.X.Strata t) {I J}
    (h : I.image (R.r t s) = J) :
    Set.range ((branch R t s).atSet I J h) = V t (i.stratum t s) J := by
  subst J
  exact (R.geo t s).range_eq I

variable (hv : ChartActInvariant V)

include hv in
theorem invariantAt (g : H) (t : FlowTriple P) (s : E.X.Strata t)
    (u : FlowTriple P) (v : E.X.Strata u) (ht : E.gen.triple g t = u)
    (hs : HEq (E.strataAct g s) v) (I) (x : (A.atlas t s).atlas.charts.space I) :
    chartActAt A g t s u v ht hs I x ∈ V u v _ ↔ x ∈ V t s I := by
  subst u
  obtain rfl := eq_of_heq hs
  exact hv g t s I x

include hv in
theorem chart_exists (g : H) (t : FlowTriple P) (s : E0.X.Strata t) :
    ∃ h : ∀ I, (A0.atlas t s).atlas.charts.space I ≃ₜ
        (A0.atlas (E0.gen.triple g t) (shift i g s)).atlas.charts.space
          (I.image (ind R g t s)),
      IsRestriction (A0.atlas t s).atlas.toPre
        (A0.atlas _ (shift i g s)).atlas.toPre (ind R g t s)
        (fun x y => y.1 = E0.act g t x.1) h ∧
      ∀ I x, HEq ((R.geo _ (shift i g s)).e _ (h I x))
        (A.chartAct g t (i.stratum t s) _ ((R.geo t s).e I x)) := by
  have hf : ∀ x : CornerSpace E0.toFlowCategoryDiagram t s,
      ∃ y : CornerSpace E0.toFlowCategoryDiagram _ (shift i g s),
        y.1 = E0.act g t x.1 := by
    intro x
    refine ⟨⟨_,?_⟩,rfl⟩
    exact (shift_level i g t x.1).le.trans
      (shift_mono i g (show (E0.stratification t).level x.1 ≤ s from x.2))
  obtain ⟨h,hh,hc⟩ := OpenCorner.pull (branch R t s) (branch R _ (shift i g s))
    (ind_eq R g t s) (fun x y => y.1 = E0.act g t x.1) (by
      intro x y h
      change HEq (i.incl _ y.1).1 (E.act g t (i.incl _ x.1).1)
      rw [h]
      exact i.Hcomm g t x.1) hf
    _ (chartActAt_isRestriction A g t (i.stratum t s) _ _
      (tripleEq i g t) (shift_comm i g s).symm) (by
      intro I x
      rw [atRange]
      change _ ↔ x ∈ Set.range ((R.geo t s).e I)
      rw [(R.geo t s).range_eq]
      exact invariantAt hv g _ _ _ _ _ _ _ _)
  exact ⟨h, hh, fun I x => (hc I x).trans (chartActAt_heq _ _ _ _ _ _ _ _ _ _)⟩

def chart (g : H) (t : FlowTriple P) (s : E0.X.Strata t) :=
  (chart_exists R hv g t s).choose

theorem chart_restriction (g : H) (t : FlowTriple P) (s : E0.X.Strata t) :
    IsRestriction (A0.atlas t s).atlas.toPre
      (A0.atlas _ (shift i g s)).atlas.toPre (ind R g t s)
      (fun x y => y.1 = E0.act g t x.1) (chart R hv g t s) :=
  (chart_exists R hv g t s).choose_spec.1

theorem chart_comm (g : H) (t : FlowTriple P) (s : E0.X.Strata t) (I)
    (x : (A0.atlas t s).atlas.charts.space I) :
    HEq ((R.geo _ (shift i g s)).e _ (chart R hv g t s I x))
      (A.chartAct g t (i.stratum t s) _ ((R.geo t s).e I x)) :=
  (chart_exists R hv g t s).choose_spec.2 I x

theorem level_congr' {t u : FlowTriple P} (ht : t = u) {s : E.X.Strata t}
    {v : E.X.Strata u} (hs : HEq s v)
    {I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t s)}
    {J : Finset (cornerIndex E.toFlowCategoryDiagram A.index u v)} (hI : HEq I J)
    {x : (A.atlas t s).atlas.charts.space I} {y : (A.atlas u v).atlas.charts.space J}
    (he : HEq x y) :
    HEq ((A.atlas t s).chartLevel I x).1 ((A.atlas u v).chartLevel J y).1 := by
  subst u
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hI
  rw [eq_of_heq he]

theorem chart_level (g : H) (t : FlowTriple P) (s : E0.X.Strata t) (I)
    (x : (A0.atlas t s).atlas.charts.space I) :
    ((A0.atlas _ (shift i g s)).chartLevel _ (chart R hv g t s I x)).1 =
      shift i g ((A0.atlas t s).chartLevel I x).1 := by
  apply (i.stratum _).injective
  rw [levels R]
  refine eq_of_heq ((level_congr' (A := A) (tripleEq i g t).symm (shift_comm i g s)
    (image_comm R g t s I).symm (chart_comm R hv g t s I x)).trans ?_)
  rw [A.chartAct_level, ← levels R]
  exact (shift_comm i g _).symm

end ImplicitAtlas.Full.EQ.HLift
end


noncomputable section
namespace ImplicitAtlas.Full.EQ.HLift
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4000
open FA FA.ResolutionPullback FA.ResolutionPullback.Atlas FA.ResolutionPullback.Diagram

variable {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A}
  {A0 : CornerAtlas E0.toFlowCategoryDiagram} {idn0 : CornerIdentification A0}
  (R : ClosedCornerRestriction i V A0 idn0)

variable (hv : ChartActInvariant V)

/-- Compare points only after identifying the stratum and the finite set. -/
theorem chart_inj {t u : FlowTriple P} (ht : t = u) {s : E0.X.Strata t}
    {v : E0.X.Strata u} (hs : HEq s v)
    {I : Finset (cornerIndex E0.toFlowCategoryDiagram A0.index t s)}
    {J : Finset (cornerIndex E0.toFlowCategoryDiagram A0.index u v)} (hI : HEq I J)
    {x : (A0.atlas t s).atlas.charts.space I} {y : (A0.atlas u v).atlas.charts.space J}
    (he : HEq ((R.geo t s).e I x) ((R.geo u v).e J y)) : HEq x y := by
  subst u
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hI
  exact heq_of_eq (((R.geo t s).openEmbedding I).injective (eq_of_heq he))

theorem chart_one (t : FlowTriple P) (s : E0.X.Strata t) (I)
    (x : (A0.atlas t s).atlas.charts.space I) : HEq (chart R hv 1 t s I x) x := by
  have ht := E0.gen.triple_one t
  have hs : HEq (shift i 1 s) s := (heq_of_eq (shift_one i s)).trans (cast_heq _ _)
  refine chart_inj R ht hs ?_ ?_
  · refine (image_heq' ht hs I (ind R 1 t s) id (fun a => ?_) (fun a => ?_)).trans
      (heq_of_eq Finset.image_id)
    · exact transSlot_one (fun z p => E0.gen.act_one z p) (ind_slot R 1 t s a)
    · exact (ind_bar R 1 t s a).trans (bar_one R _ _)
  · exact (chart_comm R hv 1 t s I x).trans (A.chartAct_one _ _ _ _)

theorem chart_mul (g h : H) (t : FlowTriple P) (s : E0.X.Strata t) (I)
    (x : (A0.atlas t s).atlas.charts.space I) :
    HEq (chart R hv (g*h) t s I x) (chart R hv g _ _ _ (chart R hv h t s I x)) := by
  have ht := E0.gen.triple_mul g h t
  have hs : HEq (shift i (g*h) s) (shift i g (shift i h s)) :=
    (heq_of_eq (shift_mul i g h s)).trans (cast_heq _ _)
  refine chart_inj R ht hs ?_ ?_
  · rw [Finset.image_image]
    refine image_heq' ht hs I _ _ (fun a => ?_) (fun a => ?_)
    · exact transSlot_mul (fun z p => E0.gen.act_mul z g h p)
        (ind_slot R (g*h) t s a) (ind_slot R h t s a)
        (ind_slot R g _ _ (ind R h t s a))
    · have ht' := AugmentedCoherence.ActChart.triple_translate (F := E0) h
        a.1.1 (ind R h t s a).1.1 (ind_slot R h t s a)
      exact (ind_bar R (g*h) t s a).trans ((bar_mul R g h _ _).trans
        ((bar_congr R g ht'.symm (ind_bar R h t s a).symm).trans
          (ind_bar R g _ _ (ind R h t s a)).symm))
  · exact (chart_comm R hv (g*h) t s I x).trans ((A.chartAct_mul g h _ _ _ _).trans
      ((chartAct_congr A g (tripleEq i h t) (shift_comm i h s).symm
        (image_comm R h t s I) (chart_comm R hv h t s I x).symm).trans
      (chart_comm R hv g _ _ _ _).symm))

theorem chart_restr (g : H) (t : FlowTriple P) (s u : E0.X.Strata t) (h : s ≤ u)
    (I) (x : (A0.atlas t u).atlas.charts.space I)
    (hx : (A0.atlas t u).chartLevel I x ≤ ⟨s,h⟩)
    (hz : (A0.atlas _ (shift i g u)).chartLevel _ (chart R hv g t u I x) ≤
      ⟨shift i g s, shift_mono i g h⟩) :
    HEq (chart R hv g t s _ (idn0.restr t s u h I ⟨x,hx⟩))
      (idn0.restr _ (shift i g s) (shift i g u) (shift_mono i g h) _
        ⟨chart R hv g t u I x,hz⟩) := by
  obtain ⟨hx',cx⟩ := R.restr t s u h I x hx
  obtain ⟨_,cz⟩ := R.restr _ _ _ (shift_mono i g h) _ _ hz
  have hz' : (A.atlas (E.gen.triple g t) (E.strataAct g (i.stratum t u))).chartLevel _
      (A.chartAct g t (i.stratum t u) _ ((R.geo t u).e I x)) ≤
      ⟨E.strataAct g (i.stratum t s), E.strataAct_mono g ((i.stratum t).monotone h)⟩ :=
    le_of_eq_of_le (α := E.X.Strata (E.gen.triple g t))
      (A.chartAct_level g _ _ _ _) (E.strataAct_mono g hx')
  have hI : (I.image (restrIdx (D := E0.toFlowCategoryDiagram) A0.index h)).image (R.r t s) =
      (I.image (R.r t u)).image (restrIdx (D := E.toFlowCategoryDiagram) A.index
        ((i.stratum t).monotone h)) := by
    rw [Finset.image_image,Finset.image_image]
    refine Finset.image_congr fun a _ => cornerIndex_ext _ _ ?_ ?_
    · exact (R.slot _ _ _).1.trans (R.slot t u a).1.symm
    · exact (R.slot _ _ _).2.trans (R.slot t u a).2.symm
  refine chart_inj R rfl HEq.rfl (heq_of_eq ?_) ?_
  · rw [Finset.image_image,Finset.image_image]
    exact Finset.image_congr fun a _ => cornerIndex_ext _ _
      ((ind_slot R g t s _).unique (ind_slot R g t u a))
      ((ind_bar R g t s _).trans (ind_bar R g t u a).symm)
  exact (chart_comm R hv g t s _ _).trans ((chartAct_congr A g rfl HEq.rfl
    (heq_of_eq hI) cx).trans
    ((A.chartAct_restr g t (i.stratum t s) (i.stratum t u)
      ((i.stratum t).monotone h) _ _ hx' hz').trans
    ((restr_congr' A (tripleEq i g t) (shift_comm i g s).symm
      (shift_comm i g u).symm _ _ (image_comm R g t u I)
      (chart_comm R hv g t u I x).symm _ _).trans cz.symm)))

theorem chart_face (g : H) (T X : FlowTriple P) (d : FaceDatum T X)
    (d' : FaceDatum (E0.gen.triple g T) (E0.gen.triple g X)) (hk : d'.k.val = d.k.val)
    (s : E0.X.Strata X) (I) (x : (A0.atlas X s).atlas.charts.space I) :
    HEq (chart R hv g T _ _ (idn0.face d s I x))
      (idn0.face d' _ _ (chart R hv g X s I x)) := by
  have hs := translate_faceStratum (W := E0.X) (act := fun z p => E0.gen.act z g p)
    d d' hk (fun a => shift i g a) (fun a => shift i g a)
    (fun a => shift_translate i g _ a) (fun a => shift_translate i g _ a) s
  obtain ⟨d₃,hk₃⟩ : ∃ d₃ : FaceDatum (E.gen.triple g T) (E.gen.triple g X),
      d₃.k.val = d'.k.val := by
    have aux : ∀ U Y, E0.gen.triple g T = U → E0.gen.triple g X = Y →
        ∃ d₃ : FaceDatum U Y, d₃.k.val = d'.k.val := by
      rintro _ _ rfl rfl
      exact ⟨d',rfl⟩
    exact aux _ _ (tripleEq i g T).symm (tripleEq i g X).symm
  have hI : HEq ((I.image (faceIdx (D := E0.toFlowCategoryDiagram) A0.index d s)).image
        (R.r T (faceStratum E0.X d s)))
      ((I.image (R.r X s)).image (faceIdx (D := E.toFlowCategoryDiagram) A.index d
        (i.stratum X s))) := by
    rw [Finset.image_image, Finset.image_image]
    refine image_heq (OpenCorner.faceEq i d s) I _ _ (fun a => ?_) (fun a => ?_)
    · exact (R.slot T _ (faceIdx (D := E0.toFlowCategoryDiagram) A0.index d s a)).1.trans
        (congrArg (fun z => CornerSlot.ofFace d z) (R.slot X s a).1.symm)
    · exact (R.slot T _ (faceIdx (D := E0.toFlowCategoryDiagram) A0.index d s a)).2.trans
        ((cast_heq _ _).trans ((R.slot X s a).2.symm.trans (cast_heq _ _).symm))
  refine chart_inj R rfl (heq_of_eq hs) ?_ ?_
  · rw [Finset.image_image,Finset.image_image]
    exact image_heq hs I _ _
      (fun a => (ind_slot R g T _ _).unique ((ind_slot R g X s a).ofFace d d' hk))
      (fun a => (ind_bar R g T _ _).trans
        ((bar_congr R g (a.1.1.triple_ofFace d) (cast_heq _ _)).trans
          ((ind_bar R g X s a).symm.trans (cast_heq _ _).symm)))
  exact (chart_comm R hv g T _ _ _).trans
    ((chartAct_congr A g rfl (heq_of_eq (OpenCorner.faceEq i d s)) hI
      (R.face d s I x)).trans
    ((A.chartAct_face g T X d d₃ (hk₃.trans hk) (i.stratum X s) _ ((R.geo X s).e I x)).trans
    ((face_congr' A (tripleEq i g T) (tripleEq i g X) d₃ d' hk₃
      (shift_comm i g s).symm (image_comm R g X s I)
      (chart_comm R hv g X s I x).symm).trans (R.face d' _ _ _).symm)))

theorem chart_prod (g : H) (T X Y : FlowTriple P) (d : ProdDatum T X Y)
    (d' : ProdDatum (E0.gen.triple g T) (E0.gen.triple g X) (E0.gen.triple g Y))
    (hk : d'.k.val = d.k.val) (hq : HEq d'.q (E0.gen.act _ g d.q))
    (s : E0.X.Strata X) (u : E0.X.Strata Y) (I J)
    (x : (A0.atlas X s).atlas.charts.space I × (A0.atlas Y u).atlas.charts.space J) :
    HEq (chart R hv g T _ _ (idn0.prod d s u I J x))
      (idn0.prod d' _ _ _ _ (chart R hv g X s I x.1,chart R hv g Y u J x.2)) := by
  have hs := translate_prodStratum (W := E0.X) (act := fun z p => E0.gen.act z g p)
    d d' hk (fun a => shift i g a) (fun a => shift i g a) (fun a => shift i g a)
    (fun a => shift_translate i g _ a) (fun a => shift_translate i g _ a)
    (fun a => shift_translate i g _ a) s u
  obtain ⟨d₃,hk₃,hq₃⟩ : ∃ d₃ : ProdDatum (E.gen.triple g T) (E.gen.triple g X)
      (E.gen.triple g Y), d₃.k.val = d'.k.val ∧ HEq d₃.q d'.q := by
    have aux : ∀ U L M, E0.gen.triple g T = U → E0.gen.triple g X = L →
        E0.gen.triple g Y = M → ∃ d₃ : ProdDatum U L M,
          d₃.k.val = d'.k.val ∧ HEq d₃.q d'.q := by
      rintro _ _ _ rfl rfl rfl
      exact ⟨d',rfl,HEq.rfl⟩
    exact aux _ _ _ (tripleEq i g T).symm (tripleEq i g X).symm (tripleEq i g Y).symm
  have hq' : HEq d₃.q (E.gen.act _ g d.q) := by
    refine hq₃.trans (hq.trans ?_)
    rw [i.gen_eq]
  have hI : HEq (((I.disjSum J).image (prodIdx (D := E0.toFlowCategoryDiagram)
          A0.index d s u)).image (R.r T (prodStratum E0.X d s u)))
      (((I.image (R.r X s)).disjSum (J.image (R.r Y u))).image
        (prodIdx (D := E.toFlowCategoryDiagram) A.index d (i.stratum X s) (i.stratum Y u))) := by
    rw [disjSum_image_map,Finset.image_image,Finset.image_image]
    refine image_heq (OpenCorner.prodEq i d s u) (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact (R.slot T _ (prodIdx (D := E0.toFlowCategoryDiagram) A0.index d s u (.inl a))).1.trans
          (congrArg (fun z => CornerSlot.ofLeft d z) (R.slot X s a).1.symm)
      · exact (R.slot T _ (prodIdx (D := E0.toFlowCategoryDiagram) A0.index d s u (.inr b))).1.trans
          (congrArg (fun z => CornerSlot.ofRight d z) (R.slot Y u b).1.symm)
    · rintro (a | b)
      · exact (R.slot T _ (prodIdx (D := E0.toFlowCategoryDiagram) A0.index d s u (.inl a))).2.trans
          ((cast_heq _ _).trans ((R.slot X s a).2.symm.trans (cast_heq _ _).symm))
      · exact (R.slot T _ (prodIdx (D := E0.toFlowCategoryDiagram) A0.index d s u (.inr b))).2.trans
          ((cast_heq _ _).trans ((R.slot Y u b).2.symm.trans (cast_heq _ _).symm))
  refine chart_inj R rfl (heq_of_eq hs) ?_ ?_
  · rw [disjSum_image_map,Finset.image_image,Finset.image_image]
    refine image_heq hs (I.disjSum J) _ _ ?_ ?_
    · rintro (a | b)
      · exact (ind_slot R g T _ _).unique ((ind_slot R g X s a).ofLeft d d')
      · exact (ind_slot R g T _ _).unique ((ind_slot R g Y u b).ofRight d d' hk)
    · rintro (a | b)
      · exact (ind_bar R g T _ _).trans
          ((bar_congr R g (a.1.1.triple_ofLeft d) (cast_heq _ _)).trans
            ((ind_bar R g X s a).symm.trans (cast_heq _ _).symm))
      · exact (ind_bar R g T _ _).trans
          ((bar_congr R g (b.1.1.triple_ofRight d) (cast_heq _ _)).trans
            ((ind_bar R g Y u b).symm.trans (cast_heq _ _).symm))
  exact (chart_comm R hv g T _ _ _).trans
    ((chartAct_congr A g rfl (heq_of_eq (OpenCorner.prodEq i d s u)) hI
      (R.prod d s u I J x.1 x.2)).trans
    ((A.chartAct_prod g T X Y d d₃ (hk₃.trans hk) hq' (i.stratum X s) (i.stratum Y u) _ _
      ((R.geo X s).e I x.1,(R.geo Y u).e J x.2)).trans
    ((prod_congr' A (tripleEq i g T) (tripleEq i g X) (tripleEq i g Y) d₃ d'
      (shift_comm i g s).symm (shift_comm i g u).symm
      (image_comm R g X s I) (image_comm R g Y u J)
      (chart_comm R hv g X s I x.1).symm (chart_comm R hv g Y u J x.2).symm).trans
      (R.prod d' _ _ _ _ _ _).symm)))

end ImplicitAtlas.Full.EQ.HLift
end


noncomputable section
namespace ImplicitAtlas.Full.EQ.HLift
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4000
open FA FA.ResolutionPullback FA.ResolutionPullback.Atlas FA.ResolutionPullback.Diagram

variable {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable {i : ClosedFlowInclusion B E0} {V : CornerDomains A}
  {A0 : CornerAtlas E0.toFlowCategoryDiagram} {idn0 : CornerIdentification A0}
  (R : ClosedCornerRestriction i V A0 idn0)

variable (hv : ChartActInvariant V)

/-- Lift the action on the fixed atlas and the three given identifications. -/
def liftedAtlas : EquivariantCornerAtlas (newDiagram i) where
  toCornerAtlas := A0
  identification := idn0
  barAct := bar R
  barAct_one := bar_one R
  barAct_mul := bar_mul R
  strataAct_translate := shift_translate i
  lift := ind R
  lift_spec := fun g t s a => ⟨ind_slot R g t s a, ind_bar R g t s a⟩
  chartAct := chart R hv
  chartAct_isRestriction := chart_restriction R hv
  chartAct_level := chart_level R hv
  chartAct_one := chart_one R hv
  chartAct_mul := chart_mul R hv
  chartAct_restr := chart_restr R hv
  chartAct_face := chart_face R hv
  chartAct_prod := chart_prod R hv

def comparison : ClosedCornerRestriction (newInclusion i) V A0 idn0 :=
  ⟨R.index_eq,R.r,R.slot,R.geo,R.strat,R.restr,R.face,R.prod⟩

def output : EquivariantCornerRestriction B V :=
  ⟨newDiagram i,newInclusion i,liftedAtlas R hv,comparison R⟩

end ImplicitAtlas.Full.EQ.HLift
end


namespace ImplicitAtlas.Full.EQ
open HLift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- Pardon, Definition 7.2.4 (equivariant case), on the prescribed open
restriction of Theorem 8.7.13, Part I. -/
theorem equivariant_corner_atlas_open_restrict : EquivariantCornerAtlasOpenRestrictStatement := by
  intro Z P H inst E A C B E0 i V A0 idn0 R hv
  exact ⟨output R hv, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, HEq.rfl, moveBar_heq _ i.gen_eq _ R.index_eq,
    fun g _ s => shift_comm i g s, ind_comm R, chart_comm R hv⟩

end ImplicitAtlas.Full.EQ

