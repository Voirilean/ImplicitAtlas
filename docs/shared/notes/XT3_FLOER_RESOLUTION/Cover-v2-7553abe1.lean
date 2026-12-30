import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Restriction
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActChart.Main

/-! Pardon, proof of Prop. 7.5.5 (ii). Choose a finite set on each free orbit
of triples and propagate its covering property to every closed corner. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace ImplicitAtlas.Full.FA.ResolutionExistence
open ResolutionPullback SystemLift
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)


section Coverage
variable {X Y S ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
  [T2Space X] [PartialOrder S] [Fintype S] [DecidableEq ι] [DecidableEq κ]
  {L : GA.Labels.{0,0} ι} {M : GA.Labels.{0,0} κ} {d : ℤ}

def Covers (F : GA.PreAtlas X L) (U : Set ι) : Prop :=
  ∀ x, ∃ I : Finset ι, (I : Set ι) ⊆ U ∧ ∃ y, y ∈ F.charts.reg I ∧
    GA.Foot F.transitions ∅ I y (F.base x)

omit [CompactSpace X] [T2Space X] [DecidableEq ι] in
theorem covers_image {F : GA.PreAtlas X L} {G : GA.PreAtlas Y M} {f : ι → κ}
    {r : X → Y → Prop} {h : ∀ I, F.charts.space I ≃ₜ G.charts.space (I.image f)}
    (hr : IsRestriction F G f r h) {U : Set ι} {V : Set κ}
    (hU : Covers F U) (hUV : Set.MapsTo f U V) : Covers G V := by
  intro y
  obtain ⟨_, _, _, _, _, reg, _, graph, _, onto, base⟩ := hr
  obtain ⟨x, hx⟩ := onto y
  obtain ⟨I, hI, z, hz, hf⟩ := hU x
  refine ⟨I.image f, ?_, h I z, (reg I z).mp hz,
    (graph_congr G.charts G.transitions (Finset.image_empty f) rfl (HEq.refl (h I z))
      (base x y hx)).mp ((graph ∅ I z _).mp hf)⟩
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  exact hUV (hI hi)

theorem covers_closed (SA : VA.StratifiedAtlas X S ι d) (s : S) {U : Set ι}
    (hU : GA.IsSubatlas SA.atlas U) : Covers (SA.closedStratumPre s) U := by
  intro x
  obtain ⟨I, hI, y, hy, hf⟩ := hU x.1
  have hle : SA.chartLevel I y ≤ s := by
    rw [SA.agree.2.2 _ _ _ _ hf, SA.agree.2.1]
    exact x.2
  exact ⟨I, hI, ⟨y, hle⟩, hy, (Atlas.foot_closed SA s ∅ I _ _).mpr hf⟩
end Coverage

abbrev CIdx (t : FlowTriple P) (s : E.X.Strata t) :=
  cornerIndex E.toFlowCategoryDiagram A.index t s

open FModule.Strata

theorem top_slot (t : FlowTriple P) (h : E.X.Supp t) (a : CIdx A t (top E.X t h)) :
    a.1.1 = (FlowFactors.top t).slot (Fin.last 0) := by
  obtain ⟨u, hu, i, hi⟩ := a.1.2
  obtain rfl := le_antisymm (le_top E.X t h u) hu
  rw [← hi]
  exact congrArg (FlowFactors.top t).slot (Subsingleton.elim (α := Fin 1) i _)

theorem top_triple (t : FlowTriple P) (h : E.X.Supp t) (a : CIdx A t (top E.X t h)) :
    a.1.1.triple = t := by
  rw [top_slot A t h a, FlowFactors.slot_triple, FlowFactors.top_factor]

include A in
theorem act_top (g : H) (t : FlowTriple P) (h : E.X.Supp t) :
    E.strataAct g (top E.X t h) = top E.X _ (E.suppAct g t h) := by
  obtain ⟨hm, he, _⟩ := A.strataAct_translate g t (top E.X t h)
  apply (codim_eq_zero_iff _ _ _ _).mp
  unfold FModule.Strata.codim FlowFactors.codim
  rw [hm, he]
  exact FlowFactors.codim_top t

def Good (t : FlowTriple P) (S : Set (A.index t)) : Prop :=
  (∀ _a ∈ S, E.X.Supp t) ∧
  ∀ h : E.X.Supp t, GA.IsSubatlas (A.atlas t (top E.X t h)).atlas
    {a | ∃ b ∈ S, HEq a.2 b}

theorem local_cover (t : FlowTriple P) : ∃ S : Set (A.index t), S.Finite ∧ Good A t S := by
  by_cases h : E.X.Supp t
  · obtain ⟨I, hi⟩ := GA.finiteSubatlasExists (A.atlas t (top E.X t h)).atlas
    let f := fun a : CIdx A t (top E.X t h) =>
      cast (congrArg A.index (top_triple A t h a)) a.2
    refine ⟨f '' (I : Set _), I.finite_toSet.image f, fun _ _ => h, fun _ =>
      GA.isSubatlas_mono _ ?_ hi⟩
    exact fun a ha => ⟨f a, Set.mem_image_of_mem _ ha, (cast_heq _ _).symm⟩
  · exact ⟨∅, Set.finite_empty, fun _ ha => ha.elim, fun ht => (h ht).elim⟩

theorem bar_congr (g : H) {u v : FlowTriple P} (e : u = v)
    {a : A.index u} {b : A.index v} (h : HEq a b) :
    HEq (A.barAct g u a) (A.barAct g v b) := by
  subst e
  cases h
  rfl

theorem good_image (g : H) (t : FlowTriple P) {S : Set (A.index t)} (hs : Good A t S) :
    Good A (E.gen.triple g t) (A.barAct g t '' S) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact E.suppAct g t (hs.1 _ ha)
  intro h'
  have h := E.suppAct g⁻¹ _ h'
  rw [E.gen.triple_inv] at h
  refine Eq.mp (congrArg (fun u : E.X.Strata (E.gen.triple g t) =>
    GA.IsSubatlas (A.atlas (E.gen.triple g t) u).atlas
      {a | ∃ b ∈ A.barAct g t '' S, HEq a.2 b}) (act_top A g t h)) ?_
  refine covers_image (A.chartAct_isRestriction g t (top E.X t h)) (hs.2 h) ?_
  rintro a ⟨b, hb, he⟩
  exact ⟨A.barAct g t b, Set.mem_image_of_mem _ hb,
    (A.lift_spec g _ _ a).2.trans (bar_congr A g (top_triple A t h a) he)⟩

theorem equivariant_cover :
    ∃ B : ∀ t, Set (A.index t), (∀ t, (B t).Finite) ∧ (∀ t, Good A t (B t)) ∧
      ∀ g t, A.barAct g t '' B t = B (E.gen.triple g t) := by
  choose S fin hs using local_cover A
  let B := fun t => cast (congrArg (fun u => Set (A.index u)) (gel_spec E.gen t))
    (A.barAct (gel E.gen t) (orep E.gen t) '' S (orep E.gen t))
  have rep (g : H) (u t : FlowTriple P) (hu : u = orep E.gen t) (hg : g = gel E.gen t) :
      HEq (B t) (A.barAct g u '' S u) := by
    subst hu hg
    exact cast_heq _ _
  have both (g : H) (u t : FlowTriple P) (ht : E.gen.triple g u = t)
      (hb : HEq (B t) (A.barAct g u '' S u)) : (B t).Finite ∧ Good A t (B t) := by
    subst ht
    rw [eq_of_heq hb]
    exact ⟨(fin u).image _, good_image A g u (hs u)⟩
  have ok (t) := both _ _ t (gel_spec E.gen t) (rep _ _ _ rfl rfl)
  refine ⟨B, fun t => (ok t).1, fun t => (ok t).2, ?_⟩
  intro g t
  have aux (h : H) (u v : FlowTriple P) (e : E.gen.triple h u = v)
      (hv : HEq (B v) (A.barAct h u '' S u))
      (hw : HEq (B (E.gen.triple g v)) (A.barAct (g*h) u '' S u)) :
      A.barAct g v '' B v = B (E.gen.triple g v) := by
    subst e
    rw [eq_of_heq hv, Set.image_image]
    apply eq_of_heq
    refine HEq.trans ?_ hw.symm
    have img {s t : FlowTriple P} (he : s = t) (f : A.index u → A.index s)
        (k : A.index u → A.index t) (hef : ∀ a, HEq (f a) (k a)) :
        HEq (f '' S u) (k '' S u) := by
      subst he
      rw [show f = k from funext fun a => eq_of_heq (hef a)]
    exact img (E.gen.triple_mul g h u).symm _ _ fun a => (A.barAct_mul g h u a).symm
  exact aux _ _ _ (gel_spec E.gen t) (rep _ _ _ rfl rfl)
    (rep _ _ _ (orep_triple E.gen g t).symm (gel_triple E.gen g t).symm)

variable (B : ∀ t, Set (A.index t))

abbrev SmallIdx (t : FlowTriple P) (s : E.X.Strata t) :=
  cornerIndex E.toFlowCategoryDiagram (fun u => ↥(B u)) t s

def inc (t : FlowTriple P) (s : E.X.Strata t) (a : SmallIdx A B t s) : CIdx A t s :=
  ⟨a.1, a.2.1⟩

theorem inc_inj (t : FlowTriple P) (s : E.X.Strata t) : Function.Injective (inc A B t s) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp h
  exact (Sigma.mk.inj_iff).mpr ⟨rfl, heq_of_eq (Subtype.ext (eq_of_heq he))⟩

theorem covers_corner (hB : ∀ t, Good A t (B t)) (t : FlowTriple P) (s : E.X.Strata t) :
    GA.IsSubatlas (A.atlas t s).atlas (Set.range (inc A B t s)) := by
  have ht := (nonempty_iff E.X t).mp ⟨s⟩
  have hle := le_top E.X t ht s
  refine covers_image (A.identification.restr_isRestriction t s _ hle)
    (covers_closed (A.atlas t _) ⟨s, hle⟩ ((hB t).2 ht)) ?_
  rintro a ⟨b, hb, he⟩
  have aux {u v : FlowTriple P} (e : u = v) {a : A.index u} {b : A.index v}
      (he : HEq a b) (hb : b ∈ B v) : a ∈ B u := by
    subst e
    rwa [eq_of_heq he]
  exact ⟨⟨⟨a.1.1, a.1.2.anti hle⟩, a.2, aux (top_triple A t ht a) he hb⟩, rfl⟩
end ImplicitAtlas.Full.FA.ResolutionExistence
end
