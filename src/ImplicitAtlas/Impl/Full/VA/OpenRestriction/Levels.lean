import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Basic
import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Reindex

/-! Chart levels and transport of the complete obstruction labels. -/
noncomputable section
open Set Topology
namespace ImplicitAtlas.Full.VA.OpenRestrict

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000

variable {X X₀ S S₀ : Type}
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
  [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
  {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
  {A : StratifiedAtlas X S ι d} {f : ι₀ ≃ ι}
  {lab₀ : GA.Labels.{0, 0} ι₀} {P : GA.PreAtlas X₀ lab₀}
  {j : X₀ → X} {V : ∀ I : Finset ι, Set (A.atlas.charts.space I)}
  (R : GA.OpenRestriction A.atlas f P j V) (φ : S₀ ↪o S)
  (hv : ∀ (I : Finset ι) (y : A.atlas.charts.space I), y ∈ V I →
      A.chartLevel I y ∈ Set.range φ)

open GA.OpenRestriction

private def bundle (l : ι₀ → FA.IndexLabel) : GA.Labels.{0,0} ι₀ where
  Γ a := (l a).Γ
  group a := (l a).group
  finiteGroup a := (l a).finiteGroup
  E a := (l a).E
  normed a := (l a).normed
  normedSpace a := (l a).normedSpace
  finiteDimensional a := (l a).finiteDimensional
  ρ a := (l a).ρ

include R in
theorem labEq : labels A.atlas.lab f = lab₀ :=
  congrArg bundle (funext R.label)

include R in
theorem dimEq (I : Finset ι₀) : GA.dimE lab₀ I = GA.dimE A.atlas.lab (I.image f) :=
  (congrArg (fun L => GA.dimE L I) (labEq R).symm).trans (dim _ _ I)

private theorem moveGroup {L L' : GA.Labels.{0,0} ι₀} (h : L = L')
    {I : Finset ι₀} (g : GA.Gamma L' I) :
    ∃ k : GA.Gamma L I, ∀ a : ↥I, HEq (k a) (g a) := by
  subst L'
  exact ⟨g, fun _ => HEq.rfl⟩

private theorem moveE {L L' : GA.Labels.{0,0} ι₀} (h : L = L') (I : Finset ι₀) :
    ∃ b : GA.E L I ≃ₜ GA.E L' I, ∀ (v : GA.E L I) (a : ↥I), HEq (b v a) (v a) := by
  subst L'
  exact ⟨Homeomorph.refl _, fun _ _ => HEq.rfl⟩

theorem obstruction (I J : Finset ι₀) :
    ∃ b : GA.E A.atlas.lab (J.image f \ I.image f) ≃ₜ GA.E lab₀ (J \ I),
    ∀ z : P.charts.space J,
      b (GA.added A.atlas.charts (I.image f) (J.image f) (R.e J z)) = GA.added P.charts I J z := by
  obtain ⟨b, hb⟩ := moveE (labEq R) (J \ I)
  refine ⟨(obs A.atlas.lab f I J).trans b, fun z => ?_⟩
  funext a
  exact eq_of_heq ((hb (obs A.atlas.lab f I J
    (GA.added A.atlas.charts (I.image f) (J.image f) (R.e J z))) a).trans
      (R.coord J ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩ z))

def level (I : Finset ι₀) (y : P.charts.space I) : S₀ :=
  (hv _ (R.e I y) (R.range_eq I ▸ (show R.e I y ∈ range (R.e I) from ⟨y, rfl⟩))).choose

theorem level_eq (I : Finset ι₀) (y : P.charts.space I) :
    φ (level R φ hv I y) = A.chartLevel (I.image f) (R.e I y) :=
  (hv _ (R.e I y) (by rw [← R.range_eq]; exact ⟨y, rfl⟩)).choose_spec

theorem lsc (I : Finset ι₀) (s : S₀) : IsOpen {y | s ≤ level R φ hv I y} := by
  have e : {y | s ≤ level R φ hv I y} =
      R.e I ⁻¹' {z | φ s ≤ A.chartLevel (I.image f) z} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, ← level_eq R φ hv, φ.le_iff_le]
  rw [e]
  exact (A.chart_lsc _ _).preimage (R.openEmbedding I).continuous

def base : Stratification X₀ S₀ where
  level x := level R φ hv ∅ (P.base x)
  upper_open s := (lsc R φ hv ∅ s).preimage P.base.continuous
  boundary := φ ⁻¹' A.baseStrata.boundary
  boundary_downward _ _ h ht := A.baseStrata.boundary_downward (φ.monotone h) ht
  dim s := A.baseStrata.dim (φ s)

theorem bd (I : Finset ι₀) :
    level R φ hv I ⁻¹' (base R φ hv).boundary = P.charts.bd I := by
  ext y
  change φ (level R φ hv I y) ∈ A.baseStrata.boundary ↔ _
  rw [level_eq, R.bd, ← A.chart_bd]
  rfl

theorem invariant (I : Finset ι₀) (g : GA.Gamma lab₀ I) (y : P.charts.space I) :
    level R φ hv I (P.charts.act I g y) = level R φ hv I y := by
  obtain ⟨k, hk⟩ := moveGroup (labEq R) g
  have he := R.act I g (up A.atlas.lab f I k)
    (fun a => (heq_of_eq (up_apply _ _ _ k a)).trans (hk a)) y
  apply φ.injective
  rw [level_eq, level_eq, he, A.chart_inv]

private theorem chart_congr {I J : Finset ι} (h : I = J)
    {y : A.atlas.charts.space I} {x : A.atlas.charts.space J} (he : HEq y x) :
    A.chartLevel I y = A.chartLevel J x := by
  subst J
  rw [eq_of_heq he]

theorem base_eq (x : X₀) : φ ((base R φ hv).level x) = A.baseStrata.level (j x) :=
  (level_eq R φ hv ∅ (P.base x)).trans
    ((chart_congr (A := A) (Finset.image_empty (f := ⇑f)) (R.base x)).trans (A.agree.2.1 _))

theorem agree (hP : P.Valid d) :
    strataAgree (base R φ hv) (GA.Atlas.ofPre P hP) (level R φ hv) := by
  refine ⟨congrArg (fun D => P.base ⁻¹' D) (bd R φ hv ∅), fun _ => rfl, ?_⟩
  intro I J y x h
  apply φ.injective
  rw [level_eq, level_eq]
  exact A.agree.2.2 _ _ _ _ ((R.foot_iff I J y x).mp h)

end ImplicitAtlas.Full.VA.OpenRestrict
end
