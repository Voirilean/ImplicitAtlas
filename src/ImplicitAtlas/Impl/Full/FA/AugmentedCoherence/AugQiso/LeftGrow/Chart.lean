import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Specs.Full.VA.RelativePartial

/-!
Lifts of the added obstruction coordinates near a finite fibre of the `(I, J)` slice, used to
compare the slices of `deform (I, J)` and `deform (J, J)`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.PureGluingProof ImplicitAtlas.Impl.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
open scoped TensorProduct

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- The obstruction components over the added indices. -/
def tailE (e : GA.E A.lab Finset.univ) : GA.E A.lab (J \ I) :=
  fun a => e ⟨a.val, Finset.mem_univ _⟩

theorem continuous_tailE : Continuous (tailE A I J) :=
  continuous_pi fun _ => continuous_apply _

/-- Replace the obstruction components over `I` by those of the chart point. -/
def vmix (hIJ : I ⊆ J) (v : A.charts.space J) (e : GA.E A.lab Finset.univ) :
    GA.E A.lab Finset.univ :=
  fun a => if h : a.val ∈ I then A.charts.coord J ⟨a.val, hIJ h⟩ v else e a

/-- The time vector `1_I + s 1_{J ∖ I}`. -/
def midTime (s : ℝ) : ι → ℝ := fun a => if a ∈ I then 1 else if a ∈ J then s else 0

theorem midTime_zero : midTime I J 0 = timeOne I := by
  funext a
  unfold midTime timeOne
  by_cases h : a ∈ I
  · simp only [if_pos h]
  · simp only [if_neg h, ite_self]

theorem midTime_one (hIJ : I ⊆ J) : midTime I J 1 = timeOne J := by
  funext a
  unfold midTime timeOne
  by_cases h : a ∈ I
  · simp only [if_pos h, if_pos (hIJ h)]
  · simp only [if_neg h]

theorem added_eq_zero {v : A.charts.space J} (hv : v ∈ GA.extraZero A.charts I J) :
    GA.added A.charts I J v = 0 :=
  funext fun a => hv ⟨a.val, (Finset.mem_sdiff.1 a.2).1⟩ (Finset.mem_sdiff.1 a.2).2

theorem extraZero_of_added {v : A.charts.space J} (hv : GA.added A.charts I J v = 0) :
    v ∈ GA.extraZero A.charts I J :=
  fun a ha => congrFun hv ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩

/-- Lifts of the added obstruction coordinates near the fibre over `x`. -/
structure SliceLift (hIJ : I ⊆ J) (x : X) where
  W : Set (A.charts.space J)
  isOpen_W : IsOpen W
  D : Set (A.charts.space J × GA.E A.lab (J \ I))
  isOpen_D : IsOpen D
  Φ : A.charts.space J × GA.E A.lab (J \ I) → A.charts.space J
  cont : ContinuousOn Φ D
  memW : ∀ p ∈ D, p.1 ∈ W
  mapW : ∀ p ∈ D, Φ p ∈ W
  add : ∀ p ∈ D, GA.added A.charts I J (Φ p) = p.2
  dom : ∀ p ∈ D, ∀ ε, ((Φ p, ε) ∈ D ↔ (p.1, ε) ∈ D)
  comp : ∀ p ∈ D, ∀ ε, (p.1, ε) ∈ D → Φ (Φ p, ε) = Φ (p.1, ε)
  self : ∀ v ∈ W, (v, GA.added A.charts I J v) ∈ D ∧ Φ (v, GA.added A.charts I J v) = v
  star : ∀ p ∈ D, ∀ s : unitInterval, (p.1, (s : ℝ) • p.2) ∈ D
  reg : W ⊆ A.charts.reg J
  regfoot : ∀ z ∈ W, ∀ hz : z ∈ GA.extraZero A.charts I J,
    (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I
  cover : ∀ w ∈ zset A I J x, slicePoint A I J w ∈ W

theorem nonempty_sliceLift (hIJ : I ⊆ J) (x : X) (hb : x ∉ A.boundary) :
    Nonempty (SliceLift A I J hIJ x) := by
  classical
  haveI := A.charts.hausdorff J
  have hfin : (zset A I J x).Finite := finite_slice_supp A I J x
  haveI : Finite ↥(zset A I J x) := hfin.to_subtype
  let v : ↥(zset A I J x) → A.charts.space J := fun w => slicePoint A I J w.val
  have hv0 : ∀ w, GA.added A.charts I J (v w) = 0 := fun w =>
    added_eq_zero A I J (slice_extraZero A I J w.val)
  have hinj : Function.Injective v := by
    intro a b h
    refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (a.2.1.trans b.2.1.symm)
      (Prod.ext ?_ h))))
    rw [slice_time A I J a.val, slice_time A I J b.val]
  obtain ⟨S, hS, hSd⟩ := (Set.finite_range v).t2_separation
  have hchart : ∀ w, ∃ (m : ℕ)
      (e : PartialHomeomorph (A.charts.space J) (VFC.Rn m × GA.E A.lab (J \ I)))
      (U : Set (A.charts.space J)), IsOpen U ∧ v w ∈ U ∧ v w ∈ e.source ∧
        (∀ y ∈ e.source, (e y).2 = GA.added A.charts I J y) ∧ U ⊆ A.charts.reg J ∧
        ∀ z ∈ U, ∀ hz : z ∈ GA.extraZero A.charts I J,
          (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I := by
    intro w
    obtain ⟨_, hp, U, hUo, hvU, hUr, hUf⟩ := exists_shrunk A I J hIJ w.val
    have hnb : v w ∉ A.charts.bd J := by
      intro h
      apply hb
      obtain ⟨x0, hx0, hf⟩ := w.2.2
      obtain rfl : x0 = x := hx0
      exact (A.compatible.2.2.2.2.2.2 ∅ J _ (A.base x0) hf).1 h
    rcases hp with ⟨m, _, e, hve, he⟩ | ⟨m, _, e, _, hvb, _⟩
    · exact ⟨m, e, U, hUo, hvU, hve, fun y hy => (he y hy).1, hUr, hUf⟩
    · exact absurd hvb hnb
  choose m e U hUo hvU hve hadd hUr hUf using hchart
  have hr : ∀ w, ∃ r > 0, Metric.ball (e w (v w)) r ⊆
      (e w).target ∩ (e w).symm ⁻¹' (U w ∩ S (v w)) := by
    intro w
    have ho : IsOpen ((e w).target ∩ (e w).symm ⁻¹' (U w ∩ S (v w))) :=
      (e w).isOpen_inter_preimage_symm ((hUo w).inter (hS _).2)
    refine Metric.isOpen_iff.1 ho _ ⟨(e w).map_source (hve w), ?_⟩
    show (e w).symm (e w (v w)) ∈ U w ∩ S (v w)
    rw [(e w).left_inv (hve w)]
    exact ⟨hvU w, (hS _).1⟩
  choose r hr0 hr using hr
  let V : ↥(zset A I J x) → Set (A.charts.space J) := fun w =>
    (e w).source ∩ (e w) ⁻¹' Metric.ball (e w (v w)) (r w)
  have hVo : ∀ w, IsOpen (V w) := fun w => (e w).isOpen_inter_preimage Metric.isOpen_ball
  have hVsub : ∀ w, ∀ y ∈ V w, y ∈ U w ∧ y ∈ S (v w) := by
    intro w y hy
    have h := (hr w hy.2).2
    change (e w).symm (e w y) ∈ U w ∩ S (v w) at h
    rwa [(e w).left_inv hy.1] at h
  have huniq : ∀ w w' y, y ∈ V w → y ∈ V w' → w = w' := by
    intro w w' y h h'
    apply hinj
    by_contra hne
    exact Set.disjoint_left.1 (hSd (mem_range_self w) (mem_range_self w') hne)
      (hVsub w y h).2 (hVsub w' y h').2
  let Φ : A.charts.space J × GA.E A.lab (J \ I) → A.charts.space J := fun p =>
    if h : ∃ w, p.1 ∈ V w then (e h.choose).symm ((e h.choose p.1).1, p.2) else p.1
  have hΦ : ∀ w (p : A.charts.space J × GA.E A.lab (J \ I)), p.1 ∈ V w →
      Φ p = (e w).symm ((e w p.1).1, p.2) := by
    intro w p hp
    have h : ∃ w, p.1 ∈ V w := ⟨w, hp⟩
    have key : ∀ z, z = w →
        (e z).symm ((e z p.1).1, p.2) = (e w).symm ((e w p.1).1, p.2) := by
      intro z hz
      subst hz
      rfl
    exact (dif_pos h).trans (key _ (huniq _ _ _ h.choose_spec hp))
  have hz : ∀ w, e w (v w) = ((e w (v w)).1, (0 : GA.E A.lab (J \ I))) := fun w =>
    Prod.ext rfl ((hadd w _ (hve w)).trans (hv0 w))
  have hball : ∀ w, Metric.ball (e w (v w)) (r w) =
      Metric.ball (e w (v w)).1 (r w) ×ˢ Metric.ball (0 : GA.E A.lab (J \ I)) (r w) := by
    intro w
    rw [ball_prod_same, ← hz w]
  have hmem : ∀ w (p : A.charts.space J × GA.E A.lab (J \ I)), p.1 ∈ V w →
      p.2 ∈ Metric.ball (0 : GA.E A.lab (J \ I)) (r w) →
      ((e w p.1).1, p.2) ∈ Metric.ball (e w (v w)) (r w) := by
    intro w p h1 h2
    have h3 : e w p.1 ∈ Metric.ball (e w (v w)) (r w) := h1.2
    rw [hball w] at h3 ⊢
    exact ⟨h3.1, h2⟩
  have hsnd : ∀ w y, y ∈ V w →
      GA.added A.charts I J y ∈ Metric.ball (0 : GA.E A.lab (J \ I)) (r w) := by
    intro w y hy
    have h3 : e w y ∈ Metric.ball (e w (v w)) (r w) := hy.2
    rw [hball w] at h3
    rw [← hadd w y hy.1]
    exact h3.2
  have hΦV : ∀ w (p : A.charts.space J × GA.E A.lab (J \ I)), p.1 ∈ V w →
      p.2 ∈ Metric.ball (0 : GA.E A.lab (J \ I)) (r w) →
      Φ p ∈ V w ∧ e w (Φ p) = ((e w p.1).1, p.2) := by
    intro w p h1 h2
    have h3 := hmem w p h1 h2
    have h4 := (hr w h3).1
    have h5 : e w (Φ p) = ((e w p.1).1, p.2) := by rw [hΦ w p h1, (e w).right_inv h4]
    refine ⟨⟨?_, ?_⟩, h5⟩
    · rw [hΦ w p h1]
      exact (e w).map_target h4
    · show e w (Φ p) ∈ Metric.ball (e w (v w)) (r w)
      rw [h5]
      exact h3
  let D : Set (A.charts.space J × GA.E A.lab (J \ I)) :=
    ⋃ w, V w ×ˢ Metric.ball (0 : GA.E A.lab (J \ I)) (r w)
  have hD : ∀ p, p ∈ D ↔ ∃ w, p.1 ∈ V w ∧ p.2 ∈ Metric.ball (0 : GA.E A.lab (J \ I)) (r w) :=
    fun p => by simp only [D, mem_iUnion, mem_prod]
  refine ⟨{
    W := ⋃ w, V w
    isOpen_W := isOpen_iUnion hVo
    D := D
    isOpen_D := isOpen_iUnion fun w => (hVo w).prod Metric.isOpen_ball
    Φ := Φ
    cont := ?_
    memW := ?_
    mapW := ?_
    add := ?_
    dom := ?_
    comp := ?_
    self := ?_
    star := ?_
    reg := ?_
    regfoot := ?_
    cover := ?_ }⟩
  · intro p hp
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    have h3 := hmem w p h1 h2
    have hloc : Φ =ᶠ[𝓝 p] fun q => (e w).symm ((e w q.1).1, q.2) := by
      filter_upwards [((hVo w).preimage continuous_fst).mem_nhds h1] with q hq
      exact hΦ w q hq
    refine (ContinuousAt.congr ?_ hloc.symm).continuousWithinAt
    have h4 : ContinuousAt (fun q : A.charts.space J × GA.E A.lab (J \ I) =>
        ((e w q.1).1, q.2)) p :=
      (continuous_fst.continuousAt.comp (((e w).continuousAt h1.1).comp
        continuous_fst.continuousAt)).prod continuous_snd.continuousAt
    exact ContinuousAt.comp (g := (e w).symm)
      (f := fun q : A.charts.space J × GA.E A.lab (J \ I) => ((e w q.1).1, q.2))
      ((e w).continuousAt_symm (hr w h3).1) h4
  · intro p hp
    obtain ⟨w, h1, _⟩ := (hD p).1 hp
    exact mem_iUnion.2 ⟨w, h1⟩
  · intro p hp
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    exact mem_iUnion.2 ⟨w, (hΦV w p h1 h2).1⟩
  · intro p hp
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    obtain ⟨h3, h4⟩ := hΦV w p h1 h2
    rw [← hadd w _ h3.1, h4]
  · intro p hp ε
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    have h3 := (hΦV w p h1 h2).1
    rw [hD, hD]
    constructor
    · rintro ⟨w', h4, h5⟩
      obtain rfl := huniq w' w _ h4 h3
      exact ⟨w', h1, h5⟩
    · rintro ⟨w', h4, h5⟩
      obtain rfl := huniq w' w _ h4 h1
      exact ⟨w', h3, h5⟩
  · intro p hp ε hε
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    obtain ⟨h3, h4⟩ := hΦV w p h1 h2
    rw [hΦ w (Φ p, ε) h3, hΦ w (p.1, ε) h1, h4]
  · intro y hy
    obtain ⟨w, hw⟩ := mem_iUnion.1 hy
    refine ⟨(hD _).2 ⟨w, hw, hsnd w y hw⟩, ?_⟩
    rw [hΦ w (y, GA.added A.charts I J y) hw]
    show (e w).symm ((e w y).1, GA.added A.charts I J y) = y
    rw [← hadd w y hw.1]
    exact (e w).left_inv hw.1
  · intro p hp s
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    refine (hD _).2 ⟨w, h1, ?_⟩
    rw [mem_ball_zero_iff] at h2 ⊢
    refine lt_of_le_of_lt ?_ h2
    show ‖(s : ℝ) • p.2‖ ≤ ‖p.2‖
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  · intro y hy
    obtain ⟨w, hw⟩ := mem_iUnion.1 hy
    exact hUr w (hVsub w y hw).1
  · intro z hz' hz''
    obtain ⟨w, hw⟩ := mem_iUnion.1 hz'
    exact hUf w z (hVsub w z hw).1 hz''
  · intro w hw
    refine mem_iUnion.2 ⟨⟨w, hw⟩, hve ⟨w, hw⟩, ?_⟩
    exact Metric.mem_ball_self (hr0 ⟨w, hw⟩)

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso
end
