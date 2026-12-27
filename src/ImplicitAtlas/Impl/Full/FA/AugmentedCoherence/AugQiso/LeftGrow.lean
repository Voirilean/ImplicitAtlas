import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.LeftGrow.Chart
import ImplicitAtlas.Specs.Full.VA.OrientedComparison

/-!
Pardon §4.2: at a point of `V_I ∩ V_J` the transfer of relative partial virtual cochains
`(I, J) → (J, J)` is a quasi-isomorphism. No orientability is used.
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

section Slide

variable {A I J} {hIJ : I ⊆ J} {x : X} (L : SliceLift A I J hIJ x)

/-- The part of the `(I, J)` slice on which the lift is defined. -/
def Nset : Set (Slice A I J) :=
  {w | (slicePoint A I J w, tailE A I J w.val.val.1) ∈ L.D}

/-- The part of the `(J, J)` slice over the lifting neighbourhood. -/
def Mset : Set (Slice A J J) := {q | slicePoint A J J q ∈ L.W}

theorem continuous_slicePair :
    Continuous fun w : Slice A I J => (slicePoint A I J w, tailE A I J w.val.val.1) :=
  (continuous_slicePoint A I J).prod_mk ((continuous_tailE A I J).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))

theorem isOpen_Nset : IsOpen (Nset L) := L.isOpen_D.preimage continuous_slicePair

theorem isOpen_Mset : IsOpen (Mset L) := L.isOpen_W.preimage (continuous_slicePoint A J J)

theorem slide_dom (w : ↥(Nset L)) (s : unitInterval) :
    (slicePoint A I J w.val, (s : ℝ) • tailE A I J w.val.val.val.1) ∈ L.D :=
  L.star _ w.2 s

/-- The lifted chart point along the homotopy. -/
def slidePoint (w : ↥(Nset L)) (s : unitInterval) : A.charts.space J :=
  L.Φ (slicePoint A I J w.val, (s : ℝ) • tailE A I J w.val.val.val.1)

theorem slide_mem (w : ↥(Nset L)) (s : unitInterval) :
    (vmix A I J hIJ (slidePoint L w s) w.val.val.val.1, midTime I J s, slidePoint L w s) ∈
      VA.deform A J J := by
  have hD := slide_dom L w s
  have hW : slidePoint L w s ∈ L.W := L.mapW _ hD
  have hadd : GA.added A.charts I J (slidePoint L w s) =
      (s : ℝ) • tailE A I J w.val.val.val.1 := L.add _ hD
  refine (VA.mem_deform A J J).2 ⟨Finset.Subset.refl J, L.reg hW, fun a => ?_,
    fun a ha => ?_, fun a => ?_, ?_⟩
  · show 0 ≤ midTime I J s a
    unfold midTime
    split_ifs
    · exact zero_le_one
    · exact s.2.1
    · exact le_refl _
  · show midTime I J s a = 0
    unfold midTime
    rw [if_neg (fun h => ha (hIJ h)), if_neg ha]
  · show A.charts.coord J a (slidePoint L w s) = midTime I J s a.val •
      vmix A I J hIJ (slidePoint L w s) w.val.val.val.1 ⟨a.val, Finset.mem_univ _⟩
    unfold midTime vmix
    by_cases ha : a.val ∈ I
    · rw [if_pos ha, dif_pos ha, one_smul]
    · rw [if_neg ha, if_pos a.2, dif_neg ha]
      exact congrFun hadd ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩
  · show ∃ y ∈ A.charts.reg (VA.positiveIndex (midTime I J s)),
      GA.Foot A.transitions (VA.positiveIndex (midTime I J s)) J (slidePoint L w s) y
    by_cases hs : (s : ℝ) = 0
    · have hpos : VA.positiveIndex (midTime I J s) = I := by
        rw [hs, midTime_zero, positiveIndex_timeOne]
      have hz : slidePoint L w s ∈ GA.extraZero A.charts I J := by
        refine extraZero_of_added A I J ?_
        rw [hadd, hs, zero_smul]
      have key : ∀ K, K = I → ∃ y ∈ A.charts.reg K,
          GA.Foot A.transitions K J (slidePoint L w s) y := by
        intro K hK
        subst hK
        exact ⟨_, L.regfoot _ hW hz, ⟨hIJ, hz, rfl⟩⟩
      exact key _ hpos
    · have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
      have hpos : VA.positiveIndex (midTime I J s) = J := by
        ext a
        rw [VA.mem_positiveIndex]
        unfold midTime
        by_cases ha : a ∈ I
        · rw [if_pos ha]
          exact ⟨fun _ => hIJ ha, fun _ => one_pos⟩
        · rw [if_neg ha]
          by_cases ha' : a ∈ J
          · rw [if_pos ha']
            exact ⟨fun _ => ha', fun _ => hs'⟩
          · rw [if_neg ha']
            exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h ha'⟩
      have key : ∀ K, K = J → ∃ y ∈ A.charts.reg K,
          GA.Foot A.transitions K J (slidePoint L w s) y := by
        intro K hK
        subst hK
        exact ⟨_, L.reg hW, (A.compatible.1 K _ _).2 rfl⟩
      exact key _ hpos

/-- The homotopy from the inclusion of the `(I, J)` slice to the lifted map. -/
def slide : C(↥(Nset L) × unitInterval, ↥(VA.deform A J J)) :=
  ⟨fun p => ⟨_, slide_mem L p.1 p.2⟩, by
    have hw : Continuous fun p : ↥(Nset L) × unitInterval => p.1.val.val.val :=
      continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))
    have hs : Continuous fun p : ↥(Nset L) × unitInterval => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hv : Continuous fun p : ↥(Nset L) × unitInterval => slidePoint L p.1 p.2 := by
      refine L.cont.comp_continuous (Continuous.prod_mk ?_ (hs.smul ?_))
        (fun p => slide_dom L p.1 p.2)
      · exact (continuous_slicePoint A I J).comp (continuous_subtype_val.comp continuous_fst)
      · exact (continuous_tailE A I J).comp (continuous_fst.comp hw)
    refine Continuous.subtype_mk (Continuous.prod_mk (continuous_pi fun a => ?_)
      (Continuous.prod_mk (continuous_pi fun a => ?_) hv)) _
    · unfold vmix
      by_cases h : a.val ∈ I
      · simp only [dif_pos h]
        exact (A.charts.continuous_coord J ⟨a.val, hIJ h⟩).comp hv
      · simp only [dif_neg h]
        exact (continuous_apply a).comp (continuous_fst.comp hw)
    · unfold midTime
      by_cases h : a ∈ I
      · simp only [if_pos h]
        exact continuous_const
      · by_cases h' : a ∈ J
        · simp only [if_neg h, if_pos h']
          exact hs
        · simp only [if_neg h, if_neg h']
          exact continuous_const⟩

/-- The lifted map between the slices. -/
def forth : C(↥(Nset L), ↥(Mset L)) :=
  ⟨fun w => ⟨⟨slide L (w, 1), fun a ha => by
      show midTime I J ((1 : unitInterval) : ℝ) a = 1
      rw [Set.Icc.coe_one, midTime_one I J hIJ]
      exact if_pos ha⟩, L.mapW _ (slide_dom L w 1)⟩,
    (((slide L).continuous.comp (continuous_id.prod_mk continuous_const)).subtype_mk _).subtype_mk
      _⟩

theorem base_dom (q : ↥(Mset L)) : (slicePoint A J J q.val, (0 : GA.E A.lab (J \ I))) ∈ L.D := by
  have h := L.star _ (L.self _ q.2).1 0
  rwa [Set.Icc.coe_zero, zero_smul] at h

/-- The chart point of the inverse map. -/
def backPoint (q : ↥(Mset L)) : A.charts.space J := L.Φ (slicePoint A J J q.val, 0)

theorem back_mem (q : ↥(Mset L)) :
    (vmix A I J hIJ (backPoint L q) q.val.val.val.1, timeOne I, backPoint L q) ∈
      VA.deform A I J := by
  have hD := base_dom L q
  have hW : backPoint L q ∈ L.W := L.mapW _ hD
  have hz : backPoint L q ∈ GA.extraZero A.charts I J :=
    extraZero_of_added A I J (L.add _ hD)
  refine (VA.mem_deform A I J).2 ⟨hIJ, L.reg hW, fun a => ?_, fun a ha => if_neg ha,
    fun a => ?_, ?_⟩
  · show 0 ≤ timeOne I a
    unfold timeOne
    split_ifs
    · exact zero_le_one
    · exact le_refl _
  · show A.charts.coord J a (backPoint L q) = timeOne I a.val •
      vmix A I J hIJ (backPoint L q) q.val.val.val.1 ⟨a.val, Finset.mem_univ _⟩
    unfold timeOne vmix
    by_cases ha : a.val ∈ I
    · rw [if_pos ha, dif_pos ha, one_smul]
    · rw [if_neg ha, zero_smul]
      exact hz a ha
  · show ∃ y ∈ A.charts.reg (VA.positiveIndex (timeOne I)),
      GA.Foot A.transitions (VA.positiveIndex (timeOne I)) J (backPoint L q) y
    have key : ∀ K, K = I → ∃ y ∈ A.charts.reg K,
        GA.Foot A.transitions K J (backPoint L q) y := by
      intro K hK
      subst hK
      exact ⟨_, L.regfoot _ hW hz, ⟨hIJ, hz, rfl⟩⟩
    exact key _ (positiveIndex_timeOne I)

theorem tail_slice_eq (q : Slice A J J) :
    tailE A I J q.val.val.1 = GA.added A.charts I J (slicePoint A J J q) := by
  funext a
  have ha := (Finset.mem_sdiff.1 a.2).1
  exact (slice_coord A J J q ⟨a.val, ha⟩ ha).symm

theorem back_Nset (q : ↥(Mset L)) :
    (backPoint L q, tailE A I J (vmix A I J hIJ (backPoint L q) q.val.val.val.1)) ∈ L.D := by
  have e : tailE A I J (vmix A I J hIJ (backPoint L q) q.val.val.val.1) =
      tailE A I J q.val.val.val.1 :=
    funext fun a => dif_neg (Finset.mem_sdiff.1 a.2).2
  rw [e, tail_slice_eq]
  exact (L.dom _ (base_dom L q) _).2 (L.self _ q.2).1

/-- The inverse map between the slices. -/
def back : C(↥(Mset L), ↥(Nset L)) :=
  ⟨fun q => ⟨⟨⟨_, back_mem L q⟩, fun _ ha => if_pos ha⟩, back_Nset L q⟩, by
    have hv : Continuous (backPoint L) :=
      L.cont.comp_continuous (((continuous_slicePoint A J J).comp
        continuous_subtype_val).prod_mk continuous_const) (base_dom L)
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prod_mk (continuous_pi fun a => ?_) (Continuous.prod_mk continuous_const hv))
      _) _) _
    unfold vmix
    by_cases h : a.val ∈ I
    · simp only [dif_pos h]
      exact (A.charts.continuous_coord J ⟨a.val, hIJ h⟩).comp hv
    · simp only [dif_neg h]
      exact (continuous_apply a).comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))⟩

theorem vmix_self (w : Slice A I J) :
    vmix A I J hIJ (slicePoint A I J w) w.val.val.1 = w.val.val.1 := by
  funext a
  unfold vmix
  by_cases h : a.val ∈ I
  · rw [dif_pos h]
    exact slice_coord A I J w ⟨a.val, hIJ h⟩ h
  · rw [dif_neg h]

/-- A point of the `(I, J)` slice has no added obstruction values in its chart point. -/
theorem lift_base (w : ↥(Nset L)) :
    L.Φ (slicePoint A I J w.val, 0) = slicePoint A I J w.val := by
  have h := (L.self _ (L.memW _ w.2)).2
  rwa [added_eq_zero A I J (slice_extraZero A I J w.val)] at h

theorem back_forth (w : ↥(Nset L)) : back L (forth L w) = w := by
  have hv : backPoint L (forth L w) = slicePoint A I J w.val := by
    have hD := slide_dom L w 1
    have h0 : (slicePoint A I J w.val, (0 : GA.E A.lab (J \ I))) ∈ L.D := by
      have h := L.star _ w.2 0
      rwa [Set.Icc.coe_zero, zero_smul] at h
    exact (L.comp _ hD 0 h0).trans (lift_base L w)
  refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ hv))))
  · show vmix A I J hIJ (backPoint L (forth L w))
      (vmix A I J hIJ (slidePoint L w 1) w.val.val.val.1) = w.val.val.val.1
    rw [hv]
    refine Eq.trans ?_ (vmix_self (hIJ := hIJ) w.val)
    funext a
    unfold vmix
    by_cases h : a.val ∈ I
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_neg h]
  · exact (slice_time A I J w.val).symm

theorem forth_back (q : ↥(Mset L)) : forth L (back L q) = q := by
  have hv : slidePoint L (back L q) 1 = slicePoint A J J q.val := by
    have hD := base_dom L q
    have e : tailE A I J (back L q).val.val.val.1 =
        GA.added A.charts I J (slicePoint A J J q.val) := by
      rw [← tail_slice_eq]
      exact funext fun a => dif_neg (Finset.mem_sdiff.1 a.2).2
    show L.Φ (backPoint L q, ((1 : unitInterval) : ℝ) • tailE A I J (back L q).val.val.val.1) = _
    rw [Set.Icc.coe_one, one_smul, e]
    exact (L.comp _ hD _ (L.self _ q.2).1).trans (L.self _ q.2).2
  refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ hv))))
  · show vmix A I J hIJ (slidePoint L (back L q) 1)
      (vmix A I J hIJ (backPoint L q) q.val.val.val.1) = q.val.val.val.1
    rw [hv]
    funext a
    unfold vmix
    by_cases h : a.val ∈ I
    · rw [dif_pos h]
      exact slice_coord A J J q.val ⟨a.val, hIJ h⟩ (hIJ h)
    · rw [dif_neg h, dif_neg h]
  · show midTime I J ((1 : unitInterval) : ℝ) = q.val.val.val.2.1
    rw [Set.Icc.coe_one, midTime_one I J hIJ, slice_time A J J q.val]

theorem slide_zero (w : ↥(Nset L)) : (slide L (w, 0)).val = w.val.val.val := by
  have hv : slidePoint L w 0 = slicePoint A I J w.val := by
    unfold slidePoint
    rw [Set.Icc.coe_zero, zero_smul]
    exact lift_base L w
  refine Prod.ext ?_ (Prod.ext ?_ hv)
  · show vmix A I J hIJ (slidePoint L w 0) w.val.val.val.1 = w.val.val.val.1
    rw [hv]
    exact vmix_self w.val
  · show midTime I J ((0 : unitInterval) : ℝ) = w.val.val.val.2.1
    rw [Set.Icc.coe_zero, midTime_zero, slice_time A I J w.val]

theorem mem_zset_of_slide (w : ↥(Nset L)) (s : unitInterval)
    (h : slide L (w, s) ∈ VA.supp A J J ⟨{x}, isCompact_singleton⟩) :
    w.val ∈ zset A I J x := by
  obtain ⟨h0, x0, hx0, hf⟩ := h
  change vmix A I J hIJ (slidePoint L w s) w.val.val.val.1 = 0 at h0
  change GA.Foot A.transitions ∅ J (slidePoint L w s) (A.base x0) at hf
  have ht : tailE A I J w.val.val.val.1 = 0 := by
    funext a
    have h1 := congrFun h0 ⟨a.val, Finset.mem_univ _⟩
    unfold vmix at h1
    rw [dif_neg (show ¬ a.val ∈ I from (Finset.mem_sdiff.1 a.2).2)] at h1
    exact h1
  have hv : slidePoint L w s = slicePoint A I J w.val := by
    unfold slidePoint
    rw [ht, smul_zero]
    exact lift_base L w
  rw [hv] at h0 hf
  rw [vmix_self] at h0
  exact ⟨h0, x0, hx0, hf⟩

theorem forth_mem_zset (w : ↥(Nset L)) (h : w.val ∈ zset A I J x) :
    (forth L w).val ∈ zset A J J x := by
  obtain ⟨h0, x0, hx0, hf⟩ := h
  have ht : tailE A I J w.val.val.val.1 = 0 := by
    rw [h0]
    rfl
  have hv : slidePoint L w 1 = slicePoint A I J w.val := by
    unfold slidePoint
    rw [ht, smul_zero]
    exact lift_base L w
  refine ⟨?_, x0, hx0, ?_⟩
  · show vmix A I J hIJ (slidePoint L w 1) w.val.val.val.1 = 0
    rw [hv, vmix_self]
    exact h0
  · show GA.Foot A.transitions ∅ J (slidePoint L w 1) (A.base x0)
    rw [hv]
    exact hf

theorem zset_subset_Nset : zset A I J x ⊆ Nset L := by
  intro w hw
  have h := (L.self _ (L.cover w hw)).1
  rw [added_eq_zero A I J (slice_extraZero A I J w)] at h
  have ht : tailE A I J w.val.val.1 = 0 := by
    rw [hw.1]
    rfl
  show (slicePoint A I J w, tailE A I J w.val.val.1) ∈ L.D
  rw [ht]
  exact h

theorem zset_subset_Mset (hxI : x ∈ A.regularImage I) : zset A J J x ⊆ Mset L := by
  intro q hq
  obtain ⟨h0, x0, hx0, hf⟩ := hq
  obtain rfl : x0 = x := hx0
  have hz : slicePoint A J J q ∈ GA.extraZero A.charts I J := by
    intro a _
    have h := slice_coord A J J q a a.2
    rw [h0] at h
    exact h
  obtain ⟨y1, hy1, hf1⟩ := hxI
  obtain ⟨y', hf2, hf3⟩ :=
    (A.compatible.2.1 ∅ I J (Finset.empty_subset I) hIJ _ _).1 hf
  have hy' : y' ∈ A.charts.reg I := by
    obtain ⟨h5, e5, p5⟩ := hf1
    obtain ⟨h6, e6, p6⟩ := hf3
    obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ I h5 ⟨y1, e5⟩ ⟨y', e6⟩).1
      (Subtype.ext (p5.trans p6.symm))
    have hg' : A.charts.act I g y1 = y' := hg
    rw [← hg']
    exact A.charts.reg_act I g y1 hy1
  have hmem : ((0 : GA.E A.lab Finset.univ), timeOne I, slicePoint A J J q) ∈
      VA.deform A I J := by
    refine (VA.mem_deform A I J).2 ⟨hIJ, VA.deform_reg A J J q.val, fun a => ?_,
      fun a ha => if_neg ha, fun a => ?_, ?_⟩
    · show 0 ≤ timeOne I a
      unfold timeOne
      split_ifs
      · exact zero_le_one
      · exact le_refl _
    · refine (slice_coord A J J q a a.2).trans ?_
      rw [h0]
      exact (smul_zero _).symm
    · show ∃ y ∈ A.charts.reg (VA.positiveIndex (timeOne I)),
        GA.Foot A.transitions (VA.positiveIndex (timeOne I)) J (slicePoint A J J q) y
      have key : ∀ K, K = I → ∃ y ∈ A.charts.reg K,
          GA.Foot A.transitions K J (slicePoint A J J q) y := by
        intro K hK
        subst hK
        exact ⟨y', hy', hf2⟩
      exact key _ (positiveIndex_timeOne I)
  let w : Slice A I J := ⟨⟨_, hmem⟩, fun _ ha => if_pos ha⟩
  have hw : w ∈ zset A I J x0 := ⟨rfl, x0, rfl, hf⟩
  exact L.cover w hw

end Slide

/-- The raw inclusion `(I, J) → (J, J)` is a homology isomorphism of pairs over `x`. -/
theorem raw_bij (hIJ : I ⊆ J) (x : X) (hxI : x ∈ A.regularImage I)
    (hb : x ∉ A.boundary) (n : ℕ) (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ))
    (hdm : MapsTo (VA.deformMap A I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J))
      (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ
      (VA.supp A J J ⟨{x}, isCompact_singleton⟩)ᶜ) :
    Function.Bijective (Hm R (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ
      (VA.supp A J J ⟨{x}, isCompact_singleton⟩)ᶜ
      (VA.deformMap A I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)) hdm n) := by
  obtain ⟨L⟩ := nonempty_sliceLift A I J hIJ x hb
  let NA : Set ↥(Nset L) := Subtype.val ⁻¹' (zset A I J x)ᶜ
  let MA : Set ↥(Mset L) := Subtype.val ⁻¹' (zset A J J x)ᶜ
  have hmI : MapsTo (iotaS A I J) (zset A I J x)ᶜ
      (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ := fun _ h => h
  have hmJ : MapsTo (iotaS A J J) (zset A J J x)ᶜ
      (VA.supp A J J ⟨{x}, isCompact_singleton⟩)ᶜ := fun _ h => h
  have hN : MapsTo (incl (Nset L)) NA (zset A I J x)ᶜ := fun _ h => h
  have hM : MapsTo (incl (Mset L)) MA (zset A J J x)ᶜ := fun _ h => h
  have hf : MapsTo (forth L) NA MA := by
    intro w hw hz
    apply hw
    have h := mem_zset_of_slide L w 1 (show slide L (w, 1) ∈ _ from hz)
    exact h
  have hg : MapsTo (back L) MA NA := by
    intro q hq hz
    apply hq
    have h := forth_mem_zset L (back L q) hz
    rwa [forth_back] at h
  have hbN : Function.Bijective (Hm R NA (zset A I J x)ᶜ (incl (Nset L)) hN n) :=
    closedExcision R (Nset L) (zset A I J x) (isOpen_Nset L) (isClosed_zset A I J x)
      (zset_subset_Nset L) n hN
  have hbM : Function.Bijective (Hm R MA (zset A J J x)ᶜ (incl (Mset L)) hM n) :=
    closedExcision R (Mset L) (zset A J J x) (isOpen_Mset L) (isClosed_zset A J J x)
      (zset_subset_Mset L hxI) n hM
  have hbf : Function.Bijective (Hm R NA MA (forth L) hf n) :=
    Function.bijective_iff_has_inverse.2 ⟨Hm R MA NA (back L) hg n,
      fun y => Hm_inv NA MA _ _ hf hg (back_forth L) n y,
      fun y => Hm_inv MA NA _ _ hg hf (forth_back L) n y⟩
  have hbI := iota_bij (R := R) A I J hIJ x n hn hmI
  have hbJ := iota_bij (R := R) A J J (Finset.Subset.refl J) x n hn hmJ
  have key : ∀ y, Hm R _ _ (VA.deformMap A I J hIJ (Finset.Subset.refl J)
        (Finset.Subset.refl J)) hdm n
        (Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmI n
          (Hm R NA (zset A I J x)ᶜ (incl (Nset L)) hN n y)) =
      Hm R (zset A J J x)ᶜ _ (iotaS A J J) hmJ n
        (Hm R MA (zset A J J x)ᶜ (incl (Mset L)) hM n (Hm R NA MA (forth L) hf n y)) := by
    intro y
    rw [Hm_comp, Hm_comp, Hm_comp, Hm_comp]
    refine Hm_homotopy NA (VA.supp A J J ⟨{x}, isCompact_singleton⟩)ᶜ n (slide L) _ _
      (fun w => ?_) (fun w => ?_) (fun w hw s => ?_) _ _ y
    rotate_left 2
    · intro h
      exact hw (mem_zset_of_slide L w s h)
    · refine Subtype.ext (Eq.trans ?_ (slide_zero L w).symm)
      refine Prod.ext rfl (Prod.ext rfl ?_)
      exact (A.compatible.1 J _ _).1
        (VA.deform_foot_proj A I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) w.val.val)
    · rfl
  have h1 : Function.Bijective
      ((Hm R _ _ (VA.deformMap A I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)) hdm n) ∘
        ((Hm R (zset A I J x)ᶜ _ (iotaS A I J) hmI n) ∘
          (Hm R NA (zset A I J x)ᶜ (incl (Nset L)) hN n))) := by
    have e := funext key
    exact Eq.mpr (congrArg Function.Bijective e) (hbJ.comp (hbM.comp hbf))
  exact (Function.Bijective.of_comp_iff _ (hbI.comp hbN)).1 h1

/-- The transfer of twisted chains `(I, J) → (J, J)` is bijective in the top degree. -/
theorem twisted_bij_grow (hU : GA.UnitsAt A.lab R) (hIJ : I ⊆ J) (x : X)
    (hxI : x ∈ A.regularImage I) (hb : x ∉ A.boundary) (n : ℕ)
    (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) :
    Function.Bijective (HomologicalComplex.homologyMap
      (VA.twistedTransfer A R I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)
        ⟨{x}, isCompact_singleton⟩) n) := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A R hU
  have hmulI : ∀ g h : GA.Gamma A.lab Finset.univ,
      VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ (g * h) =
        VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ h ≫
          VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩ g :=
    fun g h => VA.deformChainAct_mul A R I J _ g h
  have hmulJ : ∀ g h : GA.Gamma A.lab Finset.univ,
      VA.deformChainAct A R J J ⟨{x}, isCompact_singleton⟩ (g * h) =
        VA.deformChainAct A R J J ⟨{x}, isCompact_singleton⟩ h ≫
          VA.deformChainAct A R J J ⟨{x}, isCompact_singleton⟩ g :=
    fun g h => VA.deformChainAct_mul A R J J _ g h
  let raw := VA.rawTransfer A R I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)
    ⟨{x}, isCompact_singleton⟩
  let tw := VA.twistedTransfer A R I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)
    ⟨{x}, isCompact_singleton⟩
  let inI := fixedIncl R A.lab Finset.univ _
    (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩) θ
  let inJ := fixedIncl R A.lab Finset.univ _
    (VA.deformChainAct A R J J ⟨{x}, isCompact_singleton⟩) θ
  let avI := fixedAvg R A.lab Finset.univ _
    (VA.deformChainAct A R I J ⟨{x}, isCompact_singleton⟩) θ hmulI hu
  let avJ := fixedAvg R A.lab Finset.univ _
    (VA.deformChainAct A R J J ⟨{x}, isCompact_singleton⟩) θ hmulJ hu
  have hn1 : tw ≫ inJ = inI ≫ raw :=
    fixedIncl_naturality R A.lab Finset.univ _ _ _ _ raw θ
      (VA.deformChain_natural A R I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) _)
  have hn2 : avI ≫ tw = raw ≫ avJ :=
    fixedAvg_naturality R A.lab Finset.univ _ _ _ _ raw θ hmulI hu
      (VA.deformChain_natural A R I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) _)
      hmulJ
  have hiaI : inI ≫ avI = 𝟙 _ := fixedIncl_avg R A.lab Finset.univ _ _ θ hmulI hu
  have hiaJ : inJ ≫ avJ = 𝟙 _ := fixedIncl_avg R A.lab Finset.univ _ _ θ hmulJ hu
  have hdm : MapsTo (VA.deformMap A I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J))
      (VA.supp A I J ⟨{x}, isCompact_singleton⟩)ᶜ
      (VA.supp A J J ⟨{x}, isCompact_singleton⟩)ᶜ := fun p hp h =>
    hp ((VA.deformMap_mem_supp_iff A I J _ _ _ _ p).1 h)
  have hraw : Function.Bijective (HomologicalComplex.homologyMap raw n) :=
    raw_bij (R := R) A I J hIJ x hxI hb n hn hdm
  have happ : ∀ {P Q S : ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) (g : Q ⟶ S)
      (v : P.homology n), HomologicalComplex.homologyMap g n
        (HomologicalComplex.homologyMap f n v) =
          HomologicalComplex.homologyMap (f ≫ g) n v := by
    intro P Q S f g v
    rw [HomologicalComplex.homologyMap_comp]
    rfl
  have hid : ∀ {P : ChainComplex (ModuleCat.{0} R) ℕ} (v : P.homology n),
      HomologicalComplex.homologyMap (𝟙 P) n v = v := by
    intro P v
    rw [HomologicalComplex.homologyMap_id]
    rfl
  refine ⟨?_, fun z => ?_⟩
  swap
  · obtain ⟨w, hw⟩ := hraw.2 (HomologicalComplex.homologyMap inJ n z)
    refine ⟨HomologicalComplex.homologyMap avI n w, ?_⟩
    change HomologicalComplex.homologyMap tw n (HomologicalComplex.homologyMap avI n w) = z
    refine (happ avI tw w).trans ?_
    rw [hn2]
    refine (happ raw avJ w).symm.trans ?_
    rw [hw]
    refine (happ inJ avJ z).trans ?_
    rw [hiaJ]
    exact hid z
  refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap tw n).hom).2 fun v hv => ?_
  change HomologicalComplex.homologyMap tw n v = 0 at hv
  have h1 : HomologicalComplex.homologyMap raw n (HomologicalComplex.homologyMap inI n v) = 0 := by
    refine (happ inI raw v).trans ?_
    rw [← hn1]
    refine (happ tw inJ v).symm.trans ?_
    rw [hv, map_zero]
  have h2 : HomologicalComplex.homologyMap inI n v = 0 :=
    hraw.1 (h1.trans (map_zero (HomologicalComplex.homologyMap raw n).hom).symm)
  have h3 : HomologicalComplex.homologyMap avI n (HomologicalComplex.homologyMap inI n v) = v := by
    refine (happ inI avI v).trans ?_
    rw [hiaI]
    exact hid v
  rw [← h3, h2, map_zero]

theorem leftGrow_quasiIso {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) (I J : Finset ι) (hIJ : I ⊆ J) (x : X)
    (hxI : x ∈ A.regularImage I) (hxJ : x ∈ A.regularImage J) :
    HA.isQuasiIso ((VA.relTransfer A R I J hIJ (Finset.Subset.refl J)
      (Finset.Subset.refl J)).app ⟨{x}, isCompact_singleton⟩) := by
  intro q
  have hsub : Subsingleton (((VA.partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology q) →
      Subsingleton (((VA.partialRel A R J J).obj ⟨{x}, isCompact_singleton⟩).homology q) →
      Function.Bijective (HomologicalComplex.homologyMap
        ((VA.relTransfer A R I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)).app
          ⟨{x}, isCompact_singleton⟩) q) := by
    intro h1 h2
    exact ⟨fun a b _ => h1.elim a b, fun b => ⟨0, h2.elim _ _⟩⟩
  by_cases hq : q = 0
  swap
  · exact hsub ((purity A I J R hU hIJ).1.2.1 x q hq)
      ((purity A J J R hU (Finset.Subset.refl J)).1.2.1 x q hq)
  subst hq
  by_cases hb : x ∈ A.boundary
  · exact hsub (stalk_vanish (R := R) A I J hU hIJ x (Or.inr hb))
      (stalk_vanish (R := R) A J J hU (Finset.Subset.refl J) x (Or.inr hb))
  have hm0 : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) := by
    obtain ⟨y, hy, _⟩ := hxI
    have h1 := (A.regular_dimension I y hy).1
    have h2 : GA.dimE A.lab I ≤ GA.dimE A.lab Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  have htw := twisted_bij_grow (R := R) A I J hU hIJ x hxI hb n hn
  have hq : d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ) = 0 := by omega
  have h1 : QuasiIsoAt (VA.twistedTransfer A R I J hIJ (Finset.Subset.refl J)
      (Finset.Subset.refl J) ⟨{x}, isCompact_singleton⟩) n :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).2
      ((ConcreteCategory.isIso_iff_bijective _).2 htw)
  have h2 : QuasiIsoAt (HomologicalComplex.extendMap (VA.twistedTransfer A R I J hIJ
      (Finset.Subset.refl J) (Finset.Subset.refl J) ⟨{x}, isCompact_singleton⟩)
      (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ)))) 0 :=
    (HomologicalComplex.quasiIsoAt_extendMap_iff _
      (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hq).2 h1
  rw [quasiIsoAt_iff_isIso_homologyMap] at h2
  exact (ConcreteCategory.isIso_iff_bijective _).1 h2

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso
end
