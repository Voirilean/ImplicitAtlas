import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Slice
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Decomp
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Excision
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism
import ImplicitAtlas.Specs.Full.GA.NormalModel

/-!
# The local geometry of the two diagonal identifications

A class of the `(I, I')` slice relative to its support over a point is a sum of local classes at
the finitely many support points (an orbit of `Γ_{I' ∖ I}`).  Near each point the two maps to the
slices of `(I, I)` and `(I', I')` are related by the normal chart, through a homotopy of maps of
pairs.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Maps of pairs on homology -/

section Pairs

variable (R : Type) [CommRing R] {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] {S : Set Y} {T : Set Z} {U : Set W}

/-- The map on relative homology induced by a map of pairs. -/
abbrev hm (f : C(Y, Z)) (hf : MapsTo f S T) (n : ℕ) :
    (singularPair R S).homology n →ₗ[R] (singularPair R T).homology n :=
  (HomologicalComplex.homologyMap (pairMap R S T f hf) n).hom

theorem hm_comp (f : C(Y, Z)) (g : C(Z, W)) (hf : MapsTo f S T) (hg : MapsTo g T U) (n : ℕ)
    (a : (singularPair R S).homology n) :
    hm R g hg n (hm R f hf n a) = hm R (g.comp f) (hg.comp hf) n a :=
  homology_pairMap_comp R f g hf hg n a

theorem hm_congr {f g : C(Y, Z)} (h : ∀ x, f x = g x) (hf : MapsTo f S T) (hg : MapsTo g S T)
    (n : ℕ) (a : (singularPair R S).homology n) : hm R f hf n a = hm R g hg n a :=
  homology_pairMap_congr R h hf hg n a

theorem hm_zero (f : C(Y, Z)) (hf : MapsTo f S T) (h : ∀ x, f x ∈ T) (n : ℕ)
    (a : (singularPair R S).homology n) : hm R f hf n a = 0 := by
  have h1 : MapsTo (ContinuousMap.id Y) S (Set.univ : Set Y) := fun _ _ => mem_univ _
  have h2 : MapsTo f (Set.univ : Set Y) T := fun x _ => h x
  have e : hm R f hf n a = hm R f h2 n (hm R (ContinuousMap.id Y) h1 n a) := by
    rw [hm_comp]
    exact hm_congr R (fun _ => by rfl) _ _ n a
  have z : hm R (ContinuousMap.id Y) h1 n a = 0 := by
    obtain ⟨c, hc⟩ := HA.LocalProduct.class_surjective (singularPair R (Set.univ : Set Y)) n
      (hm R (ContinuousMap.id Y) h1 n a)
    have : c = 0 := by
      have hi : Function.Injective
          ((singularPair R (Set.univ : Set Y)).iCycles n).hom :=
        (ModuleCat.mono_iff_injective _).1 inferInstance
      apply hi
      rw [map_zero]
      exact pair_zero_of_univ (Set.univ : Set Y) (fun _ => mem_univ _) n _
    rw [← hc, this, map_zero]
  rw [e, z, map_zero]

theorem hm_tri {V Z' : Type} [TopologicalSpace V] [TopologicalSpace Z'] {S' : Set V}
    {T' : Set Z'} (f : C(Y, Z)) (g : C(Z, Z')) (k : C(Z', W)) (f' : C(Y, V)) (g' : C(V, W))
    (hf : MapsTo f S T) (hg : MapsTo g T T') (hk : MapsTo k T' U) (hf' : MapsTo f' S S')
    (hg' : MapsTo g' S' U) (h : ∀ y, k (g (f y)) = g' (f' y)) (n : ℕ)
    (a : (singularPair R S).homology n) :
    hm R k hk n (hm R g hg n (hm R f hf n a)) = hm R g' hg' n (hm R f' hf' n a) := by
  rw [hm_comp R f g, hm_comp, hm_comp]
  exact hm_congr R h _ _ n a

end Pairs

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  {I I' : Finset ι} (hII' : I ⊆ I') (x0 : X)

/-- The compact set consisting of the chosen point. -/
abbrev K0 : KSet X := ⟨{x0}, isCompact_singleton⟩

/-! ## The `(I, I')` slice -/

/-- Restriction of an obstruction vector to the coordinates in `J`. -/
def eR (J : Finset ι) : C(GA.E A.lab Finset.univ, GA.E A.lab J) :=
  ⟨fun e a => e ⟨a.val, Finset.mem_univ _⟩, continuous_pi fun _ => continuous_apply _⟩

def yS (m : PartialPurity.Slice A I I') : A.charts.space I' := m.val.val.2.2

def eS (m : PartialPurity.Slice A I I') : GA.E A.lab Finset.univ := m.val.val.1

theorem continuous_yS : Continuous (yS A (I := I) (I' := I')) :=
  continuous_snd.comp (continuous_snd.comp
    (continuous_subtype_val.comp continuous_subtype_val))

theorem continuous_eS : Continuous (eS A (I := I) (I' := I')) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

def zS (m : PartialPurity.Slice A I I') : A.Regular I' := ⟨yS A m, VA.deform_reg A I I' m.val⟩

theorem continuous_zS : Continuous (zS A (I := I) (I' := I')) :=
  (continuous_yS A).subtype_mk _

theorem yS_extraZero (m : PartialPurity.Slice A I I') : yS A m ∈ GA.extraZero A.charts I I' :=
  slice_extraZero A I I' m

theorem slice_coord_S (m : PartialPurity.Slice A I I') (a : ↥I') (ha : a.val ∈ I) :
    A.charts.coord I' a (yS A m) = eS A m ⟨a.val, Finset.mem_univ _⟩ :=
  slice_coord A I I' m a ha

theorem slice_ext {m n : PartialPurity.Slice A I I'} (h1 : eS A m = eS A n)
    (h2 : yS A m = yS A n) : m = n := by
  refine Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext ?_ h2)))
  rw [slice_time A I I' m, slice_time A I I' n]

theorem piY_mem (m : PartialPurity.Slice A I I') :
    (A.transitions.psi I I' hII' ⟨yS A m, yS_extraZero A m⟩).val ∈ A.charts.reg I := by
  obtain ⟨y, hy, hf⟩ := slice_foot A I I' m
  have hf' : GA.Foot A.transitions I I' (yS A m)
      (A.transitions.psi I I' hII' ⟨yS A m, yS_extraZero A m⟩).val :=
    ⟨hII', yS_extraZero A m, rfl⟩
  rw [VA.foot_unique A hf' hf]
  exact hy

/-- The footprint in `X_I^reg` of a point of the slice. -/
def piY (m : PartialPurity.Slice A I I') : A.Regular I :=
  ⟨(A.transitions.psi I I' hII' ⟨yS A m, yS_extraZero A m⟩).val, piY_mem A hII' m⟩

theorem foot_piY (m : PartialPurity.Slice A I I') :
    GA.Foot A.transitions I I' (yS A m) (piY A hII' m).val := ⟨hII', yS_extraZero A m, rfl⟩

theorem continuous_piY : Continuous (piY A hII') :=
  (continuous_subtype_val.comp ((A.transitions.cont I I' hII').comp
    (Continuous.subtype_mk (continuous_yS A) _))).subtype_mk _

/-- The map from the `(I, I')` slice to the diagonal slice of `(I, I)`. -/
def piS : C(PartialPurity.Slice A I I', VA.SliceSpace A I) where
  toFun m := (piY A hII' m, eR A (Finset.univ \ I) (eS A m))
  continuous_toFun :=
    Continuous.prod_mk (continuous_piY A hII') ((eR A _).continuous.comp (continuous_eS A))

theorem sliceMap_piS (m : PartialPurity.Slice A I I') :
    VA.sliceMap A I (piS A hII' m) =
      VA.deformMap A I I' (Finset.Subset.refl I) (Finset.Subset.refl I) hII'
        (slIncl A I I' m) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext a
    show VA.sliceVec A I (piY A hII' m) (eR A (Finset.univ \ I) (eS A m)) a = eS A m a
    unfold VA.sliceVec
    split_ifs with h
    · rw [A.compatible.2.2.1 I I' hII' _ _ (foot_piY A hII' m) ⟨a.val, h⟩]
      exact slice_coord_S A m ⟨a.val, hII' h⟩ h
    · rfl
  · show VA.sliceTime I = m.val.val.2.1
    rw [slice_time A I I' m]
    rfl
  · rfl

theorem piS_mem_support (m : PartialPurity.Slice A I I') :
    piS A hII' m ∈ VA.sliceSupport A I (K0 x0) ↔ m ∈ slSupp A I I' (K0 x0) := by
  show VA.sliceMap A I (piS A hII' m) ∈ VA.supp A I I (K0 x0) ↔
    slIncl A I I' m ∈ VA.supp A I I' (K0 x0)
  rw [sliceMap_piS]
  exact VA.deformMap_mem_supp_iff A I I' _ _ _ (K0 x0) _

theorem piS_mapsTo : MapsTo (piS A hII') (slSupp A I I' (K0 x0))ᶜ
    (VA.sliceSupport A I (K0 x0))ᶜ :=
  fun m hm h => hm ((piS_mem_support A hII' x0 m).1 h)

theorem piS_equivariant (g : GA.Gamma A.lab Finset.univ) (m : PartialPurity.Slice A I I') :
    piS A hII' (actS A I I' g m) = VA.sliceAct A I g (piS A hII' m) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  exact A.transitions.equivariant I I' hII' (GA.gammaRes A.lab (Finset.subset_univ I') g)
    ⟨yS A m, yS_extraZero A m⟩

theorem mem_slSupp (m : PartialPurity.Slice A I I') :
    m ∈ slSupp A I I' (K0 x0) ↔
      eS A m = 0 ∧ GA.Foot A.transitions ∅ I' (yS A m) (A.base x0) := by
  show slIncl A I I' m ∈ VA.supp A I I' (K0 x0) ↔ _
  rw [VA.mem_supp]
  constructor
  · rintro ⟨h, x, hx, hf⟩
    rw [mem_singleton_iff.1 hx] at hf
    exact ⟨h, hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨h, x0, rfl, hf⟩

theorem slSupp_finite : (slSupp A I I' (K0 x0)).Finite := by
  have inj : InjOn (yS A) (slSupp A I I' (K0 x0)) := fun m hm n hn h =>
    slice_ext A (((mem_slSupp A x0 m).1 hm).1.trans ((mem_slSupp A x0 n).1 hn).1.symm) h
  refine Set.Finite.of_finite_image ?_ inj
  rcases (yS A '' slSupp A I I' (K0 x0)).eq_empty_or_nonempty with h | ⟨_, m, hm, rfl⟩
  · rw [h]
    exact finite_empty
  refine Set.Finite.subset
    (Set.finite_range (fun g : GA.Gamma A.lab I' => A.charts.act I' g (yS A m))) ?_
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨_, z1, h1⟩ := ((mem_slSupp A x0 m).1 hm).2
  obtain ⟨_, z2, h2⟩ := ((mem_slSupp A x0 n).1 hn).2
  obtain ⟨g, -, hg⟩ := (A.transitions.orbit ∅ I' (Finset.empty_subset I')
    ⟨yS A m, z1⟩ ⟨yS A n, z2⟩).1 (Subtype.ext (h1.trans h2.symm))
  exact ⟨g, hg⟩

/-! ## The local boxes -/

/-- A normal chart at a point of the slice, together with a product neighbourhood in its
target and a neighbourhood of the chart point. -/
structure Box (p : PartialPurity.Slice A I I') where
  c : GA.NormalModel A I I' (piY A hII' p) (zS A p)
  V : Set (A.Regular I)
  r : ℝ
  W : Set (A.charts.space I')
  hV : IsOpen V
  hyV : piY A hII' p ∈ V
  hr : 0 < r
  hW : IsOpen W
  hyW : yS A p ∈ W
  sub : V ×ˢ Metric.ball (0 : GA.E A.lab (I' \ I)) r ⊆ c.chart.target

variable {A hII' x0}

/-- The neighbourhood of `p` cut out by a box. -/
def Box.U {p : PartialPurity.Slice A I I'} (b : Box A hII' p) :
    Set (PartialPurity.Slice A I I') :=
  {m | zS A m ∈ b.c.chart.source ∧ yS A m ∈ b.W ∧ piY A hII' m ∈ b.V ∧
    eR A (I' \ I) (eS A m) ∈ Metric.ball (0 : GA.E A.lab (I' \ I)) b.r}

theorem Box.isOpen_U {p : PartialPurity.Slice A I I'} (b : Box A hII' p) : IsOpen b.U :=
  (b.c.chart.open_source.preimage (continuous_zS A)).inter
    ((b.hW.preimage (continuous_yS A)).inter
      ((b.hV.preimage (continuous_piY A hII')).inter
        (Metric.isOpen_ball.preimage ((eR A _).continuous.comp (continuous_eS A)))))

theorem Box.mem_U {p : PartialPurity.Slice A I I'} (b : Box A hII' p)
    (hp : p ∈ slSupp A I I' (K0 x0)) : p ∈ b.U := by
  refine ⟨b.c.atSource, b.hyW, b.hyV, ?_⟩
  have h0 : eR A (I' \ I) (eS A p) = 0 := by
    rw [((mem_slSupp A x0 p).1 hp).1]
    rfl
  rw [h0]
  exact Metric.mem_ball_self b.hr

theorem chart_eq {p : PartialPurity.Slice A I I'} (b : Box A hII' p)
    {m : PartialPurity.Slice A I I'} (hm : zS A m ∈ b.c.chart.source) :
    b.c.chart (zS A m) = (piY A hII' m, 0) := by
  have hz : (zS A m).val ∈ GA.extraZero A.charts I I' := yS_extraZero A m
  refine Prod.ext ?_ ?_
  · exact Subtype.ext (VA.foot_unique A (b.c.slice _ hm hz) (foot_piY A hII' m))
  · rw [b.c.normal _ hm]
    funext a
    exact hz ⟨a.val, (Finset.mem_sdiff.1 a.2).1⟩ (Finset.mem_sdiff.1 a.2).2

theorem Box.mem_target {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U)
    (τ : unitInterval) :
    (piY A hII' m.val, (τ : ℝ) • eR A (I' \ I) (eS A m.val)) ∈ b.c.chart.target := by
  refine b.sub ⟨m.2.2.2.1, ?_⟩
  have h := m.2.2.2.2
  rw [Metric.mem_ball, dist_zero_right] at h
  rw [Metric.mem_ball, dist_zero_right, norm_smul]
  refine lt_of_le_of_lt ?_ h
  calc ‖(τ : ℝ)‖ * ‖eR A (I' \ I) (eS A m.val)‖ ≤ 1 * ‖eR A (I' \ I) (eS A m.val)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [Real.norm_of_nonneg τ.2.1]
        exact τ.2.2
    _ = _ := one_mul _

/-- The chart point with scaled normal coordinate. -/
def Box.y1 {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U) (τ : unitInterval) :
    A.Regular I' :=
  b.c.chart.symm (piY A hII' m.val, (τ : ℝ) • eR A (I' \ I) (eS A m.val))

theorem Box.chart_y1 {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U)
    (τ : unitInterval) :
    b.c.chart (b.y1 m τ) = (piY A hII' m.val, (τ : ℝ) • eR A (I' \ I) (eS A m.val)) :=
  b.c.chart.right_inv (b.mem_target m τ)

theorem Box.y1_source {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U)
    (τ : unitInterval) : b.y1 m τ ∈ b.c.chart.source :=
  b.c.chart.map_target (b.mem_target m τ)

theorem Box.y1_zero {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U) :
    b.y1 m 0 = zS A m.val := by
  unfold Box.y1
  rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, ← chart_eq b m.2.1]
  exact b.c.chart.left_inv m.2.1

theorem Box.y1_continuous {p : PartialPurity.Slice A I I'} (b : Box A hII' p) :
    Continuous (fun q : b.U × unitInterval => b.y1 q.1 q.2) := by
  refine b.c.chart.continuousOn_symm.comp_continuous ?_ (fun q => b.mem_target q.1 q.2)
  refine Continuous.prod_mk ?_ ?_
  · exact (continuous_piY A hII').comp (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_subtype_val.comp continuous_snd).smul
      ((eR A (I' \ I)).continuous.comp
        ((continuous_eS A).comp (continuous_subtype_val.comp continuous_fst)))

variable (I I') in
/-- The time vector of the homotopy. -/
def tH (τ : ℝ) : ι → ℝ := fun a => if a ∈ I then 1 else if a ∈ I' then τ else 0

/-- The obstruction vector of the homotopy. -/
def Box.eH {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U) (τ : unitInterval) :
    GA.E A.lab Finset.univ := fun a =>
  if h : a.val ∈ I then A.charts.coord I' ⟨a.val, hII' h⟩ (b.y1 m τ).val else eS A m.val a

theorem Box.coord_y1 {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U)
    (τ : unitInterval) (a : ↥I') (ha : a.val ∉ I) :
    A.charts.coord I' a (b.y1 m τ).val = (τ : ℝ) • eS A m.val ⟨a.val, Finset.mem_univ _⟩ := by
  have h1 := b.c.normal (b.y1 m τ) (b.y1_source m τ)
  rw [b.chart_y1] at h1
  exact (congrFun h1 ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩).symm

theorem Box.hom_mem {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U)
    (τ : unitInterval) :
    (b.eH m τ, tH I I' τ, (b.y1 m τ).val) ∈ VA.deform A I' I' := by
  refine ⟨Finset.Subset.refl I', (b.y1 m τ).2, fun a => ?_, fun a ha => ?_, fun a => ?_, ?_⟩
  · show 0 ≤ tH I I' τ a
    unfold tH
    split_ifs
    · exact zero_le_one
    · exact τ.2.1
    · exact le_rfl
  · show tH I I' τ a = 0
    unfold tH
    rw [if_neg (fun h => ha (hII' h)), if_neg ha]
  · show A.charts.coord I' a (b.y1 m τ).val =
      tH I I' τ a.val • b.eH m τ ⟨a.val, Finset.mem_univ _⟩
    unfold tH Box.eH
    by_cases h : a.val ∈ I
    · rw [if_pos h, dif_pos h, one_smul]
    · rw [if_neg h, dif_neg h, if_pos a.2]
      exact b.coord_y1 m τ a h
  · show ∃ y ∈ A.charts.reg (VA.positiveIndex (tH I I' τ)),
      GA.Foot A.transitions (VA.positiveIndex (tH I I' τ)) I' (b.y1 m τ).val y
    suffices h : ∃ J : Finset ι, J = VA.positiveIndex (tH I I' τ) ∧
        ∃ y ∈ A.charts.reg J, GA.Foot A.transitions J I' (b.y1 m τ).val y by
      obtain ⟨J, rfl, h⟩ := h
      exact h
    by_cases hτ : (τ : ℝ) = 0
    · refine ⟨I, ?_, ?_⟩
      · ext a
        rw [VA.mem_positiveIndex]
        unfold tH
        split_ifs with h1 h2 <;> simp [h1, hτ]
      · have hz : (b.y1 m τ).val ∈ GA.extraZero A.charts I I' := fun a ha => by
          rw [b.coord_y1 m τ a ha, hτ, zero_smul]
        have h := b.c.slice (b.y1 m τ) (b.y1_source m τ) hz
        rw [b.chart_y1] at h
        exact ⟨(piY A hII' m.val).val, (piY A hII' m.val).2, h⟩
    · have hpos : 0 < (τ : ℝ) := lt_of_le_of_ne τ.2.1 (Ne.symm hτ)
      refine ⟨I', ?_, (b.y1 m τ).val, (b.y1 m τ).2, (A.compatible.1 I' _ _).2 rfl⟩
      ext a
      rw [VA.mem_positiveIndex]
      unfold tH
      split_ifs with h1 h2
      · simp [hII' h1]
      · simp [h2, hpos]
      · simp [h2]

/-- The homotopy between the two maps to the deformation space of `(I', I')`. -/
def Box.hom {p : PartialPurity.Slice A I I'} (b : Box A hII' p) :
    C(b.U × unitInterval, ↥(VA.deform A I' I')) where
  toFun q := ⟨(b.eH q.1 q.2, tH I I' q.2, (b.y1 q.1 q.2).val), b.hom_mem q.1 q.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk (continuous_pi fun a => ?_)
      (Continuous.prod_mk (continuous_pi fun a => ?_)
        (continuous_subtype_val.comp b.y1_continuous))) _
    · unfold Box.eH
      by_cases h : a.val ∈ I
      · simp only [dif_pos h]
        exact (A.charts.continuous_coord I' _).comp
          (continuous_subtype_val.comp b.y1_continuous)
      · simp only [dif_neg h]
        exact (continuous_apply a).comp
          ((continuous_eS A).comp (continuous_subtype_val.comp continuous_fst))
    · unfold tH
      by_cases h : a ∈ I
      · simp only [if_pos h]
        exact continuous_const
      · simp only [if_neg h]
        by_cases h' : a ∈ I'
        · simp only [if_pos h']
          exact continuous_subtype_val.comp continuous_snd
        · simp only [if_neg h']
          exact continuous_const

/-- The map from a box to the diagonal slice of `(I', I')`. -/
def Box.Psi {p : PartialPurity.Slice A I I'} (b : Box A hII' p) :
    C(b.U, VA.SliceSpace A I') where
  toFun m := (b.y1 m 1, eR A (Finset.univ \ I') (eS A m.val))
  continuous_toFun :=
    Continuous.prod_mk
      (b.y1_continuous.comp (continuous_id.prod_mk continuous_const))
      ((eR A _).continuous.comp ((continuous_eS A).comp continuous_subtype_val))

/-- The inclusion of a box followed by the structure map to `(I', I')`. -/
def Box.F0 {p : PartialPurity.Slice A I I'} (b : Box A hII' p) :
    C(b.U, ↥(VA.deform A I' I')) :=
  (VA.deformMap A I I' hII' (Finset.Subset.refl I') (Finset.Subset.refl I')).comp
    ((slIncl A I I').comp ⟨Subtype.val, continuous_subtype_val⟩)

theorem Box.hom_zero {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U) :
    b.F0 m = b.hom (m, 0) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext a
    show eS A m.val a = b.eH m 0 a
    unfold Box.eH
    by_cases h : a.val ∈ I
    · rw [dif_pos h, b.y1_zero]
      exact (slice_coord_S A m.val ⟨a.val, hII' h⟩ h).symm
    · rw [dif_neg h]
  · show m.val.val.val.2.1 = tH I I' 0
    rw [slice_time A I I' m.val]
    funext a
    show timeOne I a = if a ∈ I then 1 else if a ∈ I' then (0 : ℝ) else 0
    unfold timeOne
    split_ifs <;> rfl
  · show VA.deformProj A I I' hII' (Finset.Subset.refl I') (Finset.Subset.refl I')
        (slIncl A I I' m.val) = (b.y1 m 0).val
    rw [b.y1_zero]
    exact (A.compatible.1 I' _ _).1 (VA.deform_foot_proj A I I' hII' (Finset.Subset.refl I')
      (Finset.Subset.refl I') (slIncl A I I' m.val))

theorem Box.hom_one {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U) :
    VA.sliceMap A I' (b.Psi m) = b.hom (m, 1) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    show VA.sliceVec A I' (b.y1 m 1) (eR A (Finset.univ \ I') (eS A m.val)) a = b.eH m 1 a
    unfold VA.sliceVec Box.eH
    by_cases h : a.val ∈ I
    · rw [dif_pos (hII' h), dif_pos h]
    · rw [dif_neg h]
      by_cases h' : a.val ∈ I'
      · rw [dif_pos h', b.coord_y1 m 1 ⟨a.val, h'⟩ h]
        show (1 : ℝ) • eS A m.val a = eS A m.val a
        rw [one_smul]
      · rw [dif_neg h']
        rfl
  · funext a
    show VA.sliceTime I' a = tH I I' 1 a
    unfold VA.sliceTime tH
    by_cases h : a ∈ I
    · rw [if_pos (hII' h), if_pos h]
    · rw [if_neg h]

theorem Box.hom_supp {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U)
    (τ : unitInterval) (h : b.hom (m, τ) ∈ VA.supp A I' I' (K0 x0)) :
    m.val ∈ slSupp A I I' (K0 x0) := by
  obtain ⟨h0, x, hx, hf⟩ := h
  rw [mem_singleton_iff.1 hx] at hf
  have h0' : b.eH m τ = 0 := h0
  have hout : ∀ a : ↥(Finset.univ : Finset ι), a.val ∉ I → eS A m.val a = 0 := fun a ha => by
    have h1 := congrFun h0' a
    unfold Box.eH at h1
    rwa [dif_neg ha] at h1
  have heN : eR A (I' \ I) (eS A m.val) = 0 := by
    funext a
    exact hout ⟨a.val, Finset.mem_univ _⟩ (Finset.mem_sdiff.1 a.2).2
  have hy : b.y1 m τ = zS A m.val := by
    unfold Box.y1
    rw [heN, smul_zero, ← chart_eq b m.2.1]
    exact b.c.chart.left_inv m.2.1
  have hf' : GA.Foot A.transitions ∅ I' (b.y1 m τ).val (A.base x0) := hf
  rw [hy] at hf'
  refine (mem_slSupp A x0 m.val).2 ⟨?_, hf'⟩
  funext a
  by_cases ha : a.val ∈ I
  · have h1 := congrFun h0' a
    unfold Box.eH at h1
    rw [dif_pos ha, hy] at h1
    exact (slice_coord_S A m.val ⟨a.val, hII' ha⟩ ha).symm.trans h1
  · exact hout a ha

/-! ## The point of the slice over a chart point of `X_{I'}` -/

/-! ## Symmetries and boxes -/

theorem actS_mapsTo (A : GA.Atlas X ι d) (x0 : X) (g : GA.Gamma A.lab Finset.univ) :
    MapsTo (actS A I I' g) (slSupp A I I' (K0 x0))ᶜ (slSupp A I I' (K0 x0))ᶜ :=
  fun m hm h => hm ((VA.deformAct_mem_supp_iff A I I' g _ m.val).1 h)

theorem actS_mem (g : GA.Gamma A.lab Finset.univ) {m : PartialPurity.Slice A I I'}
    (hm : m ∈ slSupp A I I' (K0 x0)) : actS A I I' g m ∈ slSupp A I I' (K0 x0) :=
  (VA.deformAct_mem_supp_iff A I I' g _ m.val).2 hm

theorem actS_injective (g : GA.Gamma A.lab Finset.univ) :
    Function.Injective (actS A I I' g) := by
  have h : ∀ m, actS A I I' g⁻¹ (actS A I I' g m) = m := fun m => by
    refine Subtype.ext ?_
    show VA.deformAct A I I' g⁻¹ (VA.deformAct A I I' g m.val) = m.val
    rw [← VA.deformAct_mul, inv_mul_cancel, VA.deformAct_one]
  intro a b hab
  rw [← h a, hab, h b]

theorem gamma_res_one (g : GA.Gamma A.lab Finset.univ)
    (hg : ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) :
    GA.gammaRes A.lab (Finset.subset_univ I) g = 1 :=
  funext fun a => hg ⟨a.val, Finset.mem_univ _⟩ a.2

theorem sliceAct_fix (y : A.Regular I) (g : GA.Gamma A.lab Finset.univ)
    (hg : ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) :
    VA.sliceAct A I g (y, (0 : GA.E A.lab (Finset.univ \ I))) = (y, 0) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show A.charts.act I (GA.gammaRes A.lab (Finset.subset_univ I) g) y.val = y.val
    rw [gamma_res_one g hg, A.charts.act_one]
  · exact map_zero _

theorem sliceAct_mapsTo (y : A.Regular I) (g : GA.Gamma A.lab Finset.univ)
    (hg : ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) :
    MapsTo (VA.sliceAct A I g) ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ) ({(y, 0)}ᶜ) := by
  intro m hm h
  have e : VA.sliceAct A I g m = VA.sliceAct A I g (y, 0) := h.trans (sliceAct_fix y g hg).symm
  have inv : ∀ z, VA.sliceAct A I g⁻¹ (VA.sliceAct A I g z) = z := fun z => by
    rw [← Slice.sliceAct_mul, inv_mul_cancel]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show A.charts.act I (GA.gammaRes A.lab (Finset.subset_univ I) 1) z.1.val = z.1.val
      rw [map_one, A.charts.act_one]
    · show GA.rhoI A.lab (Finset.univ \ I) (GA.gammaRes A.lab Finset.sdiff_subset 1) z.2 = z.2
      rw [map_one, map_one]
      rfl
  exact hm (by rw [← inv m, e, inv]; rfl)

theorem exists_box (hII' : I ⊆ I') (NM : GA.NormalModelExistence A) (p : PartialPurity.Slice A I I')
    (W : Set (A.charts.space I')) (hW : IsOpen W) (hyW : yS A p ∈ W) :
    ∃ b : Box A hII' p, b.W = W := by
  obtain ⟨c⟩ := NM I I' hII' (piY A hII' p) (zS A p) (foot_piY A hII' p)
  have h : (piY A hII' p, (0 : GA.E A.lab (I' \ I))) ∈ c.chart.target := by
    rw [← c.atPoint]
    exact c.chart.map_source c.atSource
  obtain ⟨u, v, hu, hv, hyu, h0v, huv⟩ := isOpen_prod_iff.1 c.chart.open_target _ _ h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv 0 h0v
  exact ⟨⟨c, u, r, W, hu, hyu, hr, hW, hyW, (Set.prod_mono_right hball).trans huv⟩, rfl⟩

theorem exists_boxes (hII' : I ⊆ I') (x0 : X) (NM : GA.NormalModelExistence A) :
    ∃ b : ∀ p : ↥(slSupp A I I' (K0 x0)), Box A hII' p.val,
      ∀ p q, ∀ m : PartialPurity.Slice A I I',
        yS A m ∈ (b p).W → yS A m ∈ (b q).W → p = q := by
  have hfin := (slSupp_finite A (I := I) (I' := I') x0).image (yS A)
  obtain ⟨W, hW, hd⟩ := hfin.t2_separation
  choose b hb using fun p : ↥(slSupp A I I' (K0 x0)) =>
    exists_box hII' NM p.val (W (yS A p.val)) (hW _).2 (hW _).1
  refine ⟨b, fun p q m hp hq => ?_⟩
  rw [hb] at hp hq
  by_contra h
  have hne : yS A p.val ≠ yS A q.val := fun e => h (Subtype.ext (slice_ext A
    (((mem_slSupp A x0 _).1 p.2).1.trans ((mem_slSupp A x0 _).1 q.2).1.symm) e))
  exact Set.disjoint_left.1 (hd (mem_image_of_mem _ p.2) (mem_image_of_mem _ q.2) hne) hp hq

section Boxes

variable (b : ∀ p : ↥(slSupp A I I' (K0 x0)), Box A hII' p.val)
  (hb : ∀ p q, ∀ m : PartialPurity.Slice A I I',
        yS A m ∈ (b p).W → yS A m ∈ (b q).W → p = q)

include hb in
theorem box_unique (q : ↥(slSupp A I I' (K0 x0))) {m : PartialPurity.Slice A I I'}
    (hm : m ∈ (b q).U) (hmF : m ∈ slSupp A I I' (K0 x0)) : m = q.val :=
  congrArg Subtype.val (hb ⟨m, hmF⟩ q m ((b ⟨m, hmF⟩).mem_U hmF).2.1 hm.2.1)

include hb in
theorem val_mapsTo (q : ↥(slSupp A I I' (K0 x0))) :
    MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C((b q).U, PartialPurity.Slice A I I'))
      ({⟨q.val, (b q).mem_U q.2⟩}ᶜ : Set (b q).U) (slSupp A I I' (K0 x0))ᶜ :=
  fun m hm h => hm (Subtype.ext (box_unique b hb q m.2 h))

variable (R : Type) [CommRing R]

include hb in
/-- A relative class of the slice is the sum of its local classes. -/
theorem decompose (exc : HA.PointExcision R) (k : ℕ)
    (d : (singularPair R (slSupp A I I' (K0 x0))ᶜ).homology k)
    [Fintype (slSupp A I I' (K0 x0))] :
    ∃ dq : ∀ q : ↥(slSupp A I I' (K0 x0)), pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k,
      d = ∑ q, hm R (⟨Subtype.val, continuous_subtype_val⟩ :
        C((b q).U, PartialPurity.Slice A I I')) (val_mapsTo b hb q) k (dq q) := by
  classical
  have hfin := slSupp_finite A (I := I) (I' := I') x0
  set U : Set (PartialPurity.Slice A I I') := ⋃ q : ↥(slSupp A I I' (K0 x0)), (b q).U with hUdef
  have hU : IsOpen U := isOpen_iUnion fun q => (b q).isOpen_U
  have hsub : ∀ q : ↥(slSupp A I I' (K0 x0)), (b q).U ⊆ U := fun q => subset_iUnion (fun q => (b q).U) q
  have hFU : slSupp A I I' (K0 x0) ⊆ U := fun p hp => hsub ⟨p, hp⟩ ((b ⟨p, hp⟩).mem_U hp)
  have hincl : MapsTo (incl U) (Subtype.val ⁻¹' (slSupp A I I' (K0 x0))ᶜ : Set U)
      (slSupp A I I' (K0 x0))ᶜ := fun _ h => h
  obtain ⟨dU, hdU⟩ := (closedExcision R U _ hU hfin.isClosed hFU k hincl).2 d
  let V : ↥(slSupp A I I' (K0 x0)) → Set U := fun q => Subtype.val ⁻¹' (b q).U
  have hVo : ∀ q, IsOpen (V q) := fun q => (b q).isOpen_U.preimage continuous_subtype_val
  have hVd : ∀ q q' (w : U), w ∈ V q → w ∈ V q' → q = q' :=
    fun q q' w h h' => hb q q' w.val h.2.1 h'.2.1
  have hVc : ∀ w : U, ∃ q, w ∈ V q := fun w => by
    obtain ⟨q, hq⟩ := mem_iUnion.1
      (show w.val ∈ ⋃ q : ↥(slSupp A I I' (K0 x0)), (b q).U from w.2)
    exact ⟨q, hq⟩
  let pt : ↥(slSupp A I I' (K0 x0)) → U := fun q => ⟨q.val, hFU q.2⟩
  have hpt : ∀ q, pt q ∈ V q := fun q => (b q).mem_U q.2
  have hE : MapsTo (ContinuousMap.id U)
      (Subtype.val ⁻¹' (slSupp A I I' (K0 x0))ᶜ : Set U)
      (pt '' ((Finset.univ : Finset ↥(slSupp A I I' (K0 x0))) : Set _))ᶜ := by
    rintro w hw ⟨q, _, hq⟩
    have e : q.val = w.val := congrArg Subtype.val hq
    exact hw (e ▸ q.2)
  have hZ : ∀ p ∈ (Finset.univ : Finset ↥(slSupp A I I' (K0 x0))),
      MapsTo (ContinuousMap.id U)
        (pt '' ((Finset.univ : Finset ↥(slSupp A I I' (K0 x0))) : Set _))ᶜ {pt p}ᶜ :=
    fun p hp w hw e => hw ⟨p, hp, (show w = pt p from e).symm⟩
  have hback : MapsTo (ContinuousMap.id U)
      (pt '' ((Finset.univ : Finset ↥(slSupp A I I' (K0 x0))) : Set _))ᶜ
      (Subtype.val ⁻¹' (slSupp A I I' (K0 x0))ᶜ : Set U) := fun w hw h =>
    hw ⟨⟨w.val, h⟩, Finset.mem_coe.2 (Finset.mem_univ _), Subtype.ext rfl⟩
  obtain ⟨wp, -, hsum⟩ := sum_pieces R V hVo hVd hVc pt hpt Finset.univ k
    (hm R (ContinuousMap.id U) hE k dU) hZ
  let f : ∀ q, C(V q, (b q).U) := fun q =>
    ⟨fun w => ⟨w.val.val, w.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hf : ∀ q, MapsTo (f q) ({⟨pt q, hpt q⟩}ᶜ : Set (V q))
      ({⟨q.val, (b q).mem_U q.2⟩}ᶜ : Set (b q).U) := fun q w hw h =>
    hw (Subtype.ext (Subtype.ext (show w.val.val = q.val from congrArg Subtype.val h)))
  refine ⟨fun q => hm R (f q) (hf q) k (wp q), ?_⟩
  have h1 : d = hm R (incl U) hincl k (hm R (ContinuousMap.id U) hback k
      (hm R (ContinuousMap.id U) hE k dU)) := by
    have e : hm R (ContinuousMap.id U) hback k (hm R (ContinuousMap.id U) hE k dU) = dU := by
      rw [hm_comp]
      exact homology_pairMap_id R _ (fun _ => rfl) _ k dU
    rw [e]
    exact hdU.symm
  rw [h1, hsum, map_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
    (Finset.sum_attach Finset.univ fun q => hm R (⟨Subtype.val, continuous_subtype_val⟩ :
      C((b q).U, PartialPurity.Slice A I I')) (val_mapsTo b hb q) k
      (hm R (f q) (hf q) k (wp q)))
  change hm R (incl U) hincl k (hm R (ContinuousMap.id U) hback k
    (hm R ⟨Subtype.val, continuous_subtype_val⟩ _ k (wp q.val))) = _
  rw [hm_comp, hm_comp, hm_comp]
  exact hm_congr R (fun _ => by rfl) _ _ k _

end Boxes

/-! ## The sum of local classes -/

theorem toPt_mapsTo {Y : Type} [TopologicalSpace Y] {S : Set Y} {p : Y} (hp : p ∈ S) :
    MapsTo (ContinuousMap.id Y) Sᶜ {p}ᶜ := fun q hq e =>
  hq (by rw [show q = p from e]; exact hp)

theorem foot_x (hII' : I ⊆ I') (x0 : X) (p : PartialPurity.Slice A I I') (hp : p ∈ slSupp A I I' (K0 x0)) :
    GA.Foot A.transitions ∅ I (piY A hII' p).val (A.base x0) := by
  obtain ⟨w, hw, hw'⟩ := (A.compatible.2.1 ∅ I I' (Finset.empty_subset I) hII'
    (yS A p) (A.base x0)).1 ((mem_slSupp A x0 p).1 hp).2
  rw [VA.foot_unique A hw (foot_piY A hII' p)] at hw'
  exact hw'

theorem mem_of_piS (hII' : I ⊆ I') (x0 : X) (p0 : PartialPurity.Slice A I I') (hp0 : p0 ∈ slSupp A I I' (K0 x0))
    (m : PartialPurity.Slice A I I')
    (h : piS A hII' m = (piY A hII' p0, 0)) : m ∈ slSupp A I I' (K0 x0) := by
  have h1 : piY A hII' m = piY A hII' p0 := congrArg Prod.fst h
  have h2 : eR A (Finset.univ \ I) (eS A m) = 0 := congrArg Prod.snd h
  refine (mem_slSupp A x0 m).2 ⟨?_, ?_⟩
  · funext a
    by_cases ha : a.val ∈ I
    · have e1 := slice_coord_S A m ⟨a.val, hII' ha⟩ ha
      have e2 := A.compatible.2.2.1 I I' hII' _ _ (foot_piY A hII' m) ⟨a.val, ha⟩
      have e3 := VA.coord_zero_of_foot A I (piY A hII' p0) (foot_x hII' x0 p0 hp0) a.val ha
      rw [← h1] at e3
      exact e1.symm.trans (e2.symm.trans e3)
    · exact congrFun h2 ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩
  · exact (A.compatible.2.1 ∅ I I' (Finset.empty_subset I) hII' (yS A m) (A.base x0)).2
      ⟨_, foot_piY A hII' m, h1 ▸ foot_x hII' x0 p0 hp0⟩

theorem piS_supp (hII' : I ⊆ I') (x0 : X) (p : PartialPurity.Slice A I I') (hp : p ∈ slSupp A I I' (K0 x0)) :
    piS A hII' p = (piY A hII' p, 0) := by
  refine Prod.ext rfl ?_
  show eR A (Finset.univ \ I) (eS A p) = 0
  rw [((mem_slSupp A x0 p).1 hp).1]
  rfl

theorem exists_sym (hII' : I ⊆ I') (x0 : X) (p0 q : PartialPurity.Slice A I I') (hp0 : p0 ∈ slSupp A I I' (K0 x0))
    (hq : q ∈ slSupp A I I' (K0 x0)) (h : piY A hII' q = piY A hII' p0) :
    ∃ g : GA.Gamma A.lab Finset.univ, (∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) ∧
      actS A I I' g p0 = q := by
  have e : A.transitions.psi I I' hII' ⟨yS A p0, yS_extraZero A p0⟩ =
      A.transitions.psi I I' hII' ⟨yS A q, yS_extraZero A q⟩ :=
    Subtype.ext (congrArg Subtype.val h).symm
  obtain ⟨g, hg1, hg⟩ := (A.transitions.orbit I I' hII' _ _).1 e
  classical
  let G : GA.Gamma A.lab Finset.univ := fun a =>
    if ha : a.val ∈ I' then g ⟨a.val, ha⟩ else 1
  have hG : GA.gammaRes A.lab (Finset.subset_univ I') G = g := by
    funext a
    exact dif_pos a.2
  refine ⟨G, fun a ha => ?_, ?_⟩
  · dsimp only [G]
    rw [dif_pos (hII' ha)]
    exact congrFun hg1 ⟨a.val, ha⟩
  · refine slice_ext A ?_ ?_
    · show GA.rhoI A.lab Finset.univ G (eS A p0) = eS A q
      rw [((mem_slSupp A x0 p0).1 hp0).1, ((mem_slSupp A x0 q).1 hq).1, map_zero]
    · show A.charts.act I' (GA.gammaRes A.lab (Finset.subset_univ I') G) (yS A p0) = yS A q
      rw [hG]
      exact hg

/-- The number of support points over the same footprint is `#Γ_{I' ∖ I}`. -/
theorem card_fibre (hII' : I ⊆ I') (x0 : X) (p0 : PartialPurity.Slice A I I') (hp0 : p0 ∈ slSupp A I I' (K0 x0))
    [Fintype (slSupp A I I' (K0 x0))] [DecidableEq (VA.SliceSpace A I)] :
    (Finset.univ.filter (fun q : ↥(slSupp A I I' (K0 x0)) =>
        piS A hII' q.val = (piY A hII' p0, 0))).card =
      Nat.card (GA.Gamma A.lab (I' \ I)) := by
  classical
  let Ker := {g : GA.Gamma A.lab I' // GA.gammaRes A.lab hII' g = 1}
  let G : GA.Gamma A.lab I' → GA.Gamma A.lab Finset.univ := fun g a =>
    if ha : a.val ∈ I' then g ⟨a.val, ha⟩ else 1
  have hG : ∀ g, GA.gammaRes A.lab (Finset.subset_univ I') (G g) = g := fun g => by
    funext a
    exact dif_pos a.2
  have hGI : ∀ g : Ker, ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → G g.val a = 1 :=
    fun g a ha => by
      dsimp only [G]
      rw [dif_pos (hII' ha)]
      exact congrFun g.2 ⟨a.val, ha⟩
  have hmem : ∀ g : Ker, piS A hII' (actS A I I' (G g.val) p0) = (piY A hII' p0, 0) := by
    intro g
    rw [piS_equivariant, piS_supp hII' x0 p0 hp0, sliceAct_fix _ _ (hGI g)]
  let F : Ker → {q : ↥(slSupp A I I' (K0 x0)) // piS A hII' q.val = (piY A hII' p0, 0)} :=
    fun g => ⟨⟨actS A I I' (G g.val) p0, actS_mem _ hp0⟩, hmem g⟩
  have hF : Function.Bijective F := by
    constructor
    · intro g h e
      have e' : A.charts.act I' g.val (yS A p0) = A.charts.act I' h.val (yS A p0) := by
        have e1 := congrArg (fun q => yS A q.val.val) e
        have e2 : ∀ g : Ker, yS A (actS A I I' (G g.val) p0) = A.charts.act I' g.val (yS A p0) :=
          fun g => by
            show A.charts.act I' (GA.gammaRes A.lab (Finset.subset_univ I') (G g.val))
              (yS A p0) = _
            rw [hG]
        exact (e2 g).symm.trans (e1.trans (e2 h))
      have free := (A.lifts I I' hII' _ _ (foot_piY A hII' p0) (piY A hII' p0).2).2.2
      have h1 : GA.gammaRes A.lab hII' (h.val⁻¹ * g.val) = GA.gammaOne A.lab I := by
        rw [map_mul, map_inv, g.2, h.2, inv_one, one_mul]
        rfl
      have h2 : A.charts.act I' (h.val⁻¹ * g.val) (yS A p0) = yS A p0 := by
        rw [A.charts.act_mul, e', A.charts.act_inv_act]
      have h3 : h.val⁻¹ * g.val = 1 := free _ h1 h2
      exact Subtype.ext (inv_mul_eq_one.1 h3).symm
    · rintro ⟨⟨q, hq⟩, hpq⟩
      have h1 : piY A hII' q = piY A hII' p0 := congrArg Prod.fst hpq
      obtain ⟨g, hg1, hg⟩ := exists_sym hII' x0 p0 q hp0 hq h1
      have hker : GA.gammaRes A.lab hII' (GA.gammaRes A.lab (Finset.subset_univ I') g) = 1 :=
        funext fun a => hg1 ⟨a.val, Finset.mem_univ _⟩ a.2
      refine ⟨⟨_, hker⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      show actS A I I' (G (GA.gammaRes A.lab (Finset.subset_univ I') g)) p0 = q
      rw [← hg]
      refine slice_ext A ?_ ?_
      · show GA.rhoI A.lab Finset.univ _ (eS A p0) = GA.rhoI A.lab Finset.univ g (eS A p0)
        rw [((mem_slSupp A x0 p0).1 hp0).1, map_zero, map_zero]
      · show A.charts.act I' (GA.gammaRes A.lab (Finset.subset_univ I') (G _)) (yS A p0) =
          A.charts.act I' (GA.gammaRes A.lab (Finset.subset_univ I') g) (yS A p0)
        rw [hG]
  let E : Ker ≃ GA.Gamma A.lab (I' \ I) :=
    { toFun := fun g a => g.val ⟨a.val, (Finset.mem_sdiff.1 a.2).1⟩
      invFun := fun h => ⟨fun a => if ha : a.val ∈ I then 1 else
          h ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩,
        funext fun a => dif_pos a.2⟩
      left_inv := fun g => by
        apply Subtype.ext
        funext a
        show (if ha : a.val ∈ I then 1 else g.val ⟨a.val, _⟩) = g.val a
        split_ifs with ha
        · exact (congrFun g.2 ⟨a.val, ha⟩).symm
        · rfl
      right_inv := fun h => by
        funext a
        exact dif_neg (Finset.mem_sdiff.1 a.2).2 }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_congr E]

/-! ## The geometric statement -/
/-- Separate the coordinates of `I' ∖ I` in `E_{A ∖ I}`. -/
def r1 (A : GA.Atlas X ι d) (I I' : Finset ι) :
    C(GA.E A.lab (Finset.univ \ I), GA.E A.lab (I' \ I)) :=
  ⟨fun k a => k ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 a.2).2⟩⟩,
    continuous_pi fun _ => continuous_apply _⟩

def r2 (A : GA.Atlas X ι d) (hII' : I ⊆ I') :
    C(GA.E A.lab (Finset.univ \ I), GA.E A.lab (Finset.univ \ I')) :=
  ⟨fun k a => k ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      fun h => (Finset.mem_sdiff.1 a.2).2 (hII' h)⟩⟩,
    continuous_pi fun _ => continuous_apply _⟩

section Chart

variable {y : A.Regular I} {z : A.Regular I'} (c : GA.NormalModel A I I' y z)

/-- The part of the slice of `(I, I)` on which the normal chart can be inverted. -/
def NPhi : Set (VA.SliceSpace A I) := {m | (m.1, r1 A I I' m.2) ∈ c.chart.target}

theorem isOpen_NPhi : IsOpen (NPhi c) :=
  c.chart.open_target.preimage
    (continuous_fst.prod_mk ((r1 A I I').continuous.comp continuous_snd))

/-- The local map from the slice of `(I, I)` to the slice of `(I', I')`. -/
def Phi (hII' : I ⊆ I') : C(NPhi c, VA.SliceSpace A I') where
  toFun m := (c.chart.symm (m.val.1, r1 A I I' m.val.2), r2 A hII' m.val.2)
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ((r2 A hII').continuous.comp
      (continuous_snd.comp continuous_subtype_val))
    exact c.chart.continuousOn_symm.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prod_mk
        ((r1 A I I').continuous.comp (continuous_snd.comp continuous_subtype_val)))
      (fun m => m.2)

end Chart

/-! ## The chart at a box -/

theorem Phi_mapsTo (hII' : I ⊆ I') {y : A.Regular I} {z : A.Regular I'}
    (c : GA.NormalModel A I I' y z)
    (h0 : (y, (0 : GA.E A.lab (Finset.univ \ I))) ∈ NPhi c) :
    MapsTo (Phi c hII') ({⟨(y, 0), h0⟩}ᶜ : Set (NPhi c))
      ({(z, (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ) := by
  intro m hm h
  have h1 : c.chart.symm (m.val.1, r1 A I I' m.val.2) = z := congrArg Prod.fst h
  have h2 : r2 A hII' m.val.2 = 0 := congrArg Prod.snd h
  have h3 := c.chart.right_inv m.2
  rw [h1, c.atPoint] at h3
  have e1 : y = m.val.1 := congrArg Prod.fst h3
  have e2 : r1 A I I' m.val.2 = 0 := (congrArg Prod.snd h3).symm
  apply hm
  apply Subtype.ext
  refine Prod.ext e1.symm ?_
  funext a
  show m.val.2 a = 0
  by_cases ha : a.val ∈ I'
  · exact congrFun e2 ⟨a.val, Finset.mem_sdiff.2 ⟨ha, (Finset.mem_sdiff.1 a.2).2⟩⟩
  · exact congrFun h2 ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩⟩

theorem Box.zero_mem_NPhi {p : PartialPurity.Slice A I I'} (b : Box A hII' p) :
    (piY A hII' p, (0 : GA.E A.lab (Finset.univ \ I))) ∈ NPhi b.c := by
  show (piY A hII' p, r1 A I I' 0) ∈ b.c.chart.target
  have e : r1 A I I' 0 = 0 := rfl
  rw [e, ← b.c.atPoint]
  exact b.c.chart.map_source b.c.atSource

theorem Box.piS_mem_NPhi {p : PartialPurity.Slice A I I'} (b : Box A hII' p) (m : b.U) :
    piS A hII' m.val ∈ NPhi b.c := by
  have h := b.mem_target m 1
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul] at h
  exact h

/-- The projection from a box to the domain of the chart map. -/
def Box.piN {p : PartialPurity.Slice A I I'} (b : Box A hII' p) : C(b.U, NPhi b.c) :=
  ⟨fun m => ⟨piS A hII' m.val, b.piS_mem_NPhi m⟩,
    ((piS A hII').continuous.comp continuous_subtype_val).subtype_mk _⟩

section Local

variable (R : Type) [CommRing R]
  (b : ∀ p : ↥(slSupp A I I' (K0 x0)), Box A hII' p.val)
  (hb : ∀ p q, ∀ m : PartialPurity.Slice A I I',
    yS A m ∈ (b p).W → yS A m ∈ (b q).W → p = q)

include hb in
theorem psiSupp (q : ↥(slSupp A I I' (K0 x0))) :
    MapsTo (b q).Psi ({⟨q.val, (b q).mem_U q.2⟩}ᶜ : Set (b q).U)
      (VA.sliceSupport A I' (K0 x0))ᶜ := by
  intro m hm h
  have h' : (b q).hom (m, 1) ∈ VA.supp A I' I' (K0 x0) := (b q).hom_one m ▸ h
  exact hm (Subtype.ext (box_unique b hb q m.2 ((b q).hom_supp m 1 h')))

/-- The sum of the local classes moved to the slice of `(I', I')`. -/
noncomputable def wSum [Fintype (slSupp A I I' (K0 x0))] (k : ℕ)
    (dq : ∀ q : ↥(slSupp A I I' (K0 x0)), pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k) :
    (singularPair R (VA.sliceSupport A I' (K0 x0))ᶜ).homology k :=
  ∑ q, hm R (b q).Psi (psiSupp b hb q) k (dq q)

include hb in
theorem sliceMap_w [Fintype (slSupp A I I' (K0 x0))] (k : ℕ)
    (d : (singularPair R (slSupp A I I' (K0 x0))ᶜ).homology k)
    (dq : ∀ q : ↥(slSupp A I I' (K0 x0)), pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k)
    (hd : d = ∑ q, hm R (⟨Subtype.val, continuous_subtype_val⟩ :
      C((b q).U, PartialPurity.Slice A I I')) (val_mapsTo b hb q) k (dq q))
    (h1 : MapsTo (VA.sliceMap A I') (VA.sliceSupport A I' (K0 x0))ᶜ
      (VA.supp A I' I' (K0 x0))ᶜ)
    (h2 : MapsTo ((VA.deformMap A I I' hII' (Finset.Subset.refl I')
        (Finset.Subset.refl I')).comp (slIncl A I I'))
      (slSupp A I I' (K0 x0))ᶜ (VA.supp A I' I' (K0 x0))ᶜ) :
    hm R (VA.sliceMap A I') h1 k (wSum R b hb k dq) = hm R _ h2 k d := by
  unfold wSum
  conv_rhs => rw [hd]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hm_comp, hm_comp]
  have hF0 : MapsTo (b q).F0 ({⟨q.val, (b q).mem_U q.2⟩}ᶜ : Set (b q).U)
      (VA.supp A I' I' (K0 x0))ᶜ := fun m hm h =>
    h2 (val_mapsTo b hb q hm) h
  have htpy : hm R (b q).F0 hF0 k (dq q) =
      hm R ((VA.sliceMap A I').comp (b q).Psi) (h1.comp (psiSupp b hb q)) k (dq q) := by
    have := ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.pairMap_homotopy R
      ({⟨q.val, (b q).mem_U q.2⟩}ᶜ : Set (b q).U) (VA.supp A I' I' (K0 x0))ᶜ k
      (b q).hom (b q).F0 ((VA.sliceMap A I').comp (b q).Psi) (b q).hom_zero (b q).hom_one
      (fun m hm τ h => hm (Subtype.ext (box_unique b hb q m.2 ((b q).hom_supp m τ h))))
      hF0 (h1.comp (psiSupp b hb q))
    exact congrArg (fun f => f.hom (dq q)) this
  refine htpy.symm.trans ?_
  exact hm_congr R (fun _ => by rfl) _ _ k _

variable (p0 : PartialPurity.Slice A I I') (hp0 : p0 ∈ slSupp A I I' (K0 x0))

include hp0 in
theorem psi_sep (q : ↥(slSupp A I I' (K0 x0))) (m : (b q).U)
    (h : (b q).Psi m = (zS A p0, 0)) : m.val = p0 := by
  have h1 : (b q).y1 m 1 = zS A p0 := congrArg Prod.fst h
  have h2 : eR A (Finset.univ \ I') (eS A m.val) = 0 := congrArg Prod.snd h
  have hs : zS A p0 ∈ (b q).c.chart.source := h1 ▸ (b q).y1_source m 1
  have e1 := chart_eq (b q) hs
  have e2 := (b q).chart_y1 m 1
  rw [h1] at e2
  have e3 := e1.symm.trans e2
  have eY : piY A hII' p0 = piY A hII' m.val := congrArg Prod.fst e3
  have eN : eR A (I' \ I) (eS A m.val) = 0 := by
    have := (congrArg Prod.snd e3).symm
    rwa [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul] at this
  have hmF : m.val ∈ slSupp A I I' (K0 x0) := by
    refine mem_of_piS hII' x0 p0 hp0 m.val (Prod.ext eY.symm ?_)
    funext a
    show eS A m.val ⟨a.val, Finset.mem_univ _⟩ = 0
    by_cases ha : a.val ∈ I'
    · exact congrFun eN ⟨a.val, Finset.mem_sdiff.2 ⟨ha, (Finset.mem_sdiff.1 a.2).2⟩⟩
    · exact congrFun h2 ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha⟩⟩
  have hz : zS A m.val = zS A p0 := by
    refine (b q).c.chart.injOn m.2.1 hs ?_
    rw [chart_eq (b q) m.2.1, e1, eY]
  exact slice_ext A (((mem_slSupp A x0 _).1 hmF).1.trans ((mem_slSupp A x0 _).1 hp0).1.symm)
    (congrArg Subtype.val hz)

include hb hp0 in
theorem piS_val_mapsTo (q : ↥(slSupp A I I' (K0 x0))) :
    MapsTo ((piS A hII').comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C((b q).U, PartialPurity.Slice A I I')))
      ({⟨q.val, (b q).mem_U q.2⟩}ᶜ : Set (b q).U)
      ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ) := by
  intro m hm h
  have h' : piS A hII' m.val = (piY A hII' p0, 0) := h
  exact hm (Subtype.ext (box_unique b hb q m.2 (mem_of_piS hII' x0 p0 hp0 m.val h')))

/-- The local class at `q` pushed to the slice of `(I, I)`. -/
noncomputable def locPi (q : ↥(slSupp A I I' (K0 x0))) (k : ℕ)
    (a : pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k) :
    pointH R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) k :=
  hm R _ (piS_val_mapsTo b hb p0 hp0 q) k a

include hb in
theorem phi_beta [Fintype (slSupp A I I' (K0 x0))] (p : ↥(slSupp A I I' (K0 x0))) (k : ℕ)
    (dq : ∀ q : ↥(slSupp A I I' (K0 x0)), pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k)
    (h0 : (piY A hII' p.val, (0 : GA.E A.lab (Finset.univ \ I))) ∈ NPhi (b p).c)
    (hpiN : MapsTo (b p).piN
      ({⟨p.val, (b p).mem_U p.2⟩}ᶜ : Set (b p).U)
      ({⟨(piY A hII' p.val, 0), h0⟩}ᶜ : Set (NPhi (b p).c)))
    (hΦ : MapsTo (Phi (b p).c hII')
      ({⟨(piY A hII' p.val, 0), h0⟩}ᶜ : Set (NPhi (b p).c))
      ({(zS A p.val, (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ))
    (h4 : MapsTo (ContinuousMap.id (VA.SliceSpace A I')) (VA.sliceSupport A I' (K0 x0))ᶜ
      ({(zS A p.val, (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ)) :
    pointMap R (⟨(piY A hII' p.val, 0), h0⟩ : NPhi (b p).c)
        (zS A p.val, (0 : GA.E A.lab (Finset.univ \ I'))) k (Phi (b p).c hII') hΦ
        (pointMap R (⟨p.val, (b p).mem_U p.2⟩ : (b p).U)
          (⟨(piY A hII' p.val, 0), h0⟩ : NPhi (b p).c) k (b p).piN hpiN (dq p)) =
      hm R (ContinuousMap.id (VA.SliceSpace A I')) h4 k (wSum R b hb k dq) := by
  show hm R (Phi (b p).c hII') hΦ k (hm R (b p).piN hpiN k (dq p)) = _
  unfold wSum
  rw [map_sum, Finset.sum_eq_single p]
  · rw [hm_comp, hm_comp]
    refine hm_congr R (fun m => ?_) _ _ k _
    show ((b p).c.chart.symm
          (piY A hII' m.val, r1 A I I' (eR A (Finset.univ \ I) (eS A m.val))),
        r2 A hII' (eR A (Finset.univ \ I) (eS A m.val))) =
      ((b p).c.chart.symm
          (piY A hII' m.val, ((1 : unitInterval) : ℝ) • eR A (I' \ I) (eS A m.val)),
        eR A (Finset.univ \ I') (eS A m.val))
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul]
    rfl
  · intro q _ hq
    rw [hm_comp]
    refine hm_zero R _ _ (fun m => ?_) k _
    intro e
    have e' : (b q).Psi m = (zS A p.val, 0) := e
    have h1 := psi_sep b p.val p.2 q m e'
    exact hq (Subtype.ext (box_unique b hb q (h1 ▸ m.2) p.2).symm)
  · exact fun h => absurd (Finset.mem_univ _) h

include hb in
theorem toPoint_dec [Fintype (slSupp A I I' (K0 x0))] (k : ℕ)
    (d : (singularPair R (slSupp A I I' (K0 x0))ᶜ).homology k)
    (dq : ∀ q : ↥(slSupp A I I' (K0 x0)), pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k)
    (hd : d = ∑ q, hm R (⟨Subtype.val, continuous_subtype_val⟩ :
      C((b q).U, PartialPurity.Slice A I I')) (val_mapsTo b hb q) k (dq q))
    (q : ↥(slSupp A I I' (K0 x0))) :
    hm R (ContinuousMap.id _) (toPt_mapsTo q.2) k d =
      pointInclusion R (b q).U q.val ((b q).mem_U q.2) k (dq q) := by
  classical
  conv_lhs => rw [hd]
  rw [map_sum, Finset.sum_eq_single q]
  · rw [hm_comp]
    exact hm_congr R (fun _ => by rfl) _ _ k _
  · intro r _ hr
    rw [hm_comp]
    refine hm_zero R _ _ (fun m => ?_) k _
    intro e
    have e' : m.val = q.val := e
    exact hr (Subtype.ext (box_unique b hb r (e' ▸ m.2) q.2).symm)
  · exact fun h => absurd (Finset.mem_univ _) h

include hb hp0 in
theorem loc_inv [Fintype (slSupp A I I' (K0 x0))] (exc : HA.PointExcision R) (k : ℕ)
    (d : (singularPair R (slSupp A I I' (K0 x0))ᶜ).homology k)
    (dq : ∀ q : ↥(slSupp A I I' (K0 x0)), pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k)
    (hd : d = ∑ q, hm R (⟨Subtype.val, continuous_subtype_val⟩ :
      C((b q).U, PartialPurity.Slice A I I')) (val_mapsTo b hb q) k (dq q))
    (q : ↥(slSupp A I I' (K0 x0))) (g : GA.Gamma A.lab Finset.univ)
    (hg1 : ∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1)
    (hg : actS A I I' g p0 = q.val) (δ : R) (hδ : IsUnit δ)
    (hd1 : hm R (actS A I I' g) (actS_mapsTo A x0 g) k d = δ • d)
    (hsl : ∀ α : pointH R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) k,
      hm R (VA.sliceAct A I g) (sliceAct_mapsTo (piY A hII' p0) g hg1) k α = δ • α) :
    locPi R b hb p0 hp0 q k (dq q) =
      locPi R b hb p0 hp0 ⟨p0, hp0⟩ k (dq ⟨p0, hp0⟩) := by
  have htoP := toPoint_dec R b hb k d dq hd
  let p : ↥(slSupp A I I' (K0 x0)) := ⟨p0, hp0⟩
  let N : Set (b p).U := {m | actS A I I' g m.val ∈ (b q).U}
  have hNo : IsOpen N := (b q).isOpen_U.preimage
    ((actS A I I' g).continuous.comp continuous_subtype_val)
  have hpN : (⟨p0, (b p).mem_U hp0⟩ : (b p).U) ∈ N := by
    show actS A I I' g p0 ∈ (b q).U
    rw [hg]
    exact (b q).mem_U q.2
  obtain ⟨dN, hdN⟩ := (exc (b p).U N hNo _ hpN k).2 (dq p)
  let act' : C(N, (b q).U) := ⟨fun m => ⟨actS A I I' g m.val.val, m.2⟩,
    (((actS A I I' g).continuous.comp continuous_subtype_val).comp
      continuous_subtype_val).subtype_mk _⟩
  have hact' : MapsTo act' ({⟨_, hpN⟩}ᶜ : Set N)
      ({⟨q.val, (b q).mem_U q.2⟩}ᶜ : Set (b q).U) := by
    intro m hm h
    have e : actS A I I' g m.val.val = q.val :=
      congrArg Subtype.val (show act' m = ⟨q.val, (b q).mem_U q.2⟩ from h)
    rw [← hg] at e
    exact hm (Subtype.ext (Subtype.ext (actS_injective g e)))
  have hmapAct : MapsTo (actS A I I' g) ({p0}ᶜ) ({q.val}ᶜ) := by
    intro m hm e
    have e' : actS A I I' g m = actS A I I' g p0 :=
      (show actS A I I' g m = q.val from e).trans hg.symm
    exact hm (actS_injective g e')
  have key : hm R (actS A I I' g) hmapAct k
        (hm R (ContinuousMap.id _) (toPt_mapsTo hp0) k d) =
      hm R (ContinuousMap.id _) (toPt_mapsTo q.2) k
        (hm R (actS A I I' g) (actS_mapsTo A x0 g) k d) := by
    rw [hm_comp, hm_comp]
    exact hm_congr R (fun _ => by rfl) _ _ k _
  have step1 : δ • dq q = hm R act' hact' k dN := by
    apply (exc (PartialPurity.Slice A I I') (b q).U (b q).isOpen_U q.val
      ((b q).mem_U q.2) k).1
    rw [map_smul, ← htoP q, ← map_smul, ← hd1, ← key, htoP p, ← hdN]
    change hm R (actS A I I' g) hmapAct k (hm R _ _ k (hm R _ _ k dN)) =
      hm R _ _ k (hm R act' hact' k dN)
    rw [hm_comp, hm_comp, hm_comp]
    exact hm_congr R (fun _ => by rfl) _ _ k _
  have step2 : δ • locPi R b hb p0 hp0 q k (dq q) =
      δ • locPi R b hb p0 hp0 p k (dq p) := by
    have h2 := congrArg (hm R _ (piS_val_mapsTo b hb p0 hp0 q) k) step1
    rw [map_smul] at h2
    refine h2.trans ?_
    rw [← hsl (locPi R b hb p0 hp0 p k (dq p))]
    unfold locPi
    rw [← hdN]
    exact (hm_tri R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, (b p).U))
      ((piS A hII').comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C((b p).U, PartialPurity.Slice A I I')))
      (VA.sliceAct A I g) act'
      ((piS A hII').comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C((b q).U, PartialPurity.Slice A I I')))
      (show MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(N, (b p).U))
          ({⟨_, hpN⟩}ᶜ : Set N) ({⟨p0, (b p).mem_U hp0⟩}ᶜ : Set (b p).U) from
        fun _ h e => h (Subtype.ext e)) (piS_val_mapsTo b hb p0 hp0 p)
      (sliceAct_mapsTo (piY A hII' p0) g hg1) hact' (piS_val_mapsTo b hb p0 hp0 q)
      (fun m => (piS_equivariant A hII' g m.val.val).symm) k dN).symm
  exact (IsUnit.smul_left_cancel hδ).1 step2

include hb hp0 in
theorem piS_sum [Fintype (slSupp A I I' (K0 x0))] (exc : HA.PointExcision R) (k : ℕ)
    (d : (singularPair R (slSupp A I I' (K0 x0))ᶜ).homology k)
    (dq : ∀ q : ↥(slSupp A I I' (K0 x0)), pointH R (⟨q.val, (b q).mem_U q.2⟩ : (b q).U) k)
    (hd : d = ∑ q, hm R (⟨Subtype.val, continuous_subtype_val⟩ :
      C((b q).U, PartialPurity.Slice A I I')) (val_mapsTo b hb q) k (dq q))
    (t : R) (ht : t * (Nat.card (GA.Gamma A.lab (I' \ I)) : R) = 1)
    (hsym : ∀ g : GA.Gamma A.lab Finset.univ,
      (∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) →
      ∃ δ : R, IsUnit δ ∧ hm R (actS A I I' g) (actS_mapsTo A x0 g) k d = δ • d ∧
        ∀ (h : MapsTo (VA.sliceAct A I g)
              ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
              ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ))
          (α : pointH R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) k),
          pointMap R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))
            (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) k (VA.sliceAct A I g) h α =
          δ • α)
    (h3 : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) (VA.sliceSupport A I (K0 x0))ᶜ
      ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)) :
    hm R (ContinuousMap.id (VA.SliceSpace A I)) h3 k
        (t • hm R (piS A hII') (piS_mapsTo A hII' x0) k d) =
      locPi R b hb p0 hp0 ⟨p0, hp0⟩ k (dq ⟨p0, hp0⟩) := by
  classical
  have hinv : ∀ q : ↥(slSupp A I I' (K0 x0)), piS A hII' q.val = (piY A hII' p0, 0) →
      locPi R b hb p0 hp0 q k (dq q) =
        locPi R b hb p0 hp0 ⟨p0, hp0⟩ k (dq ⟨p0, hp0⟩) := by
    intro q hq
    have h1 : piY A hII' q.val = piY A hII' p0 := congrArg Prod.fst hq
    obtain ⟨g, hg1, hg⟩ := exists_sym hII' x0 p0 q.val hp0 q.2 h1
    obtain ⟨δ, hδ, hd1, hsl⟩ := hsym g hg1
    exact loc_inv R b hb p0 hp0 exc k d dq hd q g hg1 hg δ hδ hd1
      (fun α => hsl (sliceAct_mapsTo _ g hg1) α)
  have hsum : hm R (ContinuousMap.id _) h3 k
        (hm R (piS A hII') (piS_mapsTo A hII' x0) k d) =
      ∑ q, locPi R b hb p0 hp0 q k (dq q) := by
    conv_lhs => rw [hd]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold locPi
    rw [hm_comp, hm_comp]
    exact hm_congr R (fun _ => by rfl) _ _ k _
  have hfib : ∑ q, locPi R b hb p0 hp0 q k (dq q) = ∑ _q ∈ Finset.univ.filter
      (fun q : ↥(slSupp A I I' (K0 x0)) => piS A hII' q.val = (piY A hII' p0, 0)),
        locPi R b hb p0 hp0 ⟨p0, hp0⟩ k (dq ⟨p0, hp0⟩) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · exact hinv q h
    · unfold locPi
      refine hm_zero R _ _ (fun m => ?_) k _
      intro e
      refine h ?_
      have e' : piS A hII' m.val = (piY A hII' p0, 0) := e
      have := box_unique b hb q m.2 (mem_of_piS hII' x0 p0 hp0 m.val e')
      rw [← this]
      exact e'
  rw [map_smul, hsum, hfib, Finset.sum_const, card_fibre hII' x0 p0 hp0,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, ht, one_smul]

end Local

/-- The geometry behind the compatibility of the two diagonal identifications: a symmetric
class `d` of the `(I, I')` slice gives a class `w` of the `(I', I')` slice with the same image,
and near the chosen point the two local classes correspond under the normal chart. -/
theorem geometry (R : Type) [CommRing R] (NM : GA.NormalModelExistence A)
    (exc : HA.PointExcision R) (p0 : PartialPurity.Slice A I I')
    (hp0 : p0 ∈ slSupp A I I' (K0 x0)) (k : ℕ)
    (d : (singularPair R (slSupp A I I' (K0 x0))ᶜ).homology k) (t : R)
    (ht : t * (Nat.card (GA.Gamma A.lab (I' \ I)) : R) = 1)
    (hsym : ∀ g : GA.Gamma A.lab Finset.univ,
      (∀ a : ↥(Finset.univ : Finset ι), a.val ∈ I → g a = 1) →
      ∃ δ : R, IsUnit δ ∧ hm R (actS A I I' g) (actS_mapsTo A x0 g) k d = δ • d ∧
        ∀ (h : MapsTo (VA.sliceAct A I g)
              ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
              ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ))
          (α : pointH R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) k),
          pointMap R (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))
            (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) k (VA.sliceAct A I g) h α =
          δ • α) :
    ∃ (c : GA.NormalModel A I I' (piY A hII' p0) (zS A p0))
      (w : (singularPair R (VA.sliceSupport A I' (K0 x0))ᶜ).homology k),
      (∀ h1 : MapsTo (VA.sliceMap A I') (VA.sliceSupport A I' (K0 x0))ᶜ
            (VA.supp A I' I' (K0 x0))ᶜ,
        ∀ h2 : MapsTo ((VA.deformMap A I I' hII' (Finset.Subset.refl I')
              (Finset.Subset.refl I')).comp (slIncl A I I'))
            (slSupp A I I' (K0 x0))ᶜ (VA.supp A I' I' (K0 x0))ᶜ,
          hm R (VA.sliceMap A I') h1 k w = hm R _ h2 k d) ∧
      ∃ (h0 : (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) ∈ NPhi c)
        (β : pointH R (⟨(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))), h0⟩ : NPhi c) k),
        (∀ h3 : MapsTo (ContinuousMap.id (VA.SliceSpace A I))
              (VA.sliceSupport A I (K0 x0))ᶜ
              ({(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ),
          pointInclusion R (NPhi c) (piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))) h0 k β =
            hm R (ContinuousMap.id (VA.SliceSpace A I)) h3 k
              (t • hm R (piS A hII') (piS_mapsTo A hII' x0) k d)) ∧
        ∃ hΦ : MapsTo (Phi c hII')
            ({⟨(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))), h0⟩}ᶜ : Set (NPhi c))
            ({(zS A p0, (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ),
          ∀ h4 : MapsTo (ContinuousMap.id (VA.SliceSpace A I'))
              (VA.sliceSupport A I' (K0 x0))ᶜ
              ({(zS A p0, (0 : GA.E A.lab (Finset.univ \ I')))}ᶜ),
            pointMap R (⟨(piY A hII' p0, (0 : GA.E A.lab (Finset.univ \ I))), h0⟩ : NPhi c)
              (zS A p0, (0 : GA.E A.lab (Finset.univ \ I'))) k (Phi c hII') hΦ β =
              hm R (ContinuousMap.id (VA.SliceSpace A I')) h4 k w := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p : ↥(slSupp A I I' (K0 x0)), p.val = p0 := ⟨⟨p0, hp0⟩, rfl⟩
  obtain ⟨b, hb⟩ := exists_boxes hII' x0 NM
  have hfin := slSupp_finite A (I := I) (I' := I') x0
  letI : Fintype (slSupp A I I' (K0 x0)) := hfin.fintype
  obtain ⟨dq, hd⟩ := decompose b hb R exc k d
  have h0 : (piY A hII' p.val, (0 : GA.E A.lab (Finset.univ \ I))) ∈ NPhi (b p).c :=
    (b p).zero_mem_NPhi
  have hpiN : MapsTo (b p).piN
      ({⟨p.val, (b p).mem_U p.2⟩}ᶜ : Set (b p).U)
      ({⟨(piY A hII' p.val, 0), h0⟩}ᶜ : Set (NPhi (b p).c)) := fun m hm h =>
    piS_val_mapsTo b hb p.val p.2 p hm
      (congrArg Subtype.val
        (show (b p).piN m = ⟨(piY A hII' p.val, 0), h0⟩ from h))
  have hΦ := Phi_mapsTo hII' (b p).c h0
  refine ⟨(b p).c, wSum R b hb k dq,
    fun h1 h2 => sliceMap_w R b hb k d dq hd h1 h2, h0,
    pointMap R (⟨p.val, (b p).mem_U p.2⟩ : (b p).U)
      (⟨(piY A hII' p.val, 0), h0⟩ : NPhi (b p).c) k (b p).piN hpiN (dq p),
    fun h3 => ?_, hΦ,
    fun h4 => phi_beta R b hb p k dq h0 hpiN hΦ h4⟩
  rw [piS_sum R b hb p.val p.2 exc k d dq hd t ht hsym h3]
  unfold locPi
  show hm R _ _ k (hm R (b p).piN hpiN k (dq p)) = hm R _ _ k (dq p)
  rw [hm_comp]
  exact hm_congr R (fun _ => by rfl) _ _ k _

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
