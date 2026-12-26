import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic

/-!
# Both slice maps are quasi-isomorphisms (Pardon Lemma 4.3.2)

The interior map is handled as at a point (`PartialOrientationStalk.Slice`), for an arbitrary
compactum `K`: the support is closed, the parameters can be pushed onto the slice, and the part
of the support on the faces has an acyclic relative complex.  The boundary map is the same
argument inside the atlas-boundary part, which `pushPoint` preserves.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.SliceQuasiIso

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- If the cone of `u` and the target are exact, so is the source. -/
theorem ex_source_of_cone {R : Type} [CommRing R] {V T : CochainComplex (ModuleCat.{0} R) ℤ}
    (u : V ⟶ T) (q : ℤ) (hT : Ex T q) (h : Ex (HA.cone u) (q - 1)) : Ex V q := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 + 1 := ⟨q - 2, by ring⟩
  refine Ex_of_succ _ (s + 1) fun z hz => ?_
  have huz : T.d (s + 1 + 1) (s + 1 + 1 + 1) (u.f (s + 1 + 1) z) = 0 := by
    have e := ConcreteCategory.congr_hom (u.comm (s + 1 + 1) (s + 1 + 1 + 1)) z
    change T.d (s + 1 + 1) (s + 1 + 1 + 1) (u.f (s + 1 + 1) z) =
      u.f (s + 1 + 1 + 1) (V.d (s + 1 + 1) (s + 1 + 1 + 1) z) at e
    rw [e, hz, map_zero]
  obtain ⟨t, ht⟩ := ex_get hT (s + 1) (s + 1 + 1 + 1) rfl rfl _ huz
  have hw : (HA.cone u).d (s + 1) (s + 1 + 1)
      ((z, -t) : V.X (s + 1 + 1) × T.X (s + 1)) = 0 := by
    refine (cone_d_apply u (s + 1) z (-t)).trans (Prod.ext ?_ ?_)
    · show -(V.d (s + 1 + 1) (s + 1 + 1 + 1) z) = 0
      rw [hz, neg_zero]
    · show u.f (s + 1 + 1) z + T.d (s + 1) (s + 1 + 1) (-t) = 0
      rw [map_neg, ht, add_neg_cancel]
  have h' : Ex (HA.cone u) (s + 1) := by
    have e : s + 1 + 1 - 1 = s + 1 := by ring
    rwa [e] at h
  obtain ⟨w, hw'⟩ := ex_get h' s (s + 1 + 1) (by ring) (by ring) _ hw
  obtain ⟨x, y⟩ := (w : V.X (s + 1) × T.X s)
  have h2 : -(V.d (s + 1) (s + 1 + 1) x) = z :=
    congrArg Prod.fst ((cone_d_apply u s x y).symm.trans hw')
  exact ⟨-x, by rw [map_neg, h2]⟩

section Stalk

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι) (K : KSet X)

/-- The relative cone over the faces part of the support over `K` is exact. -/
theorem faces_exK (N : Set ↥(VA.deform A I I))
    (hN : N = VA.boundaryPart A I I ∨ N = ∅) (m' : ℕ)
    (hm' : (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (q : ℤ)
    (BZ : Set ↥(VA.deform A I I))
    (hBZ : BZ = VA.supp A I I K ∩ faces A I I) :
    Ex (HA.cone ((regradeFunctor R (m' : ℤ)).map (pairArrow R N BZ))) q := by
  have hBZc : IsClosed BZ := by
    rw [hBZ]
    exact (isClosed_supp A I I K).inter (isClosed_faces A I I)
  have hsub : ∀ p ∈ BZ, p ∈ faces A I I := fun p hp => by
    rw [hBZ] at hp
    exact hp.2
  rcases BZ.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · have hz : ∀ p : ↥(VA.deform A I I), p ∈ BZᶜ := fun p => by
      rw [h]
      exact Set.not_mem_empty p
    refine ex_cone_of_zero_source _ (regrade_zero_of _ _ (fun n x => ?_)) q
      (ex_of_zero _ (regrade_zero_of _ _ (fun n x => ?_)) q)
    · exact pair_zero_of_univ (Y := ↥N) (Subtype.val ⁻¹' BZᶜ) (fun y => hz y.val) n x
    · exact pair_zero_of_univ (Y := ↥(VA.deform A I I)) BZᶜ hz n x
  · obtain ⟨a, ha, _⟩ := (mem_faces A I I).1 (hsub p hp)
    have hcard : I.card ≠ 0 := (Finset.card_pos.2 ⟨a, ha⟩).ne'
    have : NeZero (m' + I.card) := ⟨by omega⟩
    obtain ⟨c, hbp, htame⟩ := ImplicitAtlas.Impl.Full.VA.DeformationCharts.proved X ι d A I I
      (Finset.Subset.refl I) (m' + I.card) (by push_cast; omega)
    letI := c
    have : LocallyCompactSpace (EuclideanHalfSpace (m' + I.card)) := halfSpace_locallyCompact _
    have : LocallyCompactSpace ↥(VA.deform A I I) :=
      ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m' + I.card)) _
    refine ex_cone_of_disjoint (m' + I.card) BZ N hBZc ?_ ?_ _ q
    · rcases hN with rfl | rfl
      · exact htame
      · refine ⟨empty_subset _, isClosed_empty, fun x => ?_⟩
        obtain ⟨e, he, hx, V, hV, hxV, hVs, _⟩ := htame.2.2 x
        exact ⟨e, he, hx, V, hV, hxV, hVs, ∅, Or.inl rfl,
          fun z _ => ⟨fun h => h.elim, fun h => h.elim⟩⟩
    · intro x hx hu
      obtain ⟨a', ha', h0⟩ := (mem_faces A I I).1 (hsub x hx)
      have hxb : x ∈ HA.boundaryPoints (m' + I.card) ↥(VA.deform A I I) := by
        rw [hbp]
        exact Or.inr (mem_iUnion₂.2 ⟨a', ha', h0⟩)
      rcases hu with hu | ⟨hxN, V, hV, hxV, hVN⟩
      · exact hxb hu
      · rcases hN with rfl | rfl
        · obtain ⟨z, hzV, hz0, hznb⟩ := exists_off_bd A I I x hxN a' h0 V hV hxV
          refine hznb (hVN ⟨hzV, ?_⟩)
          rw [hbp]
          exact Or.inr (mem_iUnion₂.2 ⟨a', ha', hz0⟩)
        · exact hxN

/-- The deformation space is empty in negative virtual dimension. -/
theorem deform_isEmpty (hm0 : d + (GA.dimE A.lab Finset.univ : ℤ) < 0) :
    IsEmpty ↥(VA.deform A I I) := ⟨fun p => by
  obtain ⟨y, hy, _⟩ := VA.deform_posFoot A I I p
  have h1 := (A.regular_dimension _ y hy).1
  have h2 : GA.dimE A.lab (VA.positiveIndex p.val.2.1) ≤ GA.dimE A.lab Finset.univ :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega⟩

/-- The whole deformation space modulo the complement of the faces part is exact. -/
theorem total_exK (BZ : Set ↥(VA.deform A I I)) (hBZ : BZ = VA.supp A I I K ∩ faces A I I)
    (m' : ℕ) (hm' : (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (q : ℤ) :
    Ex ((regradeFunctor R (m' : ℤ)).obj (singularPair R BZᶜ)) q :=
  ex_target_of_cone
    ((regradeFunctor R (m' : ℤ)).map (pairArrow R (∅ : Set ↥(VA.deform A I I)) BZ))
    (regrade_zero_of _ _ (fun k y => pair_zero_of_univ _
      (fun w => (Set.not_mem_empty _ w.property).elim) k y)) q
    (faces_exK (R := R) A I K ∅ (Or.inr rfl) m' hm' q BZ hBZ)

theorem faces_acyclicK (BZ : Set ↥(VA.deform A I I))
    (hBZ : BZ = VA.supp A I I K ∩ faces A I I) (n : ℕ) :
    IsZero ((singularPair R BZᶜ).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (singularPair R BZᶜ).exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  change (singularPair R BZᶜ).d n (n - 1) c = 0 at hc
  show ∃ c', (singularPair R BZᶜ).d (n + 1) n c' = c
  rcases lt_or_le (d + (GA.dimE A.lab Finset.univ : ℤ)) 0 with hm0 | hm0
  · have hW := deform_isEmpty A I hm0
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (pair_zero_of_univ (Y := ↥(VA.deform A I I)) BZᶜ (fun y => isEmptyElim y) n c).symm
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  exact chain_boundary_of_ex (m' : ℤ) _ n (total_exK A R I K BZ hBZ m' hm' _) c hc

/-- The same acyclicity inside the atlas-boundary part. -/
theorem boundary_acyclicK (BZ : Set ↥(VA.deform A I I))
    (hBZ : BZ = VA.supp A I I K ∩ faces A I I) (n : ℕ) :
    IsZero ((singularPair R
      (Subtype.val ⁻¹' BZᶜ : Set ↥(VA.boundaryPart A I I))).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (singularPair R (Subtype.val ⁻¹' BZᶜ : Set ↥(VA.boundaryPart A I I))).exactAt_iff'
      (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  change (singularPair R (Subtype.val ⁻¹' BZᶜ : Set ↥(VA.boundaryPart A I I))).d n (n - 1) c =
    0 at hc
  show ∃ c', (singularPair R (Subtype.val ⁻¹' BZᶜ : Set ↥(VA.boundaryPart A I I))).d
    (n + 1) n c' = c
  rcases lt_or_le (d + (GA.dimE A.lab Finset.univ : ℤ)) 0 with hm0 | hm0
  · have hW := deform_isEmpty A I hm0
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (pair_zero_of_univ (Y := ↥(VA.boundaryPart A I I)) (Subtype.val ⁻¹' BZᶜ)
      (fun y => isEmptyElim y.val) n c).symm
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  exact chain_boundary_of_ex (m' : ℤ) _ n
    (ex_source_of_cone
      ((regradeFunctor R (m' : ℤ)).map (pairArrow R (VA.boundaryPart A I I) BZ)) _
      (total_exK A R I K BZ hBZ m' hm' _)
      (faces_exK (R := R) A I K _ (Or.inl rfl) m' hm' _ BZ hBZ)) c hc

/-- The slice map is a homology isomorphism of pairs. -/
theorem slice_pair_isoK (Z : Set ↥(VA.deform A I I)) (hZ : Z = VA.supp A I I K)
    (h : MapsTo (sliceMap A I) (sliceMap A I ⁻¹' Z)ᶜ Zᶜ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (pairMap R (sliceMap A I ⁻¹' Z)ᶜ Zᶜ (sliceMap A I) h) n) := by
  obtain ⟨P, hP⟩ : ∃ P, P = (Z ∩ faces A I I)ᶜ := ⟨_, rfl⟩
  have hZc : IsClosed Z := hZ ▸ isClosed_supp A I I K
  have hPo : IsOpen P := by
    rw [hP]
    exact (hZc.inter (isClosed_faces A I I)).isOpen_compl
  have hsliceP : ∀ w : ImplicitAtlas.Full.VA.PartialPurity.Slice A I I, w.val ∈ P := fun w => by
    rw [hP]
    exact fun h => slice_not_face A I I w h.2
  have hfaceP : ∀ p : ↥(faces A I I)ᶜ, p.val ∈ P := fun p => by
    rw [hP]
    exact fun h => p.2 h.2
  have hpush : ∀ (p : ↥(faces A I I)ᶜ) (u : unitInterval),
      (pushPoint A I I p u).val ∈ Z ↔ p.val ∈ Z := by
    intro p u
    rw [hZ]
    exact pushPoint_supp A I I _ p u
  let Zp : Set P := Subtype.val ⁻¹' Z
  let Up : Set P := Subtype.val ⁻¹' (faces A I I)ᶜ
  have hZpc : IsClosed Zp := hZc.preimage continuous_subtype_val
  have hUpo : IsOpen Up := (isClosed_faces A I I).isOpen_compl.preimage continuous_subtype_val
  have hZUp : Zp ⊆ Up := fun x hx hf => by
    exact (Set.ext_iff.1 hP x.val).1 x.property ⟨hx, hf⟩
  let sU : C(SliceSpace A I, Up) := ⟨fun m =>
    ⟨⟨(toS A I m).val, hsliceP _⟩, slice_not_face A I I (toS A I m)⟩,
    ((continuous_subtype_val.comp (toS A I).continuous).subtype_mk _).subtype_mk _⟩
  let rU : C(Up, SliceSpace A I) := ⟨fun y => ofS A I (toSlice A I I ⟨y.val.val, y.property⟩),
    (ofS A I).continuous.comp ((continuous_toSlice A I I).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))⟩
  have hHU : Continuous fun z : Up × unitInterval =>
      pushPoint A I I ⟨z.1.val.val, z.1.property⟩ z.2 :=
    (continuous_pushPoint A I I).comp
      ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk
        (fun z => z.1.property)).prod_mk continuous_snd)
  let HU : C(Up × unitInterval, Up) := ⟨fun z =>
    ⟨⟨(pushPoint A I I ⟨z.1.val.val, z.1.property⟩ z.2).val, hfaceP _⟩,
      (pushPoint A I I ⟨z.1.val.val, z.1.property⟩ z.2).property⟩,
    ((continuous_subtype_val.comp hHU).subtype_mk _).subtype_mk _⟩
  have hs1 : MapsTo sU (sliceMap A I ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) := fun _ h => h
  have hbU : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap R (sliceMap A I ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1) n) := by
    refine homotopy_bij (Subtype.val ⁻¹' Zpᶜ : Set Up) (sliceMap A I ⁻¹' Z)ᶜ sU rU hs1
      ?_ ?_ HU ?_ ?_ ?_ n
    · intro y hy h'
      refine hy ((hpush ⟨y.val.val, y.property⟩ 1).1 ?_)
      have e := congrArg Subtype.val (toS_ofS A I (toSlice A I I ⟨y.val.val, y.property⟩))
      change sliceMap A I (ofS A I (toSlice A I I ⟨y.val.val, y.property⟩)) =
        (toSlice A I I ⟨y.val.val, y.property⟩).val at e
      change sliceMap A I (ofS A I (toSlice A I I ⟨y.val.val, y.property⟩)) ∈ Z at h'
      rw [e] at h'
      exact h'
    · intro m
      exact (congrArg (ofS A I) (toSlice_slice A I I (toS A I m))).trans (ofS_toS A I m)
    · intro y
      refine Subtype.ext (Subtype.ext ?_)
      exact congrArg (fun z : ↥(faces A I I)ᶜ => z.val)
        (pushPoint_zero A I I ⟨y.val.val, y.property⟩)
    · intro y
      refine Subtype.ext (Subtype.ext ?_)
      exact (congrArg Subtype.val
        (toS_ofS A I (toSlice A I I ⟨y.val.val, y.property⟩))).symm
    · intro y hy t h'
      exact hy ((hpush ⟨y.val.val, y.property⟩ t).1 h')
  have h1 : MapsTo (incl Up) (Subtype.val ⁻¹' Zpᶜ : Set Up) Zpᶜ := fun _ h => h
  have h3 : MapsTo (incl P) (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ := fun _ h => h
  have h1' : MapsTo (incl Up) (Subtype.val ⁻¹' Zpᶜ : Set Up) (Subtype.val ⁻¹' Zᶜ : Set P) :=
    fun _ h => h
  have i1 : IsIso (HomologicalComplex.homologyMap
      (pairMap R (sliceMap A I ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1) n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbU
  have i2 : IsIso (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' Zpᶜ : Set Up) (Subtype.val ⁻¹' Zᶜ : Set P) (incl Up) h1') n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (closedExcision R Up Zp hUpo hZpc hZUp n h1)
  have i3 : IsIso (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ (incl P) h3) n) := by
    refine isIso_incl Zᶜ P ?_ h3 (fun k => ?_) n
    · rw [hP]
      exact compl_subset_compl.2 inter_subset_left
    · subst hP
      exact faces_acyclicK A R I K _ (by rw [hZ]) k
  have e : pairMap R (sliceMap A I ⁻¹' Z)ᶜ Zᶜ (sliceMap A I) h =
      pairMap R (sliceMap A I ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1 ≫
      pairMap R (Subtype.val ⁻¹' Zpᶜ : Set Up) (Subtype.val ⁻¹' Zᶜ : Set P) (incl Up) h1' ≫
      pairMap R (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ (incl P) h3 := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

/-- The boundary slice map is a homology isomorphism of pairs. -/
theorem boundary_pair_isoK (Z : Set ↥(VA.deform A I I)) (hZ : Z = VA.supp A I I K)
    (h : MapsTo (boundarySliceMap A I)
      (boundarySliceMap A I ⁻¹' (Subtype.val ⁻¹' Z))ᶜ (Subtype.val ⁻¹' Z)ᶜ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (pairMap R (boundarySliceMap A I ⁻¹' (Subtype.val ⁻¹' Z))ᶜ (Subtype.val ⁻¹' Z)ᶜ
        (boundarySliceMap A I) h) n) := by
  obtain ⟨P, hP⟩ : ∃ P, P = (Z ∩ faces A I I)ᶜ := ⟨_, rfl⟩
  have hZc : IsClosed Z := hZ ▸ isClosed_supp A I I K
  have hsliceP : ∀ w : ImplicitAtlas.Full.VA.PartialPurity.Slice A I I, w.val ∈ P := fun w => by
    rw [hP]
    exact fun h => slice_not_face A I I w h.2
  have hfaceP : ∀ p : ↥(faces A I I)ᶜ, p.val ∈ P := fun p => by
    rw [hP]
    exact fun h => p.2 h.2
  have hpush : ∀ (p : ↥(faces A I I)ᶜ) (u : unitInterval),
      (pushPoint A I I p u).val ∈ Z ↔ p.val ∈ Z := by
    intro p u
    rw [hZ]
    exact pushPoint_supp A I I _ p u
  have hNx : ∀ p p' : ↥(VA.deform A I I), p.val.2.2 = p'.val.2.2 →
      p ∈ VA.boundaryPart A I I → p' ∈ VA.boundaryPart A I I := by
    intro p p' h hp
    show p'.val.2.2 ∈ A.charts.bd I
    rw [← h]
    exact hp
  let NP : Set ↥(VA.boundaryPart A I I) := Subtype.val ⁻¹' P
  let NZ : Set ↥(VA.boundaryPart A I I) := Subtype.val ⁻¹' Z
  let Zn : Set NP := Subtype.val ⁻¹' NZ
  let Un : Set NP := (fun x : NP => x.val.val) ⁻¹' (faces A I I)ᶜ
  have hyv : Continuous fun y : Un => y.val.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hZnc : IsClosed Zn :=
    (hZc.preimage continuous_subtype_val).preimage continuous_subtype_val
  have hUno : IsOpen Un := (isClosed_faces A I I).isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have hZUn : Zn ⊆ Un := fun x hx hf => by
    exact (Set.ext_iff.1 hP x.val.val).1 x.property ⟨hx, hf⟩
  let sN : C(BoundarySliceSpace A I, Un) := ⟨fun m =>
    ⟨⟨⟨(toS A I (boundarySliceIncl A I m)).val, m.1.property⟩, hsliceP _⟩,
      slice_not_face A I I (toS A I (boundarySliceIncl A I m))⟩,
    (((continuous_subtype_val.comp ((toS A I).continuous.comp
      (boundarySliceIncl A I).continuous)).subtype_mk _).subtype_mk _).subtype_mk _⟩
  have hrN : ∀ y : Un, (toSlice A I I ⟨y.val.val.val, y.property⟩).val ∈
      VA.boundaryPart A I I := fun y => hNx y.val.val.val _ rfl y.val.val.property
  have hts : Continuous fun y : Un => toSlice A I I ⟨y.val.val.val, y.property⟩ :=
    (continuous_toSlice A I I).comp (hyv.subtype_mk (fun y => y.property))
  have hof : Continuous fun y : Un => ofS A I (toSlice A I I ⟨y.val.val.val, y.property⟩) :=
    (ofS A I).continuous.comp hts
  let rN : C(Un, BoundarySliceSpace A I) := ⟨fun y =>
    (⟨(ofS A I (toSlice A I I ⟨y.val.val.val, y.property⟩)).1, hrN y⟩,
      (ofS A I (toSlice A I I ⟨y.val.val.val, y.property⟩)).2),
    Continuous.prod_mk ((continuous_fst.comp hof).subtype_mk _) (continuous_snd.comp hof)⟩
  have hHN : Continuous fun z : Un × unitInterval =>
      pushPoint A I I ⟨z.1.val.val.val, z.1.property⟩ z.2 :=
    (continuous_pushPoint A I I).comp
      (((hyv.comp continuous_fst).subtype_mk (fun z => z.1.property)).prod_mk continuous_snd)
  have hHNm : ∀ z : Un × unitInterval,
      (pushPoint A I I ⟨z.1.val.val.val, z.1.property⟩ z.2).val ∈ VA.boundaryPart A I I :=
    fun z => hNx z.1.val.val.val _ rfl z.1.val.val.property
  let HN : C(Un × unitInterval, Un) := ⟨fun z =>
    ⟨⟨⟨(pushPoint A I I ⟨z.1.val.val.val, z.1.property⟩ z.2).val, hHNm z⟩, hfaceP _⟩,
      (pushPoint A I I ⟨z.1.val.val.val, z.1.property⟩ z.2).property⟩,
    (((continuous_subtype_val.comp hHN).subtype_mk _).subtype_mk _).subtype_mk _⟩
  have hs : MapsTo sN (boundarySliceMap A I ⁻¹' NZ)ᶜ (Subtype.val ⁻¹' Znᶜ : Set Un) :=
    fun _ h => h
  have hbN : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap R (boundarySliceMap A I ⁻¹' NZ)ᶜ (Subtype.val ⁻¹' Znᶜ : Set Un) sN hs) n) := by
    refine homotopy_bij (Subtype.val ⁻¹' Znᶜ : Set Un) (boundarySliceMap A I ⁻¹' NZ)ᶜ sN rN hs
      ?_ ?_ HN ?_ ?_ ?_ n
    · intro y hy h'
      refine hy ((hpush ⟨y.val.val.val, y.property⟩ 1).1 ?_)
      have e := congrArg Subtype.val (toS_ofS A I (toSlice A I I ⟨y.val.val.val, y.property⟩))
      change sliceMap A I (ofS A I (toSlice A I I ⟨y.val.val.val, y.property⟩)) =
        (toSlice A I I ⟨y.val.val.val, y.property⟩).val at e
      change sliceMap A I (ofS A I (toSlice A I I ⟨y.val.val.val, y.property⟩)) ∈ Z at h'
      rw [e] at h'
      exact h'
    · intro m
      have e : ofS A I (toSlice A I I ⟨(sN m).val.val.val, (sN m).property⟩) =
          boundarySliceIncl A I m :=
        (congrArg (ofS A I) (toSlice_slice A I I (toS A I (boundarySliceIncl A I m)))).trans
          (ofS_toS A I _)
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      exact Prod.ext (Subtype.ext e1) e2
    · intro y
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      exact congrArg (fun z : ↥(faces A I I)ᶜ => z.val)
        (pushPoint_zero A I I ⟨y.val.val.val, y.property⟩)
    · intro y
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      exact (congrArg Subtype.val
        (toS_ofS A I (toSlice A I I ⟨y.val.val.val, y.property⟩))).symm
    · intro y hy t h'
      exact hy ((hpush ⟨y.val.val.val, y.property⟩ t).1 h')
  have h1 : MapsTo (incl Un) (Subtype.val ⁻¹' Znᶜ : Set Un) Znᶜ := fun _ h => h
  have h3 : MapsTo (incl NP) (Subtype.val ⁻¹' NZᶜ : Set NP) NZᶜ := fun _ h => h
  have h1' : MapsTo (incl Un) (Subtype.val ⁻¹' Znᶜ : Set Un) (Subtype.val ⁻¹' NZᶜ : Set NP) :=
    fun _ h => h
  have i1 : IsIso (HomologicalComplex.homologyMap
      (pairMap R (boundarySliceMap A I ⁻¹' NZ)ᶜ (Subtype.val ⁻¹' Znᶜ : Set Un) sN hs) n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbN
  have i2 : IsIso (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' Znᶜ : Set Un) (Subtype.val ⁻¹' NZᶜ : Set NP) (incl Un) h1')
        n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (closedExcision R Un Zn hUno hZnc hZUn n h1)
  have i3 : IsIso (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' NZᶜ : Set NP) NZᶜ (incl NP) h3) n) := by
    refine isIso_incl NZᶜ NP ?_ h3 (fun k => ?_) n
    · intro x hx
      show x.val ∈ P
      rw [hP]
      exact fun h => hx h.1
    · subst hP
      exact boundary_acyclicK A R I K _ (by rw [hZ]) k
  have e : pairMap R (boundarySliceMap A I ⁻¹' NZ)ᶜ NZᶜ (boundarySliceMap A I) h =
      pairMap R (boundarySliceMap A I ⁻¹' NZ)ᶜ (Subtype.val ⁻¹' Znᶜ : Set Un) sN hs ≫
      pairMap R (Subtype.val ⁻¹' Znᶜ : Set Un) (Subtype.val ⁻¹' NZᶜ : Set NP) (incl Un) h1' ≫
      pairMap R (Subtype.val ⁻¹' NZᶜ : Set NP) NZᶜ (incl NP) h3 := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  change IsIso (HomologicalComplex.homologyMap
    (pairMap R (boundarySliceMap A I ⁻¹' NZ)ᶜ NZᶜ (boundarySliceMap A I) h) n)
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

theorem boundarySliceChainAct_mul (g h : GA.Gamma A.lab Finset.univ) :
    boundarySliceChainAct A R I K (g * h) =
      boundarySliceChainAct A R I K h ≫ boundarySliceChainAct A R I K g := by
  unfold boundarySliceChainAct
  rw [HA.pairMap_comp]
  refine RelativePartial.pairCongr fun m => ?_
  have inj : Function.Injective (boundarySliceIncl A I) := fun a b hab =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
  apply inj
  show sliceAct A I (g * h) (boundarySliceIncl A I m) =
    sliceAct A I g (sliceAct A I h (boundarySliceIncl A I m))
  exact sliceAct_mul A I g h _

end Stalk

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R],
      VA.SliceQuasiIsoStatement A R := by
  intro X _ _ _ ι _ _ d A R _ hU _ I K
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  constructor
  · refine quasiIso_fixedMap A.lab Finset.univ _ _ (sliceChainAct A R I K)
      (deformChainAct A R I I K) (sliceRawMap A R I K) (sliceRawMap_equivariant A R I K)
      (sliceChainAct_mul A R I K) (fun g h => deformChainAct_mul A R I I K g h)
      (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
      (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
    exact slice_pair_isoK A R I K _ rfl _ n
  · refine quasiIso_fixedMap A.lab Finset.univ _ _ (boundarySliceChainAct A R I K)
      (boundaryChainAct A R I I K) (boundarySliceRawMap A R I K)
      (boundarySliceRawMap_equivariant A R I K) (boundarySliceChainAct_mul A R I K)
      (fun g h => boundaryChainAct_mul A R I I K g h)
      (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
      (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
    exact boundary_pair_isoK A R I K _ rfl _ n

end ImplicitAtlas.Impl.Full.VA.SliceQuasiIso
