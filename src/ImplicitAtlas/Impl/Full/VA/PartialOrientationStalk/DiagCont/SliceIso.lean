import Mathlib
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic

/-!
The slice chain map is a quasi-isomorphism over every compactum, not only over points
(Pardon, Lemma 4.3.2: the argument only uses that the support is closed and stable under the
radial homotopy).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

section Faces
variable {R : Type} [CommRing R]
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

theorem faces_ex_K (hIJ : I ⊆ J) (K : KSet X) (N : Set ↥(VA.deform A I J))
    (hN : N = VA.boundaryPart A I J ∨ N = ∅) (m' : ℕ)
    (hm' : (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (q : ℤ)
    (BZ : Set ↥(VA.deform A I J))
    (hBZ : BZ = VA.supp A I J K ∩ faces A I J) :
    Ex (HA.cone ((regradeFunctor R (m' : ℤ)).map (pairArrow R N BZ))) q := by
  have hBZc : IsClosed BZ := by
    rw [hBZ]
    exact (isClosed_supp A I J K).inter (isClosed_faces A I J)
  have hsub : ∀ p ∈ BZ, p ∈ faces A I J := fun p hp => by
    rw [hBZ] at hp
    exact hp.2
  rcases BZ.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · have hz : ∀ p : ↥(VA.deform A I J), p ∈ BZᶜ := fun p => by
      rw [h]
      exact Set.not_mem_empty p
    refine ex_cone_of_zero_source _ (regrade_zero_of _ _ (fun n x => ?_)) q
      (ex_of_zero _ (regrade_zero_of _ _ (fun n x => ?_)) q)
    · exact pair_zero_of_univ (Y := ↥N) (Subtype.val ⁻¹' BZᶜ) (fun y => hz y.val) n x
    · exact pair_zero_of_univ (Y := ↥(VA.deform A I J)) BZᶜ hz n x
  · obtain ⟨a, ha, _⟩ := (mem_faces A I J).1 (hsub p hp)
    have hcard : I.card ≠ 0 := (Finset.card_pos.2 ⟨a, ha⟩).ne'
    have : NeZero (m' + I.card) := ⟨by omega⟩
    obtain ⟨c, hbp, htame⟩ := ImplicitAtlas.Impl.Full.VA.DeformationCharts.proved X ι d A I J hIJ
      (m' + I.card) (by push_cast; omega)
    letI := c
    have : LocallyCompactSpace (EuclideanHalfSpace (m' + I.card)) := halfSpace_locallyCompact _
    have : LocallyCompactSpace ↥(VA.deform A I J) :=
      ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m' + I.card)) _
    refine ex_cone_of_disjoint (m' + I.card) BZ N hBZc ?_ ?_ _ q
    · rcases hN with rfl | rfl
      · exact htame
      · refine ⟨empty_subset _, isClosed_empty, fun x => ?_⟩
        obtain ⟨e, he, hx, V, hV, hxV, hVs, _⟩ := htame.2.2 x
        exact ⟨e, he, hx, V, hV, hxV, hVs, ∅, Or.inl rfl,
          fun z _ => ⟨fun h => h.elim, fun h => h.elim⟩⟩
    · intro x hx hu
      obtain ⟨a', ha', h0⟩ := (mem_faces A I J).1 (hsub x hx)
      have hxb : x ∈ HA.boundaryPoints (m' + I.card) ↥(VA.deform A I J) := by
        rw [hbp]
        exact Or.inr (mem_iUnion₂.2 ⟨a', ha', h0⟩)
      rcases hu with hu | ⟨hxN, V, hV, hxV, hVN⟩
      · exact hxb hu
      · rcases hN with rfl | rfl
        · obtain ⟨z, hzV, hz0, hznb⟩ := exists_off_bd A I J x hxN a' h0 V hV hxV
          refine hznb (hVN ⟨hzV, ?_⟩)
          rw [hbp]
          exact Or.inr (mem_iUnion₂.2 ⟨a', ha', hz0⟩)
        · exact hxN

end Faces

section Stalk

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

/-- The relative complex of the deformation space modulo the complement of the part of the
support lying on the faces is acyclic. -/
theorem faces_acyclic_K (K : KSet X) (BZ : Set ↥(VA.deform A I I))
    (hBZ : BZ = VA.supp A I I K ∩ faces A I I) (n : ℕ) :
    IsZero ((singularPair R BZᶜ).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (singularPair R BZᶜ).exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  change (singularPair R BZᶜ).d n (n - 1) c = 0 at hc
  show ∃ c', (singularPair R BZᶜ).d (n + 1) n c' = c
  rcases lt_or_le (d + (GA.dimE A.lab Finset.univ : ℤ)) 0 with hm0 | hm0
  · have hW : IsEmpty ↥(VA.deform A I I) := ⟨fun p => by
      obtain ⟨y, hy, _⟩ := VA.deform_posFoot A I I p
      have h1 := (A.regular_dimension _ y hy).1
      have h2 : GA.dimE A.lab (VA.positiveIndex p.val.2.1) ≤ GA.dimE A.lab Finset.univ :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega⟩
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (pair_zero_of_univ (Y := ↥(VA.deform A I I)) BZᶜ (fun y => isEmptyElim y) n c).symm
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  refine chain_boundary_of_ex (m' : ℤ) _ n ?_ c hc
  refine ex_target_of_cone
    ((regradeFunctor R (m' : ℤ)).map (pairArrow R (∅ : Set ↥(VA.deform A I I)) BZ))
    (regrade_zero_of _ _ (fun k y => ?_)) _
    (faces_ex_K (R := R) A I I (Finset.Subset.refl I) K ∅ (Or.inr rfl) m' hm' _ BZ hBZ)
  exact pair_zero_of_univ _ (fun w => (Set.not_mem_empty _ w.property).elim) k y

/-- The slice map is a homology isomorphism of pairs. -/
theorem slice_pair_iso_K (K : KSet X) (Z : Set ↥(VA.deform A I I))
    (hZ : Z = VA.supp A I I K)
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
      exact faces_acyclic_K A R I K _ (by rw [hZ]) k
  have e : pairMap R (sliceMap A I ⁻¹' Z)ᶜ Zᶜ (sliceMap A I) h =
      pairMap R (sliceMap A I ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1 ≫
      pairMap R (Subtype.val ⁻¹' Zpᶜ : Set Up) (Subtype.val ⁻¹' Zᶜ : Set P) (incl Up) h1' ≫
      pairMap R (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ (incl P) h3 := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

end Stalk

theorem slice_quasiIso_K {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (I : Finset ι) (hU : GA.UnitsAt A.lab R) (K : KSet X) :
    QuasiIso (ImplicitAtlas.Full.VA.sliceChainMap A R I K) := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  refine quasiIso_fixedMap A.lab Finset.univ _ _ (sliceChainAct A R I _)
    (deformChainAct A R I I _) (sliceRawMap A R I _) (sliceRawMap_equivariant A R I _)
    (sliceChainAct_mul A R I _) (fun g h => deformChainAct_mul A R I I _ g h)
    (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
    (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
  exact slice_pair_iso_K A R I K _ rfl _ n

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont
