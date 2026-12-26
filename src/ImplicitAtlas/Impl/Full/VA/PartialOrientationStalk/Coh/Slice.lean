import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic

/-!
# The `(I, J)` slice `t_α = 1` (`α ∈ I`) of the deformation space

Generalisation of the diagonal slice: the inclusion of the slice into `X_{I,J,A}` is a homology
isomorphism of pairs over a point, and on invariant twisted chains it is surjective.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

/-- The inclusion of the slice. -/
def slIncl : C(PartialPurity.Slice A I J, ↥(VA.deform A I J)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The action of `Γ_A` on the slice. -/
def actS (g : GA.Gamma A.lab Finset.univ) :
    C(PartialPurity.Slice A I J, PartialPurity.Slice A I J) :=
  ⟨fun w => ⟨VA.deformAct A I J g w.val, fun a ha => w.property a ha⟩,
    ((VA.continuous_deformAct A I J g).comp continuous_subtype_val).subtype_mk _⟩

/-- The points of the slice in the support over `K`. -/
def slSupp (K : KSet X) : Set (PartialPurity.Slice A I J) := slIncl A I J ⁻¹' VA.supp A I J K

def slAct (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    HA.singularPair R (slSupp A I J K)ᶜ ⟶ HA.singularPair R (slSupp A I J K)ᶜ :=
  HA.pairMap R _ _ (actS A I J g)
    (fun m hm h => hm ((VA.deformAct_mem_supp_iff A I J g K m.val).1 h))

def slRaw (K : KSet X) :
    HA.singularPair R (slSupp A I J K)ᶜ ⟶ HA.singularPair R (VA.supp A I J K)ᶜ :=
  HA.pairMap R _ _ (slIncl A I J) (fun _ hm h => hm h)

theorem slRaw_equivariant (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    slAct A R I J K g ≫ slRaw A R I J K = slRaw A R I J K ≫ VA.deformChainAct A R I J K g := by
  unfold slAct slRaw VA.deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem slAct_mul (K : KSet X) (g h : GA.Gamma A.lab Finset.univ) :
    slAct A R I J K (g * h) = slAct A R I J K h ≫ slAct A R I J K g := by
  unfold slAct
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => Subtype.ext (VA.deformAct_mul A I J g h m.val)

def slChains (K : KSet X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R A.lab Finset.univ (HA.singularPair R (slSupp A I J K)ᶜ) (slAct A R I J K)

def slMap (K : KSet X) : slChains A R I J K ⟶ VA.twistedChains A R I J K :=
  fixedMap R A.lab Finset.univ _ (slAct A R I J K) _ (VA.deformChainAct A R I J K)
    (slRaw A R I J K) (slRaw_equivariant A R I J K)

variable (x0 : X)

theorem faces_acyclic_J (hIJ : I ⊆ J) (BZ : Set ↥(VA.deform A I J))
    (hBZ : BZ = VA.supp A I J ⟨{x0}, isCompact_singleton⟩ ∩ faces A I J) (n : ℕ) :
    IsZero ((singularPair R BZᶜ).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (singularPair R BZᶜ).exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
    ShortComplex.moduleCat_exact_iff]
  intro c hc
  change (singularPair R BZᶜ).d n (n - 1) c = 0 at hc
  show ∃ c', (singularPair R BZᶜ).d (n + 1) n c' = c
  rcases lt_or_le (d + (GA.dimE A.lab Finset.univ : ℤ)) 0 with hm0 | hm0
  · have hW : IsEmpty ↥(VA.deform A I J) := ⟨fun p => by
      obtain ⟨y, hy, _⟩ := VA.deform_posFoot A I J p
      have h1 := (A.regular_dimension _ y hy).1
      have h2 : GA.dimE A.lab (VA.positiveIndex p.val.2.1) ≤ GA.dimE A.lab Finset.univ :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega⟩
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (pair_zero_of_univ (Y := ↥(VA.deform A I J)) BZᶜ (fun y => isEmptyElim y) n c).symm
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  refine chain_boundary_of_ex (m' : ℤ) _ n ?_ c hc
  refine ex_target_of_cone
    ((regradeFunctor R (m' : ℤ)).map (pairArrow R (∅ : Set ↥(VA.deform A I J)) BZ))
    (regrade_zero_of _ _ (fun k y => ?_)) _
    (faces_ex (R := R) A I J hIJ x0 ∅ (Or.inr rfl) m' hm' _ BZ hBZ)
  exact pair_zero_of_univ _ (fun w => (Set.not_mem_empty _ w.property).elim) k y

/-- The inclusion of the slice is a homology isomorphism of pairs. -/
theorem sl_pair_iso (hIJ : I ⊆ J) (Z : Set ↥(VA.deform A I J))
    (hZ : Z = VA.supp A I J ⟨{x0}, isCompact_singleton⟩)
    (h : MapsTo (slIncl A I J) (slIncl A I J ⁻¹' Z)ᶜ Zᶜ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (pairMap R (slIncl A I J ⁻¹' Z)ᶜ Zᶜ (slIncl A I J) h) n) := by
  obtain ⟨P, hP⟩ : ∃ P, P = (Z ∩ faces A I J)ᶜ := ⟨_, rfl⟩
  have hZc : IsClosed Z := hZ ▸ isClosed_supp_point A I J x0
  have hPo : IsOpen P := by
    rw [hP]
    exact (hZc.inter (isClosed_faces A I J)).isOpen_compl
  have hsliceP : ∀ w : PartialPurity.Slice A I J, w.val ∈ P := fun w => by
    rw [hP]
    exact fun h => slice_not_face A I J w h.2
  have hfaceP : ∀ p : ↥(faces A I J)ᶜ, p.val ∈ P := fun p => by
    rw [hP]
    exact fun h => p.2 h.2
  have hpush : ∀ (p : ↥(faces A I J)ᶜ) (u : unitInterval),
      (pushPoint A I J p u).val ∈ Z ↔ p.val ∈ Z := by
    intro p u
    rw [hZ]
    exact pushPoint_supp A I J _ p u
  let Zp : Set P := Subtype.val ⁻¹' Z
  let Up : Set P := Subtype.val ⁻¹' (faces A I J)ᶜ
  have hZpc : IsClosed Zp := hZc.preimage continuous_subtype_val
  have hUpo : IsOpen Up := (isClosed_faces A I J).isOpen_compl.preimage continuous_subtype_val
  have hZUp : Zp ⊆ Up := fun x hx hf => by
    exact (Set.ext_iff.1 hP x.val).1 x.property ⟨hx, hf⟩
  let sU : C(PartialPurity.Slice A I J, Up) := ⟨fun m =>
    ⟨⟨m.val, hsliceP _⟩, slice_not_face A I J m⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let rU : C(Up, PartialPurity.Slice A I J) :=
    ⟨fun y => toSlice A I J ⟨y.val.val, y.property⟩,
      (continuous_toSlice A I J).comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hHU : Continuous fun z : Up × unitInterval =>
      pushPoint A I J ⟨z.1.val.val, z.1.property⟩ z.2 :=
    (continuous_pushPoint A I J).comp
      ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk
        (fun z => z.1.property)).prod_mk continuous_snd)
  let HU : C(Up × unitInterval, Up) := ⟨fun z =>
    ⟨⟨(pushPoint A I J ⟨z.1.val.val, z.1.property⟩ z.2).val, hfaceP _⟩,
      (pushPoint A I J ⟨z.1.val.val, z.1.property⟩ z.2).property⟩,
    ((continuous_subtype_val.comp hHU).subtype_mk _).subtype_mk _⟩
  have hs1 : MapsTo sU (slIncl A I J ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) := fun _ h => h
  have hbU : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap R (slIncl A I J ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1) n) := by
    refine homotopy_bij (Subtype.val ⁻¹' Zpᶜ : Set Up) (slIncl A I J ⁻¹' Z)ᶜ sU rU hs1
      ?_ ?_ HU ?_ ?_ ?_ n
    · intro y hy h'
      exact hy ((hpush ⟨y.val.val, y.property⟩ 1).1 h')
    · intro m
      exact toSlice_slice A I J m
    · intro y
      refine Subtype.ext (Subtype.ext ?_)
      exact congrArg (fun z : ↥(faces A I J)ᶜ => z.val)
        (pushPoint_zero A I J ⟨y.val.val, y.property⟩)
    · intro y
      refine Subtype.ext (Subtype.ext ?_)
      rfl
    · intro y hy t h'
      exact hy ((hpush ⟨y.val.val, y.property⟩ t).1 h')
  have h1 : MapsTo (incl Up) (Subtype.val ⁻¹' Zpᶜ : Set Up) Zpᶜ := fun _ h => h
  have h3 : MapsTo (incl P) (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ := fun _ h => h
  have h1' : MapsTo (incl Up) (Subtype.val ⁻¹' Zpᶜ : Set Up) (Subtype.val ⁻¹' Zᶜ : Set P) :=
    fun _ h => h
  have i1 : IsIso (HomologicalComplex.homologyMap
      (pairMap R (slIncl A I J ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1) n) :=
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
      exact faces_acyclic_J A R I J x0 hIJ _ (by rw [hZ]) k
  have e : pairMap R (slIncl A I J ⁻¹' Z)ᶜ Zᶜ (slIncl A I J) h =
      pairMap R (slIncl A I J ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1 ≫
      pairMap R (Subtype.val ⁻¹' Zpᶜ : Set Up) (Subtype.val ⁻¹' Zᶜ : Set P) (incl Up) h1' ≫
      pairMap R (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ (incl P) h3 := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

/-- The slice surjects onto the invariant twisted homology. -/
theorem slMap_quasiIso (hIJ : I ⊆ J) (hU : GA.UnitsAt A.lab R) :
    QuasiIso (slMap A R I J ⟨{x0}, isCompact_singleton⟩) := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  refine quasiIso_fixedMap A.lab Finset.univ _ _ (slAct A R I J _)
    (VA.deformChainAct A R I J _) (slRaw A R I J _) (slRaw_equivariant A R I J _)
    (slAct_mul A R I J _) (fun g h => VA.deformChainAct_mul A R I J _ g h)
    (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
    (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
  exact sl_pair_iso A R I J x0 hIJ _ rfl _ n

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
