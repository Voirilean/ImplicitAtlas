import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Stalk
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Retract
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.VA.RelativePartial.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.Basic

/-!
# The slice chain map is a quasi-isomorphism at a point

Pardon (4.3.2)/(4.3.14): the diagonal slice `X_I^reg × E_{A∖I} → X_{I,I,A}` induces a
quasi-isomorphism of the invariant twisted chains with support over a point.

The raw map of relative chains is factored as a homotopy equivalence onto the complement of
the faces, a closed excision, and the inclusion of an open part whose relative complex is
acyclic.  Invariants under the finite group preserve quasi-isomorphisms because they are a
retract (the group order is invertible).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Invariants of a quasi-isomorphism -/

theorem quasiIso_fixedMap {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (L : GA.Labels.{0,0} ι) (I : Finset ι) (C D : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L I → (C ⟶ C)) (σ : GA.Gamma L I → (D ⟶ D)) (f : C ⟶ D)
    (hf : ∀ g, ρ g ≫ f = f ≫ σ g)
    (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g) (hn : ∀ g h, σ (g * h) = σ h ≫ σ g)
    (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hu : IsUnit (Fintype.card (GA.Gamma L I) : R))
    (hq : ∀ n, IsIso (HomologicalComplex.homologyMap f n)) :
    QuasiIso (fixedMap R L I C ρ D σ f hf) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := hq n
  have e1 : fixedMap R L I C ρ D σ f hf ≫ fixedIncl R L I D σ θ =
      fixedIncl R L I C ρ θ ≫ f := fixedIncl_naturality R L I C ρ D σ f θ hf
  have e2 : fixedAvg R L I C ρ θ hm hu ≫ fixedMap R L I C ρ D σ f hf =
      f ≫ fixedAvg R L I D σ θ hn hu := fixedAvg_naturality R L I C ρ D σ f θ hm hu hf hn
  have e3 := fixedIncl_avg R L I C ρ θ hm hu
  have e4 := fixedIncl_avg R L I D σ θ hn hu
  refine ⟨HomologicalComplex.homologyMap (fixedIncl R L I D σ θ) n ≫
    inv (HomologicalComplex.homologyMap f n) ≫
    HomologicalComplex.homologyMap (fixedAvg R L I C ρ θ hm hu) n, ?_, ?_⟩
  · rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, e1,
      HomologicalComplex.homologyMap_comp, Category.assoc, IsIso.hom_inv_id_assoc,
      ← HomologicalComplex.homologyMap_comp, e3, HomologicalComplex.homologyMap_id]
  · rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp, e2,
      HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id_assoc,
      ← HomologicalComplex.homologyMap_comp, e4, HomologicalComplex.homologyMap_id]

/-! ## Chain level facts -/

section Chains

variable {R : Type} [CommRing R]

/-- If the source of a cone vanishes, exactness of the cone gives exactness of the target. -/
theorem ex_target_of_cone {V T : CochainComplex (ModuleCat.{0} R) ℤ} (u : V ⟶ T)
    (hV : ∀ i (x : V.X i), x = 0) (q : ℤ) (h : Ex (HA.cone u) q) : Ex T q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  refine Ex_of_succ _ r fun z hz => ?_
  have hz' : (HA.cone u).d (r + 1) (r + 1 + 1)
      ((0, z) : V.X (r + 1 + 1) × T.X (r + 1)) = 0 := by
    refine (cone_d_apply u (r + 1) 0 z).trans (Prod.ext ?_ ?_)
    · show -(V.d (r + 1 + 1) (r + 1 + 1 + 1) 0) = 0
      rw [map_zero, neg_zero]
    · show u.f (r + 1 + 1) 0 + T.d (r + 1) (r + 1 + 1) z = 0
      rw [map_zero, hz, add_zero]
  obtain ⟨w, hw⟩ := ex_get h r (r + 1 + 1) rfl rfl _ hz'
  obtain ⟨x, y⟩ := (w : V.X (r + 1) × T.X r)
  have h2 : u.f (r + 1) x + T.d r (r + 1) y = z :=
    congrArg Prod.snd ((cone_d_apply u r x y).symm.trans hw)
  rw [hV _ x, map_zero, zero_add] at h2
  exact ⟨y, h2⟩

/-- Exactness of the regraded complex says that cycles of the chain complex bound. -/
theorem chain_boundary_of_ex (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (h : Ex ((regradeFunctor R m).obj K) (m - n)) (c : K.X n) (hc : K.d n (n - 1) c = 0) :
    ∃ c' : K.X (n + 1), K.d (n + 1) n c' = c := by
  have hq : m - (n : ℤ) = m - n := rfl
  obtain ⟨z, hz⟩ : ∃ z, (rIso m K n (m - n) hq).hom z = c :=
    ⟨(rIso m K n (m - n) hq).inv c, iso_hom_inv _ _⟩
  have hd : ((regradeFunctor R m).obj K).d (m - n) (m - n + 1) z = 0 := by
    cases n with
    | zero =>
      have : Subsingleton (((regradeFunctor R m).obj K).X (m - ((0 : ℕ) : ℤ) + 1)) :=
        regrade_subsingleton m K _ (fun ⟨k, hk⟩ => by push_cast at hk; omega)
      exact Subsingleton.elim _ _
    | succ l =>
      have hj : m - (l : ℤ) = m - ((l + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      apply rIso_hom_injective m l _ hj
      rw [rIso_d m K l _ _ hq hj, hz, map_zero]
      exact hc
  obtain ⟨y, hy⟩ := ex_get h (m - ((n + 1 : ℕ) : ℤ)) (m - n + 1) (by push_cast; ring) rfl z hd
  have hk : m - ((n + 1 : ℕ) : ℤ) = m - ((n + 1 : ℕ) : ℤ) := rfl
  refine ⟨(rIso m K (n + 1) _ hk).hom y, ?_⟩
  rw [← rIso_d m K n _ _ hk hq y, hy, hz]

/-- The inclusion of pairs `(A', A) → (Y, A)` is a homology isomorphism when `(Y, A')` is
acyclic. -/
theorem isIso_incl {Y : Type} [TopologicalSpace Y] (A A' : Set Y) (hAA : A ⊆ A')
    (hf : MapsTo (incl A') (Subtype.val ⁻¹' A : Set A') A)
    (h0 : ∀ n, IsZero ((singularPair R A').homology n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' A : Set A') A (incl A') hf) n) := by
  have hg : MapsTo (ContinuousMap.id Y) A A' := fun _ h => hAA h
  have w : pairMap R (Subtype.val ⁻¹' A : Set A') A (incl A') hf ≫
      pairMap R A A' (ContinuousMap.id Y) hg = 0 := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact triple_zero R A A' hf hg k x
  have hS : (ShortComplex.mk _ _ w).ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun k => ?_)
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      exact fun x hx => triple_exact R A A' hAA hf hg k x hx
    · exact (ModuleCat.mono_iff_injective _).2 (triple_injective R A A' hf k)
    · exact (ModuleCat.epi_iff_surjective _).2 (triple_surjective R A A' hg k)
  have m1 : Mono (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' A : Set A') A (incl A') hf) n) :=
    (hS.homology_exact₁ (n + 1) n rfl).mono_g ((h0 (n + 1)).eq_of_src _ _)
  have m2 : Epi (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' A : Set A') A (incl A') hf) n) :=
    (hS.homology_exact₂ n).epi_f ((h0 n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Chains

/-! ## The slice -/

section Stalk

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

/-- The slice as a subspace of the deformation space. -/
def toS : C(SliceSpace A I, ImplicitAtlas.Full.VA.PartialPurity.Slice A I I) :=
  ⟨fun m => ⟨sliceMap A I m, fun _ ha => if_pos ha⟩,
    (sliceMap A I).continuous.subtype_mk _⟩

/-- The inverse of `toS`. -/
def ofS : C(ImplicitAtlas.Full.VA.PartialPurity.Slice A I I, SliceSpace A I) :=
  ⟨fun w => (⟨w.val.val.2.2, ((VA.mem_deform A I I).1 w.val.property).2.1⟩,
      fun a => w.val.val.1 ⟨a.val, Finset.mem_univ _⟩),
    Continuous.prod_mk (Continuous.subtype_mk (continuous_slicePoint A I I) _)
      (continuous_pi fun _ => (continuous_apply _).comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)))⟩

theorem ofS_toS (m : SliceSpace A I) : ofS A I (toS A I m) = m := by
  obtain ⟨y, v⟩ := m
  refine Prod.ext (Subtype.ext rfl) (funext fun a => ?_)
  show ImplicitAtlas.Full.VA.sliceVec A I y v ⟨a.val, Finset.mem_univ _⟩ = v a
  unfold ImplicitAtlas.Full.VA.sliceVec
  rw [dif_neg (Finset.mem_sdiff.1 a.property).2]

theorem toS_ofS (w : ImplicitAtlas.Full.VA.PartialPurity.Slice A I I) :
    toS A I (ofS A I w) = w := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · funext a
    show ImplicitAtlas.Full.VA.sliceVec A I (ofS A I w).1 (ofS A I w).2 a = w.val.val.1 a
    unfold ImplicitAtlas.Full.VA.sliceVec
    split_ifs with h
    · exact slice_coord A I I w ⟨a.val, h⟩ h
    · rfl
  · exact (slice_time A I I w).symm

theorem sliceAct_mul (g h : GA.Gamma A.lab Finset.univ) (m : SliceSpace A I) :
    sliceAct A I (g * h) m = sliceAct A I g (sliceAct A I h m) := by
  have inj : Function.Injective (sliceMap A I) := fun a b hab => by
    have e : toS A I a = toS A I b := Subtype.ext hab
    rw [← ofS_toS A I a, e, ofS_toS]
  apply inj
  rw [sliceMap_equivariant, sliceMap_equivariant, sliceMap_equivariant]
  exact deformAct_mul A I I g h _

theorem sliceChainAct_mul (K : KSet X) (g h : GA.Gamma A.lab Finset.univ) :
    sliceChainAct A R I K (g * h) = sliceChainAct A R I K h ≫ sliceChainAct A R I K g := by
  unfold sliceChainAct
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => sliceAct_mul A I g h m

variable (x0 : X)

/-- The relative complex of the deformation space modulo the complement of the part of the
support lying on the faces is acyclic. -/
theorem faces_acyclic (BZ : Set ↥(VA.deform A I I))
    (hBZ : BZ = VA.supp A I I ⟨{x0}, isCompact_singleton⟩ ∩ faces A I I) (n : ℕ) :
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
    (faces_ex (R := R) A I I (Finset.Subset.refl I) x0 ∅ (Or.inr rfl) m' hm' _ BZ hBZ)
  exact pair_zero_of_univ _ (fun w => (Set.not_mem_empty _ w.property).elim) k y

/-- The slice map is a homology isomorphism of pairs. -/
theorem slice_pair_iso (Z : Set ↥(VA.deform A I I))
    (hZ : Z = VA.supp A I I ⟨{x0}, isCompact_singleton⟩)
    (h : MapsTo (sliceMap A I) (sliceMap A I ⁻¹' Z)ᶜ Zᶜ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (pairMap R (sliceMap A I ⁻¹' Z)ᶜ Zᶜ (sliceMap A I) h) n) := by
  obtain ⟨P, hP⟩ : ∃ P, P = (Z ∩ faces A I I)ᶜ := ⟨_, rfl⟩
  have hZc : IsClosed Z := hZ ▸ isClosed_supp_point A I I x0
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
      exact faces_acyclic A R I x0 _ (by rw [hZ]) k
  have e : pairMap R (sliceMap A I ⁻¹' Z)ᶜ Zᶜ (sliceMap A I) h =
      pairMap R (sliceMap A I ⁻¹' Z)ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) sU hs1 ≫
      pairMap R (Subtype.val ⁻¹' Zpᶜ : Set Up) (Subtype.val ⁻¹' Zᶜ : Set P) (incl Up) h1' ≫
      pairMap R (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ (incl P) h3 := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  rw [e, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  infer_instance

end Stalk

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R],
      GA.UnitsAt A.lab R → GA.LocallyOrientable A →
      ∀ (I : Finset ι) (x : X),
        QuasiIso (ImplicitAtlas.Full.VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) := by
  intro X _ _ _ ι _ _ d A R _ hU _ I x
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  refine quasiIso_fixedMap A.lab Finset.univ _ _ (sliceChainAct A R I _)
    (deformChainAct A R I I _) (sliceRawMap A R I _) (sliceRawMap_equivariant A R I _)
    (sliceChainAct_mul A R I _) (fun g h => deformChainAct_mul A R I I _ g h)
    (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
    (ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU) (fun n => ?_)
  exact slice_pair_iso A R I x _ rfl _ n

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice
