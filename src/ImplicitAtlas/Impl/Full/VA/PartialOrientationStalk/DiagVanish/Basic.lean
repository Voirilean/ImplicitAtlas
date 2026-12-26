import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Relief
import ImplicitAtlas.Impl.Full.HA.StalkKernel

/-!
# Vanishing of the diagonal stalks off the footprint and on the atlas boundary

Pardon Lemmas 4.3.1–4.3.2 (`I = J`), degenerate points: for `x ∉ V_I` or `x ∈ ∂X` both the
degree zero cohomology of `partialRel I I` at `{x}` and the stalk at `x` of the sheaf of
orientation sections vanishing there are zero.

The cohomology is computed on the slice `X_I^reg × E_{A∖I}`.  Off `V_I` the support of the
point is empty; on `∂X` it consists of boundary points of a manifold with boundary, where all
local homology vanishes.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Opposite
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## The stalk of the vanishing sections -/

theorem stalk_subsingleton {X R : Type} [TopologicalSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) (x : X) (hx : x ∈ B) :
    Subsingleton (HA.openStalk (VA.vanishingOpen O B) x) := by
  have h0 : ∀ j : (HA.OpenAround ({x} : Set X))ᵒᵖ,
      colimit.ι (HA.openAroundDiagram (VA.vanishingOpen O B) {x}) j = 0 := by
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hU : x ∈ j.unop.1 := Set.singleton_subset_iff.mp j.unop.2
    have hz : HA.openGerm O.openModule j.unop.1 x hU a.val = 0 := a.property x hU hx
    obtain ⟨W, hxW, hW, hr⟩ :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule j.unop.1 x hU a.val).1 hz
    have : HA.openGerm (VA.vanishingOpen O B) j.unop.1 x hU a = 0 :=
      (HA.Impl.StalkKernel.openGerm_eq_zero_iff (VA.vanishingOpen O B) j.unop.1 x hU a).2
        ⟨W, hxW, hW, Subtype.ext hr⟩
    exact this
  have e : 𝟙 (colimit (HA.openAroundDiagram (VA.vanishingOpen O B) {x})) = 0 :=
    colimit.hom_ext fun j => by rw [Category.comp_id, comp_zero]; exact h0 j
  have z : ∀ a : ↑(colimit (HA.openAroundDiagram (VA.vanishingOpen O B) {x})), a = 0 :=
    fun a => ConcreteCategory.congr_hom e a
  exact ⟨fun a b => (z a).trans (z b).symm⟩

/-! ## Cycles bound when homology vanishes -/

theorem chain_bound {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (h : IsZero (K.homology n)) (c : K.X n) (hc : K.d n (n - 1) c = 0) :
    ∃ c' : K.X (n + 1), K.d (n + 1) n c' = c := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    K.exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
    ShortComplex.moduleCat_exact_iff] at h
  exact h c hc

theorem isZero_of_chains {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (h : ∀ c : K.X n, c = 0) : IsZero (K.homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    K.exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
    ShortComplex.moduleCat_exact_iff]
  intro c _
  refine ⟨0, ?_⟩
  show K.d (n + 1) n 0 = c
  rw [h c]
  exact map_zero (K.d (n + 1) n).hom

/-! ## The slice -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

/-- The relative chains of the slice with support over a point off the footprint or on the
atlas boundary are acyclic. -/
theorem slice_zero (x : X) (hx : x ∈ VA.outsideFoot A I I ∪ A.boundary) (n : ℕ) :
    IsZero ((HA.singularPair R
      (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩)ᶜ).homology n) := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩ := ⟨_, rfl⟩
  rw [← hSdef]
  by_cases hS : ∀ m : VA.SliceSpace A I, m ∉ S
  · exact isZero_of_chains _ n fun c => pair_zero_of_univ _ (fun m => hS m) n c
  push_neg at hS
  obtain ⟨m0, hm0⟩ := hS
  have hfoot : GA.Foot A.transitions ∅ I m0.1.val (A.base x) := by
    rw [hSdef] at hm0
    have hm1 : VA.sliceMap A I m0 ∈ VA.supp A I I ⟨{x}, isCompact_singleton⟩ := hm0
    obtain ⟨_, x', hx', hf⟩ := hm1
    rw [show x' = x from hx'] at hf
    exact hf
  have hxb : x ∈ A.boundary := by
    rcases hx with h | h
    · have hV : x ∈ A.regularImage I := ⟨m0.1.val, m0.1.property, hfoot⟩
      exact absurd (show x ∈ A.regularImage I ∩ A.regularImage I from ⟨hV, hV⟩) h
    · exact h
  have hbd : m0.1.val ∈ A.charts.bd I :=
    (A.compatible.2.2.2.2.2.2 ∅ I _ _ hfoot).2 hxb
  have h1 := (A.regular_dimension I m0.1.val m0.1.property).2 hbd
  have h2 : GA.dimE A.lab I ≤ GA.dimE A.lab Finset.univ :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have : NeZero m' := ⟨by omega⟩
  obtain ⟨c, htame, hempty⟩ := exists_slice_manifold A I I (Finset.Subset.refl I) m' hm'
  letI := c
  have : LocallyCompactSpace (EuclideanHalfSpace m') := halfSpace_locallyCompact m'
  have : LocallyCompactSpace (ImplicitAtlas.Full.VA.PartialPurity.Slice A I I) :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace m')
      (ImplicitAtlas.Full.VA.PartialPurity.Slice A I I)
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set (ImplicitAtlas.Full.VA.PartialPurity.Slice A I I),
      Z = Subtype.val ⁻¹' VA.supp A I I ⟨{x}, isCompact_singleton⟩ := ⟨_, rfl⟩
  have hZc : IsClosed Z := hZdef ▸ (isClosed_supp_point A I I x).preimage continuous_subtype_val
  have hdis : ∀ z ∈ Z, z ∉ HA.interiorUnion m'
      (ImplicitAtlas.Full.VA.PartialPurity.Slice A I I) ∅ := by
    intro z hz hi
    rw [hZdef] at hz
    have hz1 : z.val ∈ VA.supp A I I ⟨{x}, isCompact_singleton⟩ := hz
    obtain ⟨_, x', hx', hf⟩ := hz1
    rw [show x' = x from hx'] at hf
    have hzb : z ∈ sliceBd A I I := by
      show slicePoint A I I z ∈ A.charts.bd I
      exact (A.compatible.2.2.2.2.2.2 ∅ I _ _ hf).2 hxb
    rcases hi with hi | ⟨hi, _⟩
    · exact htame.1 hzb hi
    · exact hi
  have hZ0 : IsZero ((HA.singularPair R Zᶜ).homology n) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      (HA.singularPair R Zᶜ).exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp),
      ShortComplex.moduleCat_exact_iff]
    intro c0 hc0
    change (HA.singularPair R Zᶜ).d n (n - 1) c0 = 0 at hc0
    show ∃ c', (HA.singularPair R Zᶜ).d (n + 1) n c' = c0
    refine Slice.chain_boundary_of_ex (m' : ℤ) _ n ?_ c0 hc0
    refine Slice.ex_target_of_cone
      ((regradeFunctor R (m' : ℤ)).map
        (pairArrow R (∅ : Set (ImplicitAtlas.Full.VA.PartialPurity.Slice A I I)) Z))
      (regrade_zero_of _ _ (fun k y => ?_)) _
      (ex_cone_of_disjoint (R := R) m' Z ∅ hZc hempty hdis (m' : ℤ) _)
    exact pair_zero_of_univ _ (fun w => (Set.not_mem_empty _ w.property).elim) k y
  have htoS : MapsTo (Slice.toS A I) Sᶜ Zᶜ := by
    intro m hm h
    rw [hZdef] at h
    rw [hSdef] at hm
    exact hm h
  have hofS : MapsTo (Slice.ofS A I) Zᶜ Sᶜ := by
    intro w hw h
    refine hw ?_
    rw [hSdef] at h
    rw [hZdef, ← Slice.toS_ofS A I w]
    exact h
  have e : HA.pairMap R Sᶜ Zᶜ (Slice.toS A I) htoS ≫
      HA.pairMap R Zᶜ Sᶜ (Slice.ofS A I) hofS = 𝟙 _ := by
    rw [HA.pairMap_comp]
    have key : ∀ (f : C(VA.SliceSpace A I, VA.SliceSpace A I)) (hf : MapsTo f Sᶜ Sᶜ),
        f = ContinuousMap.id _ → HA.pairMap R Sᶜ Sᶜ f hf = 𝟙 _ := by
      rintro f hf rfl
      exact HA.pairMap_id R Sᶜ hf
    exact key _ _ (ContinuousMap.ext (Slice.ofS_toS A I))
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← e,
    HomologicalComplex.homologyMap_comp,
    hZ0.eq_of_tgt (HomologicalComplex.homologyMap
      (HA.pairMap R Sᶜ Zᶜ (Slice.toS A I) htoS) n) 0, zero_comp]

/-- The invariant twisted chains of the slice are acyclic there. -/
theorem sliceChains_zero (hU : GA.UnitsAt A.lab R) (x : X)
    (hx : x ∈ VA.outsideFoot A I I ∪ A.boundary) (n : ℕ) :
    IsZero ((VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology n) := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  have h := slice_zero A R I x hx n
  have hu : IsUnit (Fintype.card (GA.Gamma A.lab Finset.univ) : R) :=
    ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU
  have e3 := fixedIncl_avg R A.lab Finset.univ _
    (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
    (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
    (Slice.sliceChainAct_mul A R I _) hu
  refine (IsZero.iff_id_eq_zero _).2 ?_
  refine (HomologicalComplex.homologyMap_id _ n).symm.trans ?_
  refine (congrArg (fun f => HomologicalComplex.homologyMap f n) e3).symm.trans ?_
  rw [HomologicalComplex.homologyMap_comp]
  exact (congrArg₂ (· ≫ ·) (h.eq_of_tgt _ 0) rfl).trans zero_comp

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (I : Finset ι) (x : X), x ∈ VA.outsideFoot A I I ∪ A.boundary →
        Subsingleton (((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0) ∧
          Subsingleton (HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x) := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo I x hx
  refine ⟨?_, stalk_subsingleton O _ x hx⟩
  have htw : ∀ n : ℕ,
      IsZero ((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).homology n) := by
    intro n
    have q := Slice.proved X ι d A R hU hlo I x
    have : QuasiIsoAt (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) n := q.quasiIsoAt n
    rw [quasiIsoAt_iff_isIso_homologyMap] at this
    exact IsZero.of_iso (sliceChains_zero A R I hU x hx n)
      (asIso (HomologicalComplex.homologyMap
        (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩) n)).symm
  exact subsingleton_of_ex 0 (ex_regrade_of (d + (GA.dimE A.lab Finset.univ : ℤ))
    (VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩) 0
    (fun k _ c hc => chain_bound _ k (htw k) c hc))

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish
