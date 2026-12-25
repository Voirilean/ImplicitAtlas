import ImplicitAtlas.Specs.Full.XP.Completion.PureComparisonParts
import ImplicitAtlas.Impl.Full.XP.Completion.PCCharts.Slice

/-!
# Lemma 4.3.2: the slice quasi-isomorphism and the orientation line

Pardon, arXiv:1309.2370, Lemma 4.3.2 and Proposition 4.3.3.  The slice `{t = 1 on I}` includes
into the deformation space `X_{I,I}` as a quasi-isomorphism on chains supported over every compact
set, and near every `x ∈ V_I` the degree zero cohomology of the diagonal term is the constant
rational line: the slice is a manifold and local duality identifies its supported homology.
-/

open CategoryTheory CategoryTheory.Limits Set Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

open ImplicitAtlas.Impl.Full.XP.Completion.PCPurity (vanishes_regrade isOpen_V)
open ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts (foot_inj)
open ImplicitAtlas.Impl.Full.XP.Completion.PCGluing (Ex)
open ImplicitAtlas.Full.HA.Impl.ReliefConvention (EucCharts)

attribute [local instance 2000] ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.t2_normed

/-- Regrading preserves maps which are bijective on homology. -/
theorem regrade_bij (m : ℤ) {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ} (φ : K ⟶ L)
    (h : ∀ q : ℕ, Function.Bijective (HomologicalComplex.homologyMap φ q)) (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap ((chainRegrade m).map φ) i) := by
  have hq : QuasiIso φ := by
    rw [quasiIso_iff]
    intro q
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (ConcreteCategory.isIso_iff_bijective _).2 (h q)
  have h1 : QuasiIso (HomologicalComplex.extendMap φ (chainIndex m)) := by
    rw [HomologicalComplex.quasiIso_extendMap_iff]
    exact hq
  have h2 : QuasiIso ((chainRegrade m).map φ) := h1
  have h3 : IsIso (HomologicalComplex.homologyMap ((chainRegrade m).map φ) i) := by
    have := (quasiIso_iff ((chainRegrade m).map φ)).1 h2 i
    rwa [quasiIsoAt_iff_isIso_homologyMap] at this
  exact (ConcreteCategory.isIso_iff_bijective _).1 h3

section General

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (Z : Supports X Y) (m : ℤ)

/-- Supported chains vanish in a cochain degree if the matching chain homology does. -/
theorem ex_supports (L : KSet X) (j : ℤ)
    (H : ∀ q : ℕ, m - (q : ℤ) = j → IsZero ((singularPair ℚ (Z.S L)ᶜ).homology q)) :
    Ex ((Z.presheaf m).obj L) j :=
  vanishes_regrade m (singularPair ℚ (Z.S L)ᶜ) j H

/-- A map of pairs inducing bijections on homology induces them on the regraded complexes. -/
theorem arrow_bij {Y' : Type} [TopologicalSpace Y'] (f : C(Y', Y)) (K : KSet X)
    (h : ∀ q : ℕ, Function.Bijective (pm (R := ℚ) ((Z.comap f).S K)ᶜ (Z.S K)ᶜ f
      (fun _ h => h) q)) (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap ((Z.arrow m f).app K) i) :=
  regrade_bij m (pairMap ℚ ((Z.comap f).S K)ᶜ (Z.S K)ᶜ f (fun _ h => h)) h i

end General

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d) (I : Finset ι)

/-- The deformation supports over compact sets. -/
def defSupports : Supports X ↥(deformation A I I) where
  S := deformationSupport A I I
  closed := ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.isClosed_support A I I
  mono := fun K L h => deformationSupport_mono A I I K L h
  empty := ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.support_empty A I I
  union := ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.support_union A I I
  inter := ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.support_inter A I I
  nbhd := fun K p h => by
    rw [ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.support_eq_sInter A I I K]
    refine Set.mem_sInter.2 ?_
    rintro T ⟨L, hL, rfl⟩
    exact h L hL

/-- The deformation space of the diagonal term is Hausdorff. -/
theorem t2_deform : T2Space ↥(deformation A I I) := by
  haveI := A.charts.haus I
  infer_instance

/-- The slice comparison is a quasi-isomorphism over every compact set. -/
theorem slice_quasiIso (m : ℤ) (hm : m = d + ∑ a : ι, (A.charts.dim a : ℤ)) (K : KSet X)
    (i : ℤ) : Function.Bijective (HomologicalComplex.homologyMap
      (((defSupports A I).arrow m (PhaseOne.sliceIncl A I)).app K) i) := by
  haveI := A.charts.haus I
  haveI := t2_deform A I
  haveI := t2_slice A I
  have hstalk : ∀ (x : X) (j : ℤ), Function.Bijective (HomologicalComplex.homologyMap
      (((defSupports A I).arrow m (PhaseOne.sliceIncl A I)).app ⟨{x}, isCompact_singleton⟩) j) :=
    fun x j => arrow_bij (defSupports A I) m (PhaseOne.sliceIncl A I) _
      (fun q => stalk_bij A I x q) j
  obtain ⟨n', hn'⟩ := (ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.proved A I I
    (Finset.Subset.refl I)).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, EucCharts n ↥(PhaseOne.chartSlice A I) :=
    ⟨_, slice_charts A I⟩
  refine quasiIso_of_stalks ((defSupports A I).arrow m (PhaseOne.sliceIncl A I))
    (Supports.sheaf _ _) (Supports.sheaf _ _) hstalk
    (min (m - ((2 * n + 2 : ℕ) : ℤ)) (m - ((2 * n' + 2 : ℕ) : ℤ))) (fun L j hj => ?_) K i
  constructor
  · refine ex_supports ((defSupports A I).comap (PhaseOne.sliceIncl A I)) m L j (fun q hq => ?_)
    refine slice_vanish A I n hn _
      (((defSupports A I).comap (PhaseOne.sliceIncl A I)).closed L) q ?_
    have h1 : j ≤ m - ((2 * n + 2 : ℕ) : ℤ) := hj.trans (min_le_left _ _)
    exact Int.ofNat_le.1 (show ((2 * n + 2 : ℕ) : ℤ) ≤ (q : ℤ) by linarith)
  · refine ex_supports (defSupports A I) m L j (fun q hq => ?_)
    refine ImplicitAtlas.Impl.Full.XP.Completion.PCPurityHigh.proved n'
      ↥(deformation A I I) hn' _ ((defSupports A I).closed L) q ?_
    have h1 : j ≤ m - ((2 * n' + 2 : ℕ) : ℤ) := hj.trans (min_le_right _ _)
    exact Int.ofNat_le.1 (show ((2 * n' + 2 : ℕ) : ℤ) ≤ (q : ℤ) by linarith)

/-- The degree zero term of the regraded complex computes chain homology in degree `n`. -/
def regradeZero (m : ℤ) (n : ℕ) (h : m = n) (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    ((chainRegrade m).obj K).homology 0 ≅ K.homology n :=
  K.extendHomologyIso (chainIndex m) (j := n) (j' := 0)
    (show m - (n : ℤ) = 0 by rw [h, sub_self])

theorem regradeZero_natural (m : ℤ) (n : ℕ) (h : m = n)
    {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ} (φ : K ⟶ L) :
    HomologicalComplex.homologyMap ((chainRegrade m).map φ) 0 ≫ (regradeZero m n h L).hom =
      (regradeZero m n h K).hom ≫ HomologicalComplex.homologyMap φ n :=
  HomologicalComplex.extendHomologyIso_hom_naturality φ (chainIndex m) _

/-- Near every point of `V_I` the diagonal term is the constant rational line. -/
theorem orientation_line :
    ImplicitAtlas.Full.XP.PureComparisonParts.OrientationLineOn (partialVirtual A I I)
      (PhaseOne.regularFoot A I) := by
  intro x hx
  haveI := A.charts.haus I
  haveI := t2_slice A I
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = d + ∑ a : ι, (A.charts.dim a : ℤ) := ⟨_, rfl⟩
  obtain ⟨n, hnn⟩ : ∃ n : ℕ, n = (d + ∑ a : ι, (A.charts.dim a : ℤ)).toNat := ⟨_, rfl⟩
  have hn : EucCharts n ↥(PhaseOne.chartSlice A I) := hnn ▸ slice_charts A I
  -- the section of the footprint into the slice
  have h0I : (∅ : Finset ι) ⊆ I := Finset.empty_subset I
  have hV : ∀ x' : ↥(PhaseOne.regularFoot A I),
      ∃ hf : A.base x'.1 ∈ A.charts.footprint ∅ I,
        ((A.transitions.psi ∅ I h0I).symm ⟨A.base x'.1, hf⟩).val ∈ A.charts.reg I := by
    rintro ⟨x', y, hy, h, z, hz⟩
    have hf : A.base x' ∈ A.charts.footprint ∅ I :=
      hz ▸ (A.transitions.psi ∅ I h ⟨y, z⟩).2
    refine ⟨hf, ?_⟩
    have e : (A.transitions.psi ∅ I h0I).symm ⟨A.base x', hf⟩ = ⟨y, z⟩ := by
      have e1 : (⟨A.base x', hf⟩ : ↥(A.charts.footprint ∅ I)) =
          A.transitions.psi ∅ I h0I ⟨y, z⟩ := Subtype.ext hz.symm
      exact (congrArg (A.transitions.psi ∅ I h0I).symm e1).trans
        ((A.transitions.psi ∅ I h0I).symm_apply_apply _)
    rw [e]
    exact hy
  let yv : ↥(PhaseOne.regularFoot A I) → A.charts.space I := fun x' =>
    ((A.transitions.psi ∅ I h0I).symm ⟨A.base x'.1, (hV x').1⟩).val
  have cyv : Continuous yv :=
    continuous_subtype_val.comp ((A.transitions.psi ∅ I h0I).symm.continuous.comp
      (Continuous.subtype_mk (A.base.continuous.comp continuous_subtype_val) _))
  let s : ↥(PhaseOne.regularFoot A I) → ↥(PhaseOne.chartSlice A I) := fun x' =>
    slicePoint A I (yv x') (hV x').2 0
  have cs : Continuous s := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_pi fun a => ?_).prod_mk (continuous_const.prod_mk cyv)) _) _
    by_cases h : a ∈ I
    · simp only [dif_pos h]
      exact (A.charts.continuous_coord I ⟨a, h⟩).comp cyv
    · simp only [dif_neg h]
      exact continuous_const
  -- the support over `K ⊆ V_I` in the slice is the image of `K`
  have hfoot : ∀ x' : ↥(PhaseOne.regularFoot A I),
      Foot A.charts A.transitions ∅ I (yv x') (A.base x'.1) := by
    intro x'
    refine ⟨h0I, ((A.transitions.psi ∅ I h0I).symm ⟨A.base x'.1, (hV x').1⟩).2, ?_⟩
    exact congrArg Subtype.val ((A.transitions.psi ∅ I h0I).apply_symm_apply _)
  have hs_mem : ∀ (K : KSet X) (x' : ↥(PhaseOne.regularFoot A I)), x'.1 ∈ K.1 →
      PhaseOne.sliceIncl A I (s x') ∈ deformationSupport A I I K := by
    intro K x' hx'
    refine ⟨funext fun a => ?_, x'.1, hx', hfoot x'⟩
    show (if h : a ∈ I then A.charts.coord I ⟨a, h⟩ (yv x') else (0 : Out A I) ⟨a, h⟩) =
      (0 : VFC.Rn (A.charts.dim a))
    split_ifs with h
    · have e := ((A.transitions.psi ∅ I h0I).symm ⟨A.base x'.1, (hV x').1⟩).2 ⟨a, h⟩
        (Finset.not_mem_empty a)
      exact e
    · rfl
  have hbase : ∀ (K : KSet X) (p : ↥(PhaseOne.chartSlice A I)),
      PhaseOne.sliceIncl A I p ∈ deformationSupport A I I K →
      ∃ x' : ↥(PhaseOne.regularFoot A I), x'.1 ∈ K.1 ∧ s x' = p := by
    rintro K p ⟨h1, x', hx', hf⟩
    have hxV : x' ∈ PhaseOne.regularFoot A I :=
      ⟨p.val.val.2.2, p.val.property.2.1, hf⟩
    refine ⟨⟨x', hxV⟩, hx', ?_⟩
    refine slicePoint_eq A I p _ (hV ⟨x', hxV⟩).2 ?_ 0 fun a => ?_
    · exact foot_inj A (hfoot ⟨x', hxV⟩) hf
    · exact (congrFun h1 a.val).symm
  obtain ⟨W, hW, hxW, E, hE⟩ := dual n hn (s ⟨x, hx⟩)
  -- the neighbourhood of `x`
  obtain ⟨U, hUdef⟩ : ∃ U : Set X, U = Subtype.val '' (s ⁻¹' W) := ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUdef]
    exact (isOpen_V A I).isOpenMap_subtype_val _ (hW.preimage cs)
  have hUV : U ⊆ PhaseOne.regularFoot A I := by
    rw [hUdef]
    exact Subtype.coe_image_subset _ _
  have hUW : ∀ x' : ↥(PhaseOne.regularFoot A I), x'.1 ∈ U → s x' ∈ W := by
    intro x' hx'
    rw [hUdef] at hx'
    obtain ⟨y, hy, e⟩ := hx'
    obtain rfl : y = x' := Subtype.ext e
    exact hy
  refine ⟨U, hU, by rw [hUdef]; exact ⟨⟨x, hx⟩, hxW, rfl⟩, hUV, ?_⟩
  have hmn' : (d + ∑ a : ι, (A.charts.dim a : ℤ)) = n := by
    have h0 : 0 ≤ d + ∑ a : ι, (A.charts.dim a : ℤ) := by
      obtain ⟨m', hm', _⟩ := (A.valid.2.2.1 I I (yv ⟨x, hx⟩) (yv ⟨x, hx⟩)
        ((A.valid.1.1 _ _ _).2 rfl) (hV ⟨x, hx⟩).2).2
      have h1 : ∑ a ∈ I, (A.charts.dim a : ℤ) ≤ ∑ a : ι, (A.charts.dim a : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun _ _ _ => Int.natCast_nonneg _)
      have h2 : (0 : ℤ) ≤ (m' : ℤ) := Int.natCast_nonneg _
      linarith
    rw [hnn, Int.toNat_of_nonneg h0]
  -- the homeomorphism between the support in the slice and `K`
  have key : ∀ K : KSet X, K.val ⊆ U →
      ∃ h : ↥K.val ≃ₜ ↥(PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K),
        ∀ y : ↥K.val, ∀ hy : y.1 ∈ PhaseOne.regularFoot A I, (h y).1 = s ⟨y.1, hy⟩ := by
    intro K hK
    haveI : CompactSpace ↥K.val := isCompact_iff_compactSpace.mp K.2
    let f : ↥K.val → ↥(PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K) := fun y =>
      ⟨s ⟨y.1, hUV (hK y.2)⟩, hs_mem K ⟨y.1, hUV (hK y.2)⟩ y.2⟩
    have cf : Continuous f :=
      Continuous.subtype_mk (cs.comp (Continuous.subtype_mk continuous_subtype_val _)) _
    have inj : Function.Injective f := by
      intro a b hab
      have h1 : s ⟨a.1, hUV (hK a.2)⟩ = s ⟨b.1, hUV (hK b.2)⟩ := congrArg Subtype.val hab
      have h2 : yv ⟨a.1, hUV (hK a.2)⟩ = yv ⟨b.1, hUV (hK b.2)⟩ :=
        congrArg (fun p : ↥(PhaseOne.chartSlice A I) => p.val.val.2.2) h1
      have h3 := hfoot ⟨a.1, hUV (hK a.2)⟩
      have h4 := hfoot ⟨b.1, hUV (hK b.2)⟩
      rw [h2] at h3
      obtain ⟨_, z3, e3⟩ := h3
      obtain ⟨_, z4, e4⟩ := h4
      exact Subtype.ext (A.base.injective (e3.symm.trans e4))
    have surj : Function.Surjective f := by
      rintro ⟨p, hp⟩
      obtain ⟨x', hx', e⟩ := hbase K p hp
      exact ⟨⟨x'.1, hx'⟩, Subtype.ext e⟩
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj, surj⟩) cf,
      fun y _ => rfl⟩
  have data : ∀ K : KSet X, K.val ⊆ U →
      ∃ e : ((partialVirtual A I I).obj K).homology 0 ≃ₗ[ℚ] LocallyConstant ↥K.val ℚ,
        ∀ (w : (((defSupports A I).comap (PhaseOne.sliceIncl A I)).presheaf
              (d + ∑ a : ι, (A.charts.dim a : ℤ))).obj K |>.homology 0)
          (y : ↥K.val) (hy : y.1 ∈ PhaseOne.regularFoot A I) (hyW : s ⟨y.1, hy⟩ ∈ W)
          (hyK : s ⟨y.1, hy⟩ ∈
            PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K),
          e (HomologicalComplex.homologyMap (PhaseOne.sliceMap A I K) 0 w) y =
            E (s ⟨y.1, hy⟩) hyW (pv n _ (s ⟨y.1, hy⟩) hyK
              ((regradeZero _ n hmn' _).hom w)) := by
    intro K hK
    obtain ⟨h, hh⟩ := key K hK
    have hL : IsCompact (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K) := by
      haveI : CompactSpace ↥K.val := isCompact_iff_compactSpace.mp K.2
      exact isCompact_iff_compactSpace.mpr h.compactSpace
    have hLW : PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K ⊆ W := by
      intro p hp
      obtain ⟨x', hx', e⟩ := hbase K p hp
      rw [← e]
      exact hUW x' (hK hx')
    obtain ⟨Φ, hΦ⟩ := hE _ hL hLW
    let u := LinearEquiv.ofBijective
      (HomologicalComplex.homologyMap (PhaseOne.sliceMap A I K) 0).hom
      (slice_quasiIso A I _ rfl K 0)
    let r := (regradeZero _ n hmn' (singularPair ℚ
      (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K)ᶜ)).toLinearEquiv
    refine ⟨u.symm.trans (r.trans (Φ.trans (LocallyConstant.congrLeftₗ ℚ h.symm))),
      fun w y hy hyW hyK => ?_⟩
    have e1 : u.symm (HomologicalComplex.homologyMap (PhaseOne.sliceMap A I K) 0 w) = w :=
      u.symm_apply_apply w
    show (Φ (r (u.symm (HomologicalComplex.homologyMap (PhaseOne.sliceMap A I K) 0 w))))
      (h y) = _
    rw [e1, hΦ]
    have e2 : h y = ⟨s ⟨y.1, hy⟩, hyK⟩ := Subtype.ext (hh y hy)
    rw [e2]
    rfl
  choose e he using data
  refine ⟨e, fun K L hLK hKU z y => ?_⟩
  have hy : y.1 ∈ PhaseOne.regularFoot A I := hUV (hKU (hLK y.2))
  have hyW : s ⟨y.1, hy⟩ ∈ W := hUW _ (hKU (hLK y.2))
  have hyL : s ⟨y.1, hy⟩ ∈ PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I L :=
    hs_mem L _ y.2
  have hyK : s ⟨y.1, hy⟩ ∈ PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K :=
    hs_mem K _ (hLK y.2)
  obtain ⟨w, hw⟩ : ∃ w, HomologicalComplex.homologyMap (PhaseOne.sliceMap A I K) 0 w = z :=
    (slice_quasiIso A I _ rfl K 0).2 z
  have nat := ((defSupports A I).arrow (d + ∑ a : ι, (A.charts.dim a : ℤ))
    (PhaseOne.sliceIncl A I)).naturality K L hLK
  have hz : HomologicalComplex.homologyMap ((partialVirtual A I I).res K L hLK) 0 z =
      HomologicalComplex.homologyMap (PhaseOne.sliceMap A I L) 0
        (HomologicalComplex.homologyMap
          ((((defSupports A I).comap (PhaseOne.sliceIncl A I)).presheaf
            (d + ∑ a : ι, (A.charts.dim a : ℤ))).res K L hLK) 0 w) := by
    have h1 := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) nat
    simp only [HomologicalComplex.homologyMap_comp] at h1
    have h2 := ConcreteCategory.congr_hom h1 w
    rw [← hw]
    exact h2.symm
  rw [hz, he L _ _ y hy hyW hyL, ← hw, he K hKU w ⟨y.1, hLK y.2⟩ hy hyW hyK]
  refine congrArg (E (s ⟨y.1, hy⟩) hyW) ?_
  have hsub : PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I L ⊆
      PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K :=
    preimage_mono (deformationSupport_mono A I I K L hLK)
  have hr : (regradeZero _ n hmn' _).hom
      (HomologicalComplex.homologyMap
        ((((defSupports A I).comap (PhaseOne.sliceIncl A I)).presheaf
          (d + ∑ a : ι, (A.charts.dim a : ℤ))).res K L hLK) 0 w) =
      rs (R := ℚ) (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K)ᶜ
        (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I L)ᶜ
        (compl_subset_compl.mpr hsub) n ((regradeZero _ n hmn' _).hom w) :=
    ConcreteCategory.congr_hom (regradeZero_natural _ n hmn'
      (pairMap ℚ (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I K)ᶜ
        (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I L)ᶜ (ContinuousMap.id _)
        (compl_subset_compl.mpr hsub))) w
  unfold pv
  exact (congrArg (rs (R := ℚ) (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I L)ᶜ
    ({s ⟨y.1, hy⟩}ᶜ) (compl_subset_compl.mpr (singleton_subset_iff.mpr hyL)) n) hr).trans
    (ImplicitAtlas.Full.HA.Impl.ReliefConvention.rs_rs _ _ n _)

/-- Lemma 4.3.2. -/
theorem proved : ImplicitAtlas.Full.XP.PureComparisonParts.ChartStatement := by
  intro X _ _ _ ι _ _ d A I
  exact ⟨fun K q => slice_quasiIso A I _ rfl K q, orientation_line A I⟩

end ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

end
