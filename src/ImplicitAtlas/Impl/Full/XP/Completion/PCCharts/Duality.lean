import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-!
# Local duality on a topological manifold without boundary

For a point `x0` of an `n`-manifold `M` there is an open neighbourhood `W` and a trivialisation
`E y : H_n(M, M ∖ y) ≃ ℚ` over `W`, such that for every compact `L ⊆ W` the values at the points
of `L` give an isomorphism `H_n(M, M ∖ L) ≃ LocallyConstant L ℚ` (Alexander–Lefschetz duality in
degree zero; Pardon, proof of Proposition 4.3.3, "the orientation sheaf").
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Metric
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.XP.SheafImages

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

open ImplicitAtlas.Full.HA.Impl.ReliefConvention
  (EucCharts GoodAt evP evP_res exists_good exists_frame frame_coeff frame_glue section_zero
    subsingleton_univ rs_self)

variable {M : Type} [TopologicalSpace M] [T2Space M]

theorem locallyCompact_of_charts {n : ℕ} (hM : EucCharts n M) : LocallyCompactSpace M := by
  haveI : WeaklyLocallyCompactSpace M := ⟨fun x => by
    obtain ⟨ψ, hψ, h0⟩ := hM x
    refine ⟨ψ '' closedBall 0 1, (isCompact_closedBall _ _).image ψ.continuous, ?_⟩
    refine Filter.mem_of_superset ((hψ.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self one_pos, h0⟩) (image_subset _ ball_subset_closedBall)⟩
  infer_instance

/-- The value of a class supported on `L` at a point of `L`. -/
def pv (n : ℕ) (L : Set M) (y : M) (hy : y ∈ L) :
    (singularPair ℚ Lᶜ).homology n →ₗ[ℚ] (singularPair ℚ ({y}ᶜ : Set M)).homology n :=
  rs (R := ℚ) Lᶜ ({y}ᶜ) (compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) n

/-- The conclusion of local duality over the neighbourhood `W`. -/
def DualOn (n : ℕ) (W : Set M) : Prop :=
  ∃ E : ∀ y ∈ W, (singularPair ℚ ({y}ᶜ : Set M)).homology n ≃ₗ[ℚ] ℚ,
    ∀ L : Set M, IsCompact L → ∀ hLW : L ⊆ W,
      ∃ Φ : (singularPair ℚ Lᶜ).homology n ≃ₗ[ℚ] LocallyConstant ↥L ℚ,
        ∀ z (y : ↥L), Φ z y = E y.1 (hLW y.2) (pv n L y.1 y.2 z)

/-- A locally constant function on a compact subset of an open set extends to a neighbourhood. -/
theorem extend_locallyConstant (L W : Set M) (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W)
    (c : LocallyConstant ↥L ℚ) :
    ∃ V : Set M, IsOpen V ∧ L ⊆ V ∧ V ⊆ W ∧ ∃ c' : V → ℚ,
      (∀ y : V, ∃ U : Set M, IsOpen U ∧ y.1 ∈ U ∧ ∀ z : V, z.1 ∈ U → c' z = c' y) ∧
      ∀ (y : ↥L) (h : y.1 ∈ V), c' ⟨y.1, h⟩ = c y := by
  classical
  haveI : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL
  have hfin : (range (c : ↥L → ℚ)).Finite := c.range_finite
  let C : ℚ → Set M := fun r => Subtype.val '' ((c : ↥L → ℚ) ⁻¹' {r})
  have hC : ∀ r, IsCompact (C r) := fun r =>
    (IsClosed.isCompact (c.isLocallyConstant.isClosed_fiber r)).image continuous_subtype_val
  have hsep : ∀ r r' : ℚ, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ C r ⊆ A ∧ C r' ⊆ B ∧
      (r ≠ r' → Disjoint A B) := by
    intro r r'
    by_cases h : r = r'
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h' => (h' h).elim⟩
    · have hd : Disjoint (C r) (C r') := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have : b = a := Subtype.ext hab
        subst this
        exact h ((mem_singleton_iff.mp ha).symm.trans (mem_singleton_iff.mp hb))
      obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact (hC r) (hC r') hd
      exact ⟨A, B, hA, hB, h1, h2, fun _ => h3⟩
  choose A B hA hB hCA hCB hAB using hsep
  let U : ℚ → Set M := fun r => ⋂ r' ∈ hfin.toFinset.erase r, A r r' ∩ B r' r
  have hUo : ∀ r, IsOpen (U r) := fun r =>
    isOpen_biInter_finset fun r' _ => (hA r r').inter (hB r' r)
  have hCU : ∀ r, C r ⊆ U r := fun r =>
    subset_iInter₂ fun r' _ => subset_inter (hCA r r') (hCB r' r)
  have hdis : ∀ r r', r ∈ hfin.toFinset → r' ∈ hfin.toFinset → ∀ y, y ∈ U r → y ∈ U r' →
      r = r' := by
    intro r r' hr hr' y h1 h2
    by_contra hne
    have a1 := (mem_iInter₂.mp h1 r' (Finset.mem_erase.mpr ⟨Ne.symm hne, hr'⟩)).1
    have a2 := (mem_iInter₂.mp h2 r (Finset.mem_erase.mpr ⟨hne, hr⟩)).2
    exact Set.disjoint_left.mp (hAB r r' hne) a1 a2
  let V : Set M := W ∩ ⋃ r ∈ hfin.toFinset, U r
  have hVo : IsOpen V := hW.inter (isOpen_biUnion fun r _ => hUo r)
  have hmemC : ∀ y : ↥L, c y ∈ hfin.toFinset ∧ y.1 ∈ U (c y) := fun y =>
    ⟨(Set.Finite.mem_toFinset hfin).mpr ⟨y, rfl⟩, hCU (c y) ⟨y, rfl, rfl⟩⟩
  have hLV : L ⊆ V := fun y hy =>
    ⟨hLW hy, mem_iUnion₂.mpr ⟨_, (hmemC ⟨y, hy⟩).1, (hmemC ⟨y, hy⟩).2⟩⟩
  have hex : ∀ y : V, ∃ r, r ∈ hfin.toFinset ∧ y.1 ∈ U r := fun y => by
    obtain ⟨r, hr, h⟩ := mem_iUnion₂.mp y.2.2
    exact ⟨r, hr, h⟩
  choose c' hc'1 hc'2 using hex
  refine ⟨V, hVo, hLV, inter_subset_left, c', fun y => ?_, fun y h => ?_⟩
  · exact ⟨U (c' y), hUo _, hc'2 y, fun z hz => hdis _ _ (hc'1 z) (hc'1 y) z.1 (hc'2 z) hz⟩
  · exact hdis _ _ (hc'1 _) (hmemC y).1 y.1 (hc'2 ⟨y.1, h⟩) (hmemC y).2

/-! ## Positive dimension -/

theorem dual_of_ne {n : ℕ} [NeZero n] (hM : EucCharts n M) (x0 : M) :
    ∃ W : Set M, IsOpen W ∧ x0 ∈ W ∧ DualOn n W := by
  haveI := locallyCompact_of_charts hM
  obtain ⟨W, _, hx0, hgood⟩ := exists_good (R := ℚ) hM x0 ⊤ trivial
  obtain ⟨σ, hσ⟩ := exists_frame (R := ℚ) hM W hgood x0 hx0
  let fr : ∀ y ∈ W.1, ℚ ≃ₗ[ℚ] (singularPair ℚ ({y}ᶜ : Set M)).homology n := fun y hy =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ _ (evP ℚ n W y hy σ)) (hσ y hy)
  have hfr : ∀ (y : M) (hy : y ∈ W.1) (r : ℚ), (fr y hy).symm (r • evP ℚ n W y hy σ) = r :=
    fun y hy r => (fr y hy).symm_apply_apply r
  refine ⟨W.1, W.2, hx0, fun y hy => (fr y hy).symm, fun L hL hLW => ?_⟩
  let E : ↥L → (singularPair ℚ Lᶜ).homology n →ₗ[ℚ] ℚ := fun y =>
    (fr y.1 (hLW y.2)).symm.toLinearMap ∘ₗ pv n L y.1 y.2
  -- every class is the value of a section on a neighbourhood of `L`
  have sec : ∀ z : (singularPair ℚ Lᶜ).homology n,
      ∃ (V : Opens M) (τ : (orientationOpen ℚ n M).obj V) (hLV : L ⊆ V.1), V ≤ W ∧
        (∀ (y : M) (hy : y ∈ L), evP ℚ n V y (hLV hy) τ = pv n L y hy z) ∧
        (insideπ (orientationK ℚ n M) V ⟨L, hL⟩ hLV).hom τ = z := by
    intro z
    obtain ⟨c, hc, rfl⟩ := cl_surj (R := ℚ) Lᶜ n z
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
    have ext : ∃ L' : Set M, IsCompact L' ∧ L ⊆ interior L' ∧ L' ⊆ W.1 ∧
        Rel ℚ L'ᶜ n c := by
      subst hk
      rw [rel_succ] at hc
      let K0 : Set M :=
        ⋃ τ ∈ (show C(Pt k, M) →₀ ℚ from bd ℚ k c).support, range τ
      have hK0 : IsCompact K0 :=
        (Finset.finite_toSet _).isCompact_biUnion fun τ _ => isCompact_range τ.continuous
      have hdis : L ⊆ W.1 ∩ K0ᶜ := by
        refine fun y hy => ⟨hLW hy, fun hyK => ?_⟩
        obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.mp hyK
        exact hc hτ hyτ hy
      obtain ⟨L', hL', h1, h2⟩ :=
        exists_compact_between hL (W.2.inter hK0.isClosed.isOpen_compl) hdis
      refine ⟨L', hL', h1, h2.trans inter_subset_left, ?_⟩
      rw [rel_succ]
      intro τ hτ y hyτ hyL'
      exact (h2 hyL').2 (mem_iUnion₂.mpr ⟨τ, hτ, hyτ⟩)
    obtain ⟨L', hL', hint, hL'W, hrel⟩ := ext
    have hLL' : L ⊆ L' := hint.trans interior_subset
    let V : Opens M := ⟨interior L', isOpen_interior⟩
    let G := orientationK ℚ n M
    let g : ∀ K : CompactInside V, G.obj K.1 := fun K =>
      rs (R := ℚ) L'ᶜ K.1.1ᶜ (compl_subset_compl.mpr (K.2.trans interior_subset)) n
        (cl ℚ L'ᶜ n c)
    have hg : ∀ (K Q : CompactInside V) (i : Q.1 ≤ K.1), (G.res K.1 Q.1 i).hom (g K) = g Q := by
      intro K Q i
      change rs (R := ℚ) K.1.1ᶜ Q.1.1ᶜ (compl_subset_compl.mpr i) n (g K) = g Q
      simp only [g]
      rw [rs_cl _ hrel, rs_cl, rs_cl _ hrel]
      exact rel_mono (compl_subset_compl.mpr (K.2.trans interior_subset)) hrel
    obtain ⟨τ, hτ⟩ := inside_mk G V g hg
    have hπ : ∀ (K : KSet M) (hK : K.1 ⊆ V.1) (hKL : K.1 ⊆ L),
        (insideπ G V K hK).hom τ =
          rs (R := ℚ) Lᶜ K.1ᶜ (compl_subset_compl.mpr hKL) n (cl ℚ Lᶜ n c) := by
      intro K hK hKL
      rw [hτ K hK]
      change rs (R := ℚ) L'ᶜ K.1ᶜ _ n (cl ℚ L'ᶜ n c) = _
      rw [rs_cl _ hrel, rs_cl _ hc]
    refine ⟨V, τ, hint, fun y hy => hL'W (interior_subset hy), fun y hy => ?_, ?_⟩
    · exact hπ ⟨{y}, isCompact_singleton⟩ (singleton_subset_iff.mpr (hint hy))
        (singleton_subset_iff.mpr hy)
    · rw [hπ ⟨L, hL⟩ hint Subset.rfl]
      rw [rs_cl _ hc]
  have hlc : ∀ z, IsLocallyConstant fun y : ↥L => E y z := by
    intro z
    obtain ⟨V, τ, hLV, hVW, hev, _⟩ := sec z
    refine (IsLocallyConstant.iff_exists_open _).mpr fun y => ?_
    obtain ⟨W', hW'V, hyW', r, hr⟩ :=
      frame_coeff (R := ℚ) hM W σ hσ V hVW τ y.1 (hLV y.2)
    have key : ∀ y' : ↥L, y'.1 ∈ W' → E y' z = r := by
      intro y' hy'
      change (fr y'.1 (hLW y'.2)).symm (pv n L y'.1 y'.2 z) = r
      rw [← hev y'.1 y'.2, hr y'.1 hy', hfr]
    exact ⟨Subtype.val ⁻¹' W'.1, W'.2.preimage continuous_subtype_val, hyW',
      fun y' hy' => (key y' hy').trans (key y hyW').symm⟩
  let Φ : (singularPair ℚ Lᶜ).homology n →ₗ[ℚ] LocallyConstant ↥L ℚ :=
    { toFun := fun z => ⟨fun y => E y z, hlc z⟩
      map_add' := fun a b => by
        ext y
        exact map_add (E y) a b
      map_smul' := fun r a => by
        ext y
        exact map_smul (E y) r a }
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).mpr fun z hz => ?_
    obtain ⟨V, τ, hLV, hVW, hev, hz'⟩ := sec z
    have h0 : ∀ y : ↥L, ∃ W' : Opens M, ∃ hW'V : W' ≤ V, y.1 ∈ W' ∧
        ∀ (a : M) (ha : a ∈ W'), evP ℚ n V a (hW'V ha) τ = 0 := by
      intro y
      obtain ⟨W', hW'V, hyW', r, hr⟩ :=
        frame_coeff (R := ℚ) hM W σ hσ V hVW τ y.1 (hLV y.2)
      have hr0 : r = 0 := by
        have h1 : E y z = 0 := congrArg (fun f : LocallyConstant ↥L ℚ => f y) hz
        change (fr y.1 (hLW y.2)).symm (pv n L y.1 y.2 z) = 0 at h1
        rwa [← hev y.1 y.2, hr y.1 hyW', hfr] at h1
      exact ⟨W', hW'V, hyW', fun a ha => by rw [hr a ha, hr0, zero_smul]⟩
    choose W' hW'V hyW' h0 using h0
    let V0 : Opens M := ⨆ y : ↥L, W' y
    have hV0 : V0 ≤ V := iSup_le hW'V
    have hLV0 : L ⊆ V0.1 := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyW' ⟨y, hy⟩⟩
    have hres : (orientationOpen ℚ n M).res V V0 hV0 τ = 0 := by
      refine section_zero (R := ℚ) hM V0 _ fun a ha => ?_
      obtain ⟨y, hy⟩ := Opens.mem_iSup.mp ha
      exact (evP_res hV0 a ha τ).trans (h0 y a hy)
    have e := ConcreteCategory.congr_hom
      (insideRes_π (orientationK ℚ n M) hV0 ⟨L, hL⟩ hLV0) τ
    change (insideπ (orientationK ℚ n M) V0 ⟨L, hL⟩ hLV0).hom
      ((orientationOpen ℚ n M).res V V0 hV0 τ) =
      (insideπ (orientationK ℚ n M) V ⟨L, hL⟩ _).hom τ at e
    rw [hres, map_zero] at e
    exact hz'.symm.trans e.symm
  have hsurj : Function.Surjective Φ := by
    intro a
    obtain ⟨V, hVo, hLV, hVW, c', hc', hcL⟩ :=
      extend_locallyConstant L W.1 hL W.2 hLW a
    let V' : Opens M := ⟨V, hVo⟩
    have hV' : V' ≤ W := hVW
    obtain ⟨τ, hτ⟩ := frame_glue (R := ℚ) hM W σ V' hV' c' (fun y => by
      obtain ⟨U, hU, hy, h⟩ := hc' y
      exact ⟨⟨U, hU⟩, hy, h⟩)
    refine ⟨(insideπ (orientationK ℚ n M) V' ⟨L, hL⟩ hLV).hom τ, ?_⟩
    ext y
    have i : ({y.1} : Set M) ⊆ L := singleton_subset_iff.mpr y.2
    have e := ConcreteCategory.congr_hom
      (insideπ_res (orientationK ℚ n M) V' ⟨L, hL⟩ ⟨{y.1}, isCompact_singleton⟩ hLV i) τ
    have e' : pv n L y.1 y.2 ((insideπ (orientationK ℚ n M) V' ⟨L, hL⟩ hLV).hom τ) =
        evP ℚ n V' y.1 (hLV y.2) τ := e
    change (fr y.1 (hLW y.2)).symm
      (pv n L y.1 y.2 ((insideπ (orientationK ℚ n M) V' ⟨L, hL⟩ hLV).hom τ)) = a y
    rw [e', hτ ⟨y.1, hLV y.2⟩, hfr, hcL y (hLV y.2)]
  exact ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun z y => rfl⟩

/-! ## Dimension zero -/

theorem point_zero : Nonempty
    ((singularPair ℚ (∅ : Set (EuclideanSpace ℝ (Fin 0)))).homology 0 ≃ₗ[ℚ] ℚ) := by
  haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  let σ0 : C(Pt 0, EuclideanSpace ℝ (Fin 0)) := ContinuousMap.const _ 0
  let c0 := single ℚ σ0 1
  have hrel : ∀ c : singularChain ℚ (EuclideanSpace ℝ (Fin 0)) 0, Rel ℚ ∅ 0 c :=
    fun c => rel_zero _ _
  have haug : ∀ c : singularChain ℚ (EuclideanSpace ℝ (Fin 0)) 0, c = aug ℚ c • c0 := by
    intro c
    refine chain_induction ℚ 0 (P := fun c => c = aug ℚ c • c0) ?_ ?_ ?_ c
    · simp only [map_zero, zero_smul]
    · intro x y hx hy
      rw [map_add, add_smul, ← hx, ← hy]
    · intro σ a
      have : σ = σ0 := ContinuousMap.ext fun _ => Subsingleton.elim _ _
      rw [this, aug_single]
      exact single_eq_smul ℚ σ0 a
  have hbij : Function.Bijective (LinearMap.toSpanSingleton ℚ _ (cl ℚ ∅ 0 c0)) := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
      change r • cl ℚ ∅ 0 c0 = 0 at hr
      rw [← cl_smul r (hrel c0), cl_eq_zero_iff (hrel _)] at hr
      obtain ⟨q, hq⟩ := hr
      have h0 : r • c0 - bd ℚ 0 q = 0 := by
        have hsupp : (show C(Pt 0, EuclideanSpace ℝ (Fin 0)) →₀ ℚ from
            r • c0 - bd ℚ 0 q).support = ∅ := by
          refine Finset.eq_empty_of_forall_not_mem fun τ hτ => ?_
          let p : Pt 0 := ⟨fun _ => 1, by
            simp [SimplexCategory.toTopObj, Finset.sum_const, Finset.card_univ]
            rfl⟩
          exact hq hτ ⟨p, rfl⟩
        exact Finsupp.support_eq_empty.mp hsupp
      have h1 := congrArg (aug ℚ) h0
      rw [map_sub, map_smul, aug_bd, sub_zero, map_zero] at h1
      simpa only [c0, aug_single, smul_eq_mul, mul_one] using h1
    · intro v
      obtain ⟨c, _, rfl⟩ := cl_surj (R := ℚ) ∅ 0 v
      refine ⟨aug ℚ c, ?_⟩
      change aug ℚ c • cl ℚ ∅ 0 c0 = cl ℚ ∅ 0 c
      rw [← cl_smul _ (hrel c0), ← haug c]
  exact ⟨(LinearEquiv.ofBijective _ hbij).symm⟩

theorem dual_zero (hM : EucCharts 0 M) (x0 : M) :
    ∃ W : Set M, IsOpen W ∧ x0 ∈ W ∧ DualOn 0 W := by
  haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  obtain ⟨ψ, hψ, h0⟩ := hM x0
  have hrange : range ψ = {x0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨0, h0⟩)
    rintro _ ⟨v, rfl⟩
    rw [Subsingleton.elim v 0, h0]
    rfl
  have hopen : IsOpen ({x0} : Set M) := hrange ▸ hψ.isOpen_range
  have hpre : ψ ⁻¹' {x0}ᶜ = ∅ := by
    refine eq_empty_of_forall_not_mem fun v hv => hv ?_
    rw [Subsingleton.elim v 0, h0]
    rfl
  have hmaps : MapsTo ψ ∅ ({x0}ᶜ : Set M) := fun _ h => h.elim
  have hb := emb_bij (R := ℚ) ψ hψ {x0} isClosed_singleton
    (singleton_subset_iff.mpr ⟨0, h0⟩) ∅ hpre.symm hmaps 0
  obtain ⟨e0⟩ := point_zero
  have E0 : (singularPair ℚ ({x0}ᶜ : Set M)).homology 0 ≃ₗ[ℚ] ℚ :=
    (LinearEquiv.ofBijective _ hb).symm.trans e0
  have hE : ∀ y ∈ ({x0} : Set M),
      Nonempty ((singularPair ℚ ({y}ᶜ : Set M)).homology 0 ≃ₗ[ℚ] ℚ) := by
    intro y hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨E0⟩
  refine ⟨{x0}, hopen, rfl, fun y hy => Classical.choice (hE y hy), fun L _ hLW => ?_⟩
  haveI : Subsingleton ↥L := ⟨fun a b => Subtype.ext
    ((mem_singleton_iff.mp (hLW a.2)).trans (mem_singleton_iff.mp (hLW b.2)).symm)⟩
  let Φ : (singularPair ℚ Lᶜ).homology 0 →ₗ[ℚ] LocallyConstant ↥L ℚ :=
    { toFun := fun z => ⟨fun y => Classical.choice (hE y.1 (hLW y.2)) (pv 0 L y.1 y.2 z),
        IsLocallyConstant.of_discrete _⟩
      map_add' := fun a b => by
        ext y
        change (Classical.choice (hE y.1 (hLW y.2))) (pv 0 L y.1 y.2 (a + b)) =
          (Classical.choice (hE y.1 (hLW y.2))) (pv 0 L y.1 y.2 a) +
            (Classical.choice (hE y.1 (hLW y.2))) (pv 0 L y.1 y.2 b)
        rw [map_add, map_add]
      map_smul' := fun r a => by
        ext y
        change (Classical.choice (hE y.1 (hLW y.2))) (pv 0 L y.1 y.2 (r • a)) =
          r • (Classical.choice (hE y.1 (hLW y.2))) (pv 0 L y.1 y.2 a)
        rw [map_smul, map_smul] }
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).mpr fun z hz => ?_
    rcases L.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · have : Subsingleton ((singularPair ℚ (∅ᶜ : Set M)).homology 0) := by
        rw [compl_empty]
        exact subsingleton_univ 0
      exact Subsingleton.elim _ _
    · have hy0 := mem_singleton_iff.mp (hLW hy)
      have h1 : Classical.choice (hE y (hLW hy)) (pv 0 L y hy z) = 0 :=
        congrArg (fun f : LocallyConstant ↥L ℚ => f ⟨y, hy⟩) hz
      have h2 : pv 0 L y hy z = 0 :=
        (Classical.choice (hE y (hLW hy))).injective (h1.trans (map_zero _).symm)
      have hL : L = {y} := Subset.antisymm
        (fun a ha => mem_singleton_iff.mpr ((mem_singleton_iff.mp (hLW ha)).trans hy0.symm))
        (singleton_subset_iff.mpr hy)
      subst hL
      unfold pv at h2
      rwa [rs_self] at h2
  have hsurj : Function.Surjective Φ := by
    intro a
    rcases L.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨0, by ext y; exact y.2.elim⟩
    · have hy0 := mem_singleton_iff.mp (hLW hy)
      have hL : L = {y} := Subset.antisymm
        (fun b hb => mem_singleton_iff.mpr ((mem_singleton_iff.mp (hLW hb)).trans hy0.symm))
        (singleton_subset_iff.mpr hy)
      subst hL
      refine ⟨(Classical.choice (hE y (hLW hy))).symm (a ⟨y, hy⟩), ?_⟩
      ext b
      obtain rfl : b = ⟨y, hy⟩ := Subsingleton.elim _ _
      change Classical.choice (hE y (hLW hy)) (pv 0 {y} y hy
        ((Classical.choice (hE y (hLW hy))).symm (a ⟨y, hy⟩))) = a ⟨y, hy⟩
      unfold pv
      rw [rs_self, LinearEquiv.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun z y => rfl⟩

/-- Local duality in every dimension. -/
theorem dual (n : ℕ) (hM : EucCharts n M) (x0 : M) :
    ∃ W : Set M, IsOpen W ∧ x0 ∈ W ∧ DualOn n W := by
  by_cases hn : n = 0
  · subst hn
    exact dual_zero hM x0
  · haveI : NeZero n := ⟨hn⟩
    exact dual_of_ne hM x0

end ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

end
