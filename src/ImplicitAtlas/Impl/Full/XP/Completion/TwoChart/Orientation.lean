import ImplicitAtlas.Impl.Full.XP.Completion.PCGluing.Basic

/-!
# The orientation line of a pure K-presheaf

If near a point there is a compatible family of chain maps from one complex `W` with
`H⁰(W) ≅ ℚ` which is an isomorphism on `H⁰` at every point, then `H⁰` of a pure K-presheaf
is the presheaf of locally constant rational functions there.
-/

open CategoryTheory CategoryTheory.Limits Set
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Impl.Full.XP.Completion.PCGluing (toHA pure_toHA resH_resH resH_self)

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.TwoChart

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The one point compact set. -/
abbrev pt (x : X) : KSet X := ⟨{x}, isCompact_singleton⟩

/-- A class in degree zero which vanishes at every point vanishes. -/
theorem zero_of_stalks (C : HA.KComplex ℚ X) (hC : HA.sheafH C 0) (K : KSet X)
    (h : (C.obj K).homology 0)
    (hstalk : ∀ (x : X) (hx : x ∈ K.1),
      HA.resH C 0 K (pt x) (singleton_subset_iff.2 hx) h = 0) : h = 0 := by
  classical
  obtain ⟨hempty, hglue, hcont⟩ := hC
  obtain ⟨L, hint, hKL, b, hb⟩ := (hcont K).1 h
  have local' : ∀ x : K.1, ∃ (M : KSet X) (g : M.1 ⊆ L.1), x.1 ∈ interior M.1 ∧
      HA.resH C 0 L M g b = 0 := by
    intro x
    have hxL : ({x.1} : Set X) ⊆ L.1 := singleton_subset_iff.2 (hKL x.2)
    have hxK : ({x.1} : Set X) ⊆ K.1 := singleton_subset_iff.2 x.2
    have hbx : HA.resH C 0 L (pt x.1) hxL b = 0 := by
      have e := resH_resH C 0 L K (pt x.1) hKL hxK b
      rw [hb] at e
      rw [← e]
      exact hstalk x.1 x.2
    obtain ⟨M, hM, g, hg⟩ := (hcont (pt x.1)).2 L
      (singleton_subset_iff.2 (hint x.2)) hxL b hbx
    exact ⟨M, g, singleton_subset_iff.1 hM, hg⟩
  choose M g hxM hM using local'
  obtain ⟨t, ht⟩ := K.2.elim_finite_subcover (fun x : K.1 => interior (M x).1)
    (fun _ => isOpen_interior) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxM _⟩)
  have hclosed : ∀ s : Finset K.1, IsClosed (⋃ x ∈ s, (M x).1) := fun s =>
    s.finite_toSet.isClosed_biUnion fun x _ => (M x).2.isClosed
  let part : Finset K.1 → KSet X := fun s => ⟨K.1 ∩ ⋃ x ∈ s, (M x).1, K.2.inter_right (hclosed s)⟩
  have step : ∀ s : Finset K.1, HA.resH C 0 K (part s) inter_subset_left h = 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have e : part ∅ = ⟨∅, isCompact_empty⟩ := Subtype.ext (by simp [part])
      have : Subsingleton ↥((C.obj (part ∅)).homology 0) := by
        rw [e]
        exact hempty
      exact Subsingleton.elim _ _
    | insert hx ih =>
      rename_i x s
      let B : KSet X := ⟨K.1 ∩ (M x).1, K.2.inter_right (M x).2.isClosed⟩
      let I : KSet X := ⟨(part s).1 ∩ B.1, (part s).2.inter_right B.2.isClosed⟩
      have hU : (part (insert x s)).1 = (part s).1 ∪ B.1 := by
        show K.1 ∩ (⋃ y ∈ insert x s, (M y).1) =
          (K.1 ∩ ⋃ y ∈ s, (M y).1) ∪ (K.1 ∩ (M x).1)
        rw [Finset.set_biUnion_insert, inter_union_distrib_left, union_comm]
      have ha : (part s).1 ⊆ (part (insert x s)).1 := hU ▸ subset_union_left
      have hbs : B.1 ⊆ (part (insert x s)).1 := hU ▸ subset_union_right
      have huniq := hglue (part s) B (part (insert x s)) I hU rfl ha hbs
        inter_subset_left inter_subset_right 0 0 (by rw [map_zero, map_zero])
      refine huniq.unique ⟨?_, ?_⟩ ⟨map_zero _, map_zero _⟩
      · rw [resH_resH]
        exact ih
      · rw [resH_resH]
        have hBM : B.1 ⊆ (M x).1 := inter_subset_right
        have hBK : B.1 ⊆ K.1 := inter_subset_left
        have e1 := resH_resH C 0 L K B hKL hBK b
        rw [hb] at e1
        have e2 := resH_resH C 0 L (M x) B (g x) hBM b
        rw [hM x, map_zero] at e2
        exact e1.trans e2.symm
  have hK : K.1 ⊆ (part t).1 := by
    intro y hy
    refine ⟨hy, ?_⟩
    have := ht hy
    simp only [mem_iUnion] at this ⊢
    obtain ⟨x, hx, hyx⟩ := this
    exact ⟨x, hx, interior_subset hyx⟩
  have e : part t = K := Subtype.ext (Subset.antisymm inter_subset_left hK)
  have hres := congrArg (HA.resH C 0 (part t) K hK) (step t)
  rwa [resH_resH, resH_self, map_zero] at hres

set_option maxHeartbeats 2000000 in
/-- The orientation line near `x` from a compatible family of sections. -/
theorem orient (F : KPresheaf X) (hF : F.isPure) (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U)
    (W : CochainComplex (ModuleCat.{0} ℚ) ℤ) (t : W.homology 0 ≃ₗ[ℚ] ℚ)
    (f : ∀ K : KSet X, K.1 ⊆ U → (W ⟶ F.obj K))
    (hf : ∀ (K L : KSet X) (h : L.1 ⊆ K.1) (g : K.1 ⊆ U), f K g ≫ F.res K L h = f L (h.trans g))
    (hpt : ∀ (y : X) (hy : y ∈ U), Function.Bijective
      (HomologicalComplex.homologyMap (f (pt y) (singleton_subset_iff.2 hy)) 0)) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ e : ∀ (K : KSet X), K.val ⊆ V → (F.obj K).homology 0 ≃ₗ[ℚ] LocallyConstant ↥K.val ℚ,
        ∀ (K L : KSet X) (h : L.val ⊆ K.val) (g : K.val ⊆ V)
          (z : (F.obj K).homology 0) (y : ↥L.val),
          e L (h.trans g) (HomologicalComplex.homologyMap (F.res K L h) 0 z) y =
            e K g z ⟨y.val, h y.property⟩ := by
  classical
  have hC : HA.sheafH (toHA F) 0 :=
    (ImplicitAtlas.Full.XP.purity_proved.1 (toHA F) (pure_toHA F hF)).2
  let C := toHA F
  let s : ∀ K : KSet X, K.1 ⊆ U → (ℚ →ₗ[ℚ] (C.obj K).homology 0) := fun K g =>
    (HomologicalComplex.homologyMap (f K g) 0).hom.comp t.symm.toLinearMap
  have sres : ∀ (K L : KSet X) (h : L.1 ⊆ K.1) (g : K.1 ⊆ U) (c : ℚ),
      HA.resH C 0 K L h (s K g c) = s L (h.trans g) c := by
    intro K L h g c
    show HomologicalComplex.homologyMap (F.res K L h) 0
      (HomologicalComplex.homologyMap (f K g) 0 (t.symm c)) =
        HomologicalComplex.homologyMap (f L (h.trans g)) 0 (t.symm c)
    rw [← hf K L h g, HomologicalComplex.homologyMap_comp]
    rfl
  have sb : ∀ (y : X) (hy : y ∈ U), Function.Bijective (s (pt y) (singleton_subset_iff.2 hy)) :=
    fun y hy => (hpt y hy).comp t.symm.bijective
  obtain ⟨lam, lam_s, s_lam⟩ : ∃ lam : ∀ (y : X), y ∈ U → ((C.obj (pt y)).homology 0 ≃ₗ[ℚ] ℚ),
      (∀ (y : X) (hy : y ∈ U) (c : ℚ), lam y hy (s (pt y) (singleton_subset_iff.2 hy) c) = c) ∧
      (∀ (y : X) (hy : y ∈ U) (w : (C.obj (pt y)).homology 0),
        s (pt y) (singleton_subset_iff.2 hy) (lam y hy w) = w) :=
    ⟨fun y hy => (LinearEquiv.ofBijective (s (pt y) (singleton_subset_iff.2 hy)) (sb y hy)).symm,
      fun y hy c => (LinearEquiv.ofBijective _ (sb y hy)).symm_apply_apply c,
      fun y hy w => (LinearEquiv.ofBijective _ (sb y hy)).apply_symm_apply w⟩
  let val : ∀ (K : KSet X), K.1 ⊆ U → (C.obj K).homology 0 → K.1 → ℚ := fun K g z y =>
    lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) (singleton_subset_iff.2 y.2) z)
  have loc : ∀ (K : KSet X) (g : K.1 ⊆ U) (z : (C.obj K).homology 0),
      IsLocallyConstant (val K g z) := by
    intro K g z
    rw [IsLocallyConstant.iff_exists_open]
    intro y0
    obtain ⟨L, hint, hKL, b, hb⟩ := (hC.2.2 K).1 z
    obtain ⟨N, hN, hyN, hNW⟩ := exists_compact_subset (isOpen_interior.inter hU)
      (show y0.1 ∈ interior L.1 ∩ U from ⟨hint y0.2, g y0.2⟩)
    let N' : KSet X := ⟨N, hN⟩
    have hNL : N'.1 ⊆ L.1 := fun y hy => interior_subset (hNW hy).1
    have hNU : N'.1 ⊆ U := fun y hy => (hNW hy).2
    obtain ⟨c, hc⟩ : ∃ c : ℚ, c = val K g z y0 := ⟨_, rfl⟩
    obtain ⟨dd, hdd⟩ : ∃ dd : (C.obj N').homology 0,
        dd = HA.resH C 0 L N' hNL b - s N' hNU c := ⟨_, rfl⟩
    have hy0N : ({y0.1} : Set X) ⊆ N'.1 := singleton_subset_iff.2 (interior_subset hyN)
    have hd : HA.resH C 0 N' (pt y0.1) hy0N dd = 0 := by
      rw [hdd, map_sub, resH_resH, sres, sub_eq_zero]
      have hy0K : ({y0.1} : Set X) ⊆ K.1 := singleton_subset_iff.2 y0.2
      have e := resH_resH C 0 L K (pt y0.1) hKL hy0K b
      rw [hb] at e
      rw [← e, hc]
      exact (s_lam y0.1 (g y0.2) _).symm
    obtain ⟨M, hM, gM, hMd⟩ := (hC.2.2 (pt y0.1)).2 N'
      (singleton_subset_iff.2 hyN) hy0N dd hd
    refine ⟨Subtype.val ⁻¹' interior M.1, isOpen_interior.preimage continuous_subtype_val,
      (show y0.1 ∈ interior M.1 from
        (show ({y0.1} : Set X) ⊆ interior M.1 from hM) rfl), fun y hy => ?_⟩
    have hyM : ({y.1} : Set X) ⊆ M.1 := singleton_subset_iff.2 (interior_subset hy)
    have hyN' : ({y.1} : Set X) ⊆ N'.1 := hyM.trans gM
    have hyK : ({y.1} : Set X) ⊆ K.1 := singleton_subset_iff.2 y.2
    have h0 : HA.resH C 0 N' (pt y.1) hyN' dd = 0 := by
      have e := resH_resH C 0 N' M (pt y.1) gM hyM dd
      rw [hMd, map_zero] at e
      exact e.symm
    rw [hdd, map_sub, resH_resH, sres, sub_eq_zero] at h0
    have e := resH_resH C 0 L K (pt y.1) hKL hyK b
    rw [hb] at e
    show lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) hyK z) = val K g z y0
    rw [← hc, e]
    exact (congrArg (lam y.1 (g y.2)) h0).trans (lam_s _ _ _)
  let E : ∀ (K : KSet X), K.1 ⊆ U → ((C.obj K).homology 0 →ₗ[ℚ] LocallyConstant ↥K.1 ℚ) :=
    fun K g =>
    { toFun := fun z => ⟨val K g z, loc K g z⟩
      map_add' := fun z w => by
        refine LocallyConstant.ext fun y => ?_
        show lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) _ (z + w)) =
          lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) _ z) +
            lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) _ w)
        rw [map_add, map_add]
      map_smul' := fun c z => by
        refine LocallyConstant.ext fun y => ?_
        show lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) _ (c • z)) =
          c • lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) _ z)
        rw [← map_smul]
        exact congrArg (lam y.1 (g y.2)) ((HA.resH C 0 K (pt y.1) _).hom.map_smul c z) }
  have Einj : ∀ K g, Function.Injective (E K g) := by
    intro K g
    rw [injective_iff_map_eq_zero]
    intro z hz
    refine zero_of_stalks C hC K z fun y hy => ?_
    have h1 : lam y (g hy) (HA.resH C 0 K (pt y) (singleton_subset_iff.2 hy) z) = 0 := by
      have e : E K g z ⟨y, hy⟩ =
          lam y (g hy) (HA.resH C 0 K (pt y) (singleton_subset_iff.2 hy) z) := rfl
      rw [← e, hz]
      rfl
    exact (lam y (g hy)).map_eq_zero_iff.1 h1
  have Esurj : ∀ K g, Function.Surjective (E K g) := by
    intro K g φ
    haveI : CompactSpace K.1 := isCompact_iff_compactSpace.1 K.2
    have hcl : ∀ S : Set ℚ, IsClosed (φ ⁻¹' S) := fun S =>
      isOpen_compl_iff.1 (φ.isLocallyConstant Sᶜ)
    let A : Finset ℚ → KSet X := fun T =>
      ⟨Subtype.val '' (φ ⁻¹' (T : Set ℚ)), (hcl _).isCompact.image continuous_subtype_val⟩
    have hAK : ∀ T, (A T).1 ⊆ K.1 := by
      rintro T _ ⟨u, -, rfl⟩
      exact u.2
    have hAU : ∀ T, (A T).1 ⊆ U := fun T => (hAK T).trans g
    have key : ∀ T : Finset ℚ, ∃ w : (C.obj (A T)).homology 0,
        ∀ (y : X) (hy : y ∈ (A T).1) (hyK : y ∈ K.1),
          HA.resH C 0 (A T) (pt y) (singleton_subset_iff.2 hy) w =
            s (pt y) (singleton_subset_iff.2 (g hyK)) (φ ⟨y, hyK⟩) := by
      intro T
      induction T using Finset.induction with
      | empty =>
        refine ⟨0, fun y hy => ?_⟩
        obtain ⟨u, hu, -⟩ := hy
        simp at hu
      | insert hc ih =>
        rename_i c T
        obtain ⟨w, hw⟩ := ih
        have hU' : (A (insert c T)).1 = (A T).1 ∪ (A {c}).1 := by
          show Subtype.val '' (φ ⁻¹' ((insert c T : Finset ℚ) : Set ℚ)) =
            Subtype.val '' (φ ⁻¹' (T : Set ℚ)) ∪ Subtype.val '' (φ ⁻¹' (({c} : Finset ℚ) : Set ℚ))
          rw [← image_union, ← preimage_union, Finset.coe_insert, Finset.coe_singleton,
            union_singleton]
        have hI : (A T).1 ∩ (A {c}).1 = ∅ := by
          refine eq_empty_iff_forall_not_mem.2 ?_
          rintro y ⟨⟨u, hu, rfl⟩, ⟨v, hv, e⟩⟩
          have : v = u := Subtype.ext e
          subst this
          have hv' : φ v = c := by simpa using hv
          exact hc (by rw [← hv']; exact hu)
        have ha : (A T).1 ⊆ (A (insert c T)).1 := hU' ▸ subset_union_left
        have hb' : (A {c}).1 ⊆ (A (insert c T)).1 := hU' ▸ subset_union_right
        obtain ⟨z, ⟨z1, z2⟩, -⟩ := hC.2.1 (A T) (A {c}) (A (insert c T))
          ⟨∅, isCompact_empty⟩ hU' hI.symm ha hb' (empty_subset _) (empty_subset _) w
          (s (A {c}) (hAU _) c) (@Subsingleton.elim _ hC.1 _ _)
        refine ⟨z, fun y hy hyK => ?_⟩
        rw [hU'] at hy
        rcases hy with hy | hy
        · have e := resH_resH C 0 (A (insert c T)) (A T) (pt y) ha (singleton_subset_iff.2 hy) z
          rw [z1] at e
          exact e.symm.trans (hw y hy hyK)
        · have e := resH_resH C 0 (A (insert c T)) (A {c}) (pt y) hb' (singleton_subset_iff.2 hy) z
          rw [z2, sres] at e
          have hφ : φ ⟨y, hyK⟩ = c := by
            obtain ⟨u, hu, rfl⟩ := hy
            simpa using hu
          rw [hφ]
          exact e.symm
    have hfin : (range φ).Finite := φ.range_finite
    obtain ⟨w, hw⟩ := key hfin.toFinset
    have hKT : K.1 ⊆ (A hfin.toFinset).1 := fun y hy =>
      ⟨⟨y, hy⟩, show φ ⟨y, hy⟩ ∈ (hfin.toFinset : Set ℚ) by
        rw [hfin.coe_toFinset]; exact mem_range_self _, rfl⟩
    refine ⟨HA.resH C 0 (A hfin.toFinset) K hKT w, LocallyConstant.ext fun y => ?_⟩
    show lam y.1 (g y.2) (HA.resH C 0 K (pt y.1) _ (HA.resH C 0 (A hfin.toFinset) K hKT w)) = φ y
    rw [resH_resH, hw y.1 (hKT y.2) y.2, lam_s]
  refine ⟨U, hU, hx, fun K g => LinearEquiv.ofBijective (E K g) ⟨Einj K g, Esurj K g⟩, ?_⟩
  intro K L h g z y
  show lam y.1 _ (HA.resH C 0 L (pt y.1) _ (HA.resH C 0 K L h z)) =
    lam y.1 _ (HA.resH C 0 K (pt y.1) _ z)
  rw [resH_resH]

end ImplicitAtlas.Impl.Full.XP.Completion.TwoChart
end
