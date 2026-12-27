import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push.Resolution

/-!
# Pardon Lemma A.4.8 for closed embeddings, on compact Čech cohomology

Arbitrary compact covers of `Y` are not refined by preimages of compact covers of `X`, so the
bijectivity is proved through a resolution: replace the sheaf on `Y` by the germ resolution
(Lemma A.4.18), where compact Čech cohomology computes global sections on both spaces
(Proposition A.4.14).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.Impl.AroundKernel
open scoped Topology Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push

set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]

/-! ## The stalk data of a sheaf and the augmentation -/

section Sheaf
variable (F : OpenModule R Y)

def pt (y : Y) : KSet Y := ⟨{y}, isCompact_singleton⟩

abbrev sm (y : Y) : Type := (alphaToCompact F).obj (pt y)

/-- The germs of a section at all points of its domain, zero elsewhere. -/
def germFam (U : Opens Y) : F.obj U →ₗ[R] (∀ y, sm F y) :=
  LinearMap.pi fun y =>
    if h : y ∈ U then (aroundι F U (pt y) (Set.singleton_subset_iff.2 h)).hom else 0

theorem germFam_of_mem (U : Opens Y) (a : F.obj U) (y : Y) (h : y ∈ U) :
    germFam F U a y = aroundι F U (pt y) (Set.singleton_subset_iff.2 h) a := by
  simp only [germFam, LinearMap.pi_apply, dif_pos h]
  rfl

/-- Sections around `K`, as families of germs near `K`. -/
def eps (K : KSet Y) : (alphaToCompact F).obj K ⟶ ModuleCat.of R (Germs R (sm F) K.1) :=
  colimit.desc (openAroundDiagram F K.1)
    { pt := ModuleCat.of R (Germs R (sm F) K.1)
      ι :=
        { app := fun U => ModuleCat.ofHom (germOf R (sm F) K.1 ∘ₗ germFam F U.unop.1)
          naturality := fun U V i => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro a
            have hle : V.unop.1 ≤ U.unop.1 := leOfHom i.unop
            show germOf R (sm F) K.1 (germFam F V.unop.1 (F.res U.unop.1 V.unop.1 hle a))
              = germOf R (sm F) K.1 (germFam F U.unop.1 a)
            refine (germOf_eq (R := R)).2 (Filter.eventually_of_mem
              (V.unop.1.2.mem_nhdsSet.2 V.unop.2) fun y hy => ?_)
            have hy' : y ∈ V.unop.1 := hy
            rw [germFam_of_mem F _ _ _ hy', germFam_of_mem F _ _ _ (hle hy')]
            exact congrArg (fun φ => φ.hom a)
              (res_aroundι F U.unop.1 V.unop.1 hle (pt y) (Set.singleton_subset_iff.2 hy')) } }

theorem eps_apply (K : KSet Y) (U : Opens Y) (h : K.1 ⊆ U.1) (a : F.obj U) :
    eps F K (aroundι F U K h a) = germOf R (sm F) K.1 (germFam F U a) := by
  show (colimit.ι (openAroundDiagram F K.1) (op ⟨U, h⟩) ≫ eps F K).hom a = _
  unfold eps
  rw [colimit.ι_desc]
  rfl

theorem around_surj (K : KSet Y) (x : (alphaToCompact F).obj K) :
    ∃ (U : Opens Y) (h : K.1 ⊆ U.1) (a : F.obj U), aroundι F U K h a = x :=
  exists_rep F K.1 x

theorem around_res (K L : KSet Y) (hKL : L.1 ⊆ K.1) (U : Opens Y) (h : K.1 ⊆ U.1)
    (a : F.obj U) :
    (alphaToCompact F).res K L hKL (aroundι F U K h a) = aroundι F U L (hKL.trans h) a :=
  congrArg (fun φ => φ.hom a) (aroundRes_ι F hKL (op ⟨U, h⟩))

theorem eps_res (K L : KSet Y) (hKL : L.1 ⊆ K.1) (x : (alphaToCompact F).obj K) :
    eps F L ((alphaToCompact F).res K L hKL x) = germRes hKL (eps F K x) := by
  obtain ⟨U, hU, a, rfl⟩ := around_surj F K x
  rw [around_res, eps_apply, eps_apply]
  rfl

theorem eps_injective (p : Y) (x : (alphaToCompact F).obj (pt p)) (hx : eps F (pt p) x = 0) :
    x = 0 := by
  obtain ⟨U, hU, a, rfl⟩ := around_surj F (pt p) x
  rw [eps_apply] at hx
  have h : ∀ᶠ y in 𝓝ˢ {p}, germFam F U a y = 0 := (germOf_eq_zero (R := R)).1 hx
  rw [nhdsSet_singleton] at h
  have hp : p ∈ U := hU rfl
  have := h.self_of_nhds
  rw [germFam_of_mem F U a p hp] at this
  exact this

/-- The zeroth level: stalks of `F`, a family being continuous if near the point it is the
family of germs of a section. -/
def lvl₀ : Level R Y where
  M := sm F
  S y := (LinearMap.range (eps F (pt y)).hom).comap (germOf R (sm F) {y})
  vanish y s hs := by
    show germOf R (sm F) {y} s ∈ LinearMap.range _
    rw [(germOf_eq_zero (R := R)).2 hs]
    exact zero_mem _

theorem diff_eps (K : KSet Y) (x : (alphaToCompact F).obj K) :
    (lvl₀ F).diff K.1 (eps F K x) = 0 := by
  obtain ⟨U, hU, a, rfl⟩ := around_surj F K x
  rw [eps_apply]
  show germOf R (lvl₀ F).nextM K.1 ((lvl₀ F).project (germFam F U a)) = 0
  refine (germOf_eq_zero (R := R)).2
    (Filter.eventually_of_mem (U.2.mem_nhdsSet.2 hU) fun y hy => ?_)
  refine (Submodule.Quotient.mk_eq_zero ((lvl₀ F).S y)).2 ?_
  show germOf R (sm F) {y} (germFam F U a) ∈ LinearMap.range (eps F (pt y)).hom
  exact ⟨aroundι F U (pt y) (Set.singleton_subset_iff.2 hy) a,
    eps_apply F (pt y) U (Set.singleton_subset_iff.2 hy) a⟩

theorem exact_zero (p : Y) (x : Germs R (sm F) {p}) (hx : (lvl₀ F).diff {p} x = 0) :
    ∃ z : (alphaToCompact F).obj (pt p), eps F (pt p) z = x := by
  obtain ⟨s, hs, rfl⟩ := (lvl₀ F).cocycle_rep p x hx
  exact hs

abbrev shf : KComplex R Y := moduleKComplex (alphaToCompact F)

abbrev res' : KComplex R Y := germComplex (lvl₀ F)

/-- The augmentation into the germ resolution. -/
def aug : KArrow (shf F) (res' F) where
  app K := HomologicalComplex.mkHomFromSingle (eps F K) (fun k hk => by
    obtain rfl : (0 : ℤ) + 1 = k := hk
    show eps F K ≫ (cpx (lvl₀ F) K.1).d 0 (0 + 1) = 0
    rw [cpx_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact diff_eps F K x)
  naturality K L h := by
    apply HomologicalComplex.from_single_hom_ext
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    show ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        ((alphaToCompact F).res K L h)).f 0 ≫ _ = _
    rw [HomologicalComplex.single_map_f_self, HomologicalComplex.mkHomFromSingle_f,
      HomologicalComplex.mkHomFromSingle_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact eps_res F K L h x

theorem aug_zero (K : KSet Y) (z : ((shf F).obj K).X 0) :
    (((aug F).app K).f 0).hom z = eps F K
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((alphaToCompact F).obj K)).hom z) := by
  have h : ((aug F).app K).f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((alphaToCompact F).obj K)).hom ≫ eps F K := by
    simp only [aug, HomologicalComplex.mkHomFromSingle_f]
  exact congrArg (fun φ => φ.hom z) h

/-- The augmentation is a quasi-isomorphism on every stalk. -/
theorem aug_stalk : stalkQuasiIso (aug F) := by
  intro p q
  show Function.Bijective (HomologicalComplex.homologyMap ((aug F).app (pt p)) q).hom
  have hG : ∀ i : ℤ, i ≠ 0 → Subsingleton (((shf F).obj (pt p)).X i) := fun i hi =>
    ⟨fun a b => by
      rw [NormLongExact.single_eq_zero _ _ i hi a, NormLongExact.single_eq_zero _ _ i hi b]⟩
  match q with
  | .negSucc n =>
    haveI := hG (Int.negSucc n) (by omega)
    haveI : Subsingleton (((res' F).obj (pt p)).X (Int.negSucc n)) :=
      obX_neg (lvl₀ F) _ _ (Int.negSucc_lt_zero n)
    haveI := homology_subsingleton ((shf F).obj (pt p)) (Int.negSucc n)
    haveI := homology_subsingleton ((res' F).obj (pt p)) (Int.negSucc n)
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  | .ofNat 0 =>
    refine SelfProof.homologyMap_bijective_of_elements ((aug F).app (pt p)) (-1) 0 1
      (by norm_num) (by norm_num) ?_ ?_
    · rintro z _ ⟨x, hx⟩
      haveI : Subsingleton (((res' F).obj (pt p)).X (-1)) := obX_neg (lvl₀ F) _ _ (by norm_num)
      haveI := hG (-1) (by norm_num)
      refine ⟨0, ?_⟩
      rw [map_zero]
      rw [Subsingleton.elim x 0, map_zero] at hx
      have h0 := (aug_zero F (pt p) z).symm.trans hx.symm
      have h1 := eps_injective F p _ h0
      have h2 := congrArg (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((alphaToCompact F).obj (pt p))).inv h1
      rw [map_zero] at h2
      exact (((congrArg (fun φ => φ.hom z) (HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℤ) 0 ((alphaToCompact F).obj (pt p))).hom_inv_id).symm.trans h2)).symm
    · intro x hx
      have hx' : (lvl₀ F).diff {p} x = 0 := by
        have e : (cpx (lvl₀ F) {p}).d 0 (0 + 1) = obd (lvl₀ F) {p} 0 := cpx_d _ _ _
        exact (congrArg (fun φ => φ.hom x) e).symm.trans hx
      obtain ⟨w, hw⟩ := exact_zero F p x hx'
      let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((alphaToCompact F).obj (pt p))
      refine ⟨e.inv w, 0, ?_, ?_⟩
      · exact NormLongExact.single_eq_zero _ _ 1 one_ne_zero _
      · rw [map_zero, zero_add]
        refine (aug_zero F (pt p) (e.inv w)).trans ?_
        have : e.hom (e.inv w) = w := congrArg (fun φ => φ.hom w) e.inv_hom_id
        rw [this, hw]
  | .ofNat (n+1) =>
    refine SelfProof.homologyMap_bijective_of_elements ((aug F).app (pt p)) (Int.ofNat n)
      (Int.ofNat (n+1)) (Int.ofNat (n+2)) rfl rfl ?_ ?_
    · rintro z _ _
      haveI := hG (Int.ofNat n + 1) (by simp; omega)
      haveI : Subsingleton (((shf F).obj (pt p)).X (Int.ofNat (n+1))) := hG _ (by simp; omega)
      refine ⟨0, ?_⟩
      exact Subsingleton.elim _ _
    · intro x hx
      have hx' : (lv (lvl₀ F) (n+1)).diff {p} x = 0 := by
        have e : (cpx (lvl₀ F) {p}).d (Int.ofNat (n+1)) (Int.ofNat (n+1) + 1)
            = obd (lvl₀ F) {p} (Int.ofNat (n+1)) := cpx_d _ _ _
        exact (congrArg (fun φ => φ.hom x) e).symm.trans hx
      obtain ⟨w, hw⟩ := (lv (lvl₀ F) n).exact_next p x hx'
      haveI : Subsingleton (((shf F).obj (pt p)).X (Int.ofNat (n+1))) := hG _ (by simp; omega)
      refine ⟨0, w, map_zero _, ?_⟩
      rw [map_zero, add_zero]
      have e : (cpx (lvl₀ F) {p}).d (Int.ofNat n) (Int.ofNat n + 1)
          = obd (lvl₀ F) {p} (Int.ofNat n) := cpx_d _ _ _
      exact (congrArg (fun φ => φ.hom w) e).trans hw

theorem shf_nice [T2Space Y] [CompactSpace Y] (hF : OpenSheafCondition F) : Nice (shf F) := by
  have h0 : shKOne (alphaToCompact F) :=
    ((ImplicitAtlas.Full.XP.SheafImages.sheaf_equivalence (R := R) (X := Y)).1 F hF).1
  refine module_nice _ h0 ?_ ?_
  · intro K x
    obtain ⟨U, hU, a, rfl⟩ := around_surj F K x
    obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between K.2 U.2 hU
    refine ⟨⟨L, hL⟩, hKL, hKL.trans interior_subset, aroundι F U ⟨L, hL⟩ hLU a, ?_⟩
    exact around_res F ⟨L, hL⟩ K _ U hLU a
  · intro K L hKL hsub x hx
    obtain ⟨U, hU, a, rfl⟩ := around_surj F L x
    rw [around_res] at hx
    obtain ⟨W, hW, hWU, h0'⟩ := (around_eq_zero_iff F K.1 U (hsub.trans hU) a).1 hx
    obtain ⟨N, hN, hKN, hNW⟩ := exists_compact_between K.2 (W.2.inter isOpen_interior)
      (Set.subset_inter hW hKL)
    have hNL : N ⊆ L.1 := fun y hy => interior_subset (hNW hy).2
    refine ⟨⟨N, hN⟩, hKN, hNL, ?_⟩
    rw [around_res]
    have hNW' : N ⊆ W.1 := fun y hy => (hNW hy).1
    have e := congrArg (fun φ => φ.hom a)
      (res_aroundι F U W hWU ⟨N, hN⟩ hNW')
    refine e.symm.trans ?_
    show aroundι F W ⟨N, hN⟩ hNW' (F.res U W hWU a) = 0
    rw [h0', map_zero]

end Sheaf

/-! ## Pushforward along a closed embedding -/

section Closed
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [T2Space Y]
  [CompactSpace Y] (f : C(Y, X)) (hf : Topology.IsClosedEmbedding f)

abbrev dK (G : KComplex R Y) : KComplex R X := directK f (preimage_isCompact f) G

include hf in
theorem exists_nbhd (K : KSet X) (V : Set Y) (hV : IsOpen V) (hKV : f ⁻¹' K.1 ⊆ V) :
    ∃ L : KSet X, K.1 ⊆ interior L.1 ∧ f ⁻¹' L.1 ⊆ V := by
  obtain ⟨O, hO, hOV⟩ := hf.isInducing.isOpen_iff.1 hV
  have hO' : IsOpen (O ∪ (Set.range f)ᶜ) := hO.union hf.isClosed_range.isOpen_compl
  have hKO : K.1 ⊆ O ∪ (Set.range f)ᶜ := by
    intro x hx
    by_cases h : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := h
      left
      have : y ∈ V := hKV hx
      rwa [← hOV] at this
    · exact Or.inr h
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between K.2 hO' hKO
  refine ⟨⟨L, hL⟩, hKL, fun y hy => ?_⟩
  rw [← hOV]
  exact (hLO hy).resolve_right fun h => h (Set.mem_range_self y)

include hf in
theorem Nice.direct {G : KComplex R Y} (hG : Nice G) : Nice (dK f G) where
  empty i := hG.empty i
  low K i hi := hG.low ⟨f ⁻¹' K.1, preimage_isCompact f K⟩ i hi
  surj K i a := by
    obtain ⟨L', hL', hsub, b, hb⟩ := hG.surj ⟨f ⁻¹' K.1, preimage_isCompact f K⟩ i a
    obtain ⟨L, hKL, hLL⟩ := exists_nbhd f hf K (interior L'.1) isOpen_interior hL'
    have hLL' : f ⁻¹' L.1 ⊆ L'.1 := hLL.trans interior_subset
    have hKLs : K.1 ⊆ L.1 := hKL.trans interior_subset
    refine ⟨L, hKL, hKLs, (G.res L' ⟨f ⁻¹' L.1, preimage_isCompact f L⟩ hLL').f i b, ?_⟩
    refine (res_res' G L' ⟨f ⁻¹' L.1, preimage_isCompact f L⟩
      ⟨f ⁻¹' K.1, preimage_isCompact f K⟩ hLL' (Set.preimage_mono hKLs) i b).trans ?_
    exact hb
  inj K L hKL hsub i b hb := by
    have hKL' : f ⁻¹' K.1 ⊆ interior (f ⁻¹' L.1) :=
      (Set.preimage_mono hKL).trans (preimage_interior_subset_interior_preimage f.continuous)
    obtain ⟨M, hM, hML, hM0⟩ := hG.inj ⟨f ⁻¹' K.1, preimage_isCompact f K⟩
      ⟨f ⁻¹' L.1, preimage_isCompact f L⟩ hKL' (Set.preimage_mono hsub) i b hb
    obtain ⟨O, hO, hOV⟩ := hf.isInducing.isOpen_iff.1 (isOpen_interior (s := M.1))
    have hO' : IsOpen (O ∪ (Set.range f)ᶜ) := hO.union hf.isClosed_range.isOpen_compl
    have hKO : K.1 ⊆ (O ∪ (Set.range f)ᶜ) ∩ interior L.1 := by
      refine Set.subset_inter (fun x hx => ?_) hKL
      by_cases h : x ∈ Set.range f
      · obtain ⟨y, rfl⟩ := h
        left
        have : y ∈ interior M.1 := hM hx
        rwa [← hOV] at this
      · exact Or.inr h
    obtain ⟨N, hN, hKN, hNO⟩ := exists_compact_between K.2 (hO'.inter isOpen_interior) hKO
    have hNL : N ⊆ L.1 := fun x hx => interior_subset (hNO hx).2
    have hNM : f ⁻¹' N ⊆ M.1 := by
      intro y hy
      have h1 : f y ∈ O := (hNO hy).1.resolve_right fun h => h (Set.mem_range_self y)
      have h2 : y ∈ interior M.1 := by
        rw [← hOV]
        exact h1
      exact interior_subset h2
    refine ⟨⟨N, hN⟩, hKN, hNL, ?_⟩
    have e := res_res' G ⟨f ⁻¹' L.1, preimage_isCompact f L⟩ M
      ⟨f ⁻¹' N, preimage_isCompact f ⟨N, hN⟩⟩ hML hNM i b
    refine e.symm.trans ?_
    rw [hM0, map_zero]

theorem direct_mv {G : KComplex R Y} (hG : mvDescent G) : mvDescent (dK f G) := by
  intro A B U I hU hI ha hb ia ib
  exact hG ⟨f ⁻¹' A.1, preimage_isCompact f A⟩ ⟨f ⁻¹' B.1, preimage_isCompact f B⟩
    ⟨f ⁻¹' U.1, preimage_isCompact f U⟩ ⟨f ⁻¹' I.1, preimage_isCompact f I⟩
    (by show f ⁻¹' U.1 = f ⁻¹' A.1 ∪ f ⁻¹' B.1; rw [hU]; rfl)
    (by show f ⁻¹' I.1 = f ⁻¹' A.1 ∩ f ⁻¹' B.1; rw [hI]; rfl)
    (Set.preimage_mono ha) (Set.preimage_mono hb) (Set.preimage_mono ia)
    (Set.preimage_mono ib)

def dArrow {G H : KComplex R Y} (u : KArrow G H) : KArrow (dK f G) (dK f H) :=
  (directKFunctor R f (preimage_isCompact f)).map u

include hf in
theorem direct_stalk {G H : KComplex R Y} (u : KArrow G H) (hu : stalkQuasiIso u)
    (hG : Nice G) (hH : Nice H) : stalkQuasiIso (dArrow f u) := by
  intro x q
  have key : ∀ K : KSet Y, K.1 = f ⁻¹' {x} →
      Function.Bijective (HomologicalComplex.homologyMap (u.app K) q) := by
    intro K hK
    by_cases hx : x ∈ Set.range f
    · obtain ⟨p, rfl⟩ := hx
      have e : K = pt p := Subtype.ext (by
        rw [hK]
        ext y
        exact ⟨fun h => hf.injective h, fun h => congrArg f h⟩)
      subst e
      exact hu p q
    · have e : K = ⟨∅, isCompact_empty⟩ := Subtype.ext (by
        rw [hK]
        ext y
        exact ⟨fun h => hx ⟨y, h⟩, fun h => h.elim⟩)
      subst e
      haveI := hG.empty q
      haveI := hH.empty q
      haveI := homology_subsingleton (G.obj ⟨∅, isCompact_empty⟩) q
      haveI := homology_subsingleton (H.obj ⟨∅, isCompact_empty⟩) q
      exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  exact key ⟨f ⁻¹' {x}, preimage_isCompact f ⟨{x}, isCompact_singleton⟩⟩ rfl

/-! ## Pullback on Čech cohomology -/

theorem cover_rep {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (G : KComplex R Z) (q : ℤ) (z : CompactCech.compactCechH G q) :
    ∃ (n : ℕ) (C : CompactCover Z n) (h : (CompactCech.compactTotal C G).homology q),
      z = (CompactCech.refinementRelations G q).mkQ (CompactCech.coverIn G q C h) := by
  obtain ⟨i, x, hx⟩ := (NormConeSeq.coverSys G q).exists_rep (NormConeSeq.eqvH G q z)
  refine ⟨i.1, i.2, x, ?_⟩
  refine Eq.trans ?_ (NormConeSeq.eqvH_symm_ι G q i x)
  rw [← hx, LinearEquiv.symm_apply_apply]

theorem pullback_augment (I : KComplex R Y) (q : ℤ)
    (x : (I.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    CompactCech.pullback f I q (CompactCech.augment (dK f I) q x) = CompactCech.augment I q x := by
  have h1 := CompactCech.cechAugmentH_cover (dK f I) (trivialCover X) q x
  have h2 := CompactCech.cechAugmentH_cover I (CompactCech.pullCover f (trivialCover X)) q x
  refine (congrArg (CompactCech.pullback f I q) h1).trans ((CompactCech.pullback_in f I q _ _).trans ?_)
  refine Eq.trans ?_ h2.symm
  have e : CompactCech.cechAugmentation (trivialCover X) (dK f I) ≫ CompactCech.pullbackTotal f (trivialCover X) I
      = CompactCech.cechAugmentation (CompactCech.pullCover f (trivialCover X)) I := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl
  refine congrArg (fun t => (CompactCech.refinementRelations I q).mkQ
    (CompactCech.coverIn I q (CompactCech.pullCover f (trivialCover X)) t)) ?_
  rw [← e, HomologicalComplex.homologyMap_comp]
  rfl

theorem pullback_coefficient {G I : KComplex R Y} (u : KArrow G I) (q : ℤ)
    (z : CompactCech.compactCechH (dK f G) q) :
    CompactCech.pullback f I q (CompactCech.coefficient (dArrow f u) q z) = CompactCech.coefficient u q (CompactCech.pullback f G q z) := by
  obtain ⟨n, C, h, rfl⟩ := cover_rep (dK f G) q z
  refine (congrArg (CompactCech.pullback f I q) (CompactCech.cechHMap_in (dArrow f u) C q h)).trans
    ((CompactCech.pullback_in f I q C _).trans ?_)
  refine Eq.trans ?_ (congrArg (CompactCech.coefficient u q) (CompactCech.pullback_in f G q C h)).symm
  refine Eq.trans ?_ (CompactCech.cechHMap_in u (CompactCech.pullCover f C) q _).symm
  have e : CompactCech.cechCoeffMap C (dArrow f u) ≫ CompactCech.pullbackTotal f C I
      = CompactCech.pullbackTotal f C G ≫ CompactCech.cechCoeffMap (CompactCech.pullCover f C) u := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    rfl
  refine congrArg (fun t => (CompactCech.refinementRelations I q).mkQ
    (CompactCech.coverIn I q (CompactCech.pullCover f C) t)) ?_
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (CompactCech.cechCoeffMap C (dArrow f u)) (CompactCech.pullbackTotal f C I) q) h).symm.trans ?_
  rw [e, HomologicalComplex.homologyMap_comp]
  rfl

include hf in
theorem pullback_bijective (F : OpenModule R Y) (hF : OpenSheafCondition F) (q : ℤ) :
    Function.Bijective (CompactCech.pullback f (shf F) q) := by
  have nG := shf_nice F hF
  have nI : Nice (res' F) := germComplex_nice (lvl₀ F)
  have nGX := Nice.direct f hf nG
  have nIX := Nice.direct f hf nI
  have cY : Function.Bijective (CompactCech.coefficient (aug F) q) :=
    ImplicitAtlas.Full.XP.cech_norm_stalkwise R Y (shf F) (res' F) nG.emptyDescent
      nI.emptyDescent nG.compactContinuity nI.compactContinuity nG.lowerVanishing
      nI.lowerVanishing (aug F) (aug_stalk F) q
  have cX : Function.Bijective (CompactCech.coefficient (dArrow f (aug F)) q) :=
    ImplicitAtlas.Full.XP.cech_norm_stalkwise R X (dK f (shf F)) (dK f (res' F))
      nGX.emptyDescent nIX.emptyDescent nGX.compactContinuity nIX.compactContinuity
      nGX.lowerVanishing nIX.lowerVanishing (dArrow f (aug F))
      (direct_stalk f hf (aug F) (aug_stalk F) nG nI) q
  have mvI : mvDescent (res' F) := germComplex_mv (lvl₀ F)
  have aY : Function.Bijective (CompactCech.augment (res' F) q) :=
    (ImplicitAtlas.Full.XP.cech_norm_self R Y).1 (res' F) nI.emptyDescent mvI q
  have aX : Function.Bijective (CompactCech.augment (dK f (res' F)) q) :=
    (ImplicitAtlas.Full.XP.cech_norm_self R X).1 (dK f (res' F)) nIX.emptyDescent
      (direct_mv f mvI) q
  have pI : Function.Bijective (CompactCech.pullback f (res' F) q) := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := aX.2 a
      obtain ⟨y, rfl⟩ := aX.2 b
      rw [pullback_augment, pullback_augment] at hab
      exact congrArg _ (aY.1 hab)
    · intro b
      obtain ⟨x, rfl⟩ := aY.2 b
      exact ⟨CompactCech.augment (dK f (res' F)) q x, pullback_augment f (res' F) q x⟩
  constructor
  · intro a b hab
    apply cX.1
    apply pI.1
    rw [pullback_coefficient, pullback_coefficient, hab]
  · intro b
    obtain ⟨c, hc⟩ := pI.2 (CompactCech.coefficient (aug F) q b)
    obtain ⟨a, rfl⟩ := cX.2 c
    refine ⟨a, cY.1 ?_⟩
    rw [← pullback_coefficient, hc]

/-! ## Comparison of `α (f_* F)` with `f_* (α F)` -/

variable (F : OpenModule R Y)

theorem preimage_apply (S : Set X) (U : Opens X) (hU : S ⊆ U.1)
    (a : (directOpen f F).obj U) :
    aroundPreimage f F S (colimit.ι (openAroundDiagram (directOpen f F) S) (op ⟨U, hU⟩) a)
      = colimit.ι (openAroundDiagram F (f ⁻¹' S))
          (op ⟨⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩, Set.preimage_mono hU⟩) a := by
  show (colimit.ι (openAroundDiagram (directOpen f F) S) (op ⟨U, hU⟩)
    ≫ aroundPreimage f F S).hom a = _
  unfold aroundPreimage
  rw [colimit.ι_desc]
  rfl

theorem aroundRes_apply (G : OpenModule R X) {S T : Set X} (h : T ⊆ S) (U : Opens X)
    (hU : S ⊆ U.1) (a : G.obj U) :
    aroundRes G h (colimit.ι (openAroundDiagram G S) (op ⟨U, hU⟩) a)
      = colimit.ι (openAroundDiagram G T) (op ⟨U, h.trans hU⟩) a :=
  congrArg (fun φ => φ.hom a) (aroundRes_ι G h (op ⟨U, hU⟩))

theorem preimage_res {S T : Set X} (h : T ⊆ S) :
    aroundRes (directOpen f F) h ≫ aroundPreimage f F T
      = aroundPreimage f F S ≫ aroundRes F (Set.preimage_mono h) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨U, hU, a, rfl⟩ := exists_rep (directOpen f F) S x
  show aroundPreimage f F T (aroundRes (directOpen f F) h
      (colimit.ι (openAroundDiagram (directOpen f F) S) (op ⟨U, hU⟩) a))
    = aroundRes F (Set.preimage_mono h) (aroundPreimage f F S
      (colimit.ι (openAroundDiagram (directOpen f F) S) (op ⟨U, hU⟩) a))
  rw [aroundRes_apply, preimage_apply, preimage_apply, aroundRes_apply]

include hf in
theorem preimage_bijective (S : Set X) : Function.Bijective (aroundPreimage f F S) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨U, hU, a, rfl⟩ := exists_rep (directOpen f F) S z
    rw [preimage_apply] at hz
    obtain ⟨V, hV, hVU, h0⟩ := (around_eq_zero_iff F (f ⁻¹' S) _ (Set.preimage_mono hU) a).1 hz
    let W : Opens X := ⟨(f '' (V.1 : Set Y)ᶜ)ᶜ,
      (hf.isClosedMap _ V.2.isClosed_compl).isOpen_compl⟩
    have hSW : S ⊆ (U ⊓ W).1 := by
      intro x hx
      refine ⟨hU hx, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hy (hV hx)
    refine (around_eq_zero_iff (directOpen f F) S U hU a).2 ⟨U ⊓ W, hSW, inf_le_left, ?_⟩
    have hWV : (⟨f ⁻¹' (U ⊓ W).1, (U ⊓ W).2.preimage f.continuous⟩ : Opens Y) ≤ V := by
      intro y hy
      by_contra hyV
      exact hy.2 ⟨y, hyV, rfl⟩
    have e := congrArg (fun φ => φ.hom a) (F.res_comp _ V _ hVU hWV)
    refine e.symm.trans ?_
    show F.res V _ hWV (F.res _ V hVU a) = 0
    rw [h0, map_zero]
  · intro z
    obtain ⟨V, hV, a, rfl⟩ := exists_rep F (f ⁻¹' S) z
    let U : Opens X := ⟨(f '' (V.1 : Set Y)ᶜ)ᶜ,
      (hf.isClosedMap _ V.2.isClosed_compl).isOpen_compl⟩
    have hSU : S ⊆ U.1 := by
      intro x hx
      rintro ⟨y, hy, rfl⟩
      exact hy (hV hx)
    have hUV : (⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩ : Opens Y) ≤ V := by
      intro y hy
      by_contra hyV
      exact hy ⟨y, hyV, rfl⟩
    refine ⟨colimit.ι (openAroundDiagram (directOpen f F) S) (op ⟨U, hSU⟩)
      (F.res V _ hUV a), ?_⟩
    rw [preimage_apply]
    exact around_ι_res F (f ⁻¹' S) hV (Set.preimage_mono hSU) hUV a

/-- `α (f_* F) → f_* (α F)`. -/
def theta : KArrow (moduleKComplex (alphaToCompact (directOpen f F))) (dK f (shf F)) where
  app K := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (aroundPreimage f F K.1)
  naturality K L h := by
    show (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (aroundRes (directOpen f F) h) ≫
        (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (aroundPreimage f F L.1)
      = (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (aroundPreimage f F K.1) ≫
        (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (aroundRes F (Set.preimage_mono h))
    rw [← Functor.map_comp, ← Functor.map_comp, preimage_res]

include hf in
theorem theta_bijective (q : ℤ) : Function.Bijective (CompactCech.coefficient (theta f F) q) := by
  refine ImplicitAtlas.Full.XP.cech_norm_quasi_iso R X _ _ (theta f F) (fun K i => ?_) q
  haveI : IsIso (aroundPreimage f F K.1) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (preimage_bijective f hf F K.1)
  haveI : IsIso ((theta f F).app K) :=
    inferInstanceAs (IsIso ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
      (aroundPreimage f F K.1)))
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap ((theta f F).app K) i)).1 inferInstance

/-- The bijection `Ȟ^q(X; f_* F) → Ȟ^q(Y; F)`. -/
def psi (q : ℤ) : CompactCech.compactCechH (moduleKComplex (alphaToCompact (directOpen f F))) q →ₗ[R]
    CompactCech.compactCechH (shf F) q :=
  CompactCech.pullback f (shf F) q ∘ₗ CompactCech.coefficient (theta f F) q

def totalMap {n : ℕ} (C : CompactCover X n) :
    CompactCech.compactTotal C (moduleKComplex (alphaToCompact (directOpen f F))) ⟶
      CompactCech.compactTotal (CompactCech.pullCover f C) (shf F) :=
  CompactCech.cechCoeffMap C (theta f F) ≫ CompactCech.pullbackTotal f C (shf F)

theorem psi_in (q : ℤ) {n : ℕ} (C : CompactCover X n)
    (h : (CompactCech.compactTotal C (moduleKComplex (alphaToCompact (directOpen f F)))).homology q) :
    psi f F q ((CompactCech.refinementRelations _ q).mkQ (CompactCech.coverIn _ q C h)) =
      (CompactCech.refinementRelations _ q).mkQ (CompactCech.coverIn _ q (CompactCech.pullCover f C)
        (HomologicalComplex.homologyMap (totalMap f F C) q h)) := by
  refine (congrArg (CompactCech.pullback f (shf F) q) (CompactCech.cechHMap_in (theta f F) C q h)).trans
    ((CompactCech.pullback_in f (shf F) q C _).trans ?_)
  have e := congrArg (fun φ => φ.hom h)
    (HomologicalComplex.homologyMap_comp (CompactCech.cechCoeffMap C (theta f F))
      (CompactCech.pullbackTotal f C (shf F)) q)
  exact congrArg (fun t => (CompactCech.refinementRelations (shf F) q).mkQ
    (CompactCech.coverIn (shf F) q (CompactCech.pullCover f C) t)) e.symm

theorem homology_cycles {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (η : (CompactCech.compactTotal C (moduleKComplex (alphaToCompact (directOpen f F)))).cycles q) :
    HomologicalComplex.homologyMap (totalMap f F C) q
        ((CompactCech.compactTotal C _).homologyπ q η) =
      (CompactCech.compactTotal (CompactCech.pullCover f C) (shf F)).homologyπ q
        (HomologicalComplex.cyclesMap (totalMap f F C) q η) :=
  congrArg (fun φ => φ.hom η) (HomologicalComplex.homologyπ_naturality (totalMap f F C) q)

theorem cycles_i {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (η : (CompactCech.compactTotal C (moduleKComplex (alphaToCompact (directOpen f F)))).cycles q) :
    (CompactCech.compactTotal (CompactCech.pullCover f C) (shf F)).iCycles q
        (HomologicalComplex.cyclesMap (totalMap f F C) q η) =
      (totalMap f F C).f q ((CompactCech.compactTotal C _).iCycles q η) :=
  congrArg (fun φ => φ.hom η) (HomologicalComplex.cyclesMap_i (totalMap f F C) q)

theorem push_of (q : ℤ)
    (a' : CompactCech.compactCechH (moduleKComplex (alphaToCompact (directOpen f F))) q) :
    PushCorresponds f F q a' (psi f F q a') := by
  obtain ⟨n, C, h, rfl⟩ := cover_rep _ q a'
  obtain ⟨η, rfl⟩ := SelfProof.homologyπ_surj q h
  refine ⟨n, C, η, HomologicalComplex.cyclesMap (totalMap f F C) q η, ?_, rfl, ?_⟩
  · intro p T
    exact congrArg (fun w : CompactCech.CechGraded (CompactCech.pullCover f C) (shf F) q => w p T) (cycles_i f F C q η)
  · exact (psi_in f F q C _).trans (congrArg (fun t => (CompactCech.refinementRelations (shf F) q).mkQ
      (CompactCech.coverIn (shf F) q (CompactCech.pullCover f C) t)) (homology_cycles f F C q η))

theorem eq_of_push (q : ℤ)
    (a' : CompactCech.compactCechH (moduleKComplex (alphaToCompact (directOpen f F))) q)
    (a : CompactCech.compactCechH (shf F) q) (h : PushCorresponds f F q a' a) : a = psi f F q a' := by
  obtain ⟨n, C, η, η', hη, rfl, rfl⟩ := h
  have e : η' = HomologicalComplex.cyclesMap (totalMap f F C) q η := by
    apply SelfProof.iCycles_inj q
    refine Eq.trans ?_ (cycles_i f F C q η).symm
    refine funext fun p => funext fun T => ?_
    exact hη p T
  refine Eq.trans ?_ (psi_in f F q C _).symm
  subst e
  exact congrArg (fun t => (CompactCech.refinementRelations (shf F) q).mkQ
    (CompactCech.coverIn (shf F) q (CompactCech.pullCover f C) t)) (homology_cycles f F C q η).symm

include hf in
theorem psi_bijective (hF : OpenSheafCondition F) (q : ℤ) :
    Function.Bijective (psi f F q) :=
  (pullback_bijective f hf F hF q).comp (theta_bijective f hf F q)

end Closed

/-- **Pardon, Lemma A.4.8** for closed embeddings, on compact covers. -/
theorem proved (R : Type) [CommRing R] : PushCorrespondenceStatement (R := R) := by
  intro X Y _ _ _ _ _ _ f hf F hF q
  have hψ := psi_bijective f hf F hF q
  refine ⟨fun a' => ⟨psi f F q a', push_of f F q a', fun a h => eq_of_push f F q a' a h⟩,
    fun a => ?_⟩
  obtain ⟨a', ha'⟩ := hψ.2 a
  refine ⟨a', ha' ▸ push_of f F q a', fun b hb => hψ.1 ?_⟩
  rw [ha', ← eq_of_push f F q b a hb]

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push
end
