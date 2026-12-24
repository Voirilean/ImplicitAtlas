import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

/-!
# Regression file for `FIX_HA_CECH_EMPTY_NORMALIZATION`

Pardon's Defs A.1.1, A.1.4, A.2.5 and A.4.10 keep all finite intersections, including the empty
one, so a K-presheaf has a value on `∅`.  The statements of A.4.16–A.4.18 and A.4.20 were locked
without the hypotheses (ShK 1) `F(∅) = 0` resp. (hShK 1) `emptyDescent F` that the text of
A.4.16–A.4.18 uses.  This file keeps the machine-checked counterexamples against the *old*
statements (`X = Bool`, `R = ℚ`, `G(∅) = ℚ` and `G = 0` elsewhere, `Ȟ^1(Bool; G) ≠ 0`) and shows
that the new hypotheses exclude exactly this example.  The four `*StatementOld` definitions below
are verbatim copies of the statements as locked before the fix; the current statements in
`Specs/Full/HA/CompactCechComparison.lean` carry the additional hypotheses.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical DirectSum

namespace ImplicitAtlas.Full.HA.CompactCech.EmptyNormalizationRegression

/-! ## Element-level criteria for cohomology of complexes of modules

Inlined from the former `CompactBasics.Homology` (Mathlib only). -/

section Homology
variable {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℤ}

private theorem next_of (j k : ℤ) (h : j + 1 = k) : (ComplexShape.up ℤ).next j = k :=
  (ComplexShape.up ℤ).next_eq' h

private theorem prev_of (i j : ℤ) (h : i + 1 = j) : (ComplexShape.up ℤ).prev j = i :=
  (ComplexShape.up ℤ).prev_eq' h

theorem iCycles_inj (j : ℤ) : Function.Injective (K.iCycles j).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem homologyπ_surj (j : ℤ) : Function.Surjective (K.homologyπ j).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem d_iCycles (j k : ℤ) (c : K.cycles j) : K.d j k ((K.iCycles j).hom c) = 0 :=
  congrArg (fun f : K.cycles j ⟶ K.X k => f.hom c) (K.iCycles_d j k)

/-- The cycle defined by a cocycle. -/
def mkCyc (j k : ℤ) (h : j + 1 = k) (z : K.X j) (hz : K.d j k z = 0) : K.cycles j :=
  (K.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X j) z)) k (next_of j k h)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change K.d j k ((1 : R) • z) = 0
      rw [one_smul]
      exact hz)).hom (1 : R)

theorem iCycles_mkCyc (j k : ℤ) (h : j + 1 = k) (z : K.X j) (hz : K.d j k z = 0) :
    (K.iCycles j).hom (mkCyc j k h z hz) = z := by
  have := congrArg (fun f : ModuleCat.of R R ⟶ K.X j => f.hom (1 : R))
    (K.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X j) z)) k (next_of j k h)
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        change K.d j k ((1 : R) • z) = 0
        rw [one_smul]
        exact hz))
  refine this.trans ?_
  change (1 : R) • z = z
  exact one_smul _ _

theorem homologyπ_eq_zero_iff (i j : ℤ) (h : i + 1 = j) (c : K.cycles j) :
    (K.homologyπ j).hom c = 0 ↔ ∃ x : K.X i, (K.iCycles j).hom c = K.d i j x := by
  have hi := prev_of i j h
  have ex : (ShortComplex.mk (K.toCycles i j) (K.homologyπ j)
      (K.toCycles_comp_homologyπ i j)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i j hi)
  have hc : ∀ x : K.X i, (K.iCycles j).hom ((K.toCycles i j).hom x) = K.d i j x := fun x =>
    congrArg (fun f : K.X i ⟶ K.X j => f.hom x) (K.toCycles_i i j)
  constructor
  · intro h0
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex c h0
    refine ⟨x, ?_⟩
    rw [← hc x]
    exact congrArg (K.iCycles j).hom hx.symm
  · rintro ⟨x, hx⟩
    have : c = (K.toCycles i j).hom x := iCycles_inj j (by rw [hc]; exact hx)
    rw [this]
    exact congrArg (fun f : K.X i ⟶ K.homology j => f.hom x) (K.toCycles_comp_homologyπ i j)

theorem exists_mkCyc (j k : ℤ) (h : j + 1 = k) (s : K.homology j) :
    ∃ (z : K.X j) (hz : K.d j k z = 0), s = (K.homologyπ j).hom (mkCyc j k h z hz) := by
  obtain ⟨c, rfl⟩ := homologyπ_surj j s
  refine ⟨(K.iCycles j).hom c, d_iCycles j k c, ?_⟩
  congr 1
  exact iCycles_inj j (iCycles_mkCyc _ _ _ _ _).symm

theorem map_cocycle (f : K ⟶ L) (j k : ℤ) (z : K.X j) (hz : K.d j k z = 0) :
    L.d j k (f.f j z) = 0 := by
  have := congrArg (fun g : K.X j ⟶ L.X k => g.hom z) (f.comm j k)
  change L.d j k (f.f j z) = f.f k (K.d j k z) at this
  rw [this, hz, map_zero]

theorem homologyMap_mkCyc (f : K ⟶ L) (j k : ℤ) (h : j + 1 = k) (z : K.X j)
    (hz : K.d j k z = 0) :
    (HomologicalComplex.homologyMap f j).hom ((K.homologyπ j).hom (mkCyc j k h z hz)) =
      (L.homologyπ j).hom (mkCyc j k h (f.f j z) (map_cocycle f j k z hz)) := by
  have h1 := congrArg (fun g : K.cycles j ⟶ L.homology j => g.hom (mkCyc j k h z hz))
    (HomologicalComplex.homologyπ_naturality f j)
  refine h1.trans ?_
  change (L.homologyπ j).hom ((HomologicalComplex.cyclesMap f j).hom (mkCyc j k h z hz)) = _
  congr 1
  apply iCycles_inj j
  rw [iCycles_mkCyc]
  have h2 := congrArg (fun g : K.cycles j ⟶ L.X j => g.hom (mkCyc j k h z hz))
    (HomologicalComplex.cyclesMap_i f j)
  refine h2.trans ?_
  change f.f j ((K.iCycles j).hom (mkCyc j k h z hz)) = _
  rw [iCycles_mkCyc]

theorem eq_zero_of_isZero {M : ModuleCat.{0} R} (h : IsZero M) (x : M) : x = 0 :=
  congrArg (fun f : M ⟶ M => f x) (h.eq_of_src (𝟙 M) 0)

end Homology

/-! ## Degree-zero equivalence: (hShK 1) for `moduleKComplex G` is (ShK 1) for `G`

`moduleKComplex G` is concentrated in degree zero, so its empty-descent condition (hShK 1) of
Def A.2.5 — acyclicity of `(moduleKComplex G)(∅)` — holds iff `G(∅) = 0`, i.e. (ShK 1) of
Def A.1.1.  This is the bridge between the two new hypotheses. -/

section DegreeZero
variable (R X : Type) [CommRing R] [TopologicalSpace X] (G : CompactModule R X)

/-- The identification of the degree-zero part of `(moduleKComplex G)(K)` with `G(K)`. -/
def modIso (K : KSet X) : ((moduleKComplex G).obj K).X 0 ≅ G.obj K :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)

theorem isZero_single_X_of_ne (K : KSet X) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((moduleKComplex G).obj K).X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (G.obj K) i hi

theorem isZero_single_X_zero (K : KSet X) (h : Subsingleton (G.obj K)) :
    IsZero (((moduleKComplex G).obj K).X 0) := by
  haveI := h
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (modIso R X G K)

/-- **Degree-zero equivalence**: the complex `moduleKComplex G` satisfies (hShK 1) iff `G` satisfies
(ShK 1). -/
theorem emptyDescent_moduleKComplex_iff : emptyDescent (moduleKComplex G) ↔ shKOne G := by
  constructor
  · intro h
    show Subsingleton (G.obj ⟨∅, isCompact_empty⟩)
    refine ⟨fun a b => ?_⟩
    have key : ∀ c : G.obj ⟨∅, isCompact_empty⟩,
        (modIso R X G ⟨∅, isCompact_empty⟩).inv c = 0 := by
      intro c
      obtain ⟨y, hy⟩ := h 0 ((modIso R X G ⟨∅, isCompact_empty⟩).inv c)
        (eq_zero_of_isZero (isZero_single_X_of_ne R X G _ (0 + 1) (by omega)) _)
      simp only [eq_zero_of_isZero (isZero_single_X_of_ne R X G _ (0 - 1) (by omega)) y, map_zero]
        at hy
      exact hy.symm
    calc a = (modIso R X G ⟨∅, isCompact_empty⟩).hom
          ((modIso R X G ⟨∅, isCompact_empty⟩).inv a) :=
        ((modIso R X G ⟨∅, isCompact_empty⟩).inv_hom_id_apply a).symm
      _ = (modIso R X G ⟨∅, isCompact_empty⟩).hom
          ((modIso R X G ⟨∅, isCompact_empty⟩).inv b) := by
        rw [key a, key b]
      _ = b := (modIso R X G ⟨∅, isCompact_empty⟩).inv_hom_id_apply b
  · intro h q z hz
    refine ⟨0, ?_⟩
    have hz0 : z = 0 := by
      by_cases hq : q = 0
      · subst hq
        exact eq_zero_of_isZero (isZero_single_X_zero R X G _ h) z
      · exact eq_zero_of_isZero (isZero_single_X_of_ne R X G _ q hq) z
    simp only [hz0, map_zero]

end DegreeZero

/-! ## A positive example of the empty-set normalization

The K-presheaf of `ℚ`-valued functions on a compact set satisfies (ShK 1) because `ℚ^∅` is a
singleton, although it is not the zero presheaf. -/

/-- `Gf(K) = ℚ^K` with restriction given by precomposition. -/
def Gf : CompactModule ℚ Bool where
  obj K := ModuleCat.of ℚ (K.1 → ℚ)
  res K L h := ModuleCat.ofHom
    { toFun := fun f x => f (Set.inclusion (show L.1 ⊆ K.1 from h) x)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  res_id K := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  res_comp K L M hLK hML := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl

theorem Gf_shKOne : shKOne Gf :=
  ⟨fun _ _ => funext fun x => absurd x.2 (Set.not_mem_empty _)⟩

/-! ## The counterexample: `G(∅) = ℚ`, `G = 0` elsewhere, on `X = Bool` -/
/-- `G(K) = (K = ∅ → ℚ)`: a copy of `ℚ` on the empty set and zero elsewhere. -/
def resL (K L : KSet Bool) : (PLift (K.1 = ∅) → ℚ) →ₗ[ℚ] (PLift (L.1 = ∅) → ℚ) where
  toFun f _ := if h : K.1 = ∅ then f ⟨h⟩ else 0
  map_add' f g := by
    funext _
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext _
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

def G : CompactModule ℚ Bool where
  obj K := ModuleCat.of ℚ (PLift (K.1 = ∅) → ℚ)
  res K L _ := ModuleCat.ofHom (resL K L)
  res_id K := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change resL K K f = f
    funext h
    exact dif_pos h.down
  res_comp K L M hLK hML := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change resL L M (resL K L f) = resL K M f
    funext hM
    change (if h : L.1 = ∅ then (if h' : K.1 = ∅ then f ⟨h'⟩ else 0) else 0) =
      (if h' : K.1 = ∅ then f ⟨h'⟩ else 0)
    by_cases hK : K.1 = ∅
    · have hL : L.1 = ∅ := Set.eq_empty_of_subset_empty (hK ▸ show L.1 ⊆ K.1 from hLK)
      rw [dif_pos hL]
    · rw [dif_neg hK, dite_eq_ite, ite_self]

theorem G_zero_of_ne (K : KSet Bool) (h : K.1 ≠ ∅) (s : G.obj K) : s = 0 := by
  change PLift (K.1 = ∅) → ℚ at s
  change s = (0 : PLift (K.1 = ∅) → ℚ)
  funext h'
  exact absurd h'.down h

theorem G_subsingleton (K : KSet Bool) (h : K.1 ≠ ∅) : Subsingleton (G.obj K) :=
  ⟨fun a b => by rw [G_zero_of_ne K h a, G_zero_of_ne K h b]⟩

theorem G_vanishingStalks : vanishingStalks G := by
  intro x
  exact G_subsingleton ⟨{x}, isCompact_singleton⟩ (Set.singleton_ne_empty x)

/-- The compatible family over the empty open set determined by a section over `∅`. -/
def emptyCone (K : KSet Bool) (hK : K.1 = ∅) : Cone (compactInsideDiagram G (⊥ : Opens Bool)) where
  pt := G.obj K
  π :=
    { app := fun L => G.res K L.unop.1 (show L.unop.1.1 ⊆ K.1 from
        L.unop.2.trans (by rw [hK]; exact fun x hx => hx.elim))
      naturality := by
        intro L M i
        exact (Category.id_comp _).trans (G.res_comp K L.unop.1 M.unop.1 _ (leOfHom i.unop)).symm }

theorem G_shKThree : shKThree G := by
  intro K
  change IsIso (alphaCounitAt G K)
  by_cases hK : K.1 = ∅
  · have hbot : K.1 ⊆ ((⊥ : Opens Bool) : Set Bool) := by rw [hK]; exact fun x hx => hx.elim
    let inv : G.obj K ⟶ aroundSections (alphaToOpen G) K.1 :=
      limit.lift _ (emptyCone K hK) ≫ aroundι (alphaToOpen G) ⊥ K hbot
    have h1 : inv ≫ alphaCounitAt G K = 𝟙 _ := by
      have hπ : limit.lift _ (emptyCone K hK) ≫ insideπ G ⊥ K hbot = 𝟙 (G.obj K) := by
        refine (limit.lift_π (emptyCone K hK) (op ⟨K, hbot⟩)).trans ?_
        exact G.res_id K
      change (limit.lift _ (emptyCone K hK) ≫ aroundι (alphaToOpen G) ⊥ K hbot) ≫
        alphaCounitAt G K = 𝟙 _
      rw [Category.assoc, aroundι_alphaCounitAt]
      exact hπ
    have h2 : alphaCounitAt G K ≫ inv = 𝟙 _ := by
      refine around_ext (K := K) (F := alphaToOpen G) fun U h => ?_
      rw [← Category.assoc, aroundι_alphaCounitAt, Category.comp_id]
      change insideπ G U K h ≫ limit.lift _ (emptyCone K hK) ≫
        aroundι (alphaToOpen G) ⊥ K hbot = aroundι (alphaToOpen G) U K h
      have key : insideπ G U K h ≫ limit.lift _ (emptyCone K hK) =
          (alphaToOpen G).res U ⊥ bot_le := by
        change _ = insideRes G (bot_le : ⊥ ≤ U)
        refine inside_ext (G := G) (U := ⊥) fun L hL => ?_
        rw [Category.assoc, insideRes_π]
        have : limit.lift _ (emptyCone K hK) ≫ insideπ G ⊥ L hL =
            G.res K L (show L.1 ⊆ K.1 from hL.trans (by rw [hK]; exact fun x hx => hx.elim)) :=
          limit.lift_π (emptyCone K hK) (op ⟨L, hL⟩)
        rw [this, insideπ_res]
      rw [← res_aroundι (alphaToOpen G) U ⊥ bot_le K hbot, ← Category.assoc, key]
    exact ⟨inv, h2, h1⟩
  · haveI := G_subsingleton K hK
    have hz : IsZero (G.obj K) := ModuleCat.isZero_of_subsingleton _
    have hsec : ∀ (U : Opens Bool) (h : K.1 ⊆ U.1), IsZero (insideSections G U) := by
      intro U h
      rw [IsZero.iff_id_eq_zero]
      refine inside_ext (G := G) (U := U) fun L hL => ?_
      rw [Category.id_comp, zero_comp]
      by_cases hLe : L.1 = ∅
      · have hLK : L ≤ K := show L.1 ⊆ K.1 by rw [hLe]; exact Set.empty_subset _
        rw [← insideπ_res G U K L h hLK, hz.eq_of_src (G.res K L hLK) 0, comp_zero]
      · haveI := G_subsingleton L hLe
        exact (ModuleCat.isZero_of_subsingleton (G.obj L)).eq_of_tgt _ _
    have hsrc : IsZero (aroundSections (alphaToOpen G) K.1) := by
      rw [IsZero.iff_id_eq_zero]
      refine around_ext (K := K) (F := alphaToOpen G) fun U h => ?_
      exact (hsec U h).eq_of_src _ _
    exact ⟨0, hsrc.eq_of_src _ _, hz.eq_of_src _ _⟩

/-! ## The non-vanishing class -/

abbrev F : KComplex ℚ Bool := moduleKComplex G

/-- The identification of the degree zero part with `G`. -/
def e0 (K : KSet Bool) : (F.obj K).X 0 ≅ G.obj K :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)

/-- The integer carried by a degree zero section; zero unless the compactum is empty. -/
def val (K : KSet Bool) : (F.obj K).X 0 →ₗ[ℚ] ℚ where
  toFun z := if h : K.1 = ∅ then ((e0 K).hom z : PLift (K.1 = ∅) → ℚ) ⟨h⟩ else 0
  map_add' a b := by
    by_cases h : K.1 = ∅
    · simp only [dif_pos h]
      rw [map_add]
      rfl
    · simp only [dif_neg h, add_zero]
  map_smul' c a := by
    by_cases h : K.1 = ∅
    · simp only [dif_pos h]
      rw [map_smul]
      rfl
    · simp only [dif_neg h, RingHom.id_apply, smul_zero]

theorem val_of_ne (K : KSet Bool) (h : K.1 ≠ ∅) (z : (F.obj K).X 0) : val K z = 0 := dif_neg h

theorem val_res (K L : KSet Bool) (h : L.1 ⊆ K.1) (z : (F.obj K).X 0) :
    val L ((F.res K L h).f 0 z) = val K z := by
  have h1 : (F.res K L h).f 0 ≫ (e0 L).hom = (e0 K).hom ≫ G.res K L h := by
    change ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map
      (G.res K L h)).f 0 ≫ _ = _
    rw [HomologicalComplex.single_map_f_self]
    simp only [e0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat : (e0 L).hom ((F.res K L h).f 0 z) = G.res K L h ((e0 K).hom z) :=
    congrArg (fun f : (F.obj K).X 0 ⟶ G.obj L => f z) h1
  change (if hL : L.1 = ∅ then ((e0 L).hom ((F.res K L h).f 0 z) : PLift (L.1 = ∅) → ℚ) ⟨hL⟩ else 0) =
    (if hK : K.1 = ∅ then ((e0 K).hom z : PLift (K.1 = ∅) → ℚ) ⟨hK⟩ else 0)
  rw [hnat]
  by_cases hL : L.1 = ∅
  · rw [dif_pos hL]
    rfl
  · have hK : K.1 ≠ ∅ := fun hK => hL (Set.eq_empty_of_subset_empty (hK ▸ h))
    rw [dif_neg hL, dif_neg hK]
section Cover
variable {n : ℕ} (C : CompactCover Bool n)

/-- The value of a total `1`-cochain on an edge. -/
def Z (z : CechGraded C F 1) (S : Finset (Fin n)) : ℚ :=
  if h : S.card = 1 + 1 then val (C.overlap S) (show (F.obj (C.overlap S)).X 0 from z 1 ⟨S, h⟩)
  else 0

/-- The alternating form of a total `1`-cochain. -/
def edge (z : CechGraded C F 1) (a b : Fin n) : ℚ :=
  if a < b then Z C z {a, b} else if b < a then -Z C z {a, b} else 0

theorem Z_add (z w : CechGraded C F 1) (S : Finset (Fin n)) : Z C (z + w) S = Z C z S + Z C w S := by
  unfold Z
  split_ifs with h
  · exact map_add (val (C.overlap S)) (show (F.obj (C.overlap S)).X 0 from z 1 ⟨S, h⟩)
      (show (F.obj (C.overlap S)).X 0 from w 1 ⟨S, h⟩)
  · exact (add_zero 0).symm

theorem Z_smul (c : ℚ) (z : CechGraded C F 1) (S : Finset (Fin n)) : Z C (c • z) S = c * Z C z S := by
  unfold Z
  split_ifs with h
  · exact map_smul (val (C.overlap S)) c (show (F.obj (C.overlap S)).X 0 from z 1 ⟨S, h⟩)
  · exact (mul_zero c).symm

def psi (a b : Fin n) : CechGraded C F 1 →ₗ[ℚ] ℚ where
  toFun z := edge C z a b
  map_add' z w := by
    unfold edge
    split_ifs <;> simp only [Z_add] <;> ring
  map_smul' c z := by
    unfold edge
    split_ifs <;> simp only [Z_smul, RingHom.id_apply, smul_eq_mul] <;> ring

theorem edge_self (a : Fin n) (z : CechGraded C F 1) : edge C z a a = 0 := by
  unfold edge
  rw [if_neg (lt_irrefl a), if_neg (lt_irrefl a)]

theorem edge_swap (a b : Fin n) (z : CechGraded C F 1) : edge C z b a = -edge C z a b := by
  unfold edge
  rw [Finset.pair_comm b a]
  rcases lt_trichotomy a b with h | h | h
  · rw [if_neg (lt_asymm h), if_pos h, if_pos h]
  · subst h
    simp
  · rw [if_pos h, if_neg (lt_asymm h), if_pos h, neg_neg]

theorem edge_of_mem (a b : Fin n) (z : CechGraded C F 1) (x : Bool) (ha : x ∈ (C.piece a).1)
    (hb : x ∈ (C.piece b).1) : edge C z a b = 0 := by
  have hne : (C.overlap {a, b}).1 ≠ ∅ := by
    intro h
    have : x ∈ (C.overlap {a, b}).1 := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · rw [Finset.mem_singleton.mp hi]
        exact hb
    rw [h] at this
    exact this
  have hZ : Z C z {a, b} = 0 := by
    unfold Z
    split_ifs with h
    · exact val_of_ne _ hne _
    · rfl
  unfold edge
  rw [hZ, neg_zero, ite_self, ite_self]

theorem cocycle_lt (z : CechGraded C F 1) (hz : cechD C F 1 z = 0) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) : edge C z a b + edge C z b c = edge C z a c := by
  have hac : a < c := hab.trans hbc
  have hb : b ∉ ({c} : Finset (Fin n)) := by simp [ne_of_lt hbc]
  have ha : a ∉ ({b, c} : Finset (Fin n)) := by simp [ne_of_lt hab, ne_of_lt hac]
  have hT : ({a, b, c} : Finset (Fin n)).card = 1 + 1 + 1 := by
    rw [Finset.card_insert_of_not_mem ha, Finset.card_insert_of_not_mem hb, Finset.card_singleton]
  have h0 := congrFun (congrFun hz 2) ⟨{a, b, c}, hT⟩
  rw [cechD_succ C F 1 z 1, Pi.add_apply] at h0
  have hv : z (1+1) = 0 := by
    funext S
    have hzero : IsZero ((F.obj (C.overlap S.val)).X (1 - ((1+1 : ℕ) : ℤ))) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (G.obj (C.overlap S.val)) _ (by omega)
    rw [eq_zero_of_isZero hzero (z (1+1) S)]
    rfl
  have hv' : (F.obj (C.overlap ({a, b, c} : Finset (Fin n)))).d (1 - ((1+1 : ℕ) : ℤ))
      (1 + 1 - ((1+1 : ℕ) : ℤ)) (z (1+1) ⟨{a, b, c}, hT⟩) = 0 := by
    rw [hv]
    exact map_zero _
  rw [hv', smul_zero, add_zero] at h0
  have h1 : cechHorizontal C F 1 (1 - ((1 : ℕ) : ℤ)) (z 1) ⟨{a, b, c}, hT⟩ = 0 := h0
  rw [ImplicitAtlas.Full.HA.CompactCech.cechHorizontal_apply'] at h1
  have h2 := congrArg (val (C.overlap {a, b, c}))
    (show (show (F.obj (C.overlap {a, b, c})).X 0 from
      ∑ x : ↥({a, b, c} : Finset (Fin n)),
        ((-1 : ℚ) ^ (({a, b, c} : Finset (Fin n)).filter (fun y => y < x.val)).card) •
          (compactFaceRes C F (({a, b, c} : Finset (Fin n)).erase x.val) {a, b, c}
            (Finset.erase_subset _ _)).f (1 - ((1 : ℕ) : ℤ))
            (z 1 ⟨({a, b, c} : Finset (Fin n)).erase x.val, by
              rw [Finset.card_erase_of_mem x.property, hT]⟩)) = 0 from h1)
  have term : ∀ x : ↥({a, b, c} : Finset (Fin n)),
      val (C.overlap {a, b, c}) (show (F.obj (C.overlap {a, b, c})).X 0 from
        ((-1 : ℚ) ^ (({a, b, c} : Finset (Fin n)).filter (fun y => y < x.val)).card) •
          (compactFaceRes C F (({a, b, c} : Finset (Fin n)).erase x.val) {a, b, c}
            (Finset.erase_subset _ _)).f (1 - ((1 : ℕ) : ℤ))
            (z 1 ⟨({a, b, c} : Finset (Fin n)).erase x.val, by
              rw [Finset.card_erase_of_mem x.property, hT]⟩)) =
      (-1 : ℚ) ^ (({a, b, c} : Finset (Fin n)).filter (fun y => y < x.val)).card *
        Z C z (({a, b, c} : Finset (Fin n)).erase x.val) := by
    intro x
    have hc : (({a, b, c} : Finset (Fin n)).erase x.val).card = 1 + 1 := by
      rw [Finset.card_erase_of_mem x.property, hT]
    refine (map_smul (val (C.overlap {a, b, c})) _ _).trans ?_
    rw [smul_eq_mul]
    congr 1
    unfold Z
    rw [dif_pos hc]
    exact val_res _ _ _ _
  rw [map_sum, map_zero] at h2
  have h3 : ∑ x ∈ ({a, b, c} : Finset (Fin n)),
      (-1 : ℚ) ^ (({a, b, c} : Finset (Fin n)).filter (fun y => y < x)).card *
        Z C z (({a, b, c} : Finset (Fin n)).erase x) = 0 := by
    rw [← Finset.sum_coe_sort]
    exact (Finset.sum_congr rfl fun x _ => (term x).symm).trans h2
  have eA : ({a, b, c} : Finset (Fin n)).erase a = {b, c} := Finset.erase_insert ha
  have eB : ({a, b, c} : Finset (Fin n)).erase b = {a, c} := by
    rw [Finset.erase_insert_of_ne (ne_of_lt hab), Finset.erase_insert hb]
  have eC : ({a, b, c} : Finset (Fin n)).erase c = {a, b} := by
    rw [Finset.erase_insert_of_ne (ne_of_lt hac), Finset.erase_insert_of_ne (ne_of_lt hbc),
      Finset.erase_singleton]
    rfl
  have fA : (({a, b, c} : Finset (Fin n)).filter (fun y => y < a)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact lt_irrefl _
    · exact lt_asymm hab
    · exact lt_asymm hac
  have fB : (({a, b, c} : Finset (Fin n)).filter (fun y => y < b)).card = 1 := by
    have : ({a, b, c} : Finset (Fin n)).filter (fun y => y < b) = {a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · rfl
        · exact absurd h (lt_irrefl _)
        · exact absurd h (lt_asymm hbc)
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    rw [this, Finset.card_singleton]
  have fC : (({a, b, c} : Finset (Fin n)).filter (fun y => y < c)).card = 2 := by
    have : ({a, b, c} : Finset (Fin n)).filter (fun y => y < c) = {a, b} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h (lt_irrefl _)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hac⟩
        · exact ⟨Or.inr (Or.inl rfl), hbc⟩
    rw [this, Finset.card_pair (ne_of_lt hab)]
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, eA, eB, eC, fA, fB, fC]
    at h3
  have g1 : edge C z a b = Z C z {a, b} := if_pos hab
  have g2 : edge C z b c = Z C z {b, c} := if_pos hbc
  have g3 : edge C z a c = Z C z {a, c} := if_pos hac
  rw [g1, g2, g3]
  simp only [pow_zero, pow_one, one_mul, neg_one_mul, neg_one_sq] at h3
  linarith

theorem cocycle (z : CechGraded C F 1) (hz : cechD C F 1 z = 0) (a b c : Fin n) :
    edge C z a b + edge C z b c = edge C z a c := by
  by_cases h1 : a = b
  · subst h1
    rw [edge_self, zero_add]
  by_cases h2 : b = c
  · subst h2
    rw [edge_self, add_zero]
  by_cases h3 : a = c
  · subst h3
    rw [edge_self, edge_swap C a b, add_neg_cancel]
  have s1 := edge_swap C a b z
  have s2 := edge_swap C b c z
  have s3 := edge_swap C a c z
  rcases lt_or_gt_of_ne h1 with x | x <;> rcases lt_or_gt_of_ne h2 with y | y <;>
    rcases lt_or_gt_of_ne h3 with w | w
  · have := cocycle_lt C z hz a b c x y; linarith
  · exact absurd (x.trans y) (lt_asymm w)
  · have := cocycle_lt C z hz a c b w y; linarith
  · have := cocycle_lt C z hz c a b w x; linarith
  · have := cocycle_lt C z hz b a c x w; linarith
  · have := cocycle_lt C z hz b c a y w; linarith
  · exact absurd (y.trans x) (lt_asymm w)
  · have := cocycle_lt C z hz c b a y x; linarith

/-- The coboundary of a total `0`-cochain has zero value on edges between non-empty pieces. -/
theorem edge_boundary (w : CechGraded C F 0) (a b : Fin n) (x y : Bool)
    (hx : x ∈ (C.piece a).1) (hy : y ∈ (C.piece b).1) : edge C (cechD C F 0 w) a b = 0 := by
  have hov : ∀ (c : Fin n) (t : Bool), t ∈ (C.piece c).1 → (C.overlap {c}).1 ≠ ∅ := by
    intro c t ht h
    have : t ∈ (C.overlap {c}).1 := fun i hi => by rw [Finset.mem_singleton.mp hi]; exact ht
    rw [h] at this
    exact this
  have key : ∀ c d : Fin n, c < d → (C.overlap {c}).1 ≠ ∅ → (C.overlap {d}).1 ≠ ∅ →
      Z C (cechD C F 0 w) {c, d} = 0 := by
    intro c d hcd hc hd
    have hcard : ({c, d} : Finset (Fin n)).card = 1 + 1 := Finset.card_pair (ne_of_lt hcd)
    have hwz : w (0+1) = 0 := by
      funext S
      have hzero : IsZero ((F.obj (C.overlap S.val)).X (0 - ((0+1 : ℕ) : ℤ))) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          (G.obj (C.overlap S.val)) _ (by omega)
      rw [eq_zero_of_isZero hzero (w (0+1) S)]
      rfl
    have h0 : cechD C F 0 w 1 ⟨{c, d}, hcard⟩ =
        (show CechColumn C F 1 (0 + 1 - ((1 : ℕ) : ℤ)) from
          cechHorizontal C F 0 (0 - ((0 : ℕ) : ℤ)) (w 0)) ⟨{c, d}, hcard⟩ := by
      rw [cechD_succ C F 0 w 0, Pi.add_apply]
      have hv : (F.obj (C.overlap ({c, d} : Finset (Fin n)))).d (0 - ((0+1 : ℕ) : ℤ))
          (0 + 1 - ((0+1 : ℕ) : ℤ)) (w (0+1) ⟨{c, d}, hcard⟩) = 0 := by
        rw [hwz]
        exact map_zero _
      rw [hv, smul_zero, add_zero]
      rfl
    have hres : ∀ (S : {S : Finset (Fin n) // S.card = 0 + 1}), (C.overlap S.val).1 ≠ ∅ →
        ∀ (h : S.val ⊆ {c, d}), val (C.overlap {c, d}) (show (F.obj (C.overlap {c, d})).X 0 from
          (compactFaceRes C F S.val {c, d} h).f (0 - ((0 : ℕ) : ℤ)) (w 0 S)) = 0 := by
      intro S hS h
      exact (val_res _ _ _ _).trans (val_of_ne _ hS _)
    unfold Z
    rw [dif_pos hcard]
    change val (C.overlap {c, d}) (show (F.obj (C.overlap {c, d})).X 0 from
      cechD C F 0 w 1 ⟨{c, d}, hcard⟩) = 0
    rw [h0]
    change val (C.overlap {c, d}) (show (F.obj (C.overlap {c, d})).X 0 from
      cechHorizontal C F 0 (0 - ((0 : ℕ) : ℤ)) (w 0) ⟨{c, d}, hcard⟩) = 0
    rw [ImplicitAtlas.Full.HA.CompactCech.cechHorizontal_apply']
    refine (map_sum (val (C.overlap {c, d})) _ _).trans (Finset.sum_eq_zero fun t _ => ?_)
    refine (map_smul (val (C.overlap {c, d})) _ _).trans ?_
    have ht : (C.overlap (({c, d} : Finset (Fin n)).erase t.val)).1 ≠ ∅ := by
      rcases Finset.mem_insert.mp t.property with h | h
      · have e : ({c, d} : Finset (Fin n)).erase t.val = {d} := by
          rw [h]
          exact Finset.erase_insert (by simp [ne_of_lt hcd])
        rw [e]
        exact hd
      · have e : ({c, d} : Finset (Fin n)).erase t.val = {c} := by
          rw [Finset.mem_singleton.mp h, Finset.erase_insert_of_ne (ne_of_lt hcd),
            Finset.erase_singleton]
          rfl
        rw [e]
        exact hc
    have hc' : (({c, d} : Finset (Fin n)).erase t.val).card = 0 + 1 := by
      rw [Finset.card_erase_of_mem t.property, hcard]
    rw [hres ⟨_, hc'⟩ ht (Finset.erase_subset _ _), smul_zero]
  unfold edge
  split_ifs with h h'
  · exact key a b h (hov a x hx) (hov b y hy)
  · rw [Finset.pair_comm, key b a h' (hov b y hy) (hov a x hx), neg_zero]
  · rfl

/-! ### The functional on cohomology -/

def pt (t : Bool) : Fin n := (C.cover t).choose

theorem pt_mem (t : Bool) : t ∈ (C.piece (pt C t)).1 := (C.cover t).choose_spec

abbrev psiC : CechGraded C F 1 →ₗ[ℚ] ℚ := psi C (pt C true) (pt C false)

theorem psiC_boundary (w : (compactTotal C F).X 0) :
    psiC C (show CechGraded C F 1 from (compactTotal C F).d 0 1 w) = 0 := by
  have : (show CechGraded C F 1 from (compactTotal C F).d 0 1 w) =
      cechD C F 0 (show CechGraded C F 0 from w) := by
    have h : (compactTotal C F).d 0 1 = ModuleCat.ofHom (cechD C F 0) := cechTotal_d C F 0
    change (compactTotal C F).d 0 1 w = _
    rw [h]
    rfl
  rw [this]
  exact edge_boundary C _ _ _ true false (pt_mem C true) (pt_mem C false)

def psiCyc : (compactTotal C F).cycles 1 →ₗ[ℚ] ℚ :=
  (show (compactTotal C F).X 1 →ₗ[ℚ] ℚ from psiC C) ∘ₗ ((compactTotal C F).iCycles 1).hom

def psiH : (compactTotal C F).homology 1 →ₗ[ℚ] ℚ :=
  (Submodule.liftQ (LinearMap.ker ((compactTotal C F).homologyπ 1).hom) (psiCyc C) (by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      obtain ⟨x, hx⟩ := (homologyπ_eq_zero_iff 0 1 (by norm_num) c).1 hc
      change (show (compactTotal C F).X 1 →ₗ[ℚ] ℚ from psiC C)
        (((compactTotal C F).iCycles 1).hom c) = 0
      rw [hx]
      exact psiC_boundary C x))
    ∘ₗ (LinearMap.quotKerEquivOfSurjective ((compactTotal C F).homologyπ 1).hom
      (homologyπ_surj 1)).symm.toLinearMap

theorem psiH_pi (c : (compactTotal C F).cycles 1) :
    psiH C (((compactTotal C F).homologyπ 1).hom c) = psiCyc C c := by
  have h : (LinearMap.quotKerEquivOfSurjective ((compactTotal C F).homologyπ 1).hom
      (homologyπ_surj 1)).symm (((compactTotal C F).homologyπ 1).hom c) =
      Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  unfold psiH
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

end Cover

/-! ## Compatibility with refinement -/

section Refine
variable {n m : ℕ} (C : CompactCover Bool n) (D : CompactCover Bool m) (f : Fin m → Fin n)
  (h : C.Refines D f)

theorem refineSign_pair (a b : Fin m) (hab : a < b) :
    refineSign ℚ f {a, b} = if f b < f a then -1 else 1 := by
  unfold refineSign
  have e : (({a, b} ×ˢ {a, b} : Finset (Fin m × Fin m)).filter
      (fun p => p.1 < p.2 ∧ f p.2 < f p.1)) = if f b < f a then {(a, b)} else ∅ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy, hf⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (lt_irrefl _)
      · rw [if_pos hf]
        exact Finset.mem_singleton_self _
      · exact absurd hxy (lt_asymm hab)
      · exact absurd hxy (lt_irrefl _)
    · intro hp
      split_ifs at hp with hf
      · rw [Finset.mem_singleton, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hab, hf⟩
      · exact absurd hp (Finset.not_mem_empty _)
  rw [e]
  split_ifs <;> simp

theorem Z_refine (z : CechGraded C F 1) (a b : Fin m) (hab : a < b) :
    Z D (show CechGraded D F 1 from (cechRefine C D f h F).f 1 z) {a, b} =
      edge C z (f a) (f b) := by
  have hcard : ({a, b} : Finset (Fin m)).card = 1 + 1 := Finset.card_pair (ne_of_lt hab)
  have himg : ({a, b} : Finset (Fin m)).image f = {f a, f b} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have happ := cechRefine_apply C D f h F 1 z 1 ⟨{a, b}, hcard⟩
  unfold Z
  rw [dif_pos hcard]
  by_cases hf : f a = f b
  · have hc : ¬ (({a, b} : Finset (Fin m)).image f).card = 1 + 1 := by
      rw [himg, hf, Finset.pair_eq_singleton, Finset.card_singleton]
      omega
    rw [dif_neg hc] at happ
    rw [hf, edge_self]
    change val (D.overlap {a, b}) (show (F.obj (D.overlap {a, b})).X 0 from
      (cechRefine C D f h F).f 1 z 1 ⟨{a, b}, hcard⟩) = 0
    rw [happ]
    exact map_zero (val (D.overlap {a, b}))
  · have hc : (({a, b} : Finset (Fin m)).image f).card = 1 + 1 := by
      rw [himg, Finset.card_pair hf]
    rw [dif_pos hc] at happ
    change val (D.overlap {a, b}) (show (F.obj (D.overlap {a, b})).X 0 from
      (cechRefine C D f h F).f 1 z 1 ⟨{a, b}, hcard⟩) = _
    rw [happ]
    refine (map_smul (val (D.overlap {a, b})) (refineSign ℚ f {a, b}) _).trans ?_
    have hv : val (D.overlap {a, b}) (show (F.obj (D.overlap {a, b})).X 0 from
        (F.res _ _ (C.refinement_subset D f h {a, b})).f (1 - ((1 : ℕ) : ℤ))
          (z 1 ⟨({a, b} : Finset (Fin m)).image f, hc⟩)) =
        Z C z {f a, f b} := by
      have gen : ∀ (S : Finset (Fin n)) (hS : S.card = 1 + 1) (hsub : (D.overlap {a, b}).1 ⊆
          (C.overlap S).1), val (D.overlap {a, b}) (show (F.obj (D.overlap {a, b})).X 0 from
            (F.res (C.overlap S) (D.overlap {a, b}) hsub).f (1 - ((1 : ℕ) : ℤ))
              (z 1 ⟨S, hS⟩)) = Z C z S := by
        intro S hS hsub
        unfold Z
        rw [dif_pos hS]
        exact val_res _ _ _ _
      rw [gen _ hc (C.refinement_subset D f h {a, b})]
      rw [himg]
    refine (congrArg (refineSign ℚ f {a, b} • ·) hv).trans ?_
    rw [refineSign_pair f a b hab, smul_eq_mul]
    unfold edge
    rcases lt_or_gt_of_ne hf with x | x
    · rw [if_neg (lt_asymm x), if_pos x, one_mul]
    · rw [if_pos x, if_neg (lt_asymm x), if_pos x, neg_one_mul]

theorem edge_refine (z : CechGraded C F 1) (a b : Fin m) :
    edge D (show CechGraded D F 1 from (cechRefine C D f h F).f 1 z) a b =
      edge C z (f a) (f b) := by
  rcases lt_trichotomy a b with x | x | x
  · exact (if_pos x).trans (Z_refine C D f h z a b x)
  · subst x
    rw [edge_self, edge_self]
  · rw [edge_swap D b a, edge_swap C (f b) (f a)]
    exact congrArg Neg.neg ((if_pos x).trans (Z_refine C D f h z b a x))

theorem psiH_refine (x : (compactTotal C F).homology 1) :
    psiH D (HomologicalComplex.homologyMap (cechRefine C D f h F) 1 x) = psiH C x := by
  obtain ⟨z, hz, rfl⟩ := exists_mkCyc 1 (1+1) rfl x
  have hz' : cechD C F 1 (show CechGraded C F 1 from z) = 0 := by
    have e : (compactTotal C F).d 1 (1+1) = ModuleCat.ofHom (cechD C F 1) := cechTotal_d C F 1
    rw [e] at hz
    exact hz
  change psiH D ((HomologicalComplex.homologyMap (cechRefine C D f h F) 1).hom _) = _
  rw [homologyMap_mkCyc, psiH_pi, psiH_pi]
  unfold psiCyc
  rw [LinearMap.comp_apply, LinearMap.comp_apply, iCycles_mkCyc, iCycles_mkCyc]
  change edge D (show CechGraded D F 1 from (cechRefine C D f h F).f 1 z) (pt D true) (pt D false) =
    edge C (show CechGraded C F 1 from z) (pt C true) (pt C false)
  rw [edge_refine]
  have m1 : true ∈ (C.piece (f (pt D true))).1 := h _ (pt_mem D true)
  have m2 : false ∈ (C.piece (f (pt D false))).1 := h _ (pt_mem D false)
  have e1 := edge_of_mem C (pt C true) (f (pt D true)) z true (pt_mem C true) m1
  have e2 := edge_of_mem C (f (pt D false)) (pt C false) z false m2 (pt_mem C false)
  have c1 := cocycle C z hz' (pt C true) (f (pt D true)) (f (pt D false))
  have c2 := cocycle C z hz' (pt C true) (f (pt D false)) (pt C false)
  linarith

end Refine

/-! ## The counterexample -/

def C0 : CompactCover Bool 2 where
  piece := ![⟨{true}, isCompact_singleton⟩, ⟨{false}, isCompact_singleton⟩]
  cover x := by
    cases x
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

def x0 : (S : Finset (Fin 2)) → (i : ℤ) → (F.obj (C0.overlap S)).X i := fun S i =>
  if h : (0 : ℤ) = i then h ▸ (e0 (C0.overlap S)).inv (fun _ => (1 : ℚ)) else 0

def z0 : CechGraded C0 F 1 := fun p S => x0 S.val (1 - (p : ℤ))

theorem z0_zero : z0 0 = 0 := by
  funext S
  have hh : ¬ ((0 : ℤ) = 1 - ((0 : ℕ) : ℤ)) := by norm_num
  unfold z0 x0
  rw [dif_neg hh]
  rfl

theorem z0_cocycle : cechD C0 F 1 z0 = 0 := by
  funext p
  match p with
  | 0 =>
    funext T
    rw [cechD_zero, z0_zero]
    exact map_zero _
  | 1 =>
    funext T
    rw [cechD_succ C0 F 1 z0 0, Pi.add_apply, z0_zero, map_zero]
    have h1 : (cast (congrArg (CechColumn C0 F (0+1)) (show (1 : ℤ) - ((0 : ℕ) : ℤ) =
        1 + 1 - ((0+1 : ℕ) : ℤ) by omega)) (0 : CechColumn C0 F (0+1) (1 - ((0 : ℕ) : ℤ)))) T = 0 := by
      have gen : ∀ (i j : ℤ) (e : i = j),
          (cast (congrArg (CechColumn C0 F (0+1)) e) (0 : CechColumn C0 F (0+1) i)) T = 0 := by
        intro i j e
        subst e
        rfl
      exact gen _ _ (by omega)
    rw [h1, zero_add]
    have hzero : IsZero ((F.obj (C0.overlap T.val)).X (1 + 1 - ((0+1 : ℕ) : ℤ))) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (G.obj (C0.overlap T.val)) _ (by omega)
    exact (eq_zero_of_isZero hzero _).trans (eq_zero_of_isZero hzero _).symm
  | p+2 =>
    funext T
    have := T.val.card_le_univ
    rw [T.property, Fintype.card_fin] at this
    omega

theorem pt_true : pt C0 true = 0 := by
  have h := pt_mem C0 true
  revert h
  generalize pt C0 true = k
  fin_cases k
  · intro _; rfl
  · intro h
    exact absurd (show true = false from h) (by decide)

theorem pt_false : pt C0 false = 1 := by
  have h := pt_mem C0 false
  revert h
  generalize pt C0 false = k
  fin_cases k
  · intro h
    exact absurd (show false = true from h) (by decide)
  · intro _; rfl

theorem psiC_z0 : psiC C0 z0 = 1 := by
  change edge C0 z0 (pt C0 true) (pt C0 false) = 1
  rw [pt_true, pt_false]
  have hcard : ({0, 1} : Finset (Fin 2)).card = 1 + 1 := by decide
  have hE : (C0.overlap {0, 1}).1 = ∅ := by
    refine Set.eq_empty_of_forall_not_mem fun x hx => ?_
    have h0 : x = true := hx 0 (by decide)
    have h1 : x = false := hx 1 (by decide)
    exact Bool.noConfusion (h0.symm.trans h1)
  unfold edge
  rw [if_pos (show (0 : Fin 2) < 1 by decide)]
  unfold Z
  rw [dif_pos hcard]
  change val (C0.overlap {0, 1}) ((e0 (C0.overlap {0, 1})).inv (fun _ => (1 : ℚ))) = 1
  change (if h : (C0.overlap {0, 1}).1 = ∅ then
    ((e0 (C0.overlap {0, 1})).hom ((e0 (C0.overlap {0, 1})).inv (fun _ => (1 : ℚ)))
      : PLift ((C0.overlap {0, 1}).1 = ∅) → ℚ) ⟨h⟩ else 0) = 1
  rw [dif_pos hE]
  have : (e0 (C0.overlap {0, 1})).hom ((e0 (C0.overlap {0, 1})).inv (fun _ => (1 : ℚ))) =
      (fun _ => (1 : ℚ)) :=
    congrArg (fun g : G.obj (C0.overlap {0, 1}) ⟶ G.obj (C0.overlap {0, 1}) =>
      g (fun _ => (1 : ℚ))) (e0 (C0.overlap {0, 1})).inv_hom_id
  rw [this]

theorem not_subsingleton : ¬ Subsingleton (compactCechH F 1) := by
  intro hs
  have hz : (compactTotal C0 F).d 1 (1+1) z0 = 0 := by
    have e : (compactTotal C0 F).d 1 (1+1) = ModuleCat.ofHom (cechD C0 F 1) := cechTotal_d C0 F 1
    rw [e]
    exact z0_cocycle
  let x : (compactTotal C0 F).homology 1 :=
    ((compactTotal C0 F).homologyπ 1).hom (mkCyc 1 (1+1) rfl z0 hz)
  let Φ : sumCovers F 1 →ₗ[ℚ] ℚ :=
    DirectSum.toModule ℚ (CoverIndex Bool) ℚ fun U => psiH U.2
  have hΦ : ∀ (k : ℕ) (C : CompactCover Bool k) (y : (compactTotal C F).homology 1),
      Φ (coverIn F 1 C y) = psiH C y := by
    intro k C y
    exact DirectSum.toModule_lof ℚ (ι := CoverIndex Bool)
      (M := fun U => ↥((compactTotal U.2 F).homology 1)) ⟨k, C⟩ y
  have hker : refinementRelations F 1 ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨k, l, C, D, f, h, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, psiH_refine, sub_self]
  have h0 : (refinementRelations F 1).mkQ (coverIn F 1 C0 x) = 0 := Subsingleton.elim _ _
  have h1 := congrArg ((refinementRelations F 1).liftQ Φ hker) h0
  rw [map_zero] at h1
  change Φ (coverIn F 1 C0 x) = 0 at h1
  rw [hΦ, psiH_pi] at h1
  unfold psiCyc at h1
  rw [LinearMap.comp_apply, iCycles_mkCyc] at h1
  change psiC C0 z0 = 0 at h1
  rw [psiC_z0] at h1
  exact one_ne_zero h1
/-! ## Facts about the counterexample used by the refutations of A.4.17, A.4.18 -/


theorem F_continuity : compactContinuity F := by
  intro K i
  have hK : K ∈ {L : KSet Bool | K.1 ⊆ interior L.1} := by
    show K.1 ⊆ interior K.1
    rw [(isOpen_discrete K.1).interior_eq]
  refine ⟨fun a => ⟨K, hK, subset_rfl, a, ?_⟩, fun L _ h b hb => ⟨K, hK, h, hb⟩⟩
  unfold resH
  rw [F.res_id, HomologicalComplex.homologyMap_id]
  rfl

theorem subsingleton_homology (K : KSet Bool) (i : ℤ) (h : IsZero ((F.obj K).X i)) :
    Subsingleton ((F.obj K).homology i) := by
  have h1 : (F.obj K).ExactAt i := ShortComplex.exact_of_isZero_X₂ _ h
  have h2 : IsZero ((F.obj K).homology i) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 h1
  exact ⟨fun a b => (eq_zero_of_isZero h2 a).trans (eq_zero_of_isZero h2 b).symm⟩

theorem F_lower : lowerVanishing F :=
  ⟨0, fun K i hi => subsingleton_homology K i
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (G.obj K) i (by omega))⟩

theorem F_acyclicStalks : acyclicStalks F := by
  intro x q
  show Subsingleton ((F.obj ⟨{x}, isCompact_singleton⟩).homology q)
  apply subsingleton_homology
  by_cases hq : q = 0
  · subst hq
    haveI : Subsingleton (G.obj ⟨{x}, isCompact_singleton⟩) :=
      G_subsingleton _ (Set.singleton_ne_empty x)
    exact (ModuleCat.isZero_of_subsingleton (G.obj ⟨{x}, isCompact_singleton⟩)).of_iso
      (e0 ⟨{x}, isCompact_singleton⟩)
  · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (G.obj ⟨{x}, isCompact_singleton⟩) q hq

/-- The zero endomorphism of `F`: a quasi-isomorphism on every stalk. -/
def u0 : KArrow F F where
  app _ := 0
  naturality K L h := by rw [Limits.comp_zero, Limits.zero_comp]

theorem u0_stalkQuasiIso : stalkQuasiIso u0 := by
  intro x q
  haveI : Subsingleton ((F.obj ⟨{x}, isCompact_singleton⟩).homology q) := F_acyclicStalks x q
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

theorem coeffMap_u0 {n : ℕ} (C : CompactCover Bool n) : cechCoeffMap C u0 = 0 := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show coeffGraded C u0 q x = 0
  funext p
  funext S
  rfl

theorem coefficient_u0 (y : compactCechH F 1) : coefficient u0 1 y = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  induction y using DirectSum.induction_on with
  | H_zero => simp only [map_zero]
  | H_basic i x =>
    obtain ⟨n, C⟩ := i
    change coefficient u0 1 ((refinementRelations F 1).mkQ (coverIn F 1 C x)) = 0
    rw [cechHMap_in, coeffMap_u0, HomologicalComplex.homologyMap_zero]
    change (refinementRelations F 1).mkQ (coverIn F 1 C 0) = 0
    rw [map_zero, map_zero]
  | H_plus a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-! ## The statements as locked before the fix (verbatim) and their refutations -/

/-- Lemma A.4.16 as locked before `FIX_HA_CECH_EMPTY_NORMALIZATION` (without (ShK 1)). -/
def StalksVanishStatementOld (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : CompactModule R X, shKThree F → vanishingStalks F →
    ∀ q : ℤ, Subsingleton (compactCechH (moduleKComplex F) q)

/-- Lemma A.4.17 as locked before the fix (without (hShK 1)). -/
def AcyclicStalksStatementOld (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ F : KComplex R X, compactContinuity F → lowerVanishing F → acyclicStalks F →
    ∀ q : ℤ, Subsingleton (compactCechH F q)

/-- Proposition A.4.18 as locked before the fix (without (hShK 1)). -/
def StalkwiseInvarianceStatementOld (R X : Type) [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Prop :=
  ∀ (F G : KComplex R X), compactContinuity F → compactContinuity G →
    lowerVanishing F → lowerVanishing G → ∀ u : KArrow F G, stalkQuasiIso u →
      ∀ q : ℤ, Function.Bijective (coefficient u q)

/-- Lemma A.4.20 as locked before the fix (without (ShK 1)). -/
def LongExactSequenceStatementOld (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Prop :=
  ∀ S : KShortComplex R X, shKThree S.F → shKThree S.G → shKThree S.H → S.stalkExact →
    ∀ q : ℤ, ∃ hκ : Function.Bijective (coefficient S.coneMap q),
      Function.Exact (coefficient (moduleKArrow S.u) q) (coefficient (moduleKArrow S.v) q) ∧
      Function.Exact (coefficient (moduleKArrow S.v) q) (S.connecting q hκ) ∧
      Function.Exact (S.connecting q hκ) (coefficient (shiftKArrow (moduleKArrow S.u) 1) q)

/-- The old Lemma A.4.16 is false: `G` satisfies (ShK 3), has vanishing stalks, but
`Ȟ^1(Bool; G) ≠ 0`. -/
theorem stalksVanish_old_false : ¬ StalksVanishStatementOld ℚ Bool := fun h =>
  not_subsingleton (h G G_shKThree G_vanishingStalks 1)

/-- The old Lemma A.4.17 is false. -/
theorem acyclicStalks_old_false : ¬ AcyclicStalksStatementOld ℚ Bool := fun h =>
  not_subsingleton (h F F_continuity F_lower F_acyclicStalks 1)

/-- The old Proposition A.4.18 is false: `u0 = 0` is a quasi-isomorphism on every stalk of `F`, but
the induced map on `Ȟ^1` is zero and not bijective. -/
theorem stalkwise_old_false : ¬ StalkwiseInvarianceStatementOld ℚ Bool := fun h => by
  have hb := h F F F_continuity F_continuity F_lower F_lower u0 u0_stalkQuasiIso 1
  refine not_subsingleton ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hb.2 a
  obtain ⟨b', rfl⟩ := hb.2 b
  rw [coefficient_u0, coefficient_u0]

/-! ### The old Lemma A.4.20 is false -/

/-- The short complex `0 → G → G → G → 0` with zero arrows: `G` satisfies (ShK 3), the sequence is
exact on stalks (all stalks of `G` vanish), and the old statement forces `Exact (0, 0)` on
`Ȟ^1(Bool; G)`, i.e. `Ȟ^1(Bool; G) = 0`. -/
def S0 : KShortComplex ℚ Bool where
  F := G
  G := G
  H := G
  u := 0
  v := 0
  comp_zero K := by
    simp

theorem S0_stalkExact : S0.stalkExact := by
  intro x
  haveI hF : Subsingleton (S0.F.diagram.obj (Opposite.op (⟨{x}, isCompact_singleton⟩ : KSet Bool))) :=
    G_subsingleton _ (Set.singleton_ne_empty x)
  haveI hG : Subsingleton (S0.G.diagram.obj (Opposite.op (⟨{x}, isCompact_singleton⟩ : KSet Bool))) :=
    G_subsingleton _ (Set.singleton_ne_empty x)
  haveI hH : Subsingleton (S0.H.diagram.obj (Opposite.op (⟨{x}, isCompact_singleton⟩ : KSet Bool))) :=
    G_subsingleton _ (Set.singleton_ne_empty x)
  exact ⟨fun a b _ => Subsingleton.elim a b,
    fun b => ⟨fun _ => Set.mem_range.mpr ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩,
    fun c => ⟨0, Subsingleton.elim _ _⟩⟩

theorem moduleKArrow_zero (K : KSet Bool) : (moduleKArrow (0 : G.Hom G)).app K = 0 := by
  show (CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map ((0 : G.Hom G).app (Opposite.op K)) = 0
  simp

/-- A K-arrow that is zero on every compact set induces the zero map on every Čech column. -/
theorem coeffMap_zero {F' G' : KComplex ℚ Bool} (w : KArrow F' G')
    (hw : ∀ K : KSet Bool, w.app K = 0) {n : ℕ} (C : CompactCover Bool n) :
    cechCoeffMap C w = 0 := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show coeffGraded C w q x = 0
  funext p
  funext S
  show (w.app (C.overlap S.val)).f (q - p) (x p S) = 0
  exact congrArg
    (fun h : F'.obj (C.overlap S.val) ⟶ G'.obj (C.overlap S.val) => h.f (q - p) (x p S))
    (hw (C.overlap S.val)) |>.trans rfl

/-- A K-arrow that is zero on every compact set induces the zero map on `Ȟ^•`. -/
theorem coefficient_zero {F' G' : KComplex ℚ Bool} (w : KArrow F' G')
    (hw : ∀ K : KSet Bool, w.app K = 0) (q : ℤ) (y : compactCechH F' q) :
    coefficient w q y = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  induction y using DirectSum.induction_on with
  | H_zero => simp only [map_zero]
  | H_basic i x =>
    obtain ⟨n, C⟩ := i
    change coefficient w q ((refinementRelations F' q).mkQ (coverIn F' q C x)) = 0
    rw [cechHMap_in, coeffMap_zero w hw C, HomologicalComplex.homologyMap_zero]
    change (refinementRelations G' q).mkQ (coverIn G' q C 0) = 0
    rw [map_zero, map_zero]
  | H_plus a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- The old Lemma A.4.20 is false: for `S0` all hypotheses hold, but the exactness of
`Ȟ^1(G) → Ȟ^1(G) → Ȟ^1(G)` with both maps zero would force `Ȟ^1(Bool; G) = 0`. -/
theorem longExact_old_false : ¬ LongExactSequenceStatementOld ℚ Bool := by
  intro h
  obtain ⟨hκ, hex, _, _⟩ := h S0 G_shKThree G_shKThree G_shKThree S0_stalkExact 1
  have hu : ∀ K : KSet Bool, (moduleKArrow S0.u).app K = 0 := fun K => moduleKArrow_zero K
  have hv : ∀ K : KSet Bool, (moduleKArrow S0.v).app K = 0 := fun K => moduleKArrow_zero K
  have hzu : ∀ c : compactCechH F 1, coefficient (moduleKArrow S0.u) 1 c = 0 :=
    coefficient_zero _ hu 1
  have hzv : ∀ c : compactCechH F 1, coefficient (moduleKArrow S0.v) 1 c = 0 :=
    coefficient_zero _ hv 1
  refine not_subsingleton ⟨fun a b => ?_⟩
  obtain ⟨a', ha'⟩ := Set.mem_range.mp ((hex a).mp (hzv a))
  obtain ⟨b', hb'⟩ := Set.mem_range.mp ((hex b).mp (hzv b))
  rw [← ha', ← hb', hzu, hzu]

/-! ## The new premises exclude the counterexample -/

/-- `G(∅) = ℚ` is not zero, so `G` fails (ShK 1): the new hypothesis of Lemma A.4.16 and the three
new hypotheses of Lemma A.4.20 (via `S0.F = S0.G = S0.H = G`) are exactly what the counterexample
violates. -/
theorem not_shKOne_G : ¬ shKOne G := by
  intro h
  have h1 : (fun _ : PLift ((∅ : Set Bool) = ∅) => (1 : ℚ)) = (fun _ => 0) := h.elim _ _
  have h2 := congrFun h1 ⟨rfl⟩
  simp at h2

/-- `F = moduleKComplex G` fails (hShK 1): by the degree-zero equivalence this is the same
failure.  Hence the new hypotheses of Lemma A.4.17 and Proposition A.4.18 (`emptyDescent F`) are
exactly what the counterexample violates. -/
theorem not_emptyDescent_F : ¬ emptyDescent F :=
  fun h => not_shKOne_G ((emptyDescent_moduleKComplex_iff ℚ Bool G).mp h)

/-- Summary: the counterexample to the old statements satisfies none of the new hypotheses, so the
fixed statements A.4.16, A.4.17, A.4.18 and A.4.20 are not refuted by it. -/
theorem counterexample_excluded : ¬ shKOne G ∧ ¬ emptyDescent F :=
  ⟨not_shKOne_G, not_emptyDescent_F⟩

end ImplicitAtlas.Full.HA.CompactCech.EmptyNormalizationRegression
