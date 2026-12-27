import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.SA.PullOrientationComp
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.Basic

/-! (5.0.2): the comparison is natural for continuous maps.  Partitions of the target are
pulled back, and the nerve maps of the pullback intertwine both sides of (5.0.1). -/

noncomputable section
open CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Naturality

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

local instance (priority := high) partsOrder {Z : Type} [TopologicalSpace Z] (Q : Pieces Z) :
    LinearOrder ↥Q.parts := nerveOrder Q

local instance (priority := high) partsDecEq {Z : Type} [TopologicalSpace Z] (Q : Pieces Z) :
    DecidableEq ↥Q.parts := (nerveOrder Q).decidableEq

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Labels and simplices -/

/-- Composition of a singular simplex with a continuous map. -/
def pushSimplex (f : C(X,Y)) {d : ℕ} (σ : Shadow.Simplex X d) : Shadow.Simplex Y d :=
  CategoryStruct.comp (obj := TopCat) σ (f : TopCat.of X ⟶ TopCat.of Y)

theorem vertex_label (f : C(X,Y)) (P : Pieces Y) (x : X) :
    Pieces.comapVertex f P (Shadow.label (Pieces.comap f P) x) = Shadow.label P (f x) := by
  apply Subtype.ext
  by_contra h
  have h1 : f x ∈ (Pieces.comapVertex f P (Shadow.label (Pieces.comap f P) x)).val :=
    (Set.ext_iff.1 (Pieces.preimage_comapVertex f P (Shadow.label (Pieces.comap f P) x)) x).2
      ((Pieces.comap f P).covers x).choose_spec.2
  exact Set.disjoint_left.1 (P.pairwiseDisjoint (Pieces.comapVertex f P _).2
    (Shadow.label P (f x)).2 h) h1 (P.covers (f x)).choose_spec.2

theorem simplexImage_pos {Z : Type} [TopologicalSpace Z] (P : Pieces Z) (d : ℕ)
    (σ : Shadow.Simplex Z d) (g : Fin (d+1) → ↥P.parts)
    (hg : g = fun i => Shadow.label P (σ (Shadow.vertex d i)))
    (h : (Finset.univ.image g).card = d+1 ∧ ∃ x : Z, ∀ E ∈ Finset.univ.image g, x ∈ closure E.val) :
    Shadow.simplexImage P d σ =
      Finsupp.single (⟨Finset.univ.image g, h⟩ : nerveFaces P d) (pullSign g Finset.univ : ℚ) := by
  subst hg
  unfold Shadow.simplexImage
  dsimp only
  rw [dif_pos (by convert h)]
  congr!

theorem simplexImage_neg {Z : Type} [TopologicalSpace Z] (P : Pieces Z) (d : ℕ)
    (σ : Shadow.Simplex Z d) (g : Fin (d+1) → ↥P.parts)
    (hg : g = fun i => Shadow.label P (σ (Shadow.vertex d i)))
    (h : ¬ ((Finset.univ.image g).card = d+1 ∧
      ∃ x : Z, ∀ E ∈ Finset.univ.image g, x ∈ closure E.val)) :
    Shadow.simplexImage P d σ = 0 := by
  subst hg
  unfold Shadow.simplexImage
  dsimp only
  rw [dif_neg (fun h' => h (by convert h'))]

theorem simplexImage_push (f : C(X,Y)) (P : Pieces Y) (d : ℕ) (σ : Shadow.Simplex X d)
    (hσ : ∃ x : X, ∀ t, x ∈ closure (Shadow.label (Pieces.comap f P) (σ t)).val) :
    Shadow.simplexImage P d (pushSimplex f σ) =
      ImplicitAtlas.Full.SA.nerveMap ℚ (NerveArrow.pull f P) d (Shadow.simplexImage (Pieces.comap f P) d σ) := by
  classical
  set gQ : Fin (d+1) → ↥(Pieces.comap f P).parts :=
    fun i => Shadow.label (Pieces.comap f P) (σ (Shadow.vertex d i)) with hgQ
  set gP : Fin (d+1) → ↥P.parts := fun i =>
    Shadow.label P ((pushSimplex f σ) (Shadow.vertex d i)) with hgP
  have hg : gP = Pieces.comapVertex f P ∘ gQ := by
    funext i
    exact (vertex_label f P _).symm
  have meetQ : ∃ x : X, ∀ E ∈ Finset.univ.image gQ, x ∈ closure E.val := by
    obtain ⟨x, hx⟩ := hσ
    refine ⟨x, fun E hE => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hE
    exact hx _
  have himg : Finset.univ.image gP = (Finset.univ.image gQ).image (Pieces.comapVertex f P) := by
    rw [hg, Finset.image_image]
  have hinjP : (Finset.univ.image gP).card = d+1 →
      Set.InjOn (Pieces.comapVertex f P ∘ gQ) (Finset.univ : Finset (Fin (d+1))) := by
    intro h
    apply Finset.card_image_iff.1
    rw [← hg, h, Finset.card_univ, Fintype.card_fin]
  by_cases hc : (Finset.univ.image gQ).card = d+1
  · rw [simplexImage_pos (Pieces.comap f P) d σ gQ rfl ⟨hc, meetQ⟩]
    unfold ImplicitAtlas.Full.SA.nerveMap
    rw [Finsupp.linearCombination_single]
    have hinjQ : Set.InjOn gQ (Finset.univ : Finset (Fin (d+1))) := by
      apply Finset.card_image_iff.1
      rw [hc, Finset.card_univ, Fintype.card_fin]
    by_cases hi : Set.InjOn (NerveArrow.pull f P).vertex (Finset.univ.image gQ)
    · rw [dif_pos hi]
      have hcomp : Set.InjOn (Pieces.comapVertex f P ∘ gQ) (Finset.univ : Finset (Fin (d+1))) :=
        Set.InjOn.comp (g := Pieces.comapVertex f P) hi hinjQ
          (fun i _ => Finset.mem_image_of_mem gQ (Finset.mem_univ i))
      have hcP : (Finset.univ.image gP).card = d+1 ∧
          ∃ y : Y, ∀ E ∈ Finset.univ.image gP, y ∈ closure E.val := by
        rw [himg]
        exact ⟨(NerveArrow.pull f P).image_card ⟨_, hc, meetQ⟩ hi,
          (NerveArrow.pull f P).image_meets ⟨_, hc, meetQ⟩⟩
      rw [simplexImage_pos P d (pushSimplex f σ) gP rfl hcP, Finsupp.smul_single]
      have hsign : pullSign gP Finset.univ = pullSign gQ Finset.univ *
          pullSign (Pieces.comapVertex f P) (Finset.univ.image gQ) := by
        rw [hg]
        exact pullSign_composite gQ (Pieces.comapVertex f P) Finset.univ hcomp
      congr 1
      · exact Subtype.ext himg
      · rw [hsign, Int.cast_mul, smul_eq_mul]
        rfl
    · rw [dif_neg hi, smul_zero]
      refine simplexImage_neg P d (pushSimplex f σ) gP rfl ?_
      rintro ⟨hcP, -⟩
      apply hi
      have h := Set.InjOn.image_of_comp (g := Pieces.comapVertex f P) (hinjP hcP)
      rw [← Finset.coe_image] at h
      exact h
  · rw [simplexImage_neg (Pieces.comap f P) d σ gQ rfl (fun h => hc h.1), map_zero]
    refine simplexImage_neg P d (pushSimplex f σ) gP rfl ?_
    rintro ⟨hcP, -⟩
    apply hc
    have h : Set.InjOn gQ (Finset.univ : Finset (Fin (d+1))) := (hinjP hcP).of_comp
    rw [Finset.card_image_of_injOn h, Finset.card_univ, Fintype.card_fin]

/-! ### Singular chains -/

/-- The chain map of a continuous map. -/
def chainMap (f : C(X,Y)) : singularChainComplex ℚ X ⟶ singularChainComplex ℚ Y :=
  (TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (ModuleCat.free ℚ) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _).map
      (X := TopCat.of X) (Y := TopCat.of Y) f

def pushCycle (f : C(X,Y)) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) :
    (singularChainComplex ℚ Y).cycles d :=
  HomologicalComplex.cyclesMap (chainMap f) d a

theorem coefficients_push (f : C(X,Y)) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) :
    Shadow.coefficients d (pushCycle f d a) =
      Finsupp.mapDomain (pushSimplex f) (Shadow.coefficients d a) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainMap f) d) a
  exact h.trans rfl

theorem homology_push (f : C(X,Y)) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) :
    (singularChainComplex ℚ Y).homologyπ d (pushCycle f d a) =
      VFC.push d f ((singularChainComplex ℚ X).homologyπ d a) :=
  (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (chainMap f) d) a).symm

theorem small_push (f : C(X,Y)) (P : Pieces Y) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small (Pieces.comap f P) d a) : Shadow.Small P d (pushCycle f d a) := by
  classical
  intro τ hτ
  rw [coefficients_push] at hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  obtain ⟨x, hx⟩ := ha σ hσ
  refine ⟨f x, fun t => ?_⟩
  change f x ∈ closure (Shadow.label P (f (σ t))).val
  rw [← vertex_label f P (σ t)]
  exact map_mem_closure f.continuous (hx t) (fun y hy =>
    (Set.ext_iff.1 (Pieces.preimage_comapVertex f P
      (Shadow.label (Pieces.comap f P) (σ t))) y).2 hy)

theorem nerveImage_push (f : C(X,Y)) (P : Pieces Y) (d : ℕ)
    (a : (singularChainComplex ℚ X).cycles d) (ha : Shadow.Small (Pieces.comap f P) d a) :
    Shadow.nerveImage P d (pushCycle f d a) =
      ImplicitAtlas.Full.SA.nerveMap ℚ (NerveArrow.pull f P) d (Shadow.nerveImage (Pieces.comap f P) d a) := by
  unfold Shadow.nerveImage
  rw [coefficients_push, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, map_finsupp_sum]
  refine Finsupp.sum_congr fun σ hσ => ?_
  rw [map_smul, Function.comp_apply, simplexImage_push f P d σ (ha σ hσ)]

/-! ### The derived limit -/

abbrev L (Z : Type) [TopologicalSpace Z] := derivedLimit (nerveSystem ℚ Z)

/-- Transport along an equality of degrees. -/
def cst (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) {n m : ℤ} (h : n = m) (x : C.X n) : C.X m :=
  cast (congrArg (fun k => (C.X k : Type)) h) x

theorem cst_sub (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) {n m : ℤ} (h : n = m) (x y : C.X n) :
    cst C h (x - y) = cst C h x - cst C h y := by
  subst h
  rfl

theorem cst_map {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ} (φ : C ⟶ D) {n m : ℤ} (h : n = m)
    (x : C.X n) : cst D h (φ.f n x) = φ.f m (cst C h x) := by
  subst h
  rfl

theorem cast_d (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) {a b b' : ℤ} (h : b = b')
    (p : (C.X b : Type) = C.X b') (y : C.X a) : cast p (C.d a b y) = C.d a b' y := by
  subst h
  rfl

theorem degree_eq (d : ℕ) : -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) := by
  rw [Nat.cast_zero, sub_zero]

theorem projection_eq (P : Pieces Y) (d : ℕ) (b : (L Y).cycles (-(d : ℤ))) :
    Shadow.projection P d b =
      nerveBasis ℚ Y P d (cst ((nerveSystem ℚ Y).obj P) (degree_eq d)
        ((L Y).iCycles (-(d : ℤ)) b 0 (OrderHom.const _ P))) := by
  unfold Shadow.projection cst
  refine congrArg _ (eq_of_heq ?_)
  simp only [eq_mp_eq_cast, eq_mpr_eq_cast, cast_cast]
  exact (cast_heq _ _).trans (cast_heq _ _).symm

theorem d_column_zero (F : InverseComplex ℚ (Pieces Y)) (i j : ℤ) (hij : i + 1 = j)
    (x : (derivedLimit F).X i) (σ : Fin 1 →o Pieces Y) (i' j' : ℤ)
    (hi : i - ((0 : ℕ) : ℤ) = i') (hj : j - ((0 : ℕ) : ℤ) = j') :
    cst (F.obj (σ 0)) hj ((derivedLimit F).d i j x 0 σ) =
      (F.obj (σ 0)).d i' j' (cst (F.obj (σ 0)) hi (x 0 σ)) := by
  subst hij hi hj
  rw [derivedLimit_d_zero, pow_zero, one_smul]
  exact cast_d _ (by omega) _ _

theorem projection_push (f : C(X,Y)) (P : Pieces Y) (d : ℕ) (b : (L X).cycles (-(d : ℤ))) :
    Shadow.projection P d (HomologicalComplex.cyclesMap (steenrodPush ℚ f) (-(d : ℤ)) b) =
      ImplicitAtlas.Full.SA.nerveMap ℚ (NerveArrow.pull f P) d (Shadow.projection (Pieces.comap f P) d b) := by
  rw [projection_eq, projection_eq]
  have h : (L Y).iCycles (-(d : ℤ))
      (HomologicalComplex.cyclesMap (steenrodPush ℚ f) (-(d : ℤ)) b) =
      (steenrodPush ℚ f).f (-(d : ℤ)) ((L X).iCycles (-(d : ℤ)) b) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (steenrodPush ℚ f) (-(d : ℤ))) b
  rw [h]
  have h2 : (steenrodPush ℚ f).f (-(d : ℤ)) ((L X).iCycles (-(d : ℤ)) b) 0 (OrderHom.const _ P) =
      (nerveChainMap ℚ (NerveArrow.pull f P)).f (-(d : ℤ) - ((0 : ℕ) : ℤ))
        ((L X).iCycles (-(d : ℤ)) b 0 (OrderHom.const _ (Pieces.comap f P))) := rfl
  rw [h2]
  have h3 := cst_map (nerveChainMap ℚ (NerveArrow.pull f P)) (degree_eq d)
    ((L X).iCycles (-(d : ℤ)) b 0 (OrderHom.const _ (Pieces.comap f P)))
  exact (congrArg (nerveBasis ℚ Y P d) h3).trans
    (nerveChainMap_apply ℚ (NerveArrow.pull f P) d _)

/-- Homologous cycles have projections differing by a nerve boundary. -/
theorem projection_homologous (P : Pieces Y) (d : ℕ) (b b' : (L Y).cycles (-(d : ℤ)))
    (h : (L Y).homologyπ (-(d : ℤ)) b = (L Y).homologyπ (-(d : ℤ)) b') :
    ∃ e : NerveGroup ℚ P (d+1),
      Shadow.projection P d b - Shadow.projection P d b' = nerveBoundary ℚ P d e := by
  have hsucc : -((d+1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by
    push_cast
    ring
  have hprev : (ComplexShape.up ℤ).prev (-(d : ℤ)) = -((d+1 : ℕ) : ℤ) := by
    rw [CochainComplex.prev]
    push_cast
    ring
  have ex : (ShortComplex.mk ((L Y).toCycles (-((d+1 : ℕ) : ℤ)) (-(d : ℤ)))
      ((L Y).homologyπ (-(d : ℤ)))
      ((L Y).toCycles_comp_homologyπ (-((d+1 : ℕ) : ℤ)) (-(d : ℤ)))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      ((L Y).homologyIsCokernel (-((d+1 : ℕ) : ℤ)) (-(d : ℤ)) hprev)
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex (b - b')
    (show (L Y).homologyπ (-(d : ℤ)) (b - b') = 0 by rw [map_sub, h, sub_self])
  replace hc : (L Y).toCycles (-((d+1 : ℕ) : ℤ)) (-(d : ℤ)) c = b - b' := hc
  have hc' : (L Y).d (-((d+1 : ℕ) : ℤ)) (-(d : ℤ)) c =
      (L Y).iCycles (-(d : ℤ)) b - (L Y).iCycles (-(d : ℤ)) b' := by
    rw [← map_sub, ← hc]
    exact (ConcreteCategory.congr_hom
      ((L Y).toCycles_i (-((d+1 : ℕ) : ℤ)) (-(d : ℤ))) c).symm
  have hdeg : -((d+1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = -((d+1 : ℕ) : ℤ) := by
    rw [Nat.cast_zero, sub_zero]
  have key := d_column_zero (nerveSystem ℚ Y) _ _ hsucc c (OrderHom.const _ P) _ _ hdeg
    (degree_eq d)
  refine ⟨nerveBasis ℚ Y P (d+1) (cst ((nerveSystem ℚ Y).obj P) hdeg
    (c 0 (OrderHom.const _ P))), ?_⟩
  rw [projection_eq, projection_eq, ← map_sub]
  have h0 : cst ((nerveSystem ℚ Y).obj P) (degree_eq d)
        ((L Y).iCycles (-(d : ℤ)) b 0 (OrderHom.const _ P)) -
      cst ((nerveSystem ℚ Y).obj P) (degree_eq d)
        ((L Y).iCycles (-(d : ℤ)) b' 0 (OrderHom.const _ P)) =
      cst ((nerveSystem ℚ Y).obj P) (degree_eq d)
        ((L Y).d (-((d+1 : ℕ) : ℤ)) (-(d : ℤ)) c 0 (OrderHom.const _ P)) := by
    rw [hc']
    exact (cst_sub _ _ _ _).symm
  rw [h0]
  exact (congrArg (nerveBasis ℚ Y P d) key).trans
    (nerveCoordinates_d ℚ P d (cst ((nerveSystem ℚ Y).obj P) hdeg (c 0 (OrderHom.const _ P))))

/-! ### Naturality -/

theorem matches_push (f : C(X,Y)) (d : ℕ) (z : SteenrodH ℚ X d) (y : VFC.HQ d X)
    (hm : Shadow.Matches d z y) :
    Shadow.Matches d (steenrodPushH ℚ f d z) (VFC.push d f y) := by
  intro P
  obtain ⟨⟨a, ha, hsm⟩, hall⟩ := hm (Pieces.comap f P)
  have ha' : (singularChainComplex ℚ Y).homologyπ d (pushCycle f d a) = VFC.push d f y := by
    rw [homology_push, ha]
  have hsm' := small_push f P d a hsm
  refine ⟨⟨_, ha', hsm'⟩, fun c hc hcsm b hb => ?_⟩
  have hsur : Function.Surjective ((L X).homologyπ (-(d : ℤ))) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨b0, hb0⟩ := hsur z
  have hb1 : (L Y).homologyπ (-(d : ℤ))
      (HomologicalComplex.cyclesMap (steenrodPush ℚ f) (-(d : ℤ)) b0) =
      steenrodPushH ℚ f d z := by
    rw [← hb0]
    exact (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (steenrodPush ℚ f) (-(d : ℤ))) b0).symm
  obtain ⟨e1, he1⟩ := hall a ha hsm b0 hb0
  obtain ⟨e2, he2⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.compare
      P d (pushCycle f d a) c hsm' hcsm (ha'.trans hc.symm)
  obtain ⟨e3, he3⟩ := projection_homologous P d b _ (hb.trans hb1.symm)
  refine ⟨e3 + ImplicitAtlas.Full.SA.nerveMap ℚ (NerveArrow.pull f P) (d+1) e1 + e2, ?_⟩
  rw [map_add, map_add, ← he3, nerveMap_boundary, ← he1, ← he2, map_sub, ← projection_push,
    ← nerveImage_push f P d a hsm]
  abel

theorem proved :
    (∀ (X : Type) [TopologicalSpace X] (h : FinitePolyhedron X),
      CompactSpace X ∧ T2Space X ∧ ∀ d : ℕ,
        (∀ z : SteenrodH ℚ X d, ∃! y : VFC.HQ d X, Shadow.Matches d z y) ∧
        (∀ z y, Shadow.Matches d z y ↔ y = polyhedralImage X h d z) ∧
        ∃ e : SteenrodH ℚ X d ≃ₗ[ℚ] VFC.HQ d X, ∀ z, e z = polyhedralImage X h d z) →
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (h : FinitePolyhedron X) (k : FinitePolyhedron Y) (d : ℕ)
      (f : C(X,Y)) (z : SteenrodH ℚ X d),
        polyhedralImage Y k d (steenrodPushH ℚ f d z) =
          VFC.push d f (polyhedralImage X h d z) := by
  intro hfirst X Y _ _ h k d f z
  have hm : Shadow.Matches d z (polyhedralImage X h d z) :=
    (((hfirst X h).2.2 d).2.1 z _).2 rfl
  exact ((((hfirst Y k).2.2 d).2.1 _ _).1 (matches_push f d z _ hm)).symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Naturality
end
