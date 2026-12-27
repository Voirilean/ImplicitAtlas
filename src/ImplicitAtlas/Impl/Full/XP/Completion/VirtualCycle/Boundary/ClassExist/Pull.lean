import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality

/-!
# Pullback of compact Čech cohomology along a continuous map

A family of chain maps `F(K) ⟶ G(f⁻¹ K)`, natural in the compact set `K`, induces maps
`Ȟ^q(X; F) → Ȟ^q(Y; G)`.  They are compatible with the augmentations, with morphisms of
coefficients and with the squares of (A.5.3).
-/

open CategoryTheory
open scoped DirectSum

noncomputable section

namespace ImplicitAtlas.Full.HA.CompactCech.BdPull

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y, X))

/-- The preimage of a compact set. -/
def preK (K : KSet X) : KSet Y :=
  ⟨f ⁻¹' K.1, (K.2.isClosed.preimage f.continuous).isCompact⟩

theorem preK_mono {K L : KSet X} (h : L.1 ⊆ K.1) : (preK f L).1 ⊆ (preK f K).1 :=
  Set.preimage_mono h

theorem refines_pull {n m : ℕ} {C : CompactCover X n} {D : CompactCover X m} {g : Fin m → Fin n}
    (h : C.Refines D g) :
    (ImplicitAtlas.Full.VA.pullbackCover f C).Refines
      (ImplicitAtlas.Full.VA.pullbackCover f D) g :=
  fun j => Set.preimage_mono (h j)

section Family

variable {F : KComplex R X} {G : KComplex R Y} (θ : ∀ K : KSet X, F.obj K ⟶ G.obj (preK f K))
  (hθ : ∀ (K L : KSet X) (h : L.1 ⊆ K.1),
    F.res K L h ≫ θ L = θ K ≫ G.res (preK f K) (preK f L) (preK_mono f h))

include hθ in
theorem pull_res_apply (K L : KSet X) (h : L.1 ⊆ K.1) (i : ℤ) (z : (F.obj K).X i) :
    (θ L).f i ((F.res K L h).f i z) =
      (G.res (preK f K) (preK f L) (preK_mono f h)).f i ((θ K).f i z) := by
  have e := congrArg (fun φ => φ.f i z) (hθ K L h)
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using e

/-- The pullback on one Čech column. -/
def pullCol {n : ℕ} (C : CompactCover X n) (p : ℕ) (i : ℤ) :
    CechColumn C F p i →ₗ[R] CechColumn (ImplicitAtlas.Full.VA.pullbackCover f C) G p i where
  toFun x T := (θ (C.overlap T.val)).f i (x T)
  map_add' x y := by
    funext T
    exact map_add ((θ (C.overlap T.val)).f i).hom (x T) (y T)
  map_smul' c x := by
    funext T
    exact map_smul ((θ (C.overlap T.val)).f i).hom c (x T)

/-- The pullback on the graded pieces. -/
def pullGraded {n : ℕ} (C : CompactCover X n) (q : ℤ) :
    CechGraded C F q →ₗ[R] CechGraded (ImplicitAtlas.Full.VA.pullbackCover f C) G q :=
  LinearMap.pi fun p => (pullCol f θ C p (q - (p : ℤ))).comp (LinearMap.proj p)

include hθ in
theorem cechHorizontal_pullCol {n : ℕ} (C : CompactCover X n) (p : ℕ) (i : ℤ)
    (x : CechColumn C F p i) :
    cechHorizontal (ImplicitAtlas.Full.VA.pullbackCover f C) G p i (pullCol f θ C p i x) =
      pullCol f θ C (p + 1) i (cechHorizontal C F p i x) := by
  funext T
  simp only [cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, pullCol, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact (pull_res_apply f θ hθ (C.overlap (T.val.erase a.val)) (C.overlap T.val)
    (C.overlap_antitone (Finset.erase_subset _ _)) i
    (x ⟨T.val.erase a.val, by
      rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩)).symm

theorem pullCol_cast {n : ℕ} (C : CompactCover X n) (p : ℕ) {i j : ℤ} (e : i = j)
    (y : CechColumn C F p i) :
    pullCol f θ C p j (cast (congrArg (CechColumn C F p) e) y) =
      cast (congrArg (CechColumn (ImplicitAtlas.Full.VA.pullbackCover f C) G p) e)
        (pullCol f θ C p i y) := by
  subst e
  rfl

theorem pullCol_vertical {n : ℕ} (C : CompactCover X n) (p : ℕ) (i j : ℤ)
    (y : CechColumn C F p i) :
    pullCol f θ C p j (fun S => (F.obj (C.overlap S.val)).d i j (y S)) =
      fun T => (G.obj ((ImplicitAtlas.Full.VA.pullbackCover f C).overlap T.val)).d i j
        (pullCol f θ C p i y T) := by
  funext T
  have e := congrArg (fun φ => φ (y T)) ((θ (C.overlap T.val)).comm i j)
  simpa only [ModuleCat.comp_apply] using e.symm

include hθ in
theorem cechD_pull {n : ℕ} (C : CompactCover X n) (q : ℤ) (x : CechGraded C F q) :
    cechD (ImplicitAtlas.Full.VA.pullbackCover f C) G q (pullGraded f θ C q x) =
      pullGraded f θ C (q + 1) (cechD C F q x) := by
  funext p
  cases p with
  | zero =>
    have h0 : cechD C F q x 0 = fun S => (F.obj (C.overlap S.val)).d (q - ((0 : ℕ) : ℤ))
        (q + 1 - ((0 : ℕ) : ℤ)) (x 0 S) := funext fun S => cechD_zero C F q x S
    have hV := pullCol_vertical f θ C 0 (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (x 0)
    funext T
    refine (cechD_zero _ G q _ T).trans ?_
    change _ = pullCol f θ C 0 (q + 1 - ((0 : ℕ) : ℤ)) (cechD C F q x 0) T
    rw [h0, hV]
    rfl
  | succ p =>
    have e : q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) := by omega
    have hH := cechHorizontal_pullCol f θ hθ C p (q - (p : ℤ)) (x p)
    have hV := pullCol_vertical f θ C (p + 1) (q - ((p + 1 : ℕ) : ℤ))
      (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1))
    have hC := pullCol_cast f θ C (p + 1) e (cechHorizontal C F p (q - (p : ℤ)) (x p))
    have hS : pullCol f θ C (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ))
        (fun T => ((-1 : R) ^ (p + 1)) • (F.obj (C.overlap T.val)).d (q - ((p + 1 : ℕ) : ℤ))
          (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
        fun T => ((-1 : R) ^ (p + 1)) •
          (G.obj ((ImplicitAtlas.Full.VA.pullbackCover f C).overlap T.val)).d
            (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ))
            (pullCol f θ C (p + 1) (q - ((p + 1 : ℕ) : ℤ)) (x (p + 1)) T) := by
      have hm : ∀ y : CechColumn C F (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)),
          pullCol f θ C (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) (((-1 : R) ^ (p + 1)) • y) =
            ((-1 : R) ^ (p + 1)) •
              pullCol f θ C (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) y :=
        fun y => map_smul _ _ _
      rw [show (fun T => ((-1 : R) ^ (p + 1)) • (F.obj (C.overlap T.val)).d
          (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) =
          ((-1 : R) ^ (p + 1)) • (fun T => (F.obj (C.overlap T.val)).d
          (q - ((p + 1 : ℕ) : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1) T)) from rfl,
        hm, hV]
      rfl
    refine (cechD_succ _ G q (pullGraded f θ C q x) p).trans ?_
    change _ = pullCol f θ C (p + 1) (q + 1 - ((p + 1 : ℕ) : ℤ)) (cechD C F q x (p + 1))
    rw [cechD_succ C F q x p, map_add, hC, hS, ← hH]
    rfl

/-- The pullback of Čech total complexes. -/
def pullChain {n : ℕ} (C : CompactCover X n) :
    compactTotal C F ⟶ compactTotal (ImplicitAtlas.Full.VA.pullbackCover f C) G where
  f q := ModuleCat.ofHom (pullGraded f θ C q)
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [cechTotal_d, cechTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact cechD_pull f θ hθ C i x

theorem pullChain_apply {n : ℕ} (C : CompactCover X n) (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (T : {S : Finset (Fin n) // S.card = p + 1}) :
    (pullChain f θ hθ C).f q x p T = (θ (C.overlap T.val)).f (q - p) (x p T) := rfl

theorem pullChain_refine {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
    (g : Fin m → Fin n) (h : C.Refines D g) :
    pullChain f θ hθ C ≫ cechRefine (ImplicitAtlas.Full.VA.pullbackCover f C)
        (ImplicitAtlas.Full.VA.pullbackCover f D) g (refines_pull f h) G =
      cechRefine C D g h F ≫ pullChain f θ hθ D := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechRefine (ImplicitAtlas.Full.VA.pullbackCover f C)
      (ImplicitAtlas.Full.VA.pullbackCover f D) g (refines_pull f h) G).f q
      ((pullChain f θ hθ C).f q x) p T =
    (pullChain f θ hθ D).f q ((cechRefine C D g h F).f q x) p T
  rw [cechRefine_apply, pullChain_apply, cechRefine_apply]
  by_cases e : (T.val.image g).card = p + 1
  · rw [dif_pos e, dif_pos e]
    refine Eq.trans ?_ (map_smul ((θ (D.overlap T.val)).f (q - p)).hom _ _).symm
    exact congrArg (refineSign R g T.val • ·)
      (pull_res_apply f θ hθ _ _ (C.refinement_subset D g h T.val) _ _).symm
  · rw [dif_neg e, dif_neg e]
    exact (map_zero ((θ (D.overlap T.val)).f (q - p)).hom).symm

open Classical in
/-- The pullback on the sum over all covers. -/
def pullSum (q : ℤ) : sumCovers F q →ₗ[R] compactCechH G q :=
  DirectSum.toModule R (CoverIndex X) (compactCechH G q) fun U =>
    ((refinementRelations G q).mkQ.comp
      (coverIn G q (ImplicitAtlas.Full.VA.pullbackCover f U.2))).comp
      (HomologicalComplex.homologyMap (pullChain f θ hθ U.2) q).hom

theorem pullSum_coverIn {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (x : (compactTotal C F).homology q) :
    pullSum f θ hθ q (coverIn F q C x) =
      (refinementRelations G q).mkQ (coverIn G q (ImplicitAtlas.Full.VA.pullbackCover f C)
        (HomologicalComplex.homologyMap (pullChain f θ hθ C) q x)) := by
  classical
  simp only [pullSum, coverIn, DirectSum.toModule_lof]
  rfl

theorem pullSum_relations (q : ℤ) :
    refinementRelations F q ≤ LinearMap.ker (pullSum f θ hθ q) := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n, m, C, D, g, h, x, rfl⟩
  have e : HomologicalComplex.homologyMap (cechRefine (ImplicitAtlas.Full.VA.pullbackCover f C)
        (ImplicitAtlas.Full.VA.pullbackCover f D) g (refines_pull f h) G) q
        (HomologicalComplex.homologyMap (pullChain f θ hθ C) q x) =
      HomologicalComplex.homologyMap (pullChain f θ hθ D) q
        (HomologicalComplex.homologyMap (cechRefine C D g h F) q x) := by
    have e' := congrArg (fun φ : compactTotal C F ⟶
        compactTotal (ImplicitAtlas.Full.VA.pullbackCover f D) G =>
        (HomologicalComplex.homologyMap φ q) x) (pullChain_refine f θ hθ C D g h)
    simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] using e'
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, pullSum_coverIn, pullSum_coverIn,
    sub_eq_zero, coverIn_refine (ImplicitAtlas.Full.VA.pullbackCover f C)
      (ImplicitAtlas.Full.VA.pullbackCover f D) g (refines_pull f h) G q, e]

/-- The pullback on compact Čech cohomology. -/
def pull (q : ℤ) : compactCechH F q →ₗ[R] compactCechH G q :=
  Submodule.liftQ (refinementRelations F q) (pullSum f θ hθ q) (pullSum_relations f θ hθ q)

theorem pull_in {n : ℕ} (C : CompactCover X n) (q : ℤ) (x : (compactTotal C F).homology q) :
    pull f θ hθ q ((refinementRelations F q).mkQ (coverIn F q C x)) =
      (refinementRelations G q).mkQ (coverIn G q (ImplicitAtlas.Full.VA.pullbackCover f C)
        (HomologicalComplex.homologyMap (pullChain f θ hθ C) q x)) := by
  unfold pull
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact pullSum_coverIn f θ hθ C q x

theorem aug_pull_col {n : ℕ} (C : CompactCover X n) (q i : ℤ) (e : q = i)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q)
    (T : {T : Finset (Fin n) // T.card = 0 + 1})
    (hθ' : ∀ (z : (F.obj ⟨Set.univ, isCompact_univ⟩).X q),
      (θ (C.overlap T.val)).f q
          ((F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f q z) =
        (G.res ⟨Set.univ, isCompact_univ⟩
            ((ImplicitAtlas.Full.VA.pullbackCover f C).overlap T.val) (Set.subset_univ _)).f q
          ((θ ⟨Set.univ, isCompact_univ⟩).f q z)) :
    (θ (C.overlap T.val)).f i
        ((cast (congrArg (CechColumn C F 0) e)
          (show CechColumn C F 0 q from fun S =>
            (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S.val) (Set.subset_univ _)).f q x)) T) =
      (cast (congrArg (CechColumn (ImplicitAtlas.Full.VA.pullbackCover f C) G 0) e)
        (show CechColumn (ImplicitAtlas.Full.VA.pullbackCover f C) G 0 q from fun S =>
          (G.res ⟨Set.univ, isCompact_univ⟩
              ((ImplicitAtlas.Full.VA.pullbackCover f C).overlap S.val) (Set.subset_univ _)).f q
            ((θ ⟨Set.univ, isCompact_univ⟩).f q x))) T := by
  subst e
  exact hθ' x

include hθ in
theorem cechAugmentation_pull {n : ℕ} (C : CompactCover X n) :
    cechAugmentation C F ≫ pullChain f θ hθ C =
      θ ⟨Set.univ, isCompact_univ⟩ ≫
        cechAugmentation (ImplicitAtlas.Full.VA.pullbackCover f C) G := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show (pullChain f θ hθ C).f q ((cechAugmentation C F).f q x) =
    (cechAugmentation (ImplicitAtlas.Full.VA.pullbackCover f C) G).f q
      ((θ ⟨Set.univ, isCompact_univ⟩).f q x)
  funext p
  cases p with
  | zero =>
    funext T
    refine (pullChain_apply f θ hθ C q _ 0 T).trans ?_
    rw [cechAugmentation_zero C F q x]
    refine Eq.trans ?_ (congrFun (cechAugmentation_zero
      (ImplicitAtlas.Full.VA.pullbackCover f C) G q
      ((θ ⟨Set.univ, isCompact_univ⟩).f q x)) T).symm
    exact aug_pull_col f θ C q (q - ((0 : ℕ) : ℤ)) (by omega) x T
      (fun z => pull_res_apply f θ hθ _ _ (Set.subset_univ _) q z)
  | succ p =>
    funext T
    refine (pullChain_apply f θ hθ C q _ (p + 1) T).trans ?_
    rw [cechAugmentation_succ C F q x p]
    refine Eq.trans (map_zero ((θ (C.overlap T.val)).f (q - ((p + 1 : ℕ) : ℤ))).hom) ?_
    exact (congrFun (cechAugmentation_succ
      (ImplicitAtlas.Full.VA.pullbackCover f C) G q
      ((θ ⟨Set.univ, isCompact_univ⟩).f q x) p) T).symm

theorem pull_augment (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    pull f θ hθ q (augment F q x) =
      augment G q (HomologicalComplex.homologyMap (θ ⟨Set.univ, isCompact_univ⟩) q x :) := by
  have e : HomologicalComplex.homologyMap (pullChain f θ hθ (trivialCover X)) q
        (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q x) =
      HomologicalComplex.homologyMap
        (cechAugmentation (ImplicitAtlas.Full.VA.pullbackCover f (trivialCover X)) G) q
        (HomologicalComplex.homologyMap (θ ⟨Set.univ, isCompact_univ⟩) q x :) := by
    have e' := congrArg (fun φ : F.obj ⟨Set.univ, isCompact_univ⟩ ⟶
        compactTotal (ImplicitAtlas.Full.VA.pullbackCover f (trivialCover X)) G =>
        (HomologicalComplex.homologyMap φ q) x) (cechAugmentation_pull f θ hθ (trivialCover X))
    simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] using e'
  rw [cechAugmentH_cover F (trivialCover X) q x, pull_in, e,
    ← cechAugmentH_cover G (ImplicitAtlas.Full.VA.pullbackCover f (trivialCover X)) q]

end Family

section Coefficients

variable {F F2 : KComplex R X} {G G2 : KComplex R Y}
  (θ : ∀ K : KSet X, F.obj K ⟶ G.obj (preK f K))
  (hθ : ∀ (K L : KSet X) (h : L.1 ⊆ K.1),
    F.res K L h ≫ θ L = θ K ≫ G.res (preK f K) (preK f L) (preK_mono f h))
  (θ2 : ∀ K : KSet X, F2.obj K ⟶ G2.obj (preK f K))
  (hθ2 : ∀ (K L : KSet X) (h : L.1 ⊆ K.1),
    F2.res K L h ≫ θ2 L = θ2 K ≫ G2.res (preK f K) (preK f L) (preK_mono f h))
  (u : KArrow F F2) (v : KArrow G G2)
  (huv : ∀ K, u.app K ≫ θ2 K = θ K ≫ v.app (preK f K))

include huv in
theorem pull_coefficient (q : ℤ) (w : compactCechH F q) :
    pull f θ2 hθ2 q (coefficient u q w) = coefficient v q (pull f θ hθ q w) := by
  classical
  have hc : ∀ {n : ℕ} (C : CompactCover X n),
      cechCoeffMap C u ≫ pullChain f θ2 hθ2 C =
        pullChain f θ hθ C ≫ cechCoeffMap (ImplicitAtlas.Full.VA.pullbackCover f C) v := by
    intro n C
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine funext fun p => funext fun T => ?_
    have e := congrArg (fun φ => φ.f (i - p) (x p T)) (huv (C.overlap T.val))
    simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using e
  have key : (pull f θ2 hθ2 q).comp (coefficient u q) =
      (coefficient v q).comp (pull f θ hθ q) := by
    apply Submodule.linearMap_qext
    apply DirectSum.linearMap_ext
    intro U
    apply LinearMap.ext
    intro x
    show pull f θ2 hθ2 q (coefficient u q
        ((refinementRelations F q).mkQ (coverIn F q U.2 x))) =
      coefficient v q (pull f θ hθ q ((refinementRelations F q).mkQ (coverIn F q U.2 x)))
    have e : HomologicalComplex.homologyMap (pullChain f θ2 hθ2 U.2) q
          (HomologicalComplex.homologyMap (cechCoeffMap U.2 u) q x) =
        HomologicalComplex.homologyMap
          (cechCoeffMap (ImplicitAtlas.Full.VA.pullbackCover f U.2) v) q
          (HomologicalComplex.homologyMap (pullChain f θ hθ U.2) q x) := by
      have e' := congrArg (fun φ : compactTotal U.2 F ⟶
          compactTotal (ImplicitAtlas.Full.VA.pullbackCover f U.2) G2 =>
          (HomologicalComplex.homologyMap φ q) x) (hc U.2)
      simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] using e'
    rw [cechHMap_in, pull_in, pull_in, cechHMap_in, e]
  exact LinearMap.congr_fun key w

end Coefficients

section Square

/-- Naturality of the degree-zero inclusion `H⁰K[0] → τ_{≥0}K`. -/
theorem degreeZeroInclusion_natural {K L : CochainComplex (ModuleCat.{0} R) ℤ} (φ : K ⟶ L) :
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap φ 0) ≫ degreeZeroInclusionApp L =
      degreeZeroInclusionApp K ≫ CochainComplex.truncGEMap φ 0 := by
  have key := homologyToTruncGE0_natural φ
  refine HomologicalComplex.from_single_hom_ext ?_
  show ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
      (HomologicalComplex.homologyMap φ 0) ≫ degreeZeroInclusionApp L).f 0 =
    (degreeZeroInclusionApp K ≫ CochainComplex.truncGEMap φ 0).f 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.single_map_f_self, degreeZeroInclusionApp_f, degreeZeroInclusionApp_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [key]

variable {F : KComplex R X} {G : KComplex R Y} (θ : ∀ K : KSet X, F.obj K ⟶ G.obj (preK f K))
  (hθ : ∀ (K L : KSet X) (h : L.1 ⊆ K.1),
    F.res K L h ≫ θ L = θ K ≫ G.res (preK f K) (preK f L) (preK_mono f h))

/-- The induced maps on the degree-zero cohomology presheaves. -/
def zeroFam (K : KSet X) : (zeroKComplex F).obj K ⟶ (zeroKComplex G).obj (preK f K) :=
  (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (HomologicalComplex.homologyMap (θ K) 0)

/-- The induced maps on the truncations. -/
def truncFam (K : KSet X) : (truncKComplex F).obj K ⟶ (truncKComplex G).obj (preK f K) :=
  CochainComplex.truncGEMap (θ K) 0

include hθ in
theorem zeroFam_nat (K L : KSet X) (h : L.1 ⊆ K.1) :
    (zeroKComplex F).res K L h ≫ zeroFam f θ L =
      zeroFam f θ K ≫ (zeroKComplex G).res (preK f K) (preK f L) (preK_mono f h) := by
  show (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (F.res K L h) 0) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (θ L) 0) =
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (θ K) 0) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HomologicalComplex.homologyMap (G.res (preK f K) (preK f L) (preK_mono f h)) 0)
  rw [← Functor.map_comp, ← Functor.map_comp, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, hθ K L h]

include hθ in
theorem truncFam_nat (K L : KSet X) (h : L.1 ⊆ K.1) :
    (truncKComplex F).res K L h ≫ truncFam f θ L =
      truncFam f θ K ≫ (truncKComplex G).res (preK f K) (preK f L) (preK_mono f h) := by
  show CochainComplex.truncGEMap (F.res K L h) 0 ≫ CochainComplex.truncGEMap (θ L) 0 =
    CochainComplex.truncGEMap (θ K) 0 ≫
      CochainComplex.truncGEMap (G.res (preK f K) (preK f L) (preK_mono f h)) 0
  refine (HomologicalComplex.truncGEMap_comp _ _ (ComplexShape.embeddingUpIntGE 0)).symm.trans
    (Eq.trans ?_ (HomologicalComplex.truncGEMap_comp _ _ (ComplexShape.embeddingUpIntGE 0)))
  exact congrArg (fun φ => CochainComplex.truncGEMap φ 0) (hθ K L h)

theorem zeroArrow_fam (K : KSet X) :
    (zeroArrow F).app K ≫ truncFam f θ K = zeroFam f θ K ≫ (zeroArrow G).app (preK f K) :=
  (degreeZeroInclusion_natural (θ K)).symm

theorem truncArrow_fam (K : KSet X) :
    (truncArrow F).app K ≫ truncFam f θ K = θ K ≫ (truncArrow G).app (preK f K) :=
  CochainComplex.πTruncGE_naturality (θ K) 0

variable
  {SF : CompactModule R X} {SG : CompactModule R Y}
  (θS : ∀ K : KSet X, (moduleKComplex SF).obj K ⟶ (moduleKComplex SG).obj (preK f K))
  (hθS : ∀ (K L : KSet X) (h : L.1 ⊆ K.1),
    (moduleKComplex SF).res K L h ≫ θS L =
      θS K ≫ (moduleKComplex SG).res (preK f K) (preK f L) (preK_mono f h))
  (jF : KArrow (zeroKComplex F) (moduleKComplex SF))
  (jG : KArrow (zeroKComplex G) (moduleKComplex SG))
  (hj : ∀ K, zeroFam f θ K ≫ jG.app (preK f K) = jF.app K ≫ θS K)

include hθ hj in
/-- The squares of (A.5.3) are compatible with pullback. -/
theorem pull_square (q : ℤ) (hG : Function.Injective (coefficient (zeroArrow G) q))
    (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q)
    (a : compactCechH (moduleKComplex SF) q) (b : compactCechH (moduleKComplex SG) q)
    (ha : ∃ w, coefficient (zeroArrow F) q w = coefficient (truncArrow F) q (augment F q z) ∧
      coefficient jF q w = a)
    (hb : ∃ w, coefficient (zeroArrow G) q w = coefficient (truncArrow G) q
        (augment G q (HomologicalComplex.homologyMap (θ ⟨Set.univ, isCompact_univ⟩) q z :)) ∧
      coefficient jG q w = b) :
    pull f θS hθS q a = b := by
  obtain ⟨w, hw1, hw2⟩ := ha
  obtain ⟨w', hw1', hw2'⟩ := hb
  have e : w' = pull f (zeroFam f θ) (zeroFam_nat f θ hθ) q w := by
    apply hG
    refine hw1'.trans ?_
    rw [← pull_coefficient f (zeroFam f θ) (zeroFam_nat f θ hθ) (truncFam f θ)
        (truncFam_nat f θ hθ) (zeroArrow F) (zeroArrow G) (zeroArrow_fam f θ) q w, hw1,
      pull_coefficient f θ hθ (truncFam f θ) (truncFam_nat f θ hθ) (truncArrow F)
        (truncArrow G) (truncArrow_fam f θ) q, pull_augment]
  rw [← hw2', e, ← hw2]
  exact pull_coefficient f (zeroFam f θ) (zeroFam_nat f θ hθ) θS hθS jF jG
    (fun K => (hj K).symm) q w

end Square

end ImplicitAtlas.Full.HA.CompactCech.BdPull
