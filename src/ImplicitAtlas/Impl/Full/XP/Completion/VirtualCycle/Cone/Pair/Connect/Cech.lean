import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.CoverSys
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic

/-!
Pardon, arXiv:1309.2370v6, Appendix A.5 and the last part of Proposition 4.4.2: facts about the
comparison (A.5.3) `H^q F(X) → Ȟ^q(X; F) → Ȟ^q(X; τ_{≥0}F) ← Ȟ^q(X; H^0 F)`.

* the comparison square exists as soon as the three arrows are bijective;
* comparison squares are natural in morphisms of complexes of `K`-presheaves;
* the comparison intertwines connecting maps: a lift `w` of a cocycle `x` with `d w = u r`
  produces, on a fine enough finite compact cover, a Čech lift witnessing `CechConnects`.
-/

noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory Opposite ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech

namespace ImplicitAtlas.Full.HA.CompactCech.PairConnect

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact
open ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-! ## Classes on one cover -/

/-- The class in compact Čech cohomology of a cohomology class on one finite compact cover. -/
def cls (F : KComplex R X) (q : ℤ) (a : CoverIndex X) :
    ↥((compactTotal a.2 F).homology q) →ₗ[R] compactCechH F q :=
  (refinementRelations F q).mkQ ∘ₗ coverIn F q a.2

/-- The refinement chain map of a morphism of covers. -/
def ref (F : KComplex R X) {a b : CoverIndex X} (f : Rf a b) :
    compactTotal a.2 F ⟶ compactTotal b.2 F :=
  cechRefine a.2 b.2 f.1 f.2 F

theorem cls_ref (F : KComplex R X) (q : ℤ) {a b : CoverIndex X} (f : Rf a b)
    (x : (compactTotal a.2 F).homology q) :
    cls F q a x = cls F q b (HomologicalComplex.homologyMap (ref F f) q x) :=
  coverIn_refine a.2 b.2 f.1 f.2 F q x

theorem exists_cls (F : KComplex R X) (q : ℤ) (ω : compactCechH F q) :
    ∃ (a : CoverIndex X) (x : (compactTotal a.2 F).homology q), ω = cls F q a x := by
  obtain ⟨a, x, hx⟩ := (coverSys F q).exists_rep ((eqvH F q) ω)
  refine ⟨a, x, ?_⟩
  have h := congrArg (eqvH F q).symm hx
  rw [LinearEquiv.symm_apply_apply, eqvH_symm_ι] at h
  exact h

theorem cls_eq_zero (F : KComplex R X) (q : ℤ) (a : CoverIndex X)
    (x : (compactTotal a.2 F).homology q) (h : cls F q a x = 0) :
    ∃ (b : CoverIndex X) (f : Rf a b), HomologicalComplex.homologyMap (ref F f) q x = 0 := by
  have h0 : (coverSys F q).ι a x = 0 := by
    apply (eqvH F q).symm.injective
    rw [map_zero, eqvH_symm_ι]
    exact h
  exact (coverSys F q).zero_exact a x h0

theorem coefficient_cls {F G : KComplex R X} (u : KArrow F G) (q : ℤ) (a : CoverIndex X)
    (x : (compactTotal a.2 F).homology q) :
    coefficient u q (cls F q a x) =
      cls G q a (HomologicalComplex.homologyMap (cechCoeffMap a.2 u) q x) :=
  cechHMap_in u a.2 q x

theorem augment_cls (F : KComplex R X) (q : ℤ) (a : CoverIndex X)
    (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    augment F q z = cls F q a (HomologicalComplex.homologyMap (cechAugmentation a.2 F) q z) :=
  cechAugmentH_cover F a.2 q z

/-! ## Chain level naturality -/

theorem ref_coeff {F G : KComplex R X} (u : KArrow F G) {a b : CoverIndex X} (f : Rf a b)
    (q : ℤ) (x : (compactTotal a.2 F).X q) :
    (ref G f).f q ((cechCoeffMap a.2 u).f q x) =
      (cechCoeffMap b.2 u).f q ((ref F f).f q x) := by
  have h := congrArg (fun φ : compactTotal a.2 F ⟶ compactTotal b.2 G => φ.f q x)
    (cechCoeffMap_refine u a.2 b.2 f.1 f.2)
  exact h

theorem ref_aug (F : KComplex R X) {a b : CoverIndex X} (f : Rf a b) (q : ℤ)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    (ref F f).f q ((cechAugmentation a.2 F).f q x) = (cechAugmentation b.2 F).f q x := by
  have h := congrArg (fun φ : F.obj ⟨Set.univ, isCompact_univ⟩ ⟶ compactTotal b.2 F => φ.f q x)
    (cechAugmentation_refine a.2 b.2 f.1 f.2 F)
  exact h

theorem ref_d (F : KComplex R X) {a b : CoverIndex X} (f : Rf a b) (i j : ℤ)
    (x : (compactTotal a.2 F).X i) :
    (compactTotal b.2 F).d i j ((ref F f).f i x) =
      (ref F f).f j ((compactTotal a.2 F).d i j x) :=
  u_d (ref F f) i j x

theorem aug_coeff {F G : KComplex R X} (u : KArrow F G) {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    (cechCoeffMap C u).f q ((cechAugmentation C F).f q x) =
      (cechAugmentation C G).f q ((u.app ⟨Set.univ, isCompact_univ⟩).f q x) := by
  refine funext fun p => ?_
  cases p with
  | zero =>
    change coeffCol C u 0 (q - ((0 : ℕ) : ℤ)) ((cechAugmentation C F).f q x 0) =
      (cechAugmentation C G).f q ((u.app ⟨Set.univ, isCompact_univ⟩).f q x) 0
    rw [cechAugmentation_zero, cechAugmentation_zero,
      coeffCol_cast C u 0 (show q = q - ((0 : ℕ) : ℤ) by omega)]
    refine congrArg _ (funext fun T => ?_)
    exact (CoeffMapAux.app_res u _ _ _ _ _).symm
  | succ p =>
    change coeffCol C u (p + 1) (q - ((p + 1 : ℕ) : ℤ)) ((cechAugmentation C F).f q x (p + 1)) =
      (cechAugmentation C G).f q ((u.app ⟨Set.univ, isCompact_univ⟩).f q x) (p + 1)
    rw [cechAugmentation_succ, cechAugmentation_succ, map_zero]

theorem cechAugmentation_coeff {F G : KComplex R X} (u : KArrow F G) {n : ℕ}
    (C : CompactCover X n) :
    cechAugmentation C F ≫ cechCoeffMap C u =
      u.app ⟨Set.univ, isCompact_univ⟩ ≫ cechAugmentation C G := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact aug_coeff u C q x

/-! ## Naturality of the three arrows of (A.5.3) -/

theorem augment_natural {F G : KComplex R X} (u : KArrow F G) (q : ℤ)
    (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    coefficient u q (augment F q z) =
      augment G q (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z) := by
  obtain ⟨a⟩ := cover_ne (X := X)
  rw [augment_cls F q a, augment_cls G q a, coefficient_cls, map_comp_apply', map_comp_apply',
    cechAugmentation_coeff]

theorem comp_truncArrow {F G : KComplex R X} (u : KArrow F G) :
    KArrow.comp u (truncArrow G) = KArrow.comp (truncArrow F) (truncKMap u) :=
  KArrow.ext _ _ fun K => (CochainComplex.πTruncGE_naturality (u.app K) 0).symm

theorem comp_zeroArrow {F G : KComplex R X} (u : KArrow F G) :
    KArrow.comp (zeroKMap u) (zeroArrow G) = KArrow.comp (zeroArrow F) (truncKMap u) :=
  KArrow.ext _ _ fun K => degreeZeroInclusionApp_natural (u.app K)

theorem trunc_natural {F G : KComplex R X} (u : KArrow F G) (q : ℤ) (y : compactCechH F q) :
    coefficient (truncKMap u) q (coefficient (truncArrow F) q y) =
      coefficient (truncArrow G) q (coefficient u q y) := by
  have h := congrArg (fun w => coefficient w q y) (comp_truncArrow u)
  simpa only [coefficient_comp, LinearMap.comp_apply] using h.symm

theorem zero_natural {F G : KComplex R X} (u : KArrow F G) (q : ℤ)
    (y : compactCechH (zeroKComplex F) q) :
    coefficient (zeroArrow G) q (coefficient (zeroKMap u) q y) =
      coefficient (truncKMap u) q (coefficient (zeroArrow F) q y) := by
  have h := congrArg (fun w => coefficient w q y) (comp_zeroArrow u)
  simpa only [coefficient_comp, LinearMap.comp_apply] using h

/-! ## Existence of the comparison square -/

section Square

variable {F : KComplex R X} {G : CompactModule R X}
  (j : KArrow (HA.degreeZero F) (moduleKComplex G))

/-- A morphism between one term complexes is determined by its degree zero map. -/
theorem app_eq_single (K : KSet X) :
    j.app K = (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (zerothMap j K) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  show (j.app K).f 0 = ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
    (zerothMap j K)).f 0
  rw [HomologicalComplex.single_map_f_self]
  unfold zerothMap
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact ((Category.comp_id _).symm.trans (congrArg _ (Iso.hom_inv_id _).symm)).trans
    (by rfl)

theorem coefficient_bijective_of_zerothIso (hj : ZerothIso j) (q : ℤ) :
    Function.Bijective (coefficient j q) := by
  let e : ∀ K : KSet X, (F.obj K).homology 0 ≅ G.obj K := fun K =>
    (LinearEquiv.ofBijective (zerothMap j K).hom (hj K)).toModuleIso
  have he : ∀ K, (e K).hom = zerothMap j K := fun K => by
    apply ModuleCat.hom_ext
    rfl
  let inv : ∀ K : KSet X, (moduleKComplex G).obj K ⟶ (HA.degreeZero F).obj K := fun K =>
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (e K).inv
  have h1 : ∀ K, j.app K ≫ inv K = 𝟙 _ := fun K => by
    rw [app_eq_single j K, ← he]
    exact ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_comp _ _).symm.trans
      ((congrArg _ (e K).hom_inv_id).trans
        ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_id _))
  have h2 : ∀ K, inv K ≫ j.app K = 𝟙 _ := fun K => by
    rw [app_eq_single j K, ← he]
    exact ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_comp _ _).symm.trans
      ((congrArg _ (e K).inv_hom_id).trans
        ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_id _))
  let k : KArrow (moduleKComplex G) (HA.degreeZero F) :=
    { app := inv
      naturality := fun K L h => by
        have hn := j.naturality K L h
        calc (moduleKComplex G).res K L h ≫ inv L
            = (inv K ≫ j.app K) ≫ (moduleKComplex G).res K L h ≫ inv L := by
              rw [h2, Category.id_comp]
          _ = inv K ≫ (j.app K ≫ (moduleKComplex G).res K L h) ≫ inv L := by
              simp only [Category.assoc]
          _ = inv K ≫ ((HA.degreeZero F).res K L h ≫ j.app L) ≫ inv L := by rw [hn]
          _ = inv K ≫ (HA.degreeZero F).res K L h := by
              rw [Category.assoc ((HA.degreeZero F).res K L h), h1, Category.comp_id] }
  exact coefficient_bijective_of_inverse j k (KArrow.ext _ _ h1) (KArrow.ext _ _ h2) q

/-- The comparison square exists for a complex satisfying (A.5.1) and an identification of
`H^0 F`. -/
theorem exists_square (hF : comparison F) (hj : ZerothIso j) (q : ℤ) :
    ∃ c, comparisonSquare F (moduleKComplex G) j q c := by
  refine ⟨(LinearEquiv.ofBijective (augment F q) (hF q).1).trans
    ((LinearEquiv.ofBijective (coefficient (truncArrow F) q) (hF q).2.1).trans
      ((LinearEquiv.ofBijective (coefficient (zeroArrow F) q) (hF q).2.2).symm.trans
        (LinearEquiv.ofBijective (coefficient j q)
          (coefficient_bijective_of_zerothIso j hj q)))), fun z => ?_⟩
  refine ⟨(LinearEquiv.ofBijective (coefficient (zeroArrow F) q) (hF q).2.2).symm
    (coefficient (truncArrow F) q (augment F q z)), ?_, rfl⟩
  exact (LinearEquiv.ofBijective (coefficient (zeroArrow F) q) (hF q).2.2).apply_symm_apply _

end Square

/-- Identifications of `H^0` which are compatible with `u` intertwine the coefficient maps. -/
theorem comp_identification {F G : KComplex R X} (u : KArrow F G)
    {SF SG : CompactModule R X} (uS : SF.Hom SG)
    (jF : KArrow (HA.degreeZero F) (moduleKComplex SF))
    (jG : KArrow (HA.degreeZero G) (moduleKComplex SG))
    (h : ∀ (K : KSet X) (z : (F.obj K).homology 0),
      zerothMap jG K (HomologicalComplex.homologyMap (u.app K) 0 z) =
        uS.app (op K) (zerothMap jF K z)) :
    KArrow.comp (zeroKMap u) jG = KArrow.comp jF (moduleKArrow uS) := by
  refine KArrow.ext _ _ fun K => ?_
  show (zeroKMap u).app K ≫ jG.app K = jF.app K ≫ (moduleKArrow uS).app K
  rw [app_eq_single jF K, app_eq_single jG K]
  have e : HomologicalComplex.homologyMap (u.app K) 0 ≫ zerothMap jG K =
      zerothMap jF K ≫ uS.app (op K) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact h K z
  exact ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_comp _ _).symm.trans
    ((congrArg _ e).trans ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_comp _ _))

/-- **Naturality of comparison squares.** -/
theorem square_natural {F G : KComplex R X} (u : KArrow F G)
    {SF SG : CompactModule R X} (uS : SF.Hom SG)
    (jF : KArrow (HA.degreeZero F) (moduleKComplex SF))
    (jG : KArrow (HA.degreeZero G) (moduleKComplex SG))
    (h : KArrow.comp (zeroKMap u) jG = KArrow.comp jF (moduleKArrow uS)) (q : ℤ)
    (hG : Function.Injective (coefficient (zeroArrow G) q))
    (cF : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] compactCechH (moduleKComplex SF) q)
    (cG : (G.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] compactCechH (moduleKComplex SG) q)
    (hcF : comparisonSquare F (moduleKComplex SF) jF q cF)
    (hcG : comparisonSquare G (moduleKComplex SG) jG q cG)
    (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    cG (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z) =
      coefficient (moduleKArrow uS) q (cF z) := by
  obtain ⟨w, hw1, hw2⟩ := hcF z
  obtain ⟨w', hw1', hw2'⟩ := hcG
    (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z)
  have e : w' = coefficient (zeroKMap u) q w := by
    apply hG
    refine hw1'.trans ?_
    rw [zero_natural, show coefficient (zeroArrow F) q w =
      coefficient (truncArrow F) q (augment F q z) from hw1, trunc_natural, augment_natural u]
  rw [← hw2', e, ← hw2]
  have h' := congrArg (fun k => coefficient k q w) h
  simpa only [coefficient_comp, LinearMap.comp_apply] using h'

/-! ## Compatibility with the connecting maps -/

section Connecting

variable {F G H : KComplex R X} (u : KArrow F G) (v : KArrow G H)

theorem comp_zero_chain (huv : ∀ K, u.app K ≫ v.app K = 0) {n : ℕ} (C : CompactCover X n)
    (q : ℤ) (x : (compactTotal C F).X q) :
    (cechCoeffMap C v).f q ((cechCoeffMap C u).f q x) = 0 := by
  have e : cechCoeffMap C u ≫ cechCoeffMap C v = 0 := by
    rw [← cechCoeffMap_comp]
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    refine funext fun p => funext fun T => ?_
    have h := congrArg (fun φ => φ.f (i - p) (y p T)) (huv (C.overlap T.val))
    exact h
  exact congrArg (fun φ : compactTotal C F ⟶ compactTotal C H => φ.f q x) e

theorem coeff_square {A B C D : KComplex R X} (f : KArrow A B) (g : KArrow B D)
    (f' : KArrow A C) (g' : KArrow C D) (h : KArrow.comp f g = KArrow.comp f' g') {n : ℕ}
    (V : CompactCover X n) (q : ℤ) (x : (compactTotal V A).X q) :
    (cechCoeffMap V g).f q ((cechCoeffMap V f).f q x) =
      (cechCoeffMap V g').f q ((cechCoeffMap V f').f q x) := by
  have e : cechCoeffMap V f ≫ cechCoeffMap V g = cechCoeffMap V f' ≫ cechCoeffMap V g' := by
    rw [← cechCoeffMap_comp, ← cechCoeffMap_comp, h]
  exact congrArg (fun φ : compactTotal V A ⟶ compactTotal V D => φ.f q x) e

/-- A Čech lift of the class of `u r` in degree zero homology. -/
theorem exists_connecting_lift
    (huv : ∀ K, u.app K ≫ v.app K = 0)
    (q : ℤ)
    (hzG : Function.Surjective (coefficient (zeroArrow G) q))
    (hzG' : Function.Injective (coefficient (zeroArrow G) (q + 1)))
    (hzH : Function.Injective (coefficient (zeroArrow H) q))
    (x : (H.obj ⟨Set.univ, isCompact_univ⟩).cycles q)
    (w : (G.obj ⟨Set.univ, isCompact_univ⟩).X q)
    (r : (F.obj ⟨Set.univ, isCompact_univ⟩).cycles (q + 1))
    (hx : (v.app ⟨Set.univ, isCompact_univ⟩).f q w =
      (H.obj ⟨Set.univ, isCompact_univ⟩).iCycles q x)
    (hw : (G.obj ⟨Set.univ, isCompact_univ⟩).d q (q + 1) w =
      (u.app ⟨Set.univ, isCompact_univ⟩).f (q + 1)
        ((F.obj ⟨Set.univ, isCompact_univ⟩).iCycles (q + 1) r))
    (ωF : compactCechH (zeroKComplex F) (q + 1))
    (hωF : coefficient (zeroArrow F) (q + 1) ωF = coefficient (truncArrow F) (q + 1)
      (augment F (q + 1) ((F.obj ⟨Set.univ, isCompact_univ⟩).homologyπ (q + 1) r)))
    (ωH : compactCechH (zeroKComplex H) q)
    (hωH : coefficient (zeroArrow H) q ωH = coefficient (truncArrow H) q
      (augment H q ((H.obj ⟨Set.univ, isCompact_univ⟩).homologyπ q x))) :
    ∃ (a : CoverIndex X)
      (η : (compactTotal a.2 (zeroKComplex H)).cycles q)
      (γ : (compactTotal a.2 (zeroKComplex G)).X q)
      (φ : (compactTotal a.2 (zeroKComplex F)).cycles (q + 1)),
      (cechCoeffMap a.2 (zeroKMap v)).f q γ = (compactTotal a.2 (zeroKComplex H)).iCycles q η ∧
      (cechCoeffMap a.2 (zeroKMap u)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) φ) =
        (compactTotal a.2 (zeroKComplex G)).d q (q + 1) γ ∧
      ωH = cls (zeroKComplex H) q a ((compactTotal a.2 (zeroKComplex H)).homologyπ q η) ∧
      ωF = cls (zeroKComplex F) (q + 1) a
        ((compactTotal a.2 (zeroKComplex F)).homologyπ (q + 1) φ) := by
  -- Step 1: represent `ωF` and lift the relation with the truncated augmentation.
  have step1 : ∃ (a : CoverIndex X) (R0 : (compactTotal a.2 (zeroKComplex F)).cycles (q + 1))
      (s : (compactTotal a.2 (truncKComplex F)).X q),
      ωF = cls (zeroKComplex F) (q + 1) a
        ((compactTotal a.2 (zeroKComplex F)).homologyπ (q + 1) R0) ∧
      (compactTotal a.2 (truncKComplex F)).d q (q + 1) s =
        (cechCoeffMap a.2 (zeroArrow F)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) R0) -
        (cechCoeffMap a.2 (truncArrow F)).f (q + 1)
          ((cechAugmentation a.2 F).f (q + 1)
            ((F.obj ⟨Set.univ, isCompact_univ⟩).iCycles (q + 1) r)) := by
    obtain ⟨a0, ρ0, hρ⟩ := exists_cls (zeroKComplex F) (q + 1) ωF
    obtain ⟨R00, hR00⟩ := π_surjective (C := compactTotal a0.2 (zeroKComplex F)) (q + 1) ρ0
    set r1 := HomologicalComplex.cyclesMap (cechCoeffMap a0.2 (zeroArrow F)) (q + 1) R00
    set r2 := HomologicalComplex.cyclesMap (cechCoeffMap a0.2 (truncArrow F)) (q + 1)
      (HomologicalComplex.cyclesMap (cechAugmentation a0.2 F) (q + 1) r)
    have h0 : cls (truncKComplex F) (q + 1) a0
        ((compactTotal a0.2 (truncKComplex F)).homologyπ (q + 1) (r1 - r2)) = 0 := by
      have e := hωF
      rw [hρ, augment_cls F (q + 1) a0, coefficient_cls, coefficient_cls, ← hR00, map_π, map_π,
        map_π] at e
      rw [map_sub, map_sub, sub_eq_zero]
      exact e
    obtain ⟨a, f, hf⟩ := cls_eq_zero _ _ _ _ h0
    rw [map_π, π_eq_zero_iff q (q + 1) rfl] at hf
    obtain ⟨s, hs⟩ := hf
    refine ⟨a, HomologicalComplex.cyclesMap (ref _ f) (q + 1) R00, s, ?_, ?_⟩
    · rw [hρ, cls_ref _ _ f, ← hR00, map_π]
    · refine hs.trans ?_
      simp only [iCycles_map, map_sub, ref_coeff, ref_aug, r1, r2]
  obtain ⟨a1, R1, s1, hR1, hs1⟩ := step1
  -- The identity `Z (U R0) = d (T A w + T U s)` holds on every cover carrying such data.
  have key : ∀ (a : CoverIndex X) (R0 : (compactTotal a.2 (zeroKComplex F)).cycles (q + 1))
      (s : (compactTotal a.2 (truncKComplex F)).X q),
      (compactTotal a.2 (truncKComplex F)).d q (q + 1) s =
        (cechCoeffMap a.2 (zeroArrow F)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) R0) -
        (cechCoeffMap a.2 (truncArrow F)).f (q + 1)
          ((cechAugmentation a.2 F).f (q + 1)
            ((F.obj ⟨Set.univ, isCompact_univ⟩).iCycles (q + 1) r)) →
      (cechCoeffMap a.2 (zeroArrow G)).f (q + 1) ((cechCoeffMap a.2 (zeroKMap u)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) R0)) =
        (compactTotal a.2 (truncKComplex G)).d q (q + 1)
          ((cechCoeffMap a.2 (truncArrow G)).f q ((cechAugmentation a.2 G).f q w) +
            (cechCoeffMap a.2 (truncKMap u)).f q s) := by
    intro a R0 s hs
    have hs' : (cechCoeffMap a.2 (zeroArrow F)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) R0) =
        (compactTotal a.2 (truncKComplex F)).d q (q + 1) s +
        (cechCoeffMap a.2 (truncArrow F)).f (q + 1)
          ((cechAugmentation a.2 F).f (q + 1)
            ((F.obj ⟨Set.univ, isCompact_univ⟩).iCycles (q + 1) r)) := by
      rw [hs, sub_add_cancel]
    rw [coeff_square (zeroKMap u) (zeroArrow G) (zeroArrow F) (truncKMap u) (comp_zeroArrow u),
      hs', map_add, ← u_d (cechCoeffMap a.2 (truncKMap u)) q (q + 1) s,
      ← coeff_square u (truncArrow G) (truncArrow F) (truncKMap u) (comp_truncArrow u),
      aug_coeff, ← hw,
      ← u_d (cechAugmentation a.2 G) q (q + 1) w,
      ← u_d (cechCoeffMap a.2 (truncArrow G)) q (q + 1), map_add]
    exact add_comm _ _
  -- Step 2: `U R0` is a boundary after a further refinement.
  have step2 : ∃ (a : CoverIndex X) (R0 : (compactTotal a.2 (zeroKComplex F)).cycles (q + 1))
      (s : (compactTotal a.2 (truncKComplex F)).X q)
      (γ1 : (compactTotal a.2 (zeroKComplex G)).X q),
      ωF = cls (zeroKComplex F) (q + 1) a
        ((compactTotal a.2 (zeroKComplex F)).homologyπ (q + 1) R0) ∧
      (compactTotal a.2 (truncKComplex F)).d q (q + 1) s =
        (cechCoeffMap a.2 (zeroArrow F)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) R0) -
        (cechCoeffMap a.2 (truncArrow F)).f (q + 1)
          ((cechAugmentation a.2 F).f (q + 1)
            ((F.obj ⟨Set.univ, isCompact_univ⟩).iCycles (q + 1) r)) ∧
      (compactTotal a.2 (zeroKComplex G)).d q (q + 1) γ1 =
        (cechCoeffMap a.2 (zeroKMap u)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) R0) := by
    set c1 := HomologicalComplex.cyclesMap (cechCoeffMap a1.2 (zeroKMap u)) (q + 1) R1
    have h0 : cls (zeroKComplex G) (q + 1) a1
        ((compactTotal a1.2 (zeroKComplex G)).homologyπ (q + 1) c1) = 0 := by
      apply hzG'
      rw [map_zero, coefficient_cls, map_π]
      have hb : (compactTotal a1.2 (truncKComplex G)).homologyπ (q + 1)
          (HomologicalComplex.cyclesMap (cechCoeffMap a1.2 (zeroArrow G)) (q + 1) c1) = 0 := by
        rw [π_eq_zero_iff q (q + 1) rfl]
        refine ⟨_, ((key a1 R1 s1 hs1).symm.trans ?_)⟩
        rw [iCycles_map, iCycles_map]
      rw [hb, map_zero]
    obtain ⟨a, f, hf⟩ := cls_eq_zero _ _ _ _ h0
    rw [map_π, π_eq_zero_iff q (q + 1) rfl] at hf
    obtain ⟨γ1, hγ1⟩ := hf
    refine ⟨a, HomologicalComplex.cyclesMap (ref _ f) (q + 1) R1, (ref _ f).f q s1, γ1,
      ?_, ?_, ?_⟩
    · rw [hR1, cls_ref _ _ f, map_π]
    · rw [ref_d, hs1, map_sub, iCycles_map, ref_coeff, ref_coeff, ref_aug]
    · refine hγ1.trans ?_
      simp only [c1, iCycles_map, ref_coeff]
  obtain ⟨a2, R2, s2, γ2, hR2, hs2, hγ2⟩ := step2
  -- Step 3: correct `γ1` by a cocycle so that it lifts the truncated augmentation of `w`.
  have step3 : ∃ (a : CoverIndex X) (R0 : (compactTotal a.2 (zeroKComplex F)).cycles (q + 1))
      (s : (compactTotal a.2 (truncKComplex F)).X q)
      (γ : (compactTotal a.2 (zeroKComplex G)).X q)
      (μ : (compactTotal a.2 (truncKComplex G)).X (q - 1)),
      ωF = cls (zeroKComplex F) (q + 1) a
        ((compactTotal a.2 (zeroKComplex F)).homologyπ (q + 1) R0) ∧
      (compactTotal a.2 (zeroKComplex G)).d q (q + 1) γ =
        (cechCoeffMap a.2 (zeroKMap u)).f (q + 1)
          ((compactTotal a.2 (zeroKComplex F)).iCycles (q + 1) R0) ∧
      (cechCoeffMap a.2 (zeroArrow G)).f q γ =
        (cechCoeffMap a.2 (truncArrow G)).f q ((cechAugmentation a.2 G).f q w) +
          (cechCoeffMap a.2 (truncKMap u)).f q s +
          (compactTotal a.2 (truncKComplex G)).d (q - 1) q μ := by
    have hy : (compactTotal a2.2 (truncKComplex G)).d q (q + 1)
        ((cechCoeffMap a2.2 (zeroArrow G)).f q γ2 -
          ((cechCoeffMap a2.2 (truncArrow G)).f q ((cechAugmentation a2.2 G).f q w) +
            (cechCoeffMap a2.2 (truncKMap u)).f q s2)) = 0 := by
      rw [map_sub, u_d, hγ2, key a2 R2 s2 hs2, sub_self]
    obtain ⟨y, hy'⟩ := exists_cycle (C := compactTotal a2.2 (truncKComplex G)) q (q + 1) rfl _ hy
    obtain ⟨ζ, hζ⟩ := hzG (cls (truncKComplex G) q a2
      ((compactTotal a2.2 (truncKComplex G)).homologyπ q y))
    obtain ⟨e, ζe, hζe⟩ := exists_cls (zeroKComplex G) q ζ
    obtain ⟨m, ⟨g⟩, ⟨g'⟩⟩ := meet_dir a2 e
    obtain ⟨Zm, hZm⟩ := π_surjective (C := compactTotal m.2 (zeroKComplex G)) q
      (HomologicalComplex.homologyMap (ref _ g') q ζe)
    set ym := HomologicalComplex.cyclesMap (ref _ g) q y
    set zm := HomologicalComplex.cyclesMap (cechCoeffMap m.2 (zeroArrow G)) q Zm
    have h0 : cls (truncKComplex G) q m
        ((compactTotal m.2 (truncKComplex G)).homologyπ q (ym - zm)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      have h1 : cls (truncKComplex G) q m
          ((compactTotal m.2 (truncKComplex G)).homologyπ q ym) =
          cls (truncKComplex G) q a2
            ((compactTotal a2.2 (truncKComplex G)).homologyπ q y) := by
        rw [cls_ref _ _ g, map_π]
      have h2 : cls (truncKComplex G) q m
          ((compactTotal m.2 (truncKComplex G)).homologyπ q zm) =
          coefficient (zeroArrow G) q ζ := by
        rw [hζe, cls_ref _ _ g', ← hZm, coefficient_cls, map_π]
      rw [h1, h2, hζ]
    obtain ⟨n, h, hn⟩ := cls_eq_zero _ _ _ _ h0
    have hq : q - 1 + 1 = q := by omega
    rw [map_π, π_eq_zero_iff (q - 1) q hq] at hn
    obtain ⟨μ, hμ⟩ := hn
    set Zn := HomologicalComplex.cyclesMap (ref _ h) q Zm
    refine ⟨n, HomologicalComplex.cyclesMap (ref _ h) (q + 1)
        (HomologicalComplex.cyclesMap (ref _ g) (q + 1) R2),
      (ref _ h).f q ((ref _ g).f q s2),
      (ref _ h).f q ((ref _ g).f q γ2) - (compactTotal n.2 (zeroKComplex G)).iCycles q Zn,
      μ, ?_, ?_, ?_⟩
    · rw [hR2, cls_ref _ _ g, map_π, cls_ref _ _ h, map_π]
    · rw [map_sub, d_iCycles_apply, sub_zero, ref_d, ref_d, hγ2, iCycles_map, iCycles_map,
        ref_coeff, ref_coeff]
    · have hμ' : (compactTotal n.2 (truncKComplex G)).d (q - 1) q μ =
          (cechCoeffMap n.2 (zeroArrow G)).f q ((ref _ h).f q ((ref _ g).f q γ2)) -
            ((cechCoeffMap n.2 (truncArrow G)).f q ((cechAugmentation n.2 G).f q w) +
              (cechCoeffMap n.2 (truncKMap u)).f q ((ref _ h).f q ((ref _ g).f q s2))) -
            (cechCoeffMap n.2 (zeroArrow G)).f q
              ((compactTotal n.2 (zeroKComplex G)).iCycles q Zn) := by
        refine hμ.trans ?_
        simp only [ym, zm, Zn, iCycles_map, map_sub, map_add, hy', ref_coeff, ref_aug]
      rw [map_sub, hμ']
      abel
  obtain ⟨a, R0, s, γ, μ, hR, hγd, hγz⟩ := step3
  -- Step 4: push the lift to `H`.
  set γH := (cechCoeffMap a.2 (zeroKMap v)).f q γ
  have hη : (compactTotal a.2 (zeroKComplex H)).d q (q + 1) γH = 0 := by
    have huv0 : ∀ K, (zeroKMap u).app K ≫ (zeroKMap v).app K = 0 := fun K =>
      singleMap_comp_eq_zero _ _ (homologyMap_comp_eq_zero _ _ (huv K) 0)
    rw [u_d, hγd, comp_zero_chain _ _ huv0]
  obtain ⟨η, hη'⟩ := exists_cycle (C := compactTotal a.2 (zeroKComplex H)) q (q + 1) rfl γH hη
  refine ⟨a, η, γ, R0, hη'.symm, hγd.symm, ?_, hR⟩
  apply hzH
  rw [coefficient_cls, map_π, hωH, augment_cls H q a, coefficient_cls, map_π, map_π]
  refine congrArg _ ?_
  have htr : ∀ K, (truncKMap u).app K ≫ (truncKMap v).app K = 0 := fun K =>
    truncGEMap_comp_eq_zero _ _ (huv K) 0
  set c1 := HomologicalComplex.cyclesMap (cechCoeffMap a.2 (zeroArrow H)) q η
  set c2 := HomologicalComplex.cyclesMap (cechCoeffMap a.2 (truncArrow H)) q
    (HomologicalComplex.cyclesMap (cechAugmentation a.2 H) q x)
  have hb : (compactTotal a.2 (truncKComplex H)).homologyπ q (c1 - c2) = 0 := by
    have hq : q - 1 + 1 = q := by omega
    rw [π_eq_zero_iff (q - 1) q hq]
    refine ⟨(cechCoeffMap a.2 (truncKMap v)).f (q - 1) μ, ?_⟩
    rw [map_sub, iCycles_map, iCycles_map, iCycles_map, hη',
      coeff_square (zeroKMap v) (zeroArrow H) (zeroArrow G) (truncKMap v) (comp_zeroArrow v),
      hγz, map_add, map_add, comp_zero_chain _ _ htr, add_zero,
      ← coeff_square v (truncArrow H) (truncArrow G) (truncKMap v) (comp_truncArrow v),
      aug_coeff, hx, ← u_d (cechCoeffMap a.2 (truncKMap v))]
    abel
  rw [map_sub, sub_eq_zero] at hb
  exact hb.symm

end Connecting

end ImplicitAtlas.Full.HA.CompactCech.PairConnect
end
