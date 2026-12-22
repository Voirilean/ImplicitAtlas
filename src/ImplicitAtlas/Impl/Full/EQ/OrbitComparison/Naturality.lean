import Mathlib
import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Basic
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality

/-!
# Naturality of (A.5.3) and the squares of Theorem 8.5.3

The three arrows of (A.5.3) (augmentation, truncation, degree-zero embedding) are natural in
the coefficient complex, and `π^*` commutes with coefficient maps and augmentations.  Hence the
two squares of Theorem 8.5.3 commute as soon as the canonical comparisons exist and the third
arrow of (A.5.3) for the ordinary virtual cochains is injective (`orbitSquare_commute`).
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.EQ

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

/-! ## Naturality in the coefficients on one compact space -/

section Coefficients

variable {R X : Type} [CommRing R] [TopologicalSpace X]

theorem truncArrow_natural {F G : HA.KComplex R X} (u : HA.KArrow F G) :
    HA.KArrow.comp u (HA.CompactCech.truncArrow G) =
      HA.KArrow.comp (HA.CompactCech.truncArrow F) (HA.CompactCech.truncKMap u) := by
  apply HA.KArrow.ext
  intro K
  exact (CochainComplex.πTruncGE_naturality (u.app K) 0).symm

theorem zeroArrow_natural {F G : HA.KComplex R X} (u : HA.KArrow F G) :
    HA.KArrow.comp (HA.CompactCech.zeroKMap u) (HA.CompactCech.zeroArrow G) =
      HA.KArrow.comp (HA.CompactCech.zeroArrow F) (HA.CompactCech.truncKMap u) := by
  apply HA.KArrow.ext
  intro K
  exact HA.CompactCech.degreeZeroInclusionApp_natural (u.app K)

variable [CompactSpace X] [T2Space X]

theorem cast_res_natural {F G : HA.KComplex R X} (u : HA.KArrow F G) {n : ℕ}
    (C : CompactCover X n) (i j : ℤ) (e : i = j)
    (y : (F.obj ⟨Set.univ, isCompact_univ⟩).X i) (T : {S : Finset (Fin n) // S.card = 0 + 1}) :
    (u.app (C.overlap T.val)).f j
        ((cast (congrArg (HA.CompactCech.CechColumn C F 0) e)
          (show HA.CompactCech.CechColumn C F 0 i from fun S =>
            (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S.val) (Set.subset_univ _)).f i y)) T) =
      (cast (congrArg (HA.CompactCech.CechColumn C G 0) e)
        (show HA.CompactCech.CechColumn C G 0 i from fun S =>
          (G.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S.val) (Set.subset_univ _)).f i
            ((u.app ⟨Set.univ, isCompact_univ⟩).f i y))) T := by
  subst e
  simp only [cast_eq]
  have h := congrArg (fun φ : F.obj ⟨Set.univ, isCompact_univ⟩ ⟶ G.obj (C.overlap T.val) =>
      φ.f i y)
    (u.naturality ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _))
  exact h

theorem cechAugmentation_natural {F G : HA.KComplex R X} (u : HA.KArrow F G) {n : ℕ}
    (C : CompactCover X n) :
    HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C u =
      u.app ⟨Set.univ, isCompact_univ⟩ ≫ HA.CompactCech.cechAugmentation C G := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  show (HA.CompactCech.cechCoeffMap C u).f i ((HA.CompactCech.cechAugmentation C F).f i y) =
    (HA.CompactCech.cechAugmentation C G).f i ((u.app ⟨Set.univ, isCompact_univ⟩).f i y)
  funext p
  funext T
  rw [HA.CompactCech.cechCoeffMap_apply]
  cases p with
  | zero =>
    rw [HA.CompactCech.cechAugmentation_zero, HA.CompactCech.cechAugmentation_zero]
    exact cast_res_natural u C i _ (by omega) y T
  | succ p =>
    rw [HA.CompactCech.cechAugmentation_succ, HA.CompactCech.cechAugmentation_succ]
    exact map_zero ((u.app (C.overlap T.val)).f (i - ((p + 1 : ℕ) : ℤ))).hom

/-- The first arrow of (A.5.3) is natural. -/
theorem augment_natural {F G : HA.KComplex R X} (u : HA.KArrow F G) (q : ℤ)
    (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    HA.CompactCech.coefficient u q (HA.CompactCech.augment F q z) =
      HA.CompactCech.augment G q
        (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z) := by
  show HA.CompactCech.coefficient u q
      ((HA.CompactCech.refinementRelations F q).mkQ
        (HA.CompactCech.coverIn F q (trivialCover X)
          (HomologicalComplex.homologyMap
            (HA.CompactCech.cechAugmentation (trivialCover X) F) q z))) =
    (HA.CompactCech.refinementRelations G q).mkQ
      (HA.CompactCech.coverIn G q (trivialCover X)
        (HomologicalComplex.homologyMap (HA.CompactCech.cechAugmentation (trivialCover X) G) q
          (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z)))
  rw [HA.CompactCech.cechHMap_in]
  have h := congrArg (fun φ : F.obj ⟨Set.univ, isCompact_univ⟩ ⟶
      HA.CompactCech.compactTotal (trivialCover X) G => HomologicalComplex.homologyMap φ q z)
    (cechAugmentation_natural u (trivialCover X))
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h
  rw [h]

/-- A degree-zero identification is an isomorphism of complexes on every compact set. -/
theorem isIso_app_of_zerothIso {F : HA.KComplex R X} {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (hj : VA.ZerothIso j)
    (K : KSet X) : IsIso (j.app K) := by
  have h0 : IsIso ((j.app K).f 0) := by
    have h1 : IsIso (VA.zerothMap j K) := (ConcreteCategory.isIso_iff_bijective _).mpr (hj K)
    have e : (j.app K).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).hom ≫
          VA.zerothMap j K ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)).inv := by
      unfold VA.zerothMap
      simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    rw [e]
    infer_instance
  have hn : ∀ n : ℤ, IsIso ((j.app K).f n) := by
    intro n
    by_cases h : n = 0
    · subst h
      exact h0
    · have s : Limits.IsZero (((HA.degreeZero F).obj K).X n) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          ((F.obj K).homology 0) n h
      have t : Limits.IsZero (((HA.CompactCech.moduleKComplex G).obj K).X n) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (G.obj K) n h
      exact ⟨0, s.eq_of_src _ _, t.eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components (j.app K)

/-- A degree-zero identification induces bijections on Čech cohomology. -/
theorem coefficient_bijective_of_zerothIso {F : HA.KComplex R X} {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (hj : VA.ZerothIso j)
    (q : ℤ) : Function.Bijective (HA.CompactCech.coefficient j q) := by
  have hi : ∀ K, IsIso (j.app K) := isIso_app_of_zerothIso j hj
  let k : HA.KArrow (HA.CompactCech.moduleKComplex G) (HA.degreeZero F) :=
    { app := fun K => inv (j.app K)
      naturality := fun K L h => by
        rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact (j.naturality K L h).symm }
  refine HA.CompactCech.coefficient_bijective_of_inverse j k ?_ ?_ q
  · apply HA.KArrow.ext
    intro K
    exact IsIso.hom_inv_id (j.app K)
  · apply HA.KArrow.ext
    intro K
    exact IsIso.inv_hom_id (j.app K)

end Coefficients

/-! ## Compatibilities of `π^*` -/

section Orbit

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (a : Rotation X)
  (R : Type) [CommRing R]
  {hcmp : ∀ L : KSet (Orbits a), IsCompact (orbitSupport a L.1)}

/-- `π^*` on the class of a cocycle of a finite compact cover of `X/S¹`. -/
theorem orbitCechPull_in (F : HA.KComplex R X) (q : ℤ) {n : ℕ} (C : CompactCover (Orbits a) n)
    (x : (HA.CompactCech.compactTotal C (orbitPullback a R F hcmp)).homology q) :
    orbitCechPull a R F hcmp q
        ((HA.CompactCech.refinementRelations (orbitPullback a R F hcmp) q).mkQ
          (HA.CompactCech.coverIn (orbitPullback a R F hcmp) q C x)) =
      (HA.CompactCech.refinementRelations F q).mkQ
        (HA.CompactCech.coverIn F q (HA.CompactCech.pullCover (orbitProjection a) C)
          (HomologicalComplex.homologyMap
            (HA.CompactCech.pullbackTotal (orbitProjection a) C F) q x)) :=
  HA.CompactCech.pullback_in (orbitProjection a) F q C x

/-- `π^*` commutes with coefficient maps. -/
theorem orbitCechPull_coefficient {F G : HA.KComplex R X} (u : HA.KArrow F G) (q : ℤ) :
    orbitCechPull a R G hcmp q ∘ₗ
        HA.CompactCech.coefficient (orbitPullbackArrow u a hcmp) q =
      HA.CompactCech.coefficient u q ∘ₗ orbitCechPull a R F hcmp q := by
  classical
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun y => ?_
  refine DirectSum.induction_on y ?_ (fun U x => ?_) (fun x y hx hy => ?_)
  · simp only [map_zero]
  · obtain ⟨n, C⟩ := U
    change orbitCechPull a R G hcmp q
        (HA.CompactCech.coefficient (orbitPullbackArrow u a hcmp) q
          ((HA.CompactCech.refinementRelations (orbitPullback a R F hcmp) q).mkQ
            (HA.CompactCech.coverIn (orbitPullback a R F hcmp) q C x))) =
      HA.CompactCech.coefficient u q (orbitCechPull a R F hcmp q
        ((HA.CompactCech.refinementRelations (orbitPullback a R F hcmp) q).mkQ
          (HA.CompactCech.coverIn (orbitPullback a R F hcmp) q C x)))
    rw [HA.CompactCech.cechHMap_in (orbitPullbackArrow u a hcmp) C q x, orbitCechPull_in,
      orbitCechPull_in, HA.CompactCech.cechHMap_in u]
    have e : HA.CompactCech.cechCoeffMap C (orbitPullbackArrow u a hcmp) ≫
          HA.CompactCech.pullbackTotal (orbitProjection a) C G =
        HA.CompactCech.pullbackTotal (orbitProjection a) C F ≫
          HA.CompactCech.cechCoeffMap (HA.CompactCech.pullCover (orbitProjection a) C) u := by
      apply HomologicalComplex.hom_ext
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      refine funext fun p => funext fun T => ?_
      rfl
    have h := congrArg (fun φ : HA.CompactCech.compactTotal C (orbitPullback a R F hcmp) ⟶
        HA.CompactCech.compactTotal (HA.CompactCech.pullCover (orbitProjection a) C) G =>
      HomologicalComplex.homologyMap φ q x) e
    simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h
    exact congrArg (fun t => (HA.CompactCech.refinementRelations G q).mkQ
      (HA.CompactCech.coverIn G q (HA.CompactCech.pullCover (orbitProjection a) C) t)) h
  · simp only [map_add, hx, hy]

/-- `π^*` carries the augmentation of `π_*F` to the augmentation of `F`. -/
theorem orbitCechPull_augment (F : HA.KComplex R X) (q : ℤ)
    (z : ((orbitPullback a R F hcmp).obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    orbitCechPull a R F hcmp q (HA.CompactCech.augment (orbitPullback a R F hcmp) q z) =
      HA.CompactCech.augment F q z := by
  rw [HA.CompactCech.cechAugmentH_cover F
    (HA.CompactCech.pullCover (orbitProjection a) (trivialCover (Orbits a))) q z]
  change orbitCechPull a R F hcmp q
      ((HA.CompactCech.refinementRelations (orbitPullback a R F hcmp) q).mkQ
        (HA.CompactCech.coverIn (orbitPullback a R F hcmp) q (trivialCover (Orbits a))
          (HomologicalComplex.homologyMap
            (HA.CompactCech.cechAugmentation (trivialCover (Orbits a))
              (orbitPullback a R F hcmp)) q z))) = _
  rw [orbitCechPull_in]
  have e : HA.CompactCech.cechAugmentation (trivialCover (Orbits a)) (orbitPullback a R F hcmp) ≫
        HA.CompactCech.pullbackTotal (orbitProjection a) (trivialCover (Orbits a)) F =
      HA.CompactCech.cechAugmentation
        (HA.CompactCech.pullCover (orbitProjection a) (trivialCover (Orbits a))) F := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    refine funext fun p => ?_
    cases p with
    | zero => rfl
    | succ p => rfl
  have h := congrArg (fun φ : (orbitPullback a R F hcmp).obj ⟨Set.univ, isCompact_univ⟩ ⟶
      HA.CompactCech.compactTotal
        (HA.CompactCech.pullCover (orbitProjection a) (trivialCover (Orbits a))) F =>
    HomologicalComplex.homologyMap φ q z) e
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h
  exact congrArg (fun t => (HA.CompactCech.refinementRelations F q).mkQ
    (HA.CompactCech.coverIn F q
      (HA.CompactCech.pullCover (orbitProjection a) (trivialCover (Orbits a))) t)) h

/-! ## The squares of Theorem 8.5.3 -/

/-- **The squares of Theorem 8.5.3 commute.**  `u` is the Gysin comparison (8.4.9), `j` the
identification of §4.3 upstairs, `c` and `o` the two (A.5.3) comparisons; then `π^* ∘ c = o ∘ u`. -/
theorem orbitSquare_commute {V : HA.KComplex R (Orbits a)} {F G : HA.KComplex R X}
    (u : HA.KArrow V (orbitPullback a R F hcmp)) (j : HA.KArrow (HA.degreeZero F) G) (q : ℤ)
    (h3 : Function.Injective (HA.CompactCech.coefficient (HA.CompactCech.zeroArrow F) q))
    (c : (V.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.CompactCech.compactCechH (orbitPullback a R G hcmp) q)
    (o : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.CompactCech.compactCechH G q)
    (hc : VA.comparisonSquare V (orbitPullback a R G hcmp)
      (HA.KArrow.comp (HA.CompactCech.zeroKMap u) (orbitPullbackArrow j a hcmp)) q c)
    (ho : VA.comparisonSquare F G j q o)
    (z : (V.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    orbitCechPull a R G hcmp q (c z) =
      o (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z) := by
  obtain ⟨w, hw1, hw2⟩ := hc z
  obtain ⟨w', hw1', hw2'⟩ := ho
    (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z)
  let J0 : HA.KArrow (HA.CompactCech.zeroKComplex V)
      (orbitPullback a R (HA.CompactCech.zeroKComplex F) hcmp) := HA.CompactCech.zeroKMap u
  let T : HA.KArrow (HA.CompactCech.truncKComplex V)
      (orbitPullback a R (HA.CompactCech.truncKComplex F) hcmp) := HA.CompactCech.truncKMap u
  have e1 : HA.KArrow.comp J0 (orbitPullbackArrow (HA.CompactCech.zeroArrow F) a hcmp) =
      HA.KArrow.comp (HA.CompactCech.zeroArrow V) T := zeroArrow_natural u
  have e2 : HA.KArrow.comp (HA.CompactCech.truncArrow V) T =
      HA.KArrow.comp u (orbitPullbackArrow (HA.CompactCech.truncArrow F) a hcmp) :=
    (truncArrow_natural u).symm
  have key : HA.CompactCech.coefficient (HA.CompactCech.zeroArrow F) q
        (orbitCechPull a R (HA.CompactCech.zeroKComplex F) hcmp q
          (HA.CompactCech.coefficient J0 q w)) =
      HA.CompactCech.coefficient (HA.CompactCech.truncArrow F) q
        (HA.CompactCech.augment F q
          (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q z)) := by
    have s1 := LinearMap.congr_fun
      (orbitCechPull_coefficient a R (hcmp := hcmp) (HA.CompactCech.zeroArrow F) q)
      (HA.CompactCech.coefficient J0 q w)
    have s2 := LinearMap.congr_fun
      (HA.CompactCech.coefficient_comp J0
        (orbitPullbackArrow (HA.CompactCech.zeroArrow F) a hcmp) q) w
    have s3 := LinearMap.congr_fun
      (HA.CompactCech.coefficient_comp (HA.CompactCech.zeroArrow V) T q) w
    have s4 := LinearMap.congr_fun
      (HA.CompactCech.coefficient_comp (HA.CompactCech.truncArrow V) T q)
      (HA.CompactCech.augment V q z)
    have s5 := LinearMap.congr_fun
      (HA.CompactCech.coefficient_comp u
        (orbitPullbackArrow (HA.CompactCech.truncArrow F) a hcmp) q)
      (HA.CompactCech.augment V q z)
    have s6 := LinearMap.congr_fun
      (orbitCechPull_coefficient a R (hcmp := hcmp) (HA.CompactCech.truncArrow F) q)
      (HA.CompactCech.coefficient u q (HA.CompactCech.augment V q z))
    have hw1'' : HA.CompactCech.coefficient (HA.CompactCech.zeroArrow V) q w =
        HA.CompactCech.coefficient (HA.CompactCech.truncArrow V) q
          (HA.CompactCech.augment V q z) := hw1
    have t : HA.CompactCech.coefficient (orbitPullbackArrow (HA.CompactCech.zeroArrow F) a hcmp) q
          (HA.CompactCech.coefficient J0 q w) =
        HA.CompactCech.coefficient (orbitPullbackArrow (HA.CompactCech.truncArrow F) a hcmp) q
          (HA.CompactCech.coefficient u q (HA.CompactCech.augment V q z)) := by
      refine s2.symm.trans ?_
      rw [e1]
      refine s3.trans ?_
      rw [LinearMap.comp_apply, hw1'']
      refine s4.symm.trans ?_
      rw [e2]
      exact s5
    refine s1.symm.trans ?_
    refine (congrArg (orbitCechPull a R (HA.CompactCech.truncKComplex F) hcmp q) t).trans ?_
    refine s6.trans ((LinearMap.comp_apply _ _ _).trans ?_)
    refine congrArg (HA.CompactCech.coefficient (HA.CompactCech.truncArrow F) q) ?_
    rw [augment_natural u q z]
    exact orbitCechPull_augment a R F q _
  have hw' : w' = orbitCechPull a R (HA.CompactCech.zeroKComplex F) hcmp q
      (HA.CompactCech.coefficient J0 q w) := h3 (Eq.trans hw1' key.symm)
  have s7 := LinearMap.congr_fun
    (HA.CompactCech.coefficient_comp J0 (orbitPullbackArrow j a hcmp) q) w
  have s8 := LinearMap.congr_fun
    (orbitCechPull_coefficient a R (hcmp := hcmp) j q) (HA.CompactCech.coefficient J0 q w)
  refine (congrArg (orbitCechPull a R G hcmp q) (hw2.symm.trans s7)).trans ?_
  refine s8.trans ((LinearMap.comp_apply _ _ _).trans ?_)
  exact (congrArg (HA.CompactCech.coefficient j q) hw'.symm).trans hw2'

end Orbit

end ImplicitAtlas.Full.EQ

end
