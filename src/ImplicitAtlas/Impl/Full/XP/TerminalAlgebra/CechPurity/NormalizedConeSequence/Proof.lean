import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeTotal
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.CoverSys

/-!
# Pardon (A.4.9): the actual mapping-cone Čech long exact sequence

For every finite compact cover `C`, the Čech total complex of the objectwise mapping cone
`kCone u` is isomorphic to the mapping cone of `cechCoeffMap C u`; the same holds for the
objectwise shift and the shifted total complex.  Combined with exactness of the chain-level
cone long exact sequence, this gives exactness on the cohomology of each cover; passing to the
directed colimit over covers gives the statement for `compactCechH`.
-/

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X}

/-! ## Compatibility of the cone isomorphism -/

theorem cechCoeffMap_kConeIncl_apply (C : CompactCover X n) (u : KArrow F G) (q : ℤ)
    (x : (compactTotal C G).X q) (p : ℕ)
    (T : { T : Finset (Fin n) // T.card = p + 1 }) :
    ((cechCoeffMap C (kConeIncl u)).f q x) p T =
      ((0 : ↥((F.obj (C.overlap T.val)).X (q - (p : ℤ) + 1))), x p T) := by
  rw [cechCoeffMap_apply]
  exact coneIncl_apply (u.app (C.overlap T.val)) (q - (p : ℤ)) (x p T)

theorem kConeIncl_coneTotalTo (C : CompactCover X n) (u : KArrow F G) :
    cechCoeffMap C (kConeIncl u) ≫ coneTotalTo C u = coneIncl (cechCoeffMap C u) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext p
    change (coneGradedTo C u q ((cechCoeffMap C (kConeIncl u)).f q x)).1 p = 0
    rw [coneGradedTo_fst]
    have h0 : coneColFirst (C := C) (u := u)
        (((cechCoeffMap C (kConeIncl u)).f q x) p) = 0 := by
      funext T
      change (((cechCoeffMap C (kConeIncl u)).f q x) p T).1 = 0
      rw [cechCoeffMap_kConeIncl_apply C u q x p T]
    rw [h0, map_zero, smul_zero]
  · funext p
    change (coneGradedTo C u q ((cechCoeffMap C (kConeIncl u)).f q x)).2 p = x p
    rw [coneGradedTo_snd]
    funext T
    change (((cechCoeffMap C (kConeIncl u)).f q x) p T).2 = x p T
    rw [cechCoeffMap_kConeIncl_apply C u q x p T]

theorem cechCoeffMap_kConeProj_apply (C : CompactCover X n) (u : KArrow F G) (q : ℤ)
    (x : (compactTotal C (kCone u)).X q) (p : ℕ)
    (T : { T : Finset (Fin n) // T.card = p + 1 }) :
    ((cechCoeffMap C (kConeProj u)).f q x) p T = (x p T).1 := by
  rw [cechCoeffMap_apply]
  exact coneProj_apply (u.app (C.overlap T.val)) (q - (p : ℤ)) (x p T).1 (x p T).2

theorem kConeProj_shiftTotalTo (C : CompactCover X n) (u : KArrow F G) :
    cechCoeffMap C (kConeProj u) ≫ shiftTotalTo C F =
      coneTotalTo C u ≫ coneProj (cechCoeffMap C u) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change shiftGradedTo C F q ((cechCoeffMap C (kConeProj u)).f q x) =
    (coneProj (cechCoeffMap C u)).f q (coneGradedTo C u q x)
  funext p
  have hL : shiftGradedTo C F q ((cechCoeffMap C (kConeProj u)).f q x) p =
      ((-1 : R) ^ p) • castL C F p
        (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)
        ((cechCoeffMap C (kConeProj u)).f q x p) := rfl
  have hR : (coneProj (cechCoeffMap C u)).f q (coneGradedTo C u q x) p =
      ((-1 : R) ^ p) • castL C F p
        (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)
        (coneColFirst (C := C) (u := u) (x p)) := by
    rw [show (coneProj (cechCoeffMap C u)).f q (coneGradedTo C u q x) =
      (coneGradedTo C u q x).1 from by
        rw [show coneGradedTo C u q x =
          ((coneGradedTo C u q x).1, (coneGradedTo C u q x).2) from rfl, coneProj_apply]]
    exact coneGradedTo_fst C u q x p
  rw [hL, hR]
  congr 1

theorem shiftKArrow_shiftTotalTo (C : CompactCover X n) (u : KArrow F G) :
    cechCoeffMap C (shiftKArrow u 1) ≫ shiftTotalTo C G =
      shiftTotalTo C F ≫ shiftMap (cechCoeffMap C u) 1 := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change shiftGradedTo C G q ((cechCoeffMap C (shiftKArrow u 1)).f q x) =
    (cechCoeffMap C u).f (q + 1) (shiftGradedTo C F q x)
  funext p
  have hL : shiftGradedTo C G q ((cechCoeffMap C (shiftKArrow u 1)).f q x) p =
      ((-1 : R) ^ p) • castL C G p
        (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)
        ((cechCoeffMap C (shiftKArrow u 1)).f q x p) := rfl
  have hR : (cechCoeffMap C u).f (q + 1) (shiftGradedTo C F q x) p =
      ((-1 : R) ^ p) • castL C G p
        (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)
        (coeffCol C u p ((q - (p : ℤ)) + 1) (x p)) := by
    rw [show (cechCoeffMap C u).f (q + 1) (shiftGradedTo C F q x) p =
      coeffCol C u p ((q + 1) - (p : ℤ)) ((shiftGradedTo C F q x) p) from rfl]
    rw [show (shiftGradedTo C F q x) p =
      ((-1 : R) ^ p) • castL C F p
        (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega) (x p) from rfl]
    rw [map_smul]
    rw [coeffCol_castL C u p
      (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)]
  rw [hL, hR]
  congr 1

/-! ## Exactness on each cover -/

/-- Homology maps of an isomorphism of complexes are bijective. -/
theorem bijective_homologyMap_iso {K L : CochainComplex (ModuleCat.{0} R) ℤ} (e : K ≅ L)
    (q : ℤ) :
    Function.Bijective (fun x => (HomologicalComplex.homologyMap e.hom q) x) := by
  have hcomp1 := HomologicalComplex.homologyMap_comp e.hom e.inv q
  rw [e.hom_inv_id, HomologicalComplex.homologyMap_id] at hcomp1
  have hcomp2 := HomologicalComplex.homologyMap_comp e.inv e.hom q
  rw [e.inv_hom_id, HomologicalComplex.homologyMap_id] at hcomp2
  have h1 : ∀ x, (HomologicalComplex.homologyMap e.inv q)
      ((HomologicalComplex.homologyMap e.hom q) x) = x := by
    intro x
    have h := congrArg (fun φ : K.homology q ⟶ K.homology q =>
      (ModuleCat.Hom.hom φ) x) hcomp1
    simpa [ModuleCat.comp_apply] using h.symm
  have h2 : ∀ y, (HomologicalComplex.homologyMap e.hom q)
      ((HomologicalComplex.homologyMap e.inv q) y) = y := by
    intro y
    have h := congrArg (fun φ : L.homology q ⟶ L.homology q =>
      (ModuleCat.Hom.hom φ) y) hcomp2
    simpa [ModuleCat.comp_apply] using h.symm
  constructor
  · intro x y hxy
    change (HomologicalComplex.homologyMap e.hom q) x =
      (HomologicalComplex.homologyMap e.hom q) y at hxy
    calc x = (HomologicalComplex.homologyMap e.inv q)
          ((HomologicalComplex.homologyMap e.hom q) x) := (h1 x).symm
      _ = (HomologicalComplex.homologyMap e.inv q)
          ((HomologicalComplex.homologyMap e.hom q) y) := by rw [hxy]
      _ = y := h1 y
  · intro y
    exact ⟨(HomologicalComplex.homologyMap e.inv q) y, h2 y⟩

/-- Zero under a bijective map sending zero to zero. -/
theorem zero_iff_of_bijective {A B : Type*} [Zero A] [Zero B]
    (e : A → B) (he : Function.Bijective e) (he0 : e 0 = 0) (x : A) :
    e x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact he.1 (h.trans he0.symm)
  · intro h; rw [h, he0]

/-- Exactness transfer along bijections on all three terms. -/
theorem exact_of_equiv_transfer {A B C A' B' C' : Type*}
    [Zero C] [Zero C']
    (f : A → B) (g : B → C) (f' : A' → B') (g' : B' → C')
    (eA : A → A') (eB : B → B') (eC : C → C')
    (heA : Function.Bijective eA) (heB : Function.Bijective eB) (heC : Function.Bijective eC)
    (hfg : ∀ x, eB (f x) = f' (eA x)) (hgf : ∀ y, eC (g y) = g' (eB y))
    (h0C : eC 0 = 0) (h : Function.Exact f' g') : Function.Exact f g := by
  intro y
  have hC : g y = 0 ↔ g' (eB y) = 0 := by
    rw [← hgf y]
    exact (zero_iff_of_bijective eC heC h0C (g y)).symm
  rw [hC]
  constructor
  · intro hz
    obtain ⟨x', hx'⟩ := (h (eB y)).mp hz
    obtain ⟨x, rfl⟩ := heA.2 x'
    refine ⟨x, ?_⟩
    apply heB.1
    rw [hfg x, hx']
  · rintro ⟨x, rfl⟩
    exact (h (eB (f x))).mpr ⟨eA x, (hfg x).symm⟩

/-- Homology map of a composite is the composite of the homology maps, applied to a class. -/
theorem homologyMap_comp_apply {K L M : CochainComplex (ModuleCat.{0} R) ℤ}
    (φ : K ⟶ L) (ψ : L ⟶ M) (q : ℤ) (y) :
    (HomologicalComplex.homologyMap (φ ≫ ψ) q) y =
      (HomologicalComplex.homologyMap ψ q) ((HomologicalComplex.homologyMap φ q) y) := by
  have h := HomologicalComplex.homologyMap_comp φ ψ q
  have h2 := congrArg (fun θ : K.homology q ⟶ M.homology q =>
    (ModuleCat.Hom.hom θ) y) h
  simpa [ModuleCat.comp_apply] using h2

/-- Per-cover exactness of the mapping cone sequence on compact Čech cohomology. -/
theorem cover_exact (C : CompactCover X n) (u : KArrow F G) (q : ℤ) :
    Function.Exact (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C u) q) x)
      (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C (kConeIncl u)) q) x) ∧
    Function.Exact (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C (kConeIncl u)) q) x)
      (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C (kConeProj u)) q) x) ∧
    Function.Exact (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C (kConeProj u)) q) x)
      (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C (shiftKArrow u 1)) q) x) := by
  set v : compactTotal C F ⟶ compactTotal C G := cechCoeffMap C u with hv
  have h1 : cechCoeffMap C (kConeIncl u) ≫ (coneTotalIso C u).hom = coneIncl v :=
    kConeIncl_coneTotalTo C u
  have h2 : cechCoeffMap C (kConeProj u) ≫ (shiftTotalIso C F).hom =
      (coneTotalIso C u).hom ≫ coneProj v := kConeProj_shiftTotalTo C u
  have h3 : cechCoeffMap C (shiftKArrow u 1) ≫ (shiftTotalIso C G).hom =
      (shiftTotalIso C F).hom ≫ shiftMap v 1 := shiftKArrow_shiftTotalTo C u
  have hm1 : ∀ y, (HomologicalComplex.homologyMap (coneTotalIso C u).hom q)
        ((HomologicalComplex.homologyMap (cechCoeffMap C (kConeIncl u)) q) y) =
      (HomologicalComplex.homologyMap (coneIncl v) q) y := by
    intro y
    have hc : (HomologicalComplex.homologyMap
        (cechCoeffMap C (kConeIncl u) ≫ (coneTotalIso C u).hom) q) y =
        (HomologicalComplex.homologyMap (coneIncl v) q) y := by rw [h1]
    rw [homologyMap_comp_apply] at hc
    exact hc
  have hm2 : ∀ y, (HomologicalComplex.homologyMap (shiftTotalIso C F).hom q)
        ((HomologicalComplex.homologyMap (cechCoeffMap C (kConeProj u)) q) y) =
      (HomologicalComplex.homologyMap (coneProj v) q)
        ((HomologicalComplex.homologyMap (coneTotalIso C u).hom q) y) := by
    intro y
    have hc : (HomologicalComplex.homologyMap
        (cechCoeffMap C (kConeProj u) ≫ (shiftTotalIso C F).hom) q) y =
        (HomologicalComplex.homologyMap
          ((coneTotalIso C u).hom ≫ coneProj v) q) y := by rw [h2]
    rw [homologyMap_comp_apply, homologyMap_comp_apply] at hc
    exact hc
  have hm3 : ∀ y, (HomologicalComplex.homologyMap (shiftTotalIso C G).hom q)
        ((HomologicalComplex.homologyMap (cechCoeffMap C (shiftKArrow u 1)) q) y) =
      (HomologicalComplex.homologyMap (shiftMap v 1) q)
        ((HomologicalComplex.homologyMap (shiftTotalIso C F).hom q) y) := by
    intro y
    have hc : (HomologicalComplex.homologyMap
        (cechCoeffMap C (shiftKArrow u 1) ≫ (shiftTotalIso C G).hom) q) y =
        (HomologicalComplex.homologyMap
          ((shiftTotalIso C F).hom ≫ shiftMap v 1) q) y := by rw [h3]
    rw [homologyMap_comp_apply, homologyMap_comp_apply] at hc
    exact hc
  have heK := bijective_homologyMap_iso (coneTotalIso C u) q
  have heS := bijective_homologyMap_iso (shiftTotalIso C F) q
  have heT := bijective_homologyMap_iso (shiftTotalIso C G) q
  have hzeK : (fun x => (HomologicalComplex.homologyMap (coneTotalIso C u).hom q) x) 0 = 0 :=
    map_zero _
  have hzeS : (fun x => (HomologicalComplex.homologyMap (shiftTotalIso C F).hom q) x) 0 = 0 :=
    map_zero _
  have hzeT : (fun x => (HomologicalComplex.homologyMap (shiftTotalIso C G).hom q) x) 0 = 0 :=
    map_zero _
  refine ⟨?_, ?_, ?_⟩
  · -- exactness at `H^q(compactTotal C G)`
    have hEx := cone_incl_exact v q
    intro y
    have h0 : (HomologicalComplex.homologyMap (cechCoeffMap C (kConeIncl u)) q) y = 0 ↔
        (HomologicalComplex.homologyMap (coneIncl v) q) y = 0 := by
      rw [← hm1 y]
      exact (zero_iff_of_bijective _ heK hzeK ((HomologicalComplex.homologyMap
        (cechCoeffMap C (kConeIncl u)) q) y)).symm
    rw [h0]
    exact hEx y
  · -- exactness at `H^q(compactTotal C (kCone u))`
    have hEx := cone_proj_exact v q
    intro y
    have hzero : (HomologicalComplex.homologyMap (cechCoeffMap C (kConeProj u)) q) y = 0 ↔
        (HomologicalComplex.homologyMap (coneProj v) q)
          ((HomologicalComplex.homologyMap (coneTotalIso C u).hom q) y) = 0 := by
      rw [← hm2 y]
      exact (zero_iff_of_bijective _ heS hzeS ((HomologicalComplex.homologyMap
        (cechCoeffMap C (kConeProj u)) q) y)).symm
    rw [hzero]
    -- rewrite the right-hand side membership
    have hmem : (HomologicalComplex.homologyMap (coneTotalIso C u).hom q) y ∈
        Set.range (fun x => (HomologicalComplex.homologyMap (coneIncl v) q) x) ↔
        y ∈ Set.range
          (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C (kConeIncl u)) q) x) := by
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, heK.1 ((hm1 w).trans hw)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, (hm1 x).symm⟩
    rw [← hmem]
    exact hEx _
  · -- exactness at `H^q(compactTotal C (objectwiseShift F 1))`
    have hEx := cone_shift_exact v q
    intro y
    have hzero : (HomologicalComplex.homologyMap (cechCoeffMap C (shiftKArrow u 1)) q) y = 0 ↔
        (HomologicalComplex.homologyMap (shiftMap v 1) q)
          ((HomologicalComplex.homologyMap (shiftTotalIso C F).hom q) y) = 0 := by
      rw [← hm3 y]
      exact (zero_iff_of_bijective _ heT hzeT ((HomologicalComplex.homologyMap
        (cechCoeffMap C (shiftKArrow u 1)) q) y)).symm
    rw [hzero]
    have hmem : (HomologicalComplex.homologyMap (shiftTotalIso C F).hom q) y ∈
        Set.range (fun x => (HomologicalComplex.homologyMap (coneProj v) q) x) ↔
        y ∈ Set.range
          (fun x => (HomologicalComplex.homologyMap (cechCoeffMap C (kConeProj u)) q) x) := by
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨x, rfl⟩ := heK.2 w
        exact ⟨x, heS.1 ((hm2 x).trans hw)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(HomologicalComplex.homologyMap (coneTotalIso C u).hom q) x, (hm2 x).symm⟩
    rw [← hmem]
    exact hEx _

/-! ## Passing to the colimit over covers -/

theorem colimit_exact₁ (u : KArrow F G) (q : ℤ) :
    Function.Exact (fun x => coefficient u q x)
      (fun x => coefficient (kConeIncl u) q x) := by
  have hpt : ∀ i : CoverIndex X,
      Function.Exact
        (fun x => (HomologicalComplex.homologyMap (cechCoeffMap i.2 u) q).hom x)
        (fun x => (HomologicalComplex.homologyMap
          (cechCoeffMap i.2 (kConeIncl u)) q).hom x) := by
    intro i
    exact (cover_exact i.2 u q).1
  have hmap := exact_map_of_pointwise (coverSys F q) (coverSys G q)
    (coverSys (kCone u) q)
    (fun i => (HomologicalComplex.homologyMap (cechCoeffMap i.2 u) q).hom)
    (fun i j f x => CechCoeffAux.homologyMap_coeff_refine u i.2 j.2 f.1 f.2 q x)
    (fun i => (HomologicalComplex.homologyMap
      (cechCoeffMap i.2 (kConeIncl u)) q).hom)
    (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeIncl u)
      i.2 j.2 f.1 f.2 q x)
    hpt
  exact exact_of_equiv_transfer
    (fun x => coefficient u q x) (fun x => coefficient (kConeIncl u) q x)
    ((coverSys F q).map (coverSys G q)
      (fun i => (HomologicalComplex.homologyMap (cechCoeffMap i.2 u) q).hom)
      (fun i j f x => CechCoeffAux.homologyMap_coeff_refine u i.2 j.2 f.1 f.2 q x))
    ((coverSys G q).map (coverSys (kCone u) q)
      (fun i => (HomologicalComplex.homologyMap
        (cechCoeffMap i.2 (kConeIncl u)) q).hom)
      (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeIncl u)
        i.2 j.2 f.1 f.2 q x))
    (fun z => eqvH F q z) (fun z => eqvH G q z) (fun z => eqvH (kCone u) q z)
    (LinearEquiv.bijective _) (LinearEquiv.bijective _) (LinearEquiv.bijective _)
    (fun x => eqvH_coefficient F G u q x)
    (fun y => eqvH_coefficient G (kCone u) (kConeIncl u) q y)
    (map_zero _) hmap

theorem colimit_exact₂ (u : KArrow F G) (q : ℤ) :
    Function.Exact (fun x => coefficient (kConeIncl u) q x)
      (fun x => coefficient (kConeProj u) q x) := by
  have hpt : ∀ i : CoverIndex X,
      Function.Exact
        (fun x => (HomologicalComplex.homologyMap
          (cechCoeffMap i.2 (kConeIncl u)) q).hom x)
        (fun x => (HomologicalComplex.homologyMap
          (cechCoeffMap i.2 (kConeProj u)) q).hom x) := by
    intro i
    exact (cover_exact i.2 u q).2.1
  have hmap := exact_map_of_pointwise (coverSys G q) (coverSys (kCone u) q)
    (coverSys (objectwiseShift F 1) q)
    (fun i => (HomologicalComplex.homologyMap
      (cechCoeffMap i.2 (kConeIncl u)) q).hom)
    (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeIncl u)
      i.2 j.2 f.1 f.2 q x)
    (fun i => (HomologicalComplex.homologyMap
      (cechCoeffMap i.2 (kConeProj u)) q).hom)
    (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeProj u)
      i.2 j.2 f.1 f.2 q x)
    hpt
  exact exact_of_equiv_transfer
    (fun x => coefficient (kConeIncl u) q x) (fun x => coefficient (kConeProj u) q x)
    ((coverSys G q).map (coverSys (kCone u) q)
      (fun i => (HomologicalComplex.homologyMap
        (cechCoeffMap i.2 (kConeIncl u)) q).hom)
      (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeIncl u)
        i.2 j.2 f.1 f.2 q x))
    ((coverSys (kCone u) q).map (coverSys (objectwiseShift F 1) q)
      (fun i => (HomologicalComplex.homologyMap
        (cechCoeffMap i.2 (kConeProj u)) q).hom)
      (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeProj u)
        i.2 j.2 f.1 f.2 q x))
    (fun z => eqvH G q z) (fun z => eqvH (kCone u) q z)
    (fun z => eqvH (objectwiseShift F 1) q z)
    (LinearEquiv.bijective _) (LinearEquiv.bijective _) (LinearEquiv.bijective _)
    (fun x => eqvH_coefficient G (kCone u) (kConeIncl u) q x)
    (fun y => eqvH_coefficient (kCone u) (objectwiseShift F 1) (kConeProj u) q y)
    (map_zero _) hmap

theorem colimit_exact₃ (u : KArrow F G) (q : ℤ) :
    Function.Exact (fun x => coefficient (kConeProj u) q x)
      (fun x => coefficient (shiftKArrow u 1) q x) := by
  have hpt : ∀ i : CoverIndex X,
      Function.Exact
        (fun x => (HomologicalComplex.homologyMap
          (cechCoeffMap i.2 (kConeProj u)) q).hom x)
        (fun x => (HomologicalComplex.homologyMap
          (cechCoeffMap i.2 (shiftKArrow u 1)) q).hom x) := by
    intro i
    exact (cover_exact i.2 u q).2.2
  have hmap := exact_map_of_pointwise (coverSys (kCone u) q)
    (coverSys (objectwiseShift F 1) q) (coverSys (objectwiseShift G 1) q)
    (fun i => (HomologicalComplex.homologyMap
      (cechCoeffMap i.2 (kConeProj u)) q).hom)
    (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeProj u)
      i.2 j.2 f.1 f.2 q x)
    (fun i => (HomologicalComplex.homologyMap
      (cechCoeffMap i.2 (shiftKArrow u 1)) q).hom)
    (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (shiftKArrow u 1)
      i.2 j.2 f.1 f.2 q x)
    hpt
  exact exact_of_equiv_transfer
    (fun x => coefficient (kConeProj u) q x)
    (fun x => coefficient (shiftKArrow u 1) q x)
    ((coverSys (kCone u) q).map (coverSys (objectwiseShift F 1) q)
      (fun i => (HomologicalComplex.homologyMap
        (cechCoeffMap i.2 (kConeProj u)) q).hom)
      (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (kConeProj u)
        i.2 j.2 f.1 f.2 q x))
    ((coverSys (objectwiseShift F 1) q).map (coverSys (objectwiseShift G 1) q)
      (fun i => (HomologicalComplex.homologyMap
        (cechCoeffMap i.2 (shiftKArrow u 1)) q).hom)
      (fun i j f x => CechCoeffAux.homologyMap_coeff_refine (shiftKArrow u 1)
        i.2 j.2 f.1 f.2 q x))
    (fun z => eqvH (kCone u) q z) (fun z => eqvH (objectwiseShift F 1) q z)
    (fun z => eqvH (objectwiseShift G 1) q z)
    (LinearEquiv.bijective _) (LinearEquiv.bijective _) (LinearEquiv.bijective _)
    (fun x => eqvH_coefficient (kCone u) (objectwiseShift F 1) (kConeProj u) q x)
    (fun y => eqvH_coefficient (objectwiseShift F 1) (objectwiseShift G 1)
      (shiftKArrow u 1) q y)
    (map_zero _) hmap

end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
end

section

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.CompactCech

/-- Pardon (A.4.9): the actual mapping-cone Čech long exact sequence. -/
theorem cech_norm_cone :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.ConeSequenceStatement R X := by
  intro R _ X _ _ _
  intro F G u q
  exact ⟨ImplicitAtlas.Full.HA.CompactCech.NormConeSeq.colimit_exact₁ u q, ImplicitAtlas.Full.HA.CompactCech.NormConeSeq.colimit_exact₂ u q,
    ImplicitAtlas.Full.HA.CompactCech.NormConeSeq.colimit_exact₃ u q⟩

end ImplicitAtlas.Full.XP
end
