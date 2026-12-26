import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Chains
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Basic
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.HA.StalkKernel

/-!
# The stalk of `H⁰ partialAbs` at a boundary point

Pardon, Lemma 4.3.2 at `x ∈ ∂X`.  `partialAbs` is the cone of `boundaryK → partialRel`.  At a
boundary point `partialRel` has vanishing cohomology in degrees `0` (its orientation sheaf
vanishes on the boundary) and `1` (purity), so `H⁰ partialAbs ≅ H¹ boundaryK`, which is
`H⁰ partialRel (∂A)`, computed by the relative theorem for the boundary atlas.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Cohomology classes of cochain complexes of modules -/

section Classes

variable {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ) (p n m : ℤ)

theorem exists_cycle (hm : n + 1 = m) (c : K.X n) (hc : K.d n m c = 0) :
    ∃ z : K.cycles n, K.iCycles n z = c := by
  let f : ModuleCat.of R R ⟶ K.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X n) c)
  have hf : f ≫ K.d n m = 0 := by
    refine ConcreteCategory.hom_ext _ _ fun r => ?_
    change K.d n m (r • c) = 0
    rw [map_smul, hc, smul_zero]
  have hn : (ComplexShape.up ℤ).next n = m := by simp [← hm]
  refine ⟨K.liftCycles f m hn hf (1 : R), ?_⟩
  have := congrArg (fun g => g (1 : R)) (K.liftCycles_i f m hn hf)
  change K.iCycles n (K.liftCycles f m hn hf (1 : R)) = (1 : R) • c at this
  rw [this, one_smul]

/-- The class of a cocycle. -/
def cls (hm : n + 1 = m) (c : K.X n) (hc : K.d n m c = 0) : K.homology n :=
  K.homologyπ n (exists_cycle K n m hm c hc).choose

theorem iCycles_cls (hm : n + 1 = m) (c : K.X n) (hc : K.d n m c = 0) :
    K.iCycles n (exists_cycle K n m hm c hc).choose = c :=
  (exists_cycle K n m hm c hc).choose_spec

theorem iCycles_inj : Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

theorem cls_surj (hm : n + 1 = m) (h : K.homology n) : ∃ c hc, h = cls K n m hm c hc := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (K.homologyπ n)) h
  have dz : K.d n m (K.iCycles n z) = 0 :=
    congrArg (fun g => g z) (K.iCycles_d n m)
  refine ⟨K.iCycles n z, dz, ?_⟩
  unfold cls
  exact congrArg _ (iCycles_inj K n (iCycles_cls K n m hm _ dz).symm)

theorem cls_eq_zero (hp : p + 1 = n) (hm : n + 1 = m) (c : K.X n) (hc : K.d n m c = 0) :
    cls K n m hm c hc = 0 ↔ ∃ b : K.X p, K.d p n b = c := by
  have hprev : (ComplexShape.up ℤ).prev n = p := by simp [← hp]
  have ex : (ShortComplex.mk (K.toCycles p n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel p n hprev)
  have hi : ∀ b : K.X p, K.iCycles n (K.toCycles p n b) = K.d p n b := fun b =>
    congrArg (fun g => g b) (K.toCycles_i p n)
  unfold cls
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex _ h
    refine ⟨b, ?_⟩
    rw [← hi b]
    exact (congrArg (K.iCycles n) hb).trans (iCycles_cls K n m hm c hc)
  · rintro ⟨b, hb⟩
    have e : (exists_cycle K n m hm c hc).choose = K.toCycles p n b :=
      iCycles_inj K n (by rw [iCycles_cls K n m hm c hc, hi, hb])
    rw [e]
    exact congrArg (fun g => g b) (K.toCycles_comp_homologyπ p n)

theorem map_cycle {L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (c : K.X n)
    (hc : K.d n m c = 0) : L.d n m (f.f n c) = 0 := by
  have := congrArg (fun g => g c) (f.comm n m)
  change L.d n m (f.f n c) = f.f m (K.d n m c) at this
  rw [this, hc, map_zero]

theorem map_cls {L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (hm : n + 1 = m)
    (c : K.X n) (hc : K.d n m c = 0) (hc' : L.d n m (f.f n c) = 0) :
    HomologicalComplex.homologyMap f n (cls K n m hm c hc) = cls L n m hm (f.f n c) hc' := by
  unfold cls
  have nat (z : K.cycles n) : HomologicalComplex.homologyMap f n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap f n z) :=
    congrArg (fun g => g z) (HomologicalComplex.homologyπ_naturality f n)
  have iN (z : K.cycles n) : L.iCycles n (HomologicalComplex.cyclesMap f n z) =
      f.f n (K.iCycles n z) :=
    congrArg (fun g => g z) (HomologicalComplex.cyclesMap_i f n)
  rw [nat]
  refine congrArg _ (iCycles_inj L n ?_)
  rw [iN, iCycles_cls K n m hm c hc, iCycles_cls L n m hm (f.f n c) hc']

theorem exact_of_subsingleton (hp : p + 1 = n) (hm : n + 1 = m)
    (h : Subsingleton (K.homology n)) (c : K.X n) (hc : K.d n m c = 0) :
    ∃ b : K.X p, K.d p n b = c :=
  (cls_eq_zero K p n m hp hm c hc).mp (Subsingleton.elim _ _)

theorem hmap_smul {L : CochainComplex (ModuleCat.{0} R) ℤ} (a : R) (f : K ⟶ L) :
    HomologicalComplex.homologyMap (a • f) n = a • HomologicalComplex.homologyMap f n := by
  show ShortComplex.homologyMap
      (a • (HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) n).map f) = _
  exact ShortComplex.homologyMap_smul _ _

end Classes

/-! ## Stalks of the vanishing subsheaf -/

theorem vanishing_stalk_zero {X R : Type} [TopologicalSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) (x : X) (hx : x ∈ B)
    (a : HA.aroundSections (VA.vanishingOpen O B) {x}) : a = 0 := by
  obtain ⟨U, hu, b, rfl⟩ :=
    HA.Impl.AroundKernel.exists_rep (F := VA.vanishingOpen O B) (S := {x}) a
  have hxU : x ∈ U := Set.singleton_subset_iff.mp hu
  obtain ⟨V, hxV, hVU, h0⟩ := (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U x hxU
    _).mp (b.property x hxU hx)
  show HA.openGerm (VA.vanishingOpen O B) U x hxU b = 0
  have h1 : (VA.vanishingOpen O B).res U V hVU b = 0 := Subtype.ext h0
  rw [← HA.openGerm_res (VA.vanishingOpen O B) hVU x hxV b, h1, map_zero]

/-! ## The boundary point -/

section Point

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]

/-- `Ψ` is an isomorphism on `H⁰` at a boundary point as soon as `partialRel` has no
cohomology there in degrees `0` and `1`. -/
theorem psi_bijective (I J : Finset ι) (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1)
    (h0 : Subsingleton (((partialRel A R I J).obj K).homology 0))
    (h1 : Subsingleton (((partialRel A R I J).obj K).homology (0 + 1))) :
    Function.Bijective (HomologicalComplex.homologyMap (psi A R I J K K' hK) 0) := by
  let B := (boundaryK A R I J).obj K
  let P := (partialRel A R I J).obj K
  let Q := (partialRel (dA A) R I J).obj K'
  let C := (partialAbs A R I J).obj K
  let u : B ⟶ P := (boundaryArrow A R I J).app K
  have ucomm : ∀ (i j : ℤ) (b : B.X i), P.d i j (u.f i b) = u.f j (B.d i j b) :=
    fun i j b => congrArg (fun g => g b) (u.comm i j)
  have dC : ∀ (q : ℤ) (x : B.X (q + 1)) (y : P.X q),
      C.d q (q + 1) ((x, y) : B.X (q + 1) × P.X q) =
        ((-(B.d (q + 1) (q + 1 + 1) x), u.f (q + 1) x + P.d q (q + 1) y) :
          B.X (q + 1 + 1) × P.X (q + 1)) := fun q x y => partialAbs_d A R I J K q x y
  have psi0 : ∀ (x : B.X (0 + 1)) (y : P.X 0),
      (psi A R I J K K' hK).f 0 ((x, y) : B.X (0 + 1) × P.X 0) =
        shF A R I J K K' hK 0 (0 + 1) rfl x := by
    intro x y
    rw [psi_apply, Int.negOnePow_zero, Units.val_one, one_smul]
  have finj : ∀ (n m : ℤ) (h : m = n + 1), Function.Injective (shF A R I J K K' hK n m h) :=
    fun n m h => Function.LeftInverse.injective (shB_shF A R I J K K' hK n m h)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨c, hc, rfl⟩ := cls_surj C 0 (0 + 1) rfl a
    have hc' := map_cycle C 0 (0 + 1) (psi A R I J K K' hK) c hc
    rw [map_cls C 0 (0 + 1) _ rfl c hc hc'] at ha
    obtain ⟨w, hw⟩ := (cls_eq_zero Q (-1) 0 (0 + 1) rfl rfl _ hc').mp ha
    obtain ⟨x, y⟩ := (c : B.X (0 + 1) × P.X 0)
    rw [psi0] at hw
    let v : B.X 0 := shB A R I J K K' hK (-1) 0 rfl w
    have hv : B.d 0 (0 + 1) v = x := by
      apply finj 0 (0 + 1) rfl
      rw [← shF_d A R I J K K' hK (-1) 0 0 (0 + 1) rfl rfl rfl v]
      change Q.d (-1) 0 (shF A R I J K K' hK (-1) 0 rfl (shB A R I J K K' hK (-1) 0 rfl w)) = _
      rw [shF_shB]
      exact hw
    have hxy : u.f (0 + 1) x + P.d 0 (0 + 1) y = 0 := by
      have := congrArg Prod.snd (show ((-(B.d (0 + 1) (0 + 1 + 1) x),
          u.f (0 + 1) x + P.d 0 (0 + 1) y) : B.X (0 + 1 + 1) × P.X (0 + 1)) = 0 from
        (dC 0 x y).symm.trans hc)
      exact this
    have hcyc : P.d 0 (0 + 1) (u.f 0 v + y) = 0 := by
      rw [map_add, ucomm, hv]
      exact hxy
    obtain ⟨t, ht⟩ := exact_of_subsingleton P (-1) 0 (0 + 1) rfl rfl h0 _ hcyc
    refine (cls_eq_zero C (-1) 0 (0 + 1) rfl rfl _ hc).mpr
      ⟨((-v, t) : B.X 0 × P.X (-1)), ?_⟩
    refine (dC (-1) (-v) t).trans ?_
    refine Prod.ext ?_ ?_
    · show -(B.d 0 (0 + 1) (-v)) = x
      rw [map_neg, neg_neg]
      exact hv
    · show u.f 0 (-v) + P.d (-1) 0 t = y
      rw [ht, map_neg, neg_add_cancel_left]
  · intro h
    obtain ⟨z, hz, rfl⟩ := cls_surj Q 0 (0 + 1) rfl h
    let x : B.X (0 + 1) := shB A R I J K K' hK 0 (0 + 1) rfl z
    have hx : shF A R I J K K' hK 0 (0 + 1) rfl x = z := shF_shB A R I J K K' hK 0 (0 + 1) rfl z
    have dx : B.d (0 + 1) (0 + 1 + 1) x = 0 := by
      apply finj (0 + 1) (0 + 1 + 1) rfl
      rw [← shF_d A R I J K K' hK 0 (0 + 1) (0 + 1) (0 + 1 + 1) rfl rfl rfl x, hx, map_zero]
      exact hz
    have hux : P.d (0 + 1) (0 + 1 + 1) (u.f (0 + 1) x) = 0 := by
      rw [ucomm, dx, map_zero]
    obtain ⟨y, hy⟩ := exact_of_subsingleton P 0 (0 + 1) (0 + 1 + 1) rfl rfl h1 _ hux
    have hc : C.d 0 (0 + 1) ((x, -y) : B.X (0 + 1) × P.X 0) = 0 := by
      refine (dC 0 x (-y)).trans (Prod.ext ?_ ?_)
      · show -(B.d (0 + 1) (0 + 1 + 1) x) = 0
        rw [dx, neg_zero]
      · show u.f (0 + 1) x + P.d 0 (0 + 1) (-y) = 0
        rw [map_neg, hy, add_neg_cancel]
    have hc' := map_cycle C 0 (0 + 1) (psi A R I J K K' hK) _ hc
    refine ⟨cls C 0 (0 + 1) rfl _ hc, ?_⟩
    rw [map_cls C 0 (0 + 1) _ rfl _ hc hc']
    have e : (psi A R I J K K' hK).f 0 ((x, -y) : B.X (0 + 1) × P.X 0) = z :=
      (psi0 x (-y)).trans hx
    unfold cls
    exact congrArg _ (iCycles_inj Q 0 (by
      rw [iCycles_cls Q 0 (0 + 1) rfl _ hc', iCycles_cls Q 0 (0 + 1) rfl z hz]
      exact e))

end Point

/-! ## The three statements -/

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A → GA.IsOrientation A R O →
      (∀ (I J : Finset ι), I ⊆ J → ∀ x ∈ A.boundary, x ∈ A.regularImage I → x ∈ A.regularImage J →
        ∃ (K : KSet X) (hx : x ∈ interior K.1) (g : ((VA.partialAbs A R I J).obj K).homology 0),
          Function.Bijective fun r : R => r • (HA.resH (VA.partialAbs A R I J) 0 K
            ⟨{x}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 (interior_subset hx))).hom g) ∧
      (∀ (I J : Finset ι), I ⊆ J → ∀ x ∈ A.boundary, x ∉ A.regularImage I ∩ A.regularImage J →
        Subsingleton (((VA.partialAbs A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0)) ∧
      (∀ (I J : Finset ι) (hIJ : I ⊆ J), ∀ x ∈ A.boundary,
        x ∈ A.regularImage I → x ∈ A.regularImage J →
        Function.Bijective (HomologicalComplex.homologyMap
          ((VA.absTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
            ⟨{x}, isCompact_singleton⟩) 0)) := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo hO
  classical
  let hv := GA.boundaryRestrictionValid A
  have hex : GA.OrientationExists A R := fun _ _ => ⟨O, hO⟩
  obtain ⟨Obd, hObd⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.boundaryOrientationExists
      ι X d A R hv hex hex (dA_locallyOrientable A hlo)
  have hU' : GA.UnitsAt (dA A).lab R := hU
  -- the relative theorem on `X` and on `∂X`
  obtain ⟨locX, zX, _⟩ := ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.proved
    X ι d A R hU O hlo hO
  obtain ⟨locB, zB, compB⟩ := ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.proved
    ↥A.boundary ι (d - 1) (dA A) R hU' Obd (dA_locallyOrientable A hlo) hObd
  have pure := fun (I J : Finset ι) (hIJ : I ⊆ J) =>
    ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo I J hIJ
  -- the points
  have hK : ∀ (x : X) (hx : x ∈ A.boundary) (z : ↥A.boundary),
      z ∈ ({⟨x, hx⟩} : Set ↥A.boundary) ↔ z.val ∈ ({x} : Set X) := by
    intro x hx z
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  have relX0 : ∀ (I J : Finset ι) (_ : I ⊆ J) (x : X), x ∈ A.boundary →
      Subsingleton (((partialRel A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0) := by
    intro I J hIJ x hx
    have inj := (zX I J hIJ ⟨{x}, isCompact_singleton⟩).injective
    refine ⟨fun a b => inj ?_⟩
    have z : ∀ s : (VA.orientationSections O (VA.outsideFoot A I J ∪ A.boundary)).obj
        ⟨{x}, isCompact_singleton⟩, s = 0 := fun s =>
      vanishing_stalk_zero O _ x (Or.inr hx) s
    rw [z (VA.zerothMap (locX I J hIJ) ⟨{x}, isCompact_singleton⟩ a),
      z (VA.zerothMap (locX I J hIJ) ⟨{x}, isCompact_singleton⟩ b)]
  have psibij : ∀ (I J : Finset ι) (_ : I ⊆ J) (x : X) (hx : x ∈ A.boundary),
      Function.Bijective (HomologicalComplex.homologyMap
        (psi A R I J ⟨{x}, isCompact_singleton⟩ ⟨{⟨x, hx⟩}, isCompact_singleton⟩ (hK x hx)) 0) :=
    fun I J hIJ x hx => psi_bijective A R I J _ _ _ (relX0 I J hIJ x hx)
      ((pure I J hIJ).1.2.1 x (0 + 1) (by norm_num))
  have closedB : ∀ I J : Finset ι,
      IsClosed (VA.outsideFoot (dA A) I J ∪ (dA A).boundary) := fun I J =>
    (((dA A).regularImage_open I).inter ((dA A).regularImage_open J)).isClosed_compl.union
      (dA A).boundary_closed
  have notB : ∀ (I J : Finset ι) (x : X) (hx : x ∈ A.boundary), x ∈ A.regularImage I →
      x ∈ A.regularImage J →
      (⟨x, hx⟩ : ↥A.boundary) ∉ VA.outsideFoot (dA A) I J ∪ (dA A).boundary := by
    intro I J x hx hI hJ h
    rcases h with h | h
    · exact h ⟨(dA_regularImage_iff A I ⟨x, hx⟩).mpr hI,
        (dA_regularImage_iff A J ⟨x, hx⟩).mpr hJ⟩
    · exact h
  have stalkB : ∀ (I J : Finset ι) (x : X) (hx : x ∈ A.boundary), x ∈ A.regularImage I →
      x ∈ A.regularImage J →
      Function.Bijective (HA.aroundStalkMap (VA.vanishingIncl Obd
        (VA.outsideFoot (dA A) I J ∪ (dA A).boundary)) {(⟨x, hx⟩ : ↥A.boundary)}).hom :=
    fun I J x hx hI hJ =>
      ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.vanishing_stalk_bijective
        R Obd _ (closedB I J) _ (notB I J x hx hI hJ)
  refine ⟨?_, ?_, ?_⟩
  · intro I J hIJ x hx hI hJ
    let x' : ↥A.boundary := ⟨x, hx⟩
    let K0 : KSet X := ⟨{x}, isCompact_singleton⟩
    let K' : KSet ↥A.boundary := ⟨{x'}, isCompact_singleton⟩
    -- the rank one fibre of `o_{∂X}`
    obtain ⟨e, _⟩ := hObd
    have hI' : x' ∈ (dA A).regularImage I := (dA_regularImage_iff A I x').mpr hI
    obtain ⟨y, hy, hf⟩ := hI'
    have ranks := ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι ↥A.boundary (d - 1) (dA A) R
    obtain ⟨eo⟩ := ranks.1 I
    obtain ⟨ec⟩ := ranks.2.1 I ⟨y, hy⟩
    let fib : Obd.fiber x' ≃ₗ[R] R :=
      (e I x' ⟨y, hy⟩ hf).trans ((LinearEquiv.arrowCongr eo.symm ec.symm).trans
        (LinearMap.ringLmapEquivSelf R R R))
    -- assemble
    let z := LinearEquiv.ofBijective (VA.zerothMap (locB I J hIJ) K').hom (zB I J hIJ K')
    let s := LinearEquiv.ofBijective _ (stalkB I J x hx hI hJ)
    let ps := LinearEquiv.ofBijective (HomologicalComplex.homologyMap
      (psi A R I J K0 K' (hK x hx)) 0).hom (psibij I J hIJ x hx)
    let Φ : (((partialAbs A R I J).obj K0).homology 0) ≃ₗ[R] R :=
      ps.trans (z.trans (s.trans fib))
    have cont := (pure I J hIJ).2.1.2.2 K0 0
    obtain ⟨L, hL, hsub, g, hg⟩ := cont.1 (Φ.symm 1)
    have hxL : x ∈ interior L.1 := hL (Set.mem_singleton x)
    refine ⟨L, hxL, g, ?_⟩
    have e1 : (HA.resH (VA.partialAbs A R I J) 0 L K0
        (Set.singleton_subset_iff.2 (interior_subset hxL))).hom g = Φ.symm 1 := hg
    have e2 : (fun r : R => r • (HA.resH (VA.partialAbs A R I J) 0 L K0
        (Set.singleton_subset_iff.2 (interior_subset hxL))).hom g) = Φ.symm := by
      funext r
      rw [e1, ← map_smul, smul_eq_mul, mul_one]
    change Function.Bijective (fun r : R => r • (HA.resH (VA.partialAbs A R I J) 0 L K0
      (Set.singleton_subset_iff.2 (interior_subset hxL))).hom g)
    rw [e2]
    exact Φ.symm.bijective
  · intro I J hIJ x hx hnot
    let x' : ↥A.boundary := ⟨x, hx⟩
    let K' : KSet ↥A.boundary := ⟨{x'}, isCompact_singleton⟩
    have hB : x' ∈ VA.outsideFoot (dA A) I J ∪ (dA A).boundary :=
      Or.inl fun h => hnot ⟨(dA_regularImage_iff A I x').mp h.1,
        (dA_regularImage_iff A J x').mp h.2⟩
    have zero : ∀ s : (VA.orientationSections Obd (VA.outsideFoot (dA A) I J ∪
        (dA A).boundary)).obj K', s = 0 := fun s => vanishing_stalk_zero Obd _ x' hB s
    have sub : Subsingleton (((partialRel (dA A) R I J).obj K').homology 0) :=
      ⟨fun a b => (zB I J hIJ K').injective (by
        rw [zero (VA.zerothMap (locB I J hIJ) K' a), zero (VA.zerothMap (locB I J hIJ) K' b)])⟩
    exact (psibij I J hIJ x hx).injective.subsingleton
  · intro I J hIJ x hx hI hJ
    let x' : ↥A.boundary := ⟨x, hx⟩
    let K0 : KSet X := ⟨{x}, isCompact_singleton⟩
    let K' : KSet ↥A.boundary := ⟨{x'}, isCompact_singleton⟩
    have hII : I ⊆ I := Finset.Subset.refl I
    have hsub : VA.outsideFoot (dA A) I I ∪ (dA A).boundary ⊆
        VA.outsideFoot (dA A) I J ∪ (dA A).boundary :=
      Set.union_subset_union_left _ (Set.compl_subset_compl.mpr fun w hw => ⟨hw.1, hw.1⟩)
    let w : R := VA.transitionWeight (dA A).lab R hU' J I
    let T := HomologicalComplex.homologyMap
      ((relTransfer (dA A) R I J hII hII hIJ).app K') 0
    let c := HA.aroundStalkMap (VA.coeffInclusion Obd hsub) {x'}
    have cbij : Function.Bijective c.hom := by
      have comp : VA.coeffInclusion Obd hsub ≫ VA.vanishingIncl Obd
            (VA.outsideFoot (dA A) I I ∪ (dA A).boundary) =
          VA.vanishingIncl Obd (VA.outsideFoot (dA A) I J ∪ (dA A).boundary) := rfl
      have key : ∀ a, (HA.aroundStalkMap (VA.vanishingIncl Obd
            (VA.outsideFoot (dA A) I I ∪ (dA A).boundary)) {x'}).hom (c.hom a) =
          (HA.aroundStalkMap (VA.vanishingIncl Obd
            (VA.outsideFoot (dA A) I J ∪ (dA A).boundary)) {x'}).hom a := by
        intro a
        have e := HA.aroundStalkMap_comp (VA.coeffInclusion Obd hsub) (VA.vanishingIncl Obd
          (VA.outsideFoot (dA A) I I ∪ (dA A).boundary)) {x'}
        rw [comp] at e
        exact (congrArg (fun m => m a) e).symm
      have b1 := stalkB I I x hx hI hI
      have b2 := stalkB I J x hx hI hJ
      constructor
      · intro a b h
        apply b2.injective
        rw [← key a, ← key b, h]
      · intro b
        obtain ⟨a, ha⟩ := b2.surjective ((HA.aroundStalkMap (VA.vanishingIncl Obd
          (VA.outsideFoot (dA A) I I ∪ (dA A).boundary)) {x'}).hom b)
        exact ⟨a, b1.injective ((key a).trans ha)⟩
    have wT : Function.Bijective fun z => w • T.hom z := by
      have eq : ∀ z, (VA.zerothMap (locB I I hII) K').hom (w • T.hom z) =
          c.hom ((VA.zerothMap (locB I J hIJ) K').hom z) := by
        intro z
        have h := compB I J I I hII hII hIJ hIJ hsub K' z
        rw [hmap_smul] at h
        exact h
      have zII := zB I I hII K'
      have zIJ := zB I J hIJ K'
      constructor
      · intro a b h
        apply zIJ.injective
        apply cbij.injective
        rw [← eq a, ← eq b]
        exact congrArg _ h
      · intro b
        obtain ⟨t, ht⟩ := cbij.surjective ((VA.zerothMap (locB I I hII) K').hom b)
        obtain ⟨a, ha⟩ := zIJ.surjective t
        refine ⟨a, zII.injective ?_⟩
        exact (eq a).trans ((congrArg c.hom ha).trans ht)
    have Tbij : Function.Bijective T.hom := by
      have hw : IsUnit w := VA.transitionWeight_unit (dA A).lab R hU' J I
      obtain ⟨u, hu⟩ := hw
      constructor
      · intro a b h
        exact wT.injective (congrArg (fun t => w • t) h)
      · intro b
        obtain ⟨a, ha⟩ := wT.surjective (w • b)
        refine ⟨a, ?_⟩
        have := congrArg (fun t => (↑u⁻¹ : R) • t) ha
        simpa only [← hu, smul_smul, Units.inv_mul, one_smul] using this
    have sq := psi_transfer A R I J K0 K' (hK x hx) hII hII hIJ
    have sq0 := congrArg (fun f => HomologicalComplex.homologyMap f 0) sq
    simp only [HomologicalComplex.homologyMap_comp] at sq0
    have p1 := psibij I J hIJ x hx
    have p2 := psibij I I hII x hx
    have keyT : ∀ a, (HomologicalComplex.homologyMap (psi A R I I K0 K' (hK x hx)) 0).hom
          ((HomologicalComplex.homologyMap
            ((absTransfer A R I J hII hII hIJ).app K0) 0).hom a) =
        T.hom ((HomologicalComplex.homologyMap (psi A R I J K0 K' (hK x hx)) 0).hom a) :=
      fun a => (congrArg (fun m => m a) sq0).symm
    constructor
    · intro a b h
      apply p1.injective
      apply Tbij.injective
      rw [← keyT a, ← keyT b]
      exact congrArg _ h
    · intro b
      obtain ⟨t, ht⟩ := Tbij.surjective
        ((HomologicalComplex.homologyMap (psi A R I I K0 K' (hK x hx)) 0).hom b)
      obtain ⟨a, ha⟩ := p1.surjective t
      refine ⟨a, p2.injective ?_⟩
      exact (keyT a).trans ((congrArg T.hom ha).trans ht)

end ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
end
