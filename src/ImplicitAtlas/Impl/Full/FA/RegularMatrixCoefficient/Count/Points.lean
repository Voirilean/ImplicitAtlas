import Mathlib
import ImplicitAtlas.Specs.Full.VA.RegularPointCount
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange
import ImplicitAtlas.Impl.Full.VA.VirtualScalars.ChainCoeff
import ImplicitAtlas.Impl.Full.VA.RegularPointCount.Basic

/-!
Point classes in degree zero local homology, and the integer coefficient of an orientation
identification with respect to them.

Pardon, arXiv:1309.2370v6, (7.8.1)–(7.8.2): at a point of a zero dimensional regular chart the
orientation identification `o_x ≃ Hom(o_E, o_reg)` takes an element of the orientation fibre to an
integer multiple of the point class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Count

open ImplicitAtlas.Impl.Full.VA.RegularPointCount

/-! ## Point classes -/

section Point

variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] (y : M)

theorem simplexZero_eq (a b : HA.stdSimplex 0) : a = b := by
  have key : ∀ (c : HA.stdSimplex 0) (i), c.1 i = 1 := by
    intro c i
    have hc := c.2
    change ∑ j : Fin 1, c.1 j = 1 at hc
    rw [Fin.sum_univ_one] at hc
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    exact hc
  exact Subtype.ext (funext fun i => (key a i).trans (key b i).symm)

/-- The chain of the constant simplex at `y`. -/
def ptChain (n : ℕ) : HA.singularChain R M n :=
  (Finsupp.single (ContinuousMap.const (↥(SimplexCategory.toTop.obj (SimplexCategory.mk n))) y)
    (1 : R) : HA.singularChain R M n)

/-- The point of the standard `0`-simplex. -/
def pt0 : HA.stdSimplex 0 := ImplicitAtlas.Full.HA.StandardShuffleRegression.vtx 0 0

/-- The coefficient sum of the `0`-simplices at `y`. -/
def eps : HA.singularChain R M 0 →ₗ[R] R :=
  (Finsupp.linearCombination R (fun σ : C(HA.stdSimplex 0, M) =>
    if σ pt0 = y then (1 : R) else 0) : (C(HA.stdSimplex 0, M) →₀ R) →ₗ[R] R)

theorem eps_single (σ : C(HA.stdSimplex 0, M)) (r : R) :
    eps R y (Finsupp.single σ r : HA.singularChain R M 0) =
      r * (if σ pt0 = y then 1 else 0) := by
  show Finsupp.linearCombination R _ (Finsupp.single σ r) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

theorem eps_ptChain : eps R y (ptChain R y 0) = 1 := by
  refine (eps_single R y _ 1).trans ?_
  exact (one_mul _).trans (if_pos rfl)

/-- Modulo the complement of `y`, a `0`-chain is a multiple of the point chain. -/
theorem proj_zero (x : HA.singularChain R M 0) :
    ((HA.singularPairProj R ({y}ᶜ : Set M)).f 0).hom x =
      eps R y x • ((HA.singularPairProj R ({y}ᶜ : Set M)).f 0).hom (ptChain R y 0) := by
  have key : ((HA.singularPairProj R ({y}ᶜ : Set M)).f 0).hom =
      (eps R y).smulRight
        (((HA.singularPairProj R ({y}ᶜ : Set M)).f 0).hom (ptChain R y 0)) := by
    refine chain_ext R _ _ (fun σ r => ?_)
    rw [LinearMap.smulRight_apply, eps_single]
    by_cases hσ : σ pt0 = y
    · rw [if_pos hσ, mul_one]
      have hc : σ = ContinuousMap.const (HA.stdSimplex 0) y :=
        ContinuousMap.ext fun u => (congrArg σ (simplexZero_eq u pt0)).trans hσ
      have hs : (Finsupp.single σ r : HA.singularChain R M 0) = r • ptChain R y 0 := by
        rw [hc]
        show Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) y) r =
          r • Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) y) (1 : R)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul]
    · rw [if_neg hσ, mul_zero, zero_smul]
      have hmem : ∀ u, σ u ∈ ({y}ᶜ : Set M) := by
        intro u hu
        exact hσ ((congrArg σ (simplexZero_eq pt0 u)).trans hu)
      let τ : C(HA.stdSimplex 0, ↥({y}ᶜ : Set M)) :=
        ⟨fun u => ⟨σ u, hmem u⟩, σ.continuous.subtype_mk hmem⟩
      have h := ConcreteCategory.congr_hom
        (congrArg (fun m => m.f 0) (cokernel.condition (HA.subspaceChain R ({y}ᶜ : Set M))))
        (Finsupp.single τ r : HA.singularChain R ↥({y}ᶜ : Set M) 0)
      have h2 := sf_single R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set M), M)) 0 τ r
      have h3 : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set M), M)).comp τ = σ :=
        ContinuousMap.ext fun _ => rfl
      rw [h3] at h2
      exact (congrArg (((HA.singularPairProj R ({y}ᶜ : Set M)).f 0).hom) h2).symm.trans h
  exact LinearMap.congr_fun key x

/-- Degree zero chains are cycles. -/
theorem exists_cycle_zero (K : ChainComplex (ModuleCat.{0} R) ℕ) (a : K.X 0) :
    ∃ z : K.cycles 0, (K.iCycles 0).hom z = a := by
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 0 (by simp) (K.shape _ _ (by simp))
  refine ⟨(inv (K.iCycles 0)).hom a, ?_⟩
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (K.iCycles 0)) a

theorem exists_isPt (n : ℕ) (hn : n = 0) :
    ∃ c : (HA.singularPair R ({y}ᶜ : Set M)).homology n, IsPtClass R y n c := by
  subst hn
  obtain ⟨z, hz⟩ := exists_cycle_zero R (HA.singularPair R ({y}ᶜ : Set M))
    (((HA.singularPairProj R ({y}ᶜ : Set M)).f 0).hom (ptChain R y 0))
  exact ⟨((HA.singularPair R ({y}ᶜ : Set M)).homologyπ 0).hom z, rfl, z, rfl, hz⟩

theorem isPt_unique {n : ℕ} {c c' : (HA.singularPair R ({y}ᶜ : Set M)).homology n}
    (h : IsPtClass R y n c) (h' : IsPtClass R y n c') : c = c' := by
  obtain ⟨-, z, rfl, hz⟩ := h
  obtain ⟨-, z', rfl, hz'⟩ := h'
  rw [cycles_ext (hz.trans hz'.symm)]

/-- Every degree zero class is a multiple of the point class. -/
theorem isPt_generates {n : ℕ} {c₀ : (HA.singularPair R ({y}ᶜ : Set M)).homology n}
    (h₀ : IsPtClass R y n c₀) (c : (HA.singularPair R ({y}ᶜ : Set M)).homology n) :
    ∃ r : R, c = r • c₀ := by
  obtain ⟨hn, z, rfl, hz⟩ := h₀
  subst hn
  obtain ⟨z', rfl⟩ := class_surj (K := HA.singularPair R ({y}ᶜ : Set M)) 0 c
  obtain ⟨x, hx⟩ := pairProj_surjective R ({y}ᶜ : Set M) 0
    (((HA.singularPair R ({y}ᶜ : Set M)).iCycles 0).hom z')
  refine ⟨eps R y x, ?_⟩
  have hzz : z' = eps R y x • z := by
    refine cycles_ext ?_
    rw [map_smul, hz, ← hx]
    exact proj_zero R y x
  rw [hzz, map_smul]

/-- When `M` is discrete, the point class has no torsion: there is an augmentation. -/
theorem exists_augmentation [DiscreteTopology M] (n : ℕ) (hn : n = 0) :
    ∃ δ : (HA.singularPair R ({y}ᶜ : Set M)).homology n →ₗ[R] R,
      ∀ c₀, IsPtClass R y n c₀ → δ c₀ = 1 := by
  subst hn
  set p := ((HA.singularPairProj R ({y}ᶜ : Set M)).f 0).hom with hp
  have hs : Function.Surjective p := pairProj_surjective R ({y}ᶜ : Set M) 0
  have hker : LinearMap.ker p ≤ LinearMap.ker (eps R y) := by
    rw [hp, ker_pairProj]
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    have h0 : (eps R y).comp ((HA.subspaceChain R ({y}ᶜ : Set M)).f 0).hom = 0 := by
      refine chain_ext R _ _ (fun τ r => ?_)
      have h2 := sf_single R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set M), M)) 0 τ r
      refine (congrArg (eps R y) h2).trans ?_
      rw [eps_single, if_neg, mul_zero]
      · rfl
      · exact (τ pt0).2
    exact LinearMap.congr_fun h0 b
  let e : (HA.singularPair R ({y}ᶜ : Set M)).X 0 →ₗ[R] R :=
    ((LinearMap.ker p).liftQ (eps R y) hker).comp (p.quotKerEquivOfSurjective hs).symm.toLinearMap
  have he : ∀ x, e (p x) = eps R y x := by
    intro x
    have h1 : (p.quotKerEquivOfSurjective hs).symm (p x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show (LinearMap.ker p).liftQ (eps R y) hker ((p.quotKerEquivOfSurjective hs).symm (p x)) = _
    rw [h1, Submodule.liftQ_apply]
  have hd : (HA.singularPair R ({y}ᶜ : Set M)).d 1 0 ≫ ModuleCat.ofHom e = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    obtain ⟨w', rfl⟩ := pairProj_surjective R ({y}ᶜ : Set M) 1 w
    have hcomm := ConcreteCategory.congr_hom
      ((HA.singularPairProj R ({y}ᶜ : Set M)).comm 1 0) w'
    change e (((HA.singularPair R ({y}ᶜ : Set M)).d 1 0).hom
      (((HA.singularPairProj R ({y}ᶜ : Set M)).f 1).hom w')) = 0
    change ((HA.singularPair R ({y}ᶜ : Set M)).d 1 0).hom
        (((HA.singularPairProj R ({y}ᶜ : Set M)).f 1).hom w') =
      p ((((HA.singularFunctor R).obj (TopCat.of M)).d 1 0).hom w') at hcomm
    rw [hcomm, he]
    have h0 : (eps R y).comp (((HA.singularFunctor R).obj (TopCat.of M)).d 1 0).hom = 0 := by
      refine chain_ext R _ _ (fun σ r => ?_)
      have hpre : PreconnectedSpace (HA.stdSimplex 1) :=
        ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.preconnected_simplex 1
      have hconst : ∀ u v : HA.stdSimplex 1, σ u = σ v := fun u v => hpre.constant σ.continuous
      have hd1 : (((HA.singularFunctor R).obj (TopCat.of M)).d 1 0).hom
            (Finsupp.single σ r : HA.singularChain R M 1) =
          (Finsupp.single (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)))) r :
              HA.singularChain R M 0) -
            (Finsupp.single (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)))) r :
              HA.singularChain R M 0) := by
        have hface : ∀ i : Fin 2,
            ((((SimplicialObject.whiskering _ _).obj (ModuleCat.free R)).obj
              (TopCat.toSSet.obj (TopCat.of M))).δ i).hom
              (Finsupp.single σ r : HA.singularChain R M 1) =
            (Finsupp.single (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ i))) r :
              HA.singularChain R M 0) := by
          intro i
          show Finsupp.lmapDomain R R _ (Finsupp.single σ r) = _
          rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          rfl
        have hdd : ((HA.singularFunctor R).obj (TopCat.of M)).d 1 0 =
            (((SimplicialObject.whiskering _ _).obj (ModuleCat.free R)).obj
              (TopCat.toSSet.obj (TopCat.of M))).δ 0 -
            (((SimplicialObject.whiskering _ _).obj (ModuleCat.free R)).obj
              (TopCat.toSSet.obj (TopCat.of M))).δ 1 := by
          refine (AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ 0).trans ?_
          rw [Fin.sum_univ_two]
          simp [sub_eq_add_neg]
        rw [hdd]
        exact congrArg₂ (fun a b => a - b) (hface 0) (hface 1)
      show eps R y ((((HA.singularFunctor R).obj (TopCat.of M)).d 1 0).hom
        (Finsupp.single σ r : HA.singularChain R M 1)) = 0
      rw [hd1, map_sub, eps_single, eps_single, sub_eq_zero]
      congr 1
      refine if_congr ?_ rfl rfl
      exact Eq.congr_left (hconst _ _)
    exact LinearMap.congr_fun h0 w'
  refine ⟨(((HA.singularPair R ({y}ᶜ : Set M)).homologyι 0) ≫
    (HA.singularPair R ({y}ᶜ : Set M)).descOpcycles (ModuleCat.ofHom e) 1 (by simp) hd).hom, ?_⟩
  rintro c₀ ⟨-, z, rfl, hz⟩
  have h1 : (HA.singularPair R ({y}ᶜ : Set M)).homologyπ 0 ≫
        ((HA.singularPair R ({y}ᶜ : Set M)).homologyι 0 ≫
          (HA.singularPair R ({y}ᶜ : Set M)).descOpcycles (ModuleCat.ofHom e) 1 (by simp) hd) =
      (HA.singularPair R ({y}ᶜ : Set M)).iCycles 0 ≫ ModuleCat.ofHom e := by
    rw [HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles]
  have h2 := ConcreteCategory.congr_hom h1 z
  refine h2.trans ?_
  show e (((HA.singularPair R ({y}ᶜ : Set M)).iCycles 0).hom z) = 1
  rw [hz]
  exact (he _).trans (eps_ptChain R y)

/-- A multiple of a point class determines its coefficient when `M` is discrete. -/
theorem isPt_smul_injective [DiscreteTopology M] {n : ℕ}
    {c₀ : (HA.singularPair R ({y}ᶜ : Set M)).homology n} (h₀ : IsPtClass R y n c₀) {r s : R}
    (h : r • c₀ = s • c₀) : r = s := by
  obtain ⟨δ, hδ⟩ := exists_augmentation R y n h₀.1
  have := congrArg δ h
  rwa [map_smul, map_smul, hδ c₀ h₀, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this

/-- `isPt_generates` with the integer action of the underlying group. -/
theorem isPt_generates_int {n : ℕ} {c₀ : (HA.singularPair ℤ ({y}ᶜ : Set M)).homology n}
    (h₀ : IsPtClass ℤ y n c₀) (c : (HA.singularPair ℤ ({y}ᶜ : Set M)).homology n) :
    ∃ r : ℤ, c = r • c₀ := by
  obtain ⟨r, hr⟩ := isPt_generates ℤ y h₀ c
  exact ⟨r, hr.trans (int_smul_eq_zsmul _ r c₀)⟩

/-- `isPt_smul_injective` with the integer action of the underlying group. -/
theorem isPt_zsmul_injective [DiscreteTopology M] {n : ℕ}
    {c₀ : (HA.singularPair ℤ ({y}ᶜ : Set M)).homology n} (h₀ : IsPtClass ℤ y n c₀) {r s : ℤ}
    (h : r • c₀ = s • c₀) : r = s :=
  isPt_smul_injective ℤ y h₀
    ((int_smul_eq_zsmul _ r c₀).trans (h.trans (int_smul_eq_zsmul _ s c₀).symm))

theorem isPt_eqToHom {n m : ℕ} (hnm : n = m)
    {c : (HA.singularPair R ({y}ᶜ : Set M)).homology n} (hc : IsPtClass R y n c)
    (e : (HA.singularPair R ({y}ᶜ : Set M)).homology n =
      (HA.singularPair R ({y}ᶜ : Set M)).homology m) :
    IsPtClass R y m ((eqToHom e).hom c) := by
  subst hnm
  exact hc

theorem isPt_map {M' : Type} [TopologicalSpace M'] (y' : M') (f : C(M, M')) (hf : f y = y')
    (hmaps : Set.MapsTo f ({y}ᶜ : Set M) ({y'}ᶜ : Set M')) {n : ℕ}
    {c : (HA.singularPair R ({y}ᶜ : Set M)).homology n} (hc : IsPtClass R y n c) :
    IsPtClass R y' n
      ((HomologicalComplex.homologyMap (HA.pairMap R _ _ f hmaps) n).hom c) := by
  obtain ⟨hn, z, rfl, hz⟩ := hc
  refine ⟨hn, (HomologicalComplex.cyclesMap (HA.pairMap R _ _ f hmaps) n).hom z,
    (map_class _ n z).symm, ?_⟩
  rw [iCycles_map, hz]
  refine (proj_single R _ _ f hmaps n (ContinuousMap.const _ y) 1).trans ?_
  have : f.comp (ContinuousMap.const (HA.stdSimplex n) y) =
      ContinuousMap.const (HA.stdSimplex n) y' :=
    ContinuousMap.ext fun _ => hf
  rw [this]
  rfl

/-- The `R` point class is the image of the integral one, with multiplicities. -/
theorem isCoeffClass_pt (m : ℤ) {n : ℕ}
    {cZ : (HA.singularPair ℤ ({y}ᶜ : Set M)).homology n} (hZ : IsPtClass ℤ y n cZ)
    {cR : (HA.singularPair R ({y}ᶜ : Set M)).homology n} (hR : IsPtClass R y n cR) :
    GA.IsCoeffClass R ({y}ᶜ : Set M) n (m • cZ) ((m : R) • cR) := by
  obtain ⟨-, z, rfl, hz⟩ := hZ
  obtain ⟨-, z', rfl, hz'⟩ := hR
  refine ⟨m • z, (m : R) • z', map_zsmul _ _ _, map_smul _ _ _, ?_⟩
  have h1 : ((HA.singularPair ℤ ({y}ᶜ : Set M)).iCycles n).hom (m • z) =
      relGen ℤ ({y}ᶜ : Set M) n
        (ContinuousMap.const (↥(SimplexCategory.toTop.obj (SimplexCategory.mk n))) y) m := by
    rw [map_zsmul, hz]
    unfold relGen
    rw [← map_zsmul]
    refine congrArg _ ?_
    refine (Finsupp.smul_single m _ (1 : ℤ)).trans ?_
    rw [smul_eq_mul, mul_one]
  have h2 : ((HA.singularPair R ({y}ᶜ : Set M)).iCycles n).hom ((m : R) • z') =
      relGen R ({y}ᶜ : Set M) n
        (ContinuousMap.const (↥(SimplexCategory.toTop.obj (SimplexCategory.mk n))) y) (m : R) := by
    rw [map_smul, hz']
    unfold relGen
    rw [← map_smul]
    refine congrArg _ ?_
    refine (Finsupp.smul_single (m : R) _ (1 : R)).trans ?_
    rw [smul_eq_mul, mul_one]
  rw [h1, h2, relCoeff_gen]
  rfl

end Point

/-! ## The coefficient of an orientation identification -/

theorem apply_smul_one {R M : Type} [CommRing R] [AddCommGroup M] {_ : Module R M} (δ : M →ₗ[R] R)
    (c : M) (hc : δ c = 1) (r : R) (x : M) (hx : x = r • c) : δ x = r := by
  rw [hx, map_smul, hc, smul_eq_mul, mul_one]

/-- The empty chart of a zero dimensional atlas with no singular points is discrete. -/
theorem discrete_empty {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (hd : d = 0)
    (hreg : ∀ y : A.charts.space ∅, y ∈ A.charts.reg ∅) : DiscreteTopology (A.charts.space ∅) := by
  subst hd
  refine singletons_open_iff_discrete.1 fun y => ?_
  have p : GA.Foot A.transitions ∅ ∅ y y := (A.compatible.1 ∅ y y).2 rfl
  have h0 : GA.dimE A.lab ∅ = 0 := by simp [GA.dimE]
  rcases (A.lifts ∅ ∅ (Finset.Subset.refl _) y y p (hreg y)).2.1 with
    ⟨m, hm, e, hye, -⟩ | ⟨m, hm, -⟩
  · have hm0 : m = 0 := by rw [h0] at hm; omega
    subst hm0
    have hs1 : Subsingleton (VFC.Rn 0) := by
      unfold VFC.Rn
      infer_instance
    have hs2 : Subsingleton (GA.E A.lab (∅ \ ∅)) :=
      ⟨fun f g => funext fun a => absurd (Finset.mem_sdiff.1 a.2).1 (Finset.not_mem_empty _)⟩
    have hsrc : e.source = {y} := by
      refine Set.Subset.antisymm (fun w hw => ?_) (Set.singleton_subset_iff.2 hye)
      exact e.injOn hw hye (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    rw [← hsrc]
    exact e.open_source
  · rw [h0] at hm
    omega

section Coeff

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (O : GA.OrientationSystem X ℤ)
  (eo : GA.OrientationIdentification A ℤ O) (x : X)

/-- `f` is the coefficient of the identification, at the empty chart, with respect to the point
classes. -/
def IsPtCoeff (f : O.fiber x →ₗ[ℤ] ℤ) : Prop :=
  ∀ (J : Finset ι), J = ∅ → ∀ (y : A.Regular J)
    (hf : GA.Foot A.transitions ∅ J y.val (A.base x)) (hy : y.val ∉ A.charts.bd J)
    (g : O.fiber x) (w : GA.ObsLine A.lab J ℤ),
    IsPtClass ℤ (0 : GA.E A.lab J) (GA.dimE A.lab J) w →
    ∀ (c : GA.interiorLine A J y ℤ), IsPtClass ℤ y (GA.regDim A J) c →
      eo J x y hf g w = (eqToHom (GA.chartLine_of_not_bd A J y hy ℤ).symm).hom (f g • c)

theorem exists_ptCoeff (hd : d = 0) (hreg : ∀ y : A.charts.space ∅, y ∈ A.charts.reg ∅) :
    ∃ f, IsPtCoeff A O eo x f := by
  by_cases hb : A.base x ∈ A.charts.bd ∅
  · refine ⟨0, ?_⟩
    intro J hJ
    subst hJ
    intro y hf hy
    have : A.base x = y.val := (A.compatible.1 ∅ (A.base x) y.val).1 hf
    exact absurd (this ▸ hb) hy
  have hdisc := discrete_empty A hd hreg
  let y₀ : A.Regular ∅ := ⟨A.base x, hreg _⟩
  have hf₀ : GA.Foot A.transitions ∅ ∅ y₀.val (A.base x) := (A.compatible.1 ∅ _ _).2 rfl
  have hE : GA.dimE A.lab ∅ = 0 := by simp [GA.dimE]
  have hn : GA.regDim A ∅ = 0 := by
    unfold GA.regDim
    rw [hE, hd]
    rfl
  obtain ⟨w₀, hw₀⟩ := exists_isPt ℤ (0 : GA.E A.lab ∅) (GA.dimE A.lab ∅) hE
  obtain ⟨c₀, hc₀⟩ := exists_isPt ℤ y₀ (GA.regDim A ∅) hn
  have : DiscreteTopology (A.Regular ∅) := inferInstance
  obtain ⟨δ, hδ⟩ := exists_augmentation ℤ y₀ (GA.regDim A ∅) hn
  have hy₀ : y₀.val ∉ A.charts.bd ∅ := hb
  let f : O.fiber x →ₗ[ℤ] ℤ :=
    AddMonoidHom.toIntLinearMap (AddMonoidHom.mk'
      (fun g => δ ((eqToHom (GA.chartLine_of_not_bd A ∅ y₀ hy₀ ℤ)).hom (eo ∅ x y₀ hf₀ g w₀)))
      (fun a b => by simp only [map_add, LinearMap.add_apply]))
  refine ⟨f, ?_⟩
  intro J hJ
  subst hJ
  intro y hf hy g w hw c hc
  have hyy : y = y₀ :=
    Subtype.ext ((A.compatible.1 ∅ (A.base x) y.val).1 hf).symm
  subst hyy
  have hw' := isPt_unique ℤ (0 : GA.E A.lab ∅) hw hw₀
  have hc' := isPt_unique ℤ y₀ hc hc₀
  subst hw' hc'
  obtain ⟨r, hr⟩ := isPt_generates ℤ y₀ hc₀
    ((eqToHom (GA.chartLine_of_not_bd A ∅ y₀ hy₀ ℤ)).hom (eo ∅ x y₀ hf₀ g w))
  have hfg : f g = r := by
    exact apply_smul_one δ c (hδ _ hc₀) r _ hr
  have hr' : (eqToHom (GA.chartLine_of_not_bd A ∅ y₀ hy₀ ℤ)).hom (eo ∅ x y₀ hf₀ g w) =
      r • c := hr.trans (int_smul_eq_zsmul _ r c)
  rw [hfg, ← hr']
  have hcancel := ConcreteCategory.congr_hom
    (show eqToHom (GA.chartLine_of_not_bd A ∅ y₀ hy₀ ℤ) ≫
        eqToHom (GA.chartLine_of_not_bd A ∅ y₀ hy₀ ℤ).symm = 𝟙 _ by
      rw [eqToHom_trans, eqToHom_refl])
    (eo ∅ x y₀ hf₀ g w)
  exact hcancel.symm

/-- The coefficient, or zero when the identification has none. -/
def ptCoeff : O.fiber x →ₗ[ℤ] ℤ :=
  if h : ∃ f, IsPtCoeff A O eo x f then h.choose else 0

theorem ptCoeff_spec (hd : d = 0) (hreg : ∀ y : A.charts.space ∅, y ∈ A.charts.reg ∅) :
    IsPtCoeff A O eo x (ptCoeff A O eo x) := by
  have h := exists_ptCoeff A O eo x hd hreg
  unfold ptCoeff
  rw [dif_pos h]
  exact h.choose_spec

end Coeff

end ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Count

end
