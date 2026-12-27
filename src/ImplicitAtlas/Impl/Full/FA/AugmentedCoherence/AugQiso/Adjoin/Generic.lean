import ImplicitAtlas.Specs.Full.HA.PointTransport
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Excision
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Stalk
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Decomp

/-!
Generic facts for the adjoining quasi-isomorphism: bijectivity on cohomology from cycle
representatives, and the splitting of the relative homology of finitely many points into the
local homology groups.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.AdjoinAux

open ImplicitAtlas.Full ImplicitAtlas.Full.HA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ## Cycle representatives -/

theorem pi_eq_zero_iff (K : CochainComplex (ModuleCat.{0} R) ℤ) (p q : ℤ) (hpq : p + 1 = q)
    (z : K.cycles q) :
    (K.homologyπ q).hom z = 0 ↔ ∃ v : K.X p, (K.d p q).hom v = (K.iCycles q).hom z := by
  have hp : (ComplexShape.up ℤ).prev q = p := by
    rw [CochainComplex.prev]
    omega
  have ex : (ShortComplex.mk (K.toCycles p q) (K.homologyπ q)
      (K.toCycles_comp_homologyπ p q)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel p q hp)
  rw [ShortComplex.moduleCat_exact_iff] at ex
  have hd : ∀ v : K.X p, (K.iCycles q).hom ((K.toCycles p q).hom v) = (K.d p q).hom v :=
    fun v => congrArg (fun m => m.hom v) (K.toCycles_i p q)
  have inj : Function.Injective (K.iCycles q).hom :=
    (ModuleCat.mono_iff_injective (K.iCycles q)).1 inferInstance
  constructor
  · intro h
    obtain ⟨v, hv⟩ := ex z h
    exact ⟨v, (hd v).symm.trans (congrArg (K.iCycles q).hom hv)⟩
  · rintro ⟨v, hv⟩
    have e : (K.toCycles p q).hom v = z := inj ((hd v).trans hv)
    rw [← e]
    exact congrArg (fun m => m.hom v) (K.toCycles_comp_homologyπ p q)

theorem cycle_exists (K : CochainComplex (ModuleCat.{0} R) ℤ) (q r : ℤ) (hqr : q + 1 = r)
    (x : K.X q) (hx : (K.d q r).hom x = 0) : ∃ z : K.cycles q, (K.iCycles q).hom z = x := by
  have hr : (ComplexShape.up ℤ).next q = r := by
    rw [CochainComplex.next]
    exact hqr
  exact ⟨K.cyclesMk x r hr hx, K.i_cyclesMk x r hr hx⟩

theorem pi_surjective (K : CochainComplex (ModuleCat.{0} R) ℤ) (q : ℤ) :
    Function.Surjective (K.homologyπ q).hom :=
  (ModuleCat.epi_iff_surjective (K.homologyπ q)).1 inferInstance

/-- Bijectivity on a cohomology group, tested on cycles. -/
theorem homology_bijective_of_cycles {C D : CochainComplex (ModuleCat.{0} R) ℤ} (f : C ⟶ D)
    (p q r : ℤ) (hpq : p + 1 = q) (hqr : q + 1 = r)
    (hinj : ∀ x : C.X q, (C.d q r).hom x = 0 → ∀ w : D.X p, (D.d p q).hom w = (f.f q).hom x →
      ∃ v : C.X p, (C.d p q).hom v = x)
    (hsurj : ∀ y : D.X q, (D.d q r).hom y = 0 →
      ∃ x : C.X q, (C.d q r).hom x = 0 ∧ ∃ w : D.X p, (f.f q).hom x + (D.d p q).hom w = y) :
    Function.Bijective (HomologicalComplex.homologyMap f q).hom := by
  have nat : ∀ z : C.cycles q,
      (HomologicalComplex.homologyMap f q).hom ((C.homologyπ q).hom z) =
        (D.homologyπ q).hom ((HomologicalComplex.cyclesMap f q).hom z) := fun z =>
    congrArg (fun m => m.hom z) (HomologicalComplex.homologyπ_naturality f q)
  have nati : ∀ z : C.cycles q,
      (D.iCycles q).hom ((HomologicalComplex.cyclesMap f q).hom z) =
        (f.f q).hom ((C.iCycles q).hom z) := fun z =>
    congrArg (fun m => m.hom z) (HomologicalComplex.cyclesMap_i f q)
  have closed : ∀ (K : CochainComplex (ModuleCat.{0} R) ℤ) (z : K.cycles q),
      (K.d q r).hom ((K.iCycles q).hom z) = 0 := fun K z =>
    congrArg (fun m => m.hom z) (K.iCycles_d q r)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z, rfl⟩ := pi_surjective C q a
    rw [nat, pi_eq_zero_iff D p q hpq] at ha
    obtain ⟨w, hw⟩ := ha
    rw [nati] at hw
    exact (pi_eq_zero_iff C p q hpq z).2 (hinj _ (closed C z) w hw)
  · intro b
    obtain ⟨z, rfl⟩ := pi_surjective D q b
    obtain ⟨x, hx, w, hw⟩ := hsurj _ (closed D z)
    obtain ⟨z', hz'⟩ := cycle_exists C q r hqr x hx
    refine ⟨(C.homologyπ q).hom z', ?_⟩
    rw [nat, ← sub_eq_zero, ← map_sub, pi_eq_zero_iff D p q hpq]
    refine ⟨-w, ?_⟩
    rw [map_neg, map_sub, nati, hz', ← hw]
    abel

/-! ## Finitely many points -/

section Points
variable {M : Type} [TopologicalSpace M]

theorem res_mapsTo (F : Set M) (p : M) (hp : p ∈ F) :
    Set.MapsTo (ContinuousMap.id M) Fᶜ ({p}ᶜ : Set M) := by
  intro x hx h
  have e : x = p := h
  exact hx (e.symm ▸ hp)

/-- Restriction of a class relative to `M ∖ F` to the local group at a point of `F`. -/
def res (F : Set M) (n : ℕ) (p : M) (hp : p ∈ F) :
    (singularPair R Fᶜ).homology n →ₗ[R] pointH R p n :=
  (HomologicalComplex.homologyMap (pairMap R Fᶜ ({p}ᶜ : Set M) (ContinuousMap.id M)
    (res_mapsTo F p hp)) n).hom

theorem hm_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} (f : C(X, Y)) (g : C(Y, Z)) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g B C) (n : ℕ) (a : (singularPair R A).homology n) :
    (HomologicalComplex.homologyMap (pairMap R B C g hg) n).hom
        ((HomologicalComplex.homologyMap (pairMap R A B f hf) n).hom a) =
      (HomologicalComplex.homologyMap (pairMap R A C (g.comp f) (hg.comp hf)) n).hom a := by
  have e := congrArg (fun m => HomologicalComplex.homologyMap m n) (pairMap_comp R A B C f g hf hg)
  simp only [HomologicalComplex.homologyMap_comp] at e
  exact congrArg (fun m => m.hom a) e

theorem hm_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    {f g : C(X, Y)} (h : ∀ x, f x = g x) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ)
    (a : (singularPair R A).homology n) :
    (HomologicalComplex.homologyMap (pairMap R A B f hf) n).hom a =
      (HomologicalComplex.homologyMap (pairMap R A B g hg) n).hom a := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

theorem hm_zero_of_factor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (hu : ∀ x, f x ∈ B) (n : ℕ)
    (a : (singularPair R A).homology n) :
    (HomologicalComplex.homologyMap (pairMap R A B f hf) n).hom a = 0 := by
  have h1 : Set.MapsTo (ContinuousMap.id X) A Set.univ := fun _ _ => trivial
  have h2 : Set.MapsTo f Set.univ B := fun x _ => hu x
  have e : (HomologicalComplex.homologyMap (pairMap R A B f hf) n).hom a =
      (HomologicalComplex.homologyMap (pairMap R Set.univ B f h2) n).hom
        ((HomologicalComplex.homologyMap (pairMap R A Set.univ (ContinuousMap.id X) h1) n).hom
          a) := by
    rw [hm_comp]
    exact hm_congr (fun _ => rfl) _ _ n a
  have z : ∀ b : (singularPair R (Set.univ : Set X)).homology n, b = 0 := by
    intro b
    have hz : ∀ c : (singularPair R (Set.univ : Set X)).X n, c = 0 := fun c =>
      VA.PartialPurity.pair_zero_of_univ _ (fun y => mem_univ y) n c
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((singularPair R (Set.univ : Set X)).homologyπ n)).1 inferInstance b
    have : z = 0 := (ModuleCat.mono_iff_injective
      ((singularPair R (Set.univ : Set X)).iCycles n)).1 inferInstance (by rw [map_zero]; exact hz _)
    rw [this, map_zero]
  rw [e, z ((HomologicalComplex.homologyMap (pairMap R A Set.univ (ContinuousMap.id X) h1) n).hom
    a), map_zero]

variable [T2Space M]

/-- The restrictions to the points of a finite set are jointly bijective. -/
theorem res_bijective (F : Set M) (hF : F.Finite) (n : ℕ) :
    (∀ w : (singularPair R Fᶜ).homology n, (∀ p (hp : p ∈ F), res F n p hp w = 0) → w = 0) ∧
    (∀ x : ∀ p : M, pointH R p n, ∃ w : (singularPair R Fᶜ).homology n,
      ∀ p (hp : p ∈ F), res F n p hp w = x p) := by
  classical
  obtain ⟨V, hV, hVd⟩ := hF.t2_separation
  obtain ⟨U, hU⟩ : ∃ U : Set M, U = ⋃ p ∈ F, V p := ⟨_, rfl⟩
  have hUo : IsOpen U := hU ▸ isOpen_biUnion fun p _ => (hV p).2
  have hFU : F ⊆ U := fun p hp => hU ▸ mem_biUnion hp (hV p).1
  let ιU : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιU : Set.MapsTo ιU (Subtype.val ⁻¹' Fᶜ : Set U) Fᶜ := fun _ h => h
  have exc : Function.Bijective (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' Fᶜ : Set U) Fᶜ ιU hιU) n).hom :=
    VA.PartialPurity.closedExcision R U F hUo hF.isClosed hFU n hιU
  -- the pieces
  have : Finite F := hF.to_subtype
  have : Fintype F := Fintype.ofFinite _
  let W : F → Set U := fun p => Subtype.val ⁻¹' V p.val
  have hWo : ∀ p, IsOpen (W p) := fun p => (hV p.val).2.preimage continuous_subtype_val
  have hWd : ∀ p q : F, ∀ w : U, w ∈ W p → w ∈ W q → p = q := by
    intro p q w hp hq
    by_contra h
    exact Set.disjoint_left.1 (hVd p.property q.property (fun e => h (Subtype.ext e))) hp hq
  have hWc : ∀ w : U, ∃ p : F, w ∈ W p := by
    intro w
    have : (w : M) ∈ ⋃ p ∈ F, V p := hU ▸ w.property
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 this
    exact ⟨⟨p, hp⟩, h⟩
  let pt : F → U := fun p => ⟨p.val, hFU p.property⟩
  have hpt : ∀ p, pt p ∈ W p := fun p => (hV p.val).1
  have himg : pt '' ((Finset.univ : Finset F) : Set F) = (Subtype.val ⁻¹' F : Set U) := by
    ext w
    constructor
    · rintro ⟨p, _, rfl⟩
      exact p.property
    · intro hw
      exact ⟨⟨w.val, hw⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  have hcompl : (Subtype.val ⁻¹' Fᶜ : Set U) = (pt '' ((Finset.univ : Finset F) : Set F))ᶜ := by
    rw [himg, preimage_compl]
  -- restriction on `U`
  have hres : ∀ (p : F), Set.MapsTo (ContinuousMap.id U) (Subtype.val ⁻¹' Fᶜ : Set U)
      ({pt p}ᶜ : Set U) := fun p w hw e => hw (by
    have e' : w = pt p := e
    show w.val ∈ F
    rw [e']
    exact p.property)
  have hinc : ∀ p : F, Set.MapsTo ιU ({pt p}ᶜ : Set U) ({p.val}ᶜ : Set M) :=
    fun p w hw e => hw (Subtype.ext e)
  have excp : ∀ p : F, Function.Bijective
      (HomologicalComplex.homologyMap (pairMap R _ _ ιU (hinc p)) n).hom := fun p =>
    ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R M U hUo p.val (hFU p.property) n
  have square : ∀ (p : F) (a : (singularPair R (Subtype.val ⁻¹' Fᶜ : Set U)).homology n),
      res F n p.val p.property ((HomologicalComplex.homologyMap
          (pairMap R _ _ ιU hιU) n).hom a) =
        (HomologicalComplex.homologyMap (pairMap R _ _ ιU (hinc p)) n).hom
          ((HomologicalComplex.homologyMap (pairMap R _ _ _ (hres p)) n).hom a) := by
    intro p a
    unfold res
    rw [hm_comp, hm_comp]
    exact hm_congr (fun _ => rfl) _ _ n a
  have hWp : ∀ p : F, Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(W p, U))
      ({⟨pt p, hpt p⟩}ᶜ : Set (W p)) ({pt p}ᶜ : Set U) :=
    fun p w hw e => hw (Subtype.ext e)
  have excW : ∀ p : F, Function.Bijective
      (HomologicalComplex.homologyMap (pairMap R _ _ _ (hWp p)) n).hom := fun p =>
    ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R U (W p) (hWo p) (pt p) (hpt p) n
  refine ⟨fun w hw => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := exc.2 w
    have ha : ∀ p : F, (HomologicalComplex.homologyMap (pairMap R _ _ _ (hres p)) n).hom a = 0 := by
      intro p
      apply (excp p).1
      rw [map_zero, ← square]
      exact hw p.val p.property
    have h0 : ∀ b : (singularPair R (pt '' ((Finset.univ : Finset F) : Set F))ᶜ).homology n,
        (∀ (p : F) (h : Set.MapsTo (ContinuousMap.id U)
          (pt '' ((Finset.univ : Finset F) : Set F))ᶜ ({pt p}ᶜ : Set U)),
          (HomologicalComplex.homologyMap (pairMap R _ _ _ h) n).hom b = 0) → b = 0 := by
      intro b hb
      have hZ : ∀ p ∈ (Finset.univ : Finset F), Set.MapsTo (ContinuousMap.id U)
          (pt '' ((Finset.univ : Finset F) : Set F))ᶜ ({pt p}ᶜ : Set U) := by
        intro p _
        rw [← hcompl]
        exact hres p
      obtain ⟨wp, h1, h2⟩ := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.sum_pieces
        R W hWo hWd hWc pt hpt Finset.univ n b hZ
      have hwp : ∀ p, wp p = 0 := by
        intro p
        apply (excW p).1
        rw [map_zero]
        exact (h1 p (Finset.mem_univ _)).trans (hb p (hZ p (Finset.mem_univ _)))
      rw [h2]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hwp p.val, map_zero]
    have key : ∀ (T : Set U), T = (pt '' ((Finset.univ : Finset F) : Set F))ᶜ →
        ∀ (hr : ∀ p : F, Set.MapsTo (ContinuousMap.id U) T ({pt p}ᶜ : Set U))
          (b : (singularPair R T).homology n),
          (∀ p : F, (HomologicalComplex.homologyMap (pairMap R _ _ _ (hr p)) n).hom b = 0) →
            b = 0 := by
      intro T hT
      subst hT
      intro hr b hb
      exact h0 b fun p _ => hb p
    rw [key _ hcompl hres a ha, map_zero]
  · have hx : ∀ p : F, ∃ y : pointH R (⟨pt p, hpt p⟩ : W p) n,
        (HomologicalComplex.homologyMap (pairMap R _ _ ιU (hinc p)) n).hom
          ((HomologicalComplex.homologyMap (pairMap R _ _ _ (hWp p)) n).hom y) = x p.val := by
      intro p
      obtain ⟨b, hb⟩ := (excp p).2 (x p.val)
      obtain ⟨y, hy⟩ := (excW p).2 b
      exact ⟨y, by rw [hy, hb]⟩
    choose y hy using hx
    have hin : ∀ p : F, Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(W p, U))
        ({⟨pt p, hpt p⟩}ᶜ : Set (W p)) (Subtype.val ⁻¹' Fᶜ : Set U) := by
      intro p w hw hF'
      apply hw
      have hq : w.val.val ∈ V (w.val.val) := (hV _).1
      have : (⟨w.val.val, hF'⟩ : F) = p :=
        hWd _ _ w.val hq w.property
      have e : w.val.val = p.val := congrArg Subtype.val this
      exact Subtype.ext (Subtype.ext e)
    let a : (singularPair R (Subtype.val ⁻¹' Fᶜ : Set U)).homology n :=
      ∑ p : F, (HomologicalComplex.homologyMap (pairMap R _ _ _ (hin p)) n).hom (y p)
    refine ⟨(HomologicalComplex.homologyMap (pairMap R _ _ ιU hιU) n).hom a, fun q hq => ?_⟩
    rw [square ⟨q, hq⟩ a]
    have e : (HomologicalComplex.homologyMap (pairMap R _ _ _ (hres ⟨q, hq⟩)) n).hom a =
        (HomologicalComplex.homologyMap (pairMap R _ _ _ (hWp ⟨q, hq⟩)) n).hom (y ⟨q, hq⟩) := by
      simp only [a, map_sum]
      rw [Finset.sum_eq_single (⟨q, hq⟩ : F)]
      · rw [hm_comp]
        exact hm_congr (fun _ => rfl) _ _ n _
      · intro p _ hp
        rw [hm_comp]
        refine hm_zero_of_factor _ _ (fun w => ?_) n _
        intro e'
        have e'' : w.val = pt ⟨q, hq⟩ := e'
        exact hp (hWd p ⟨q, hq⟩ w.val w.property (by rw [e'']; exact hpt ⟨q, hq⟩))
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [e]
    exact hy ⟨q, hq⟩

end Points

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.AdjoinAux
end
