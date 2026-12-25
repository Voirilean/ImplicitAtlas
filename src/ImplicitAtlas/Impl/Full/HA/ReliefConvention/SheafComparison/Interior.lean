import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison.Cone

/-!
# Orientation sections of the interior from cone classes

A class of `H⁰F•(L)` restricts, at compacta of the interior, to relative homology classes of
the interior, hence gives a section of `o_M` over every open `W ⊆ L`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

variable (R : Type) [CommRing R]

/-! ## Generators -/

def IsGen {V : Type} [AddCommGroup V] [Module R V] (v : V) : Prop :=
  Function.Bijective (fun r : R => r • v)

theorem isGen_map {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (hf : Function.Bijective f) (v : V) : IsGen R (f v) ↔ IsGen R v :=
  free_iff f hf v

theorem isGen_smul_iff {V : Type} [AddCommGroup V] [Module R V] {e : V} (he : IsGen R e)
    (r : R) : IsGen R (r • e) ↔ IsUnit r := by
  unfold IsGen
  have h : (fun s : R => s • r • e) = (fun s : R => s • e) ∘ (fun s : R => s * r) := by
    funext s
    rw [Function.comp_apply, smul_smul]
  rw [h, Function.Bijective.of_comp_iff' he]
  constructor
  · intro hb
    obtain ⟨s, hs⟩ := hb.surjective 1
    exact isUnit_of_mul_eq_one r s ((mul_comm r s).trans hs)
  · intro hu
    obtain ⟨u, rfl⟩ := hu
    exact (Units.mulRight u).bijective

/-! ## Excision to the interior -/

variable (p : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (p+1)) M] (N : Set M)

set_option quotPrecheck false

local notation "II" => ↥(interiorPoints (p+1) M)
local notation "jI" => interiorInclusion (p+1) M

/-- The image of a compactum of the interior. -/
def jK (C : KSet II) : KSet M := ⟨jI '' C.1, C.2.image (ContinuousMap.continuous jI)⟩

theorem jI_inj : Function.Injective jI := Subtype.val_injective

theorem valN_jI (hN : N ⊆ boundaryPoints (p+1) M) (C : Set II) :
    (Subtype.val : ↥N → M) ⁻¹' (jI '' C) = ∅ := by
  refine eq_empty_of_forall_not_mem fun y hy => ?_
  obtain ⟨c, _, hc⟩ := hy
  have h : y.1 ∈ interiorPoints (p+1) M := hc ▸ c.2
  exact hN y.2 h

theorem jI_maps (C : Set II) : MapsTo jI Cᶜ (jI '' C)ᶜ := by
  intro x hx ⟨c, hc, h⟩
  exact hx (jI_inj p h ▸ hc)

def exc (C : KSet II) : (singularPair R C.1ᶜ).homology (p+1) →ₗ[R]
    (singularPair R (jK p C).1ᶜ).homology (p+1) :=
  pm C.1ᶜ (jI '' C.1)ᶜ jI (jI_maps p C.1) (p+1)

theorem exc_bij (C : KSet II) : Function.Bijective (exc R p C) :=
  emb_bij (R := R) jI (interiorInclusion_isOpenEmbedding (p+1) M) (jI '' C.1)
    (jK p C).2.isClosed (image_subset_range _ _) C.1ᶜ
    (by rw [preimage_compl, preimage_image_eq _ (jI_inj p)]) (jI_maps p C.1) (p+1)

theorem rs_exc (C C' : KSet II) (h : C'.1 ⊆ C.1) (x : (singularPair R C.1ᶜ).homology (p+1)) :
    rs (jK p C).1ᶜ (jK p C').1ᶜ (compl_subset_compl.mpr (image_subset _ h)) (p+1)
        (exc R p C x) =
      exc R p C' (rs C.1ᶜ C'.1ᶜ (compl_subset_compl.mpr h) (p+1) x) := by
  unfold exc rs
  erw [pm_comp, pm_comp]
  exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _

def EE (C : KSet II) : (singularPair R C.1ᶜ).homology (p+1) →ₗ[R] H0 R p N (jK p C).1 :=
  (io R p N (jK p C).1).comp (exc R p C)

theorem EE_bij (hN : N ⊆ boundaryPoints (p+1) M) (C : KSet II) :
    Function.Bijective (EE R p N C) :=
  (io_bij R p N _ (valN_jI p N hN C.1)).comp (exc_bij R p C)

theorem EE_res (C C' : KSet II) (h : C'.1 ⊆ C.1) (x : (singularPair R C.1ᶜ).homology (p+1)) :
    resS R p N (jK p C).1 (jK p C').1 (image_subset _ h) (EE R p N C x) =
      EE R p N C' (rs C.1ᶜ C'.1ᶜ (compl_subset_compl.mpr h) (p+1) x) := by
  unfold EE
  rw [LinearMap.comp_apply, LinearMap.comp_apply, resS_io, rs_exc R p C C' h]

/-! ## Sections of `o_M` -/

/-- The trace of an open of `M` on the interior. -/
def pre (W : Opens M) : Opens II := ⟨jI ⁻¹' W.1, W.2.preimage (ContinuousMap.continuous jI)⟩

theorem jK_sub {L : Set M} {W : Opens M} (h : W.1 ⊆ L) (C : KSet II) (hC : C.1 ⊆ (pre p W).1) :
    (jK p C).1 ⊆ L := by
  rintro _ ⟨c, hc, rfl⟩
  exact h (hC hc)

variable (hN : N ⊆ boundaryPoints (p+1) M)

def legσ (L : Set M) (W : Opens M) (h : W.1 ⊆ L) (C : KSet II) (hC : C.1 ⊆ (pre p W).1) :
    H0 R p N L →ₗ[R] (singularPair R C.1ᶜ).homology (p+1) :=
  (LinearEquiv.ofBijective (EE R p N C) (EE_bij R p N hN C)).symm.toLinearMap.comp
    (resS R p N L (jK p C).1 (jK_sub p h C hC))

theorem EE_legσ (L : Set M) (W : Opens M) (h : W.1 ⊆ L) (C : KSet II) (hC : C.1 ⊆ (pre p W).1)
    (c : H0 R p N L) : EE R p N C (legσ R p N hN L W h C hC c) =
      resS R p N L (jK p C).1 (jK_sub p h C hC) c :=
  (LinearEquiv.ofBijective (EE R p N C) (EE_bij R p N hN C)).apply_symm_apply _

theorem legσ_res (L : Set M) (W : Opens M) (h : W.1 ⊆ L) (C C' : KSet II)
    (hC : C.1 ⊆ (pre p W).1) (i : C'.1 ⊆ C.1) (c : H0 R p N L) :
    rs C.1ᶜ C'.1ᶜ (compl_subset_compl.mpr i) (p+1) (legσ R p N hN L W h C hC c) =
      legσ R p N hN L W h C' (i.trans hC) c := by
  apply (EE_bij R p N hN C').1
  rw [← EE_res R p N C C' i, EE_legσ, EE_legσ, resS_resS]

def σcone (L : Set M) (W : Opens M) (h : W.1 ⊆ L) :
    Cone (compactInsideDiagram (orientationK R (p+1) II) (pre p W)) where
  pt := ModuleCat.of R (H0 R p N L)
  π :=
    { app := fun C => ModuleCat.ofHom (legσ R p N hN L W h C.unop.1 C.unop.2)
      naturality := by
        intro C C' i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        exact (legσ_res R p N hN L W h C.unop.1 C'.unop.1 C.unop.2 (leOfHom i.unop) c).symm }

/-- The section of `o_M` over `W` defined by a class on `L ⊇ W`. -/
def sig (L : Set M) (W : Opens M) (h : W.1 ⊆ L) :
    H0 R p N L →ₗ[R] (orientationM R (p+1) M).obj W :=
  (limit.lift _ (σcone R p N hN L W h)).hom

theorem sig_π (L : Set M) (W : Opens M) (h : W.1 ⊆ L) (C : KSet II) (hC : C.1 ⊆ (pre p W).1)
    (c : H0 R p N L) :
    insideπ (orientationK R (p+1) II) (pre p W) C hC (sig R p N hN L W h c) =
      legσ R p N hN L W h C hC c :=
  ConcreteCategory.congr_hom (limit.lift_π (σcone R p N hN L W h) (op ⟨C, hC⟩)) c

theorem inside_elem_ext {X : Type} [TopologicalSpace X] (G : CompactModule R X) (U : Opens X)
    (x y : insideSections G U)
    (h : ∀ (K : KSet X) (hK : K.1 ⊆ U.1), insideπ G U K hK x = insideπ G U K hK y) : x = y :=
  Concrete.limit_ext (compactInsideDiagram G U) x y (fun j => h j.unop.1 j.unop.2)

theorem sig_res (L : Set M) (W W' : Opens M) (h : W.1 ⊆ L) (i : W' ≤ W) (c : H0 R p N L) :
    (orientationM R (p+1) M).res W W' i (sig R p N hN L W h c) =
      sig R p N hN L W' ((show W'.1 ⊆ W.1 from i).trans h) c := by
  have i' : pre p W' ≤ pre p W := fun x hx => i hx
  show insideRes (orientationK R (p+1) II) i' (sig R p N hN L W h c) = _
  refine inside_elem_ext R (orientationK R (p+1) II) (pre p W') _ _ fun C hC => ?_
  have e := ConcreteCategory.congr_hom (insideRes_π (orientationK R (p+1) II) i' C hC)
    (sig R p N hN L W h c)
  refine e.trans ?_
  refine Eq.trans ?_ (sig_π R p N hN L W' _ C hC c).symm
  exact sig_π R p N hN L W h C (fun x hx => i' (hC hx)) c

theorem sig_resS (L L' : Set M) (W : Opens M) (h' : W.1 ⊆ L') (i : L' ⊆ L) (c : H0 R p N L) :
    sig R p N hN L' W h' (resS R p N L L' i c) = sig R p N hN L W (h'.trans i) c := by
  refine inside_elem_ext R (orientationK R (p+1) II) (pre p W) _ _ fun C hC => ?_
  refine (sig_π R p N hN L' W h' C hC _).trans (Eq.trans ?_ (sig_π R p N hN L W _ C hC c).symm)
  apply (EE_bij R p N hN C).1
  rw [EE_legσ, EE_legσ, resS_resS]

theorem EE_evP (L : Set M) (W : Opens M) (h : W.1 ⊆ L) (q : II) (hq : q ∈ pre p W)
    (c : H0 R p N L) :
    EE R p N ⟨{q}, isCompact_singleton⟩ (evP R (p+1) (pre p W) q hq (sig R p N hN L W h c)) =
      resS R p N L (jK p ⟨{q}, isCompact_singleton⟩).1
        (jK_sub p h _ (singleton_subset_iff.mpr hq)) c := by
  have e : evP R (p+1) (pre p W) q hq (sig R p N hN L W h c) =
      legσ R p N hN L W h ⟨{q}, isCompact_singleton⟩ (singleton_subset_iff.mpr hq) c :=
    sig_π R p N hN L W h _ _ c
  rw [e, EE_legσ]

theorem jK_point (q : II) : (jK p ⟨{q}, isCompact_singleton⟩).1 = {jI q} :=
  image_singleton

theorem isGen_evP_iff (L : Set M) (W : Opens M) (h : W.1 ⊆ L) (q : II) (hq : q ∈ pre p W)
    (c : H0 R p N L) (x : M) (hx : jI q = x) (hxL : {x} ⊆ L) :
    IsGen R (evP R (p+1) (pre p W) q hq (sig R p N hN L W h c)) ↔
      IsGen R (resS R p N L {x} hxL c) := by
  have e1 : (jK p ⟨{q}, isCompact_singleton⟩).1 = {x} := (jK_point p q).trans (by rw [hx])
  have i1 : ({x} : Set M) ⊆ (jK p ⟨{q}, isCompact_singleton⟩).1 := by rw [e1]
  have i2 : (jK p ⟨{q}, isCompact_singleton⟩).1 ⊆ {x} := by rw [e1]
  have h1 := isGen_map R (EE R p N ⟨{q}, isCompact_singleton⟩) (EE_bij R p N hN _)
    (evP R (p+1) (pre p W) q hq (sig R p N hN L W h c))
  rw [EE_evP R p N hN L W h q hq c] at h1
  have h2 := isGen_map R (resS R p N _ {x} i1) (resS_bij R p N _ _ i1 i2)
    (resS R p N L (jK p ⟨{q}, isCompact_singleton⟩).1
      (jK_sub p h _ (singleton_subset_iff.mpr hq)) c)
  rw [resS_resS] at h2
  exact h1.symm.trans h2.symm

/-! ## Local constancy -/

variable [LocallyCompactSpace M]

instance : LocallyCompactSpace ↥(interiorPoints (p+1) M) :=
  (isOpen_interiorPoints (p+1) M).locallyCompactSpace

theorem interior_point_line (q : II) :
    Nonempty ((singularPair R ({q}ᶜ : Set II)).homology (p+1) ≃ₗ[R] R) :=
  point_line (R := R) (interior_charts (p+1) M) q

theorem locally_coeff (U : Opens II) (τ : (orientationOpen R (p+1) II).obj U) (y : II)
    (hy : y ∈ U) : ∃ W : Opens II, W ≤ U ∧ y ∈ W ∧ ∃ (a : R)
      (e : ∀ z ∈ W, (singularPair R ({z}ᶜ : Set II)).homology (p+1)),
      ∀ (z : II) (hz : z ∈ W) (hzU : z ∈ U), IsGen R (e z hz) ∧
        evP R (p+1) U z hzU τ = a • e z hz := by
  have hX := interior_charts (p+1) M
  obtain ⟨W, hWU, hyW, hW⟩ := exists_good (R := R) hX y U hy
  obtain ⟨φ, hφ⟩ := exists_frame (R := R) hX W hW y hyW
  obtain ⟨W', hW'W, hyW', r, hr⟩ := frame_coeff (R := R) hX W φ hφ W le_rfl
    ((orientationOpen R (p+1) II).res U W hWU τ) y hyW
  refine ⟨W', hW'W.trans hWU, hyW', r, fun z hz => evP R (p+1) W z (hW'W hz) φ,
    fun z hz hzU => ⟨hφ z (hW'W hz), ?_⟩⟩
  rw [← hr z hz]
  exact (evP_res hWU z (hW'W hz) τ).symm

theorem clopen_prop (U : Opens II) (hU : IsPreconnected U.1) (P : ∀ z : II, z ∈ U → Prop)
    (hP : ∀ y (_ : y ∈ U), ∃ W : Opens II, W ≤ U ∧ y ∈ W ∧ ∀ z (_ : z ∈ W) (hz : z ∈ U)
      (z' : II) (_ : z' ∈ W) (hz' : z' ∈ U), P z hz ↔ P z' hz')
    (q0 : II) (hq0 : q0 ∈ U) (h0 : P q0 hq0) (q : II) (hq : q ∈ U) : P q hq := by
  haveI : PreconnectedSpace ↥U.1 := isPreconnected_iff_preconnectedSpace.mp hU
  let f : ↥U.1 → Prop := fun z => P z.1 z.2
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨W, hWU, hxW, h⟩ := hP x.1 x.2
    refine ⟨(Subtype.val : ↥U.1 → II) ⁻¹' W.1, W.2.preimage continuous_subtype_val, hxW,
      fun z hz => propext (h z.1 hz z.2 x.1 hxW x.2)⟩
  have e : f ⟨q, hq⟩ = f ⟨q0, hq0⟩ := hf.apply_eq_of_preconnectedSpace _ _
  exact cast e.symm h0

theorem gen_everywhere (U : Opens II) (hU : IsPreconnected U.1)
    (τ : (orientationOpen R (p+1) II).obj U) (q0 : II) (hq0 : q0 ∈ U)
    (h0 : IsGen R (evP R (p+1) U q0 hq0 τ)) (q : II) (hq : q ∈ U) :
    IsGen R (evP R (p+1) U q hq τ) := by
  refine clopen_prop p U hU (fun z hz => IsGen R (evP R (p+1) U z hz τ)) (fun y hy => ?_)
    q0 hq0 h0 q hq
  obtain ⟨W, hWU, hyW, a, e, h⟩ := locally_coeff R p U τ y hy
  refine ⟨W, hWU, hyW, fun z hz hzU z' hz' hzU' => ?_⟩
  dsimp only
  rw [(h z hz hzU).2, (h z' hz' hzU').2, isGen_smul_iff R (h z hz hzU).1,
    isGen_smul_iff R (h z' hz' hzU').1]

theorem eq_smul_of_gen (U : Opens II) (hU : IsPreconnected U.1)
    (τ τ0 : (orientationOpen R (p+1) II).obj U)
    (h0 : ∀ (q : II) (hq : q ∈ U), IsGen R (evP R (p+1) U q hq τ0))
    (q0 : II) (hq0 : q0 ∈ U) : ∃ r : R, τ = r • τ0 := by
  obtain ⟨r, hr⟩ := (h0 q0 hq0).surjective (evP R (p+1) U q0 hq0 τ)
  refine ⟨r, sub_eq_zero.mp ?_⟩
  refine section_zero (R := R) (interior_charts (p+1) M) U _ fun q hq => ?_
  refine clopen_prop p U hU (fun z hz => evP R (p+1) U z hz (τ - r • τ0) = 0) (fun y hy => ?_)
    q0 hq0 ?_ q hq
  · obtain ⟨W, hWU, hyW, a, e, h⟩ := locally_coeff R p U (τ - r • τ0) y hy
    refine ⟨W, hWU, hyW, fun z hz hzU z' hz' hzU' => ?_⟩
    have key : ∀ (w : II) (hw : w ∈ W) (hwU : w ∈ U),
        evP R (p+1) U w hwU (τ - r • τ0) = 0 ↔ a = 0 := by
      intro w hw hwU
      rw [(h w hw hwU).2]
      constructor
      · intro hz0
        exact (h w hw hwU).1.injective (hz0.trans (zero_smul R _).symm)
      · intro ha
        rw [ha, zero_smul]
    dsimp only
    rw [key z hz hzU, key z' hz' hzU']
  · dsimp only
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hr.symm

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

end
