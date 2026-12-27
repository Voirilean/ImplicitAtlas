import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Theta
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Basic
import ImplicitAtlas.Impl.Full.HA.GermFamily.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Sections
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange

/-!
The global change of coefficients `Γ(𝔬 ⊗ R) ≃ Γ(X; O')`, computed pointwise by `θ_x`.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_unique rel_d rel_push)
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
  (pullbackOrientation pullbackFiber pullbackFiber_germ isSection_pullback_iff)
open ImplicitAtlas.Full.VA (orientationSections vanishingOpen vanishingIncl valueAt)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId (vanishingRetract)

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Homology classes through cycles -/

section Classes

variable {R : Type} [CommRing R]

theorem isClassOf_iff (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (b : P.X k)
    (v : P.homology k) :
    GA.IsClassOf P k b v ↔ ∃ z : P.cycles k, P.iCycles k z = b ∧ P.homologyπ k z = v := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(P.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b))
      ((ComplexShape.down ℕ).next k) rfl (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp [h])).hom 1, ?_, rfl⟩
    have := ConcreteCategory.congr_hom (P.liftCycles_i
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b))
      ((ComplexShape.down ℕ).next k) rfl (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp [h])) (1 : R)
    refine this.trans ?_
    exact one_smul R b
  · rintro ⟨z, hz, hv⟩
    have h : P.d k ((ComplexShape.down ℕ).next k) b = 0 := by
      rw [← hz]
      exact ConcreteCategory.congr_hom (P.iCycles_d k _) z
    refine ⟨h, ?_⟩
    unfold GA.chainClass
    rw [← hv]
    congr 1
    apply (ModuleCat.mono_iff_injective (P.iCycles k)).mp inferInstance
    have := ConcreteCategory.congr_hom (P.liftCycles_i
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b))
      ((ComplexShape.down ℕ).next k) rfl (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp [h])) (1 : R)
    refine hz.trans (Eq.symm ?_)
    refine this.trans ?_
    exact one_smul R b

theorem isClassOf_smul {P : ChainComplex (ModuleCat.{0} R) ℕ} {k : ℕ} {b : P.X k}
    {v : P.homology k} (h : GA.IsClassOf P k b v) (r : R) : GA.IsClassOf P k (r • b) (r • v) := by
  obtain ⟨z, hz, hv⟩ := (isClassOf_iff P k b v).mp h
  exact (isClassOf_iff P k _ _).mpr ⟨r • z, by rw [map_smul, hz], by rw [map_smul, hv]⟩

variable (R)

theorem isClassOf_bc {Y : Type} [TopologicalSpace Y] (B : Set Y) (n : ℕ)
    (b : (HA.singularPair ℤ B).X n) (v : (HA.singularPair ℤ B).homology n)
    (vR : (HA.singularPair R B).homology n) (h : GA.IsClassOf (HA.singularPair ℤ B) n b v)
    (hc : Chg ℤ R B n v vR) :
    GA.IsClassOf (HA.singularPair R B) n (VA.relCoeff ℤ R B n b) vR := by
  obtain ⟨z, hz, hv⟩ := (isClassOf_iff _ n b v).mp h
  have hd : (HA.singularPair R B).d n ((ComplexShape.down ℕ).next n)
      (VA.relCoeff ℤ R B n b) = 0 := by
    have hb : (HA.singularPair ℤ B).d n ((ComplexShape.down ℕ).next n) b = 0 := by
      rw [← hz]
      exact ConcreteCategory.congr_hom ((HA.singularPair ℤ B).iCycles_d n _) z
    rw [rel_d, hb, map_zero]
  obtain ⟨y, hy⟩ : ∃ y : (HA.singularPair R B).cycles n,
      (HA.singularPair R B).iCycles n y = VA.relCoeff ℤ R B n b := by
    have hcl : GA.IsClassOf (HA.singularPair R B) n (VA.relCoeff ℤ R B n b)
        (GA.chainClass _ n _ hd) := ⟨hd, rfl⟩
    obtain ⟨y, hy, -⟩ := (isClassOf_iff _ n _ _).mp hcl
    exact ⟨y, hy⟩
  have hcy : Chg ℤ R B n v ((HA.singularPair R B).homologyπ n y) :=
    ⟨z, y, hv, rfl, by rw [hy, hz]⟩
  exact (isClassOf_iff _ n _ _).mpr ⟨y, hy, chg_unique ℤ R B n v _ _ hcy hc⟩

end Classes

/-! ### Change of coefficients of regular sections -/

section Regular

variable {κ : Type} [DecidableEq κ] {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {d : ℤ} (A : GA.Atlas Z κ d) (I : Finset κ) (R : Type) [CommRing R]

/-- A relative cycle over `R` obtained from an integral one. -/
def cycleBC {K : KSet (A.Regular I)} (c : GA.ReliefCycle A I ℤ K) (r : R) :
    GA.ReliefCycle A I R K where
  bdChain := r • VA.relCoeff ℤ R (GA.reliefBdSet A I K)ᶜ (GA.regDim A I - 1) c.bdChain
  chain := r • VA.relCoeff ℤ R K.1ᶜ (GA.regDim A I) c.chain
  bd_closed := by
    rw [map_smul, rel_d, c.bd_closed, map_zero, smul_zero]
  boundary_eq := by
    rw [map_smul, rel_d, c.boundary_eq, map_neg, rel_push, map_smul, smul_neg]

theorem represents_bc {K : KSet (A.Regular I)} (c : GA.ReliefCycle A I ℤ K) (r : R)
    (z : A.Regular I) (hz : z ∈ K.1) (v : GA.chartLine A I z ℤ) (vR : GA.chartLine A I z R)
    (hv : ChgL ℤ R A I z v vR) (h : c.Represents z hz v) :
    (cycleBC A I R c r).Represents z hz (r • vR) := by
  unfold GA.ReliefCycle.Represents at h ⊢
  split_ifs at h ⊢ with hb
  · have h1 := isClassOf_smul (isClassOf_bc R _ _ _ _ _ h (hv.1 hb)) r
    have e1 : (cycleBC A I R c r).pointBdChain z hb hz =
        r • VA.relCoeff ℤ R _ (GA.regDim A I - 1) (c.pointBdChain z hb hz) := by
      unfold GA.ReliefCycle.pointBdChain cycleBC
      rw [map_smul]
      congr 1
      exact (rel_push ℤ R _ _ _ _ _ _).symm
    rw [e1, map_smul]
    exact h1
  · have h1 := isClassOf_smul (isClassOf_bc R _ _ _ _ _ h (hv.2 hb)) r
    have e1 : (cycleBC A I R c r).pointChain z hz =
        r • VA.relCoeff ℤ R _ (GA.regDim A I) (c.pointChain z hz) := by
      unfold GA.ReliefCycle.pointChain cycleBC
      rw [map_smul]
      congr 1
      exact (rel_push ℤ R _ _ _ _ _ _).symm
    rw [e1, map_smul]
    exact h1

theorem regular_bc (S : Set (GA.RegularZero A I))
    (t : ∀ z : S, HomL ℤ A I z.1.chart)
    (h : GA.IsRegularSection A I ℤ S t) :
    GA.IsRegularSection A I R S (fun z => bc ℤ R A I z.1.chart (t z)) := by
  intro z₀
  obtain ⟨K, hK, h'⟩ := h z₀
  refine ⟨K, hK, fun w => ?_⟩
  obtain ⟨u, uR, huu, -, huR⟩ := obs_gen ℤ R A.lab I
  obtain ⟨r, rfl⟩ := huR.surjective w
  obtain ⟨c, hc⟩ := h' u
  refine ⟨cycleBC A I R c r, fun z hz => ?_⟩
  have h2 := bc_spec ℤ R A I z.1.chart (t z) u uR huu
  change (cycleBC A I R c r).Represents z.1.chart hz (bc ℤ R A I z.1.chart (t z) (r • uR))
  rw [map_smul]
  exact represents_bc A I R c r z.1.chart hz _ _ h2 (hc z hz)

end Regular

/-! ### The global isomorphism -/

section Global

variable {κ : Type} [DecidableEq κ] {Z Z₀ : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [TopologicalSpace Z₀]
  {d : ℤ} (A : GA.Atlas Z κ d) (R : Type) [CommRing R]
  (g : Z ≃ₜ Z₀) (O : GA.OrientationSystem Z₀ ℤ)
  (e : GA.OrientationIdentification A ℤ (pullbackOrientation g O))
  (O' : GA.OrientationSystem Z R) (e' : GA.OrientationIdentification A R O')
  (he : GA.CompatibleIdentification A ℤ (pullbackOrientation g O) e)
  (he' : GA.CompatibleIdentification A R O' e')

/-- Extension of scalars of an additive equivalence of abelian groups. -/
def tcongr {F G : Type} [AddCommGroup F] [AddCommGroup G] {mF : Module ℤ F} {mG : Module ℤ G}
    (ψ : F ≃+ G) : R ⊗[ℤ] F ≃ₗ[R] R ⊗[ℤ] G :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
    { ψ with
      map_smul' := fun n x =>
        (congrArg ψ (int_smul_eq_zsmul mF n x)).trans
          ((map_zsmul ψ n x).trans (int_smul_eq_zsmul mG n (ψ x)).symm) }

theorem tcongr_tmul {F G : Type} [AddCommGroup F] [AddCommGroup G] {mF : Module ℤ F}
    {mG : Module ℤ G} (ψ : F ≃+ G) (r : R) (x : F) :
    tcongr (mF := mF) (mG := mG) R ψ (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] ψ x := rfl

/-- The stalk of the pulled back system. -/
def psi (x : Z) : (pullbackOrientation g O).fiber x ≃+ O.fiber (g x) :=
  { Equiv.ofBijective (fun v => pullbackFiber g O x v)
      ⟨EquivLike.injective (pullbackFiber g O x), EquivLike.surjective (pullbackFiber g O x)⟩ with
    map_add' := fun a b => map_add (pullbackFiber g O x) a b }

/-- The base change at `x`, on the stalk of the original system. -/
def thetaO (x : Z) : R ⊗[ℤ] O.fiber (g x) ≃ₗ[R] O'.fiber x :=
  (tcongr R (psi g O x)).symm.trans (thetaX A R (pullbackOrientation g O) e O' e' x)

theorem thetaO_tcongr (x : Z) (t : R ⊗[ℤ] (pullbackOrientation g O).fiber x) :
    thetaO A R g O e O' e' x (tcongr R (psi g O x) t) =
      thetaX A R (pullbackOrientation g O) e O' e' x t := by
  change thetaX A R (pullbackOrientation g O) e O' e' x
    ((tcongr R (psi g O x)).symm (tcongr R (psi g O x) t)) = _
  rw [LinearEquiv.symm_apply_apply]

include he he' in
/-- `θ` maps local sections to local sections. -/
theorem theta_local (V : Opens Z) (s : ∀ y : (V : Set Z), (pullbackOrientation g O).fiber y.1)
    (hs : GA.IsSection (pullbackOrientation g O) (V : Set Z) s) (x₀ : Z) (hx₀ : x₀ ∈ V) :
    ∃ W : Opens Z, x₀ ∈ W ∧ W ≤ V ∧ ∃ b : O'.openModule.obj W,
      ∀ (y : Z) (hyW : y ∈ W) (hyV : y ∈ V),
        thetaX A R (pullbackOrientation g O) e O' e' y ((1 : R) ⊗ₜ[ℤ] s ⟨y, hyV⟩) =
          HA.openGerm O'.openModule W y hyW b := by
  obtain ⟨I, y₀, hy₀, p₀⟩ := A.covering x₀
  let z₀ : GA.RegularZero A I := ⟨x₀, ⟨y₀, hy₀⟩, p₀⟩
  let S : Set (GA.RegularZero A I) := GA.RegularZero.pr₁ A I ⁻¹' (V : Set Z)
  have hS : IsOpen S := V.isOpen.preimage (GA.RegularZero.pr₁ A I).continuous
  have hz₀ : z₀ ∈ S := hx₀
  have hcont : Continuous (fun z : S => z.1.base) :=
    (GA.RegularZero.pr₁ A I).continuous.comp continuous_subtype_val
  have hpb : GA.IsPulledBackSection (pullbackOrientation g O) (fun z : S => z.1.base)
      (fun z => s ⟨z.1.base, z.2⟩) := by
    intro z
    obtain ⟨U, hU, a, ha⟩ := hs ⟨z.1.base, z.2⟩
    exact ⟨Opens.comap ⟨fun z : S => z.1.base, hcont⟩ U, hU, U, fun t => t.2, a,
      fun t => ha ⟨t.1.1.base, t.1.2⟩ t.2⟩
  have hreg := (he.1 I S hS).1 _ hpb
  have hreg' := regular_bc A I R S _ hreg
  have hpb' := (he'.1 I S hS).2 _ hreg'
  obtain ⟨W, hW, V₂, hV₂, b, hb⟩ := hpb' ⟨z₀, hz₀⟩
  have hopen : IsOpenMap (fun z : S => z.1.base) :=
    (GA.RegularZero.pr₁_isOpenMap A I).comp hS.isOpenMap_subtype_val
  let W' : Opens Z := ⟨(fun z : S => z.1.base) '' (W : Set S), hopen _ W.isOpen⟩ ⊓ (V₂ ⊓ V)
  have hW' : x₀ ∈ W' := ⟨⟨⟨z₀, hz₀⟩, hW, rfl⟩, hV₂ ⟨_, hW⟩, hx₀⟩
  have h2 : W' ≤ V₂ := inf_le_right.trans inf_le_left
  refine ⟨W', hW', inf_le_right.trans inf_le_right, O'.openModule.res V₂ W' h2 b, ?_⟩
  intro y hyW hyV
  obtain ⟨z, hz, rfl⟩ := hyW.1
  rw [HA.openGerm_res]
  refine Eq.trans ?_ (hb ⟨z, hz⟩)
  apply (e' I z.1.base z.1.chart z.1.foot).injective
  rw [LinearEquiv.apply_symm_apply,
    e_thetaX A R (pullbackOrientation g O) e O' e' he he' z.1.base I z.1.chart z.1.foot,
    bcLin_tmul, one_smul]
  rfl

theorem germ_inj (b b' : O'.openModule.obj ⊤)
    (h : ∀ x : Z, HA.openGerm O'.openModule ⊤ x trivial b =
      HA.openGerm O'.openModule ⊤ x trivial b') : b = b' :=
  (HA.Impl.GermFamily.germFamilyMap_bijective O'.sheaf ⊤).1
    (Subtype.ext (funext fun x => h x.1))

theorem exists_glue (F : ∀ x : Z, O'.fiber x)
    (hF : GA.IsSection O' Set.univ (fun x => F x.1)) :
    ∃ b : O'.openModule.obj ⊤, ∀ x : Z, HA.openGerm O'.openModule ⊤ x trivial b = F x := by
  obtain ⟨b, hb⟩ := (HA.Impl.GermFamily.germFamilyMap_bijective O'.sheaf ⊤).2
    ⟨fun x => F x.1, fun x => by
      obtain ⟨V, hV, a, ha⟩ := hF ⟨x.1, trivial⟩
      exact ⟨V, hV, a, fun y hy => ha ⟨y.1, trivial⟩ hy⟩⟩
  exact ⟨b, fun x => congrFun (congrArg Subtype.val hb) ⟨x, trivial⟩⟩

include he he' in
theorem isSection_theta (σ : GA.coeffSections O R) :
    GA.IsSection O' Set.univ (fun x => thetaO A R g O e O' e' x.1 (σ.1 (g x.1))) := by
  intro x₀
  obtain ⟨V, hx, k, r, a, ha⟩ := σ.2 (g x₀.1)
  let Vc : Opens Z := Opens.comap ⟨g, g.continuous⟩ V
  have hloc : ∀ i : Fin k, ∃ W : Opens Z, x₀.1 ∈ W ∧ W ≤ Vc ∧
      ∃ b : O'.openModule.obj W, ∀ (y : Z) (hyW : y ∈ W) (hyV : y ∈ Vc),
        thetaX A R (pullbackOrientation g O) e O' e' y
          ((1 : R) ⊗ₜ[ℤ] (psi g O y).symm (HA.openGerm O.openModule V (g y) hyV (a i))) =
          HA.openGerm O'.openModule W y hyW b := by
    intro i
    have hsec : GA.IsSection (pullbackOrientation g O) (Vc : Set Z)
        (fun y => (psi g O y.1).symm (HA.openGerm O.openModule V (g y.1) y.2 (a i))) := by
      refine (isSection_pullback_iff g O (Vc : Set Z) _ (V : Set Z₀)
        (fun y => HA.openGerm O.openModule V y.1 y.2 (a i)) ?_ ?_).mpr ?_
      · exact (Set.image_preimage_eq (V : Set Z₀) g.surjective).symm
      · rintro ⟨x, hxV⟩ ⟨y, hyV⟩ (rfl : y = g x)
        exact heq_of_eq ((psi g O x).apply_symm_apply _).symm
      · exact fun x => ⟨V, x.2, a i, fun _ _ => rfl⟩
    exact theta_local A R g O e O' e' he he' Vc _ hsec x₀.1 hx
  choose W hxW hWV b hb using hloc
  let W₀ : Opens Z := ⟨⋂ i, (W i : Set Z), isOpen_iInter_of_finite fun i => (W i).isOpen⟩ ⊓ Vc
  have hW₀ : ∀ i, W₀ ≤ W i := fun i y hy => Set.mem_iInter.mp hy.1 i
  refine ⟨W₀, ⟨Set.mem_iInter.mpr hxW, hx⟩,
    ∑ i, r i • O'.openModule.res (W i) W₀ (hW₀ i) (b i), fun y hy => ?_⟩
  have hyV : y.1 ∈ Vc := hy.2
  change thetaO A R g O e O' e' y.1 (σ.1 (g y.1)) = _
  rw [ha (g y.1) hyV, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have h1 : (r i ⊗ₜ[ℤ] HA.openGerm O.openModule V (g y.1) hyV (a i) :
      R ⊗[ℤ] O.fiber (g y.1)) = r i • ((1 : R) ⊗ₜ[ℤ]
        HA.openGerm O.openModule V (g y.1) hyV (a i)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h2 : ((1 : R) ⊗ₜ[ℤ] HA.openGerm O.openModule V (g y.1) hyV (a i) :
      R ⊗[ℤ] O.fiber (g y.1)) = tcongr R (psi g O y.1)
        ((1 : R) ⊗ₜ[ℤ] (psi g O y.1).symm
          (HA.openGerm O.openModule V (g y.1) hyV (a i))) := by
    rw [tcongr_tmul, AddEquiv.apply_symm_apply]
  rw [h1, map_smul, h2, thetaO_tcongr,
    hb i y.1 (hW₀ i hy) hyV]
  exact congrArg (r i • ·) (HA.openGerm_res O'.openModule (hW₀ i) y.1 hy (b i)).symm

include he he' in
/-- The global section of `O'` obtained from a section of `𝔬 ⊗ R`. -/
def glued (σ : GA.coeffSections O R) : O'.openModule.obj ⊤ :=
  (exists_glue R O' (fun x => thetaO A R g O e O' e' x (σ.1 (g x)))
    (isSection_theta A R g O e O' e' he he' σ)).choose

theorem germ_glued (σ : GA.coeffSections O R) (x : Z) :
    HA.openGerm O'.openModule ⊤ x trivial (glued A R g O e O' e' he he' σ) =
      thetaO A R g O e O' e' x (σ.1 (g x)) :=
  (exists_glue R O' (fun x => thetaO A R g O e O' e' x (σ.1 (g x)))
    (isSection_theta A R g O e O' e' he he' σ)).choose_spec x

/-- The nbhd `⊤` of the whole space. -/
abbrev topNbhd : (HA.OpenAround (Set.univ : Set Z))ᵒᵖ := op ⟨⊤, Set.subset_univ _⟩

/-- A global section of `O'` as a compact section. -/
def ofTop : O'.openModule.obj ⊤ →ₗ[R]
    (orientationSections O' ∅).obj ⟨Set.univ, isCompact_univ⟩ :=
  ((vanishingRetract O').app (op ⊤) ≫
    Limits.colimit.ι (HA.openAroundDiagram (vanishingOpen O' ∅) Set.univ) topNbhd).hom

theorem valueAt_ι (a : (vanishingOpen O' ∅).obj ⊤) (x : Z) :
    valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
      (Limits.colimit.ι (HA.openAroundDiagram (vanishingOpen O' ∅) Set.univ) topNbhd a) =
      HA.openGerm O'.openModule ⊤ x trivial ((vanishingIncl O' ∅).app (op ⊤) a) := by
  have h1 := ConcreteCategory.congr_hom (HA.aroundRes_ι (vanishingOpen O' ∅)
    (Set.singleton_subset_iff.mpr (Set.mem_univ x)) topNbhd) a
  have h2 := ConcreteCategory.congr_hom (HA.aroundStalkMap_ι (vanishingIncl O' ∅) {x}
    (HA.openAroundInclOp (Set.singleton_subset_iff.mpr (Set.mem_univ x)) topNbhd)) a
  exact (congrArg (HA.aroundStalkMap (vanishingIncl O' ∅) {x}).hom h1).trans h2

theorem valueAt_ofTop (b : O'.openModule.obj ⊤) (x : Z) :
    valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x) (ofTop R O' b) =
      HA.openGerm O'.openModule ⊤ x trivial b :=
  valueAt_ι R O' ((vanishingRetract O').app (op ⊤) b) x

/-- The change of coefficients on global sections. -/
def phiMap : GA.coeffSections O R →ₗ[R]
    (orientationSections O' ∅).obj ⟨Set.univ, isCompact_univ⟩ where
  toFun σ := ofTop R O' (glued A R g O e O' e' he he' σ)
  map_add' σ τ := by
    have h : glued A R g O e O' e' he he' (σ + τ) =
        glued A R g O e O' e' he he' σ + glued A R g O e O' e' he he' τ := by
      refine germ_inj R O' _ _ fun x => ?_
      rw [map_add, germ_glued, germ_glued, germ_glued]
      exact map_add (thetaO A R g O e O' e' x) (σ.1 (g x)) (τ.1 (g x))
    change ofTop R O' (glued A R g O e O' e' he he' (σ + τ)) =
      ofTop R O' (glued A R g O e O' e' he he' σ) +
        ofTop R O' (glued A R g O e O' e' he he' τ)
    rw [h, map_add]
  map_smul' r σ := by
    have h : glued A R g O e O' e' he he' (r • σ) =
        r • glued A R g O e O' e' he he' σ := by
      refine germ_inj R O' _ _ fun x => ?_
      rw [map_smul, germ_glued, germ_glued]
      exact map_smul (thetaO A R g O e O' e' x) r (σ.1 (g x))
    change ofTop R O' (glued A R g O e O' e' he he' (r • σ)) =
      r • ofTop R O' (glued A R g O e O' e' he he' σ)
    rw [h, map_smul]

theorem valueAt_phiMap (σ : GA.coeffSections O R) (x : Z) :
    valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
      (phiMap A R g O e O' e' he he' σ) = thetaO A R g O e O' e' x (σ.1 (g x)) :=
  (valueAt_ofTop R O' _ x).trans (germ_glued A R g O e O' e' he he' σ x)

theorem phiMap_injective : Function.Injective (phiMap A R g O e O' e' he he') := by
  intro σ τ h
  refine Subtype.ext (funext fun x₀ => ?_)
  obtain ⟨x, rfl⟩ := g.surjective x₀
  apply (thetaO A R g O e O' e' x).injective
  rw [← valueAt_phiMap A R g O e O' e' he he', ← valueAt_phiMap A R g O e O' e' he he', h]

include he he' in
theorem mem_coeff (β : O'.openModule.obj ⊤)
    (σ : ∀ x₀ : Z₀, R ⊗[ℤ] O.fiber x₀)
    (hσ : ∀ x : Z, thetaO A R g O e O' e' x (σ (g x)) =
      HA.openGerm O'.openModule ⊤ x trivial β) : σ ∈ GA.coeffSections O R := by
  intro x₀
  obtain ⟨x₁, rfl⟩ := g.surjective x₀
  obtain ⟨I, y, hy, p⟩ := A.covering x₁
  obtain ⟨h0, uR, cR, -, huR, hcR, hbc⟩ := hom_gen ℤ R A I ⟨y, hy⟩
  let g0 : (pullbackOrientation g O).fiber x₁ :=
    (eAdd A (pullbackOrientation g O) e x₁ I ⟨y, hy⟩ p).symm h0
  obtain ⟨V', hV', a', ha'⟩ := HA.Impl.AroundKernel.exists_rep
    (F := (pullbackOrientation g O).openModule) (S := {x₁}) g0
  have hx₁ : x₁ ∈ V' := Set.singleton_subset_iff.mp hV'
  have hsec : GA.IsSection (pullbackOrientation g O) (V' : Set Z)
      (fun z => HA.openGerm (pullbackOrientation g O).openModule V' z.1 z.2 a') :=
    fun z => ⟨V', z.2, a', fun _ _ => rfl⟩
  obtain ⟨W, hxW, hWV, b, hb⟩ :=
    theta_local A R g O e O' e' he he' V' _ hsec x₁ hx₁
  -- the germ of `b` generates the stalk of `O'` at `x₁`
  have hg0 : HA.openGerm (pullbackOrientation g O).openModule V' x₁ hx₁ a' = g0 := ha'
  obtain ⟨r, hr⟩ : ∃ r : R, HA.openGerm O'.openModule ⊤ x₁ trivial β =
      r • HA.openGerm O'.openModule W x₁ hxW b := by
    obtain ⟨r, hr⟩ := hcR.surjective
      (e' I x₁ ⟨y, hy⟩ p (HA.openGerm O'.openModule ⊤ x₁ trivial β) uR)
    refine ⟨r, ?_⟩
    rw [← hb x₁ hxW hx₁]
    apply (e' I x₁ ⟨y, hy⟩ p).injective
    rw [map_smul,
      e_thetaX A R (pullbackOrientation g O) e O' e' he he' x₁ I ⟨y, hy⟩ p,
      bcLin_tmul, one_smul]
    have e1 : eAdd A (pullbackOrientation g O) e x₁ I ⟨y, hy⟩ p
        (HA.openGerm (pullbackOrientation g O).openModule V' x₁ hx₁ a') = h0 := by
      rw [hg0]
      exact (eAdd A (pullbackOrientation g O) e x₁ I ⟨y, hy⟩ p).apply_symm_apply h0
    rw [e1]
    refine DFunLike.ext _ _ fun w => ?_
    obtain ⟨s, rfl⟩ := huR.surjective w
    change (e' I x₁ ⟨y, hy⟩ p) _ (s • uR) = r • bc ℤ R A I ⟨y, hy⟩ h0 (s • uR)
    rw [map_smul, map_smul, hbc, ← hr, smul_comm]
  -- hence `β = r • b` near `x₁`
  let c : O'.openModule.obj W :=
    O'.openModule.res ⊤ W le_top β - r • b
  have hc : HA.openGerm O'.openModule W x₁ hxW c = 0 := by
    change HA.openGerm O'.openModule W x₁ hxW
      (O'.openModule.res ⊤ W le_top β - r • b) = 0
    rw [map_sub, map_smul, HA.openGerm_res, sub_eq_zero]
    exact hr
  obtain ⟨W₂, hx₂, h₂, hc₂⟩ :=
    (HA.Impl.StalkKernel.openGerm_eq_zero_iff O'.openModule W x₁ hxW c).mp hc
  have hW₂ : W₂ ≤ V' := h₂.trans hWV
  have key : ∀ (z : Z) (hz : z ∈ W₂), HA.openGerm O'.openModule ⊤ z trivial β =
      r • HA.openGerm O'.openModule W z (h₂ hz) b := by
    intro z hz
    have h0' : HA.openGerm O'.openModule W z (h₂ hz) c = 0 := by
      rw [← HA.openGerm_res O'.openModule h₂ z hz c, hc₂, map_zero]
    change HA.openGerm O'.openModule W z (h₂ hz)
      (O'.openModule.res ⊤ W le_top β - r • b) = 0 at h0'
    rw [map_sub, map_smul, HA.openGerm_res, sub_eq_zero] at h0'
    exact h0'
  have hle : Opens.comap ⟨g.symm, g.symm.continuous⟩ W₂ ≤
      Opens.comap ⟨g.symm, g.symm.continuous⟩ V' := fun z hz => hW₂ hz
  have hx₃ : g x₁ ∈ Opens.comap ⟨g.symm, g.symm.continuous⟩ W₂ := by
    change g.symm (g x₁) ∈ W₂
    rw [g.symm_apply_apply]
    exact hx₂
  have main : ∀ (z : Z) (hz : z ∈ W₂) (hz₀ : g z ∈ Opens.comap ⟨g.symm, g.symm.continuous⟩ W₂),
      σ (g z) = r ⊗ₜ[ℤ] HA.openGerm O.openModule
        (Opens.comap ⟨g.symm, g.symm.continuous⟩ V') (g z) (hle hz₀) a' := by
    intro z hz hz₀
    have h3 : σ (g z) = r • tcongr R (psi g O z) ((1 : R) ⊗ₜ[ℤ]
        HA.openGerm (pullbackOrientation g O).openModule V' z (hW₂ hz) a') := by
      apply (thetaO A R g O e O' e' z).injective
      rw [hσ z, map_smul, thetaO_tcongr, hb z (h₂ hz) (hW₂ hz)]
      exact key z hz
    rw [h3, tcongr_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact congrArg (fun v => r ⊗ₜ[ℤ] v) (pullbackFiber_germ g O z V' (hW₂ hz) a')
  refine ⟨Opens.comap ⟨g.symm, g.symm.continuous⟩ W₂, hx₃, 1, fun _ => r,
    fun _ => O.openModule.res (Opens.comap ⟨g.symm, g.symm.continuous⟩ V')
      (Opens.comap ⟨g.symm, g.symm.continuous⟩ W₂) hle a', fun y₀ hy₀ => ?_⟩
  obtain ⟨z, rfl⟩ := g.surjective y₀
  have hz : z ∈ W₂ := by
    have := hy₀
    change g.symm (g z) ∈ W₂ at this
    rwa [g.symm_apply_apply] at this
  rw [Fin.sum_univ_one, main z hz hy₀, HA.openGerm_res]

theorem phiMap_surjective : Function.Surjective (phiMap A R g O e O' e' he he') := by
  intro τ
  obtain ⟨V, hV, a, ha⟩ := HA.Impl.AroundKernel.exists_rep
    (F := vanishingOpen O' ∅) (S := (Set.univ : Set Z)) τ
  have hVt : V = ⊤ := top_le_iff.mp fun x _ => hV (Set.mem_univ x)
  subst hVt
  have ha' : Limits.colimit.ι (HA.openAroundDiagram (vanishingOpen O' ∅) Set.univ) topNbhd a =
      τ := ha
  set β : O'.openModule.obj ⊤ := (vanishingIncl O' ∅).app (op ⊤) a with hβ
  let σ : ∀ x₀ : Z₀, R ⊗[ℤ] O.fiber x₀ :=
    Equiv.piCongrLeft (fun x₀ => R ⊗[ℤ] O.fiber x₀) g.toEquiv
      (fun x => (thetaO A R g O e O' e' x).symm (HA.openGerm O'.openModule ⊤ x trivial β))
  have hσ : ∀ x : Z, thetaO A R g O e O' e' x (σ (g x)) =
      HA.openGerm O'.openModule ⊤ x trivial β := by
    intro x
    have h1 : σ (g x) = (thetaO A R g O e O' e' x).symm
        (HA.openGerm O'.openModule ⊤ x trivial β) :=
      Equiv.piCongrLeft_apply_apply (fun x₀ => R ⊗[ℤ] O.fiber x₀) g.toEquiv _ x
    rw [h1, LinearEquiv.apply_symm_apply]
  refine ⟨⟨σ, mem_coeff A R g O e O' e' he he' β σ hσ⟩, ?_⟩
  have h2 : glued A R g O e O' e' he he' ⟨σ, mem_coeff A R g O e O' e' he he' β σ hσ⟩ = β :=
    germ_inj R O' _ _ fun x => (germ_glued A R g O e O' e' he he' _ x).trans (hσ x)
  change ofTop R O' (glued A R g O e O' e' he he' _) = τ
  rw [h2, ← ha']
  rfl

/-- The change of coefficients `Γ(𝔬 ⊗ R) ≃ Γ(X; O')`. -/
def phi : GA.coeffSections O R ≃ₗ[R]
    (orientationSections O' ∅).obj ⟨Set.univ, isCompact_univ⟩ :=
  LinearEquiv.ofBijective (phiMap A R g O e O' e' he he')
    ⟨phiMap_injective A R g O e O' e' he he', phiMap_surjective A R g O e O' e' he he'⟩

theorem valueAt_phi (σ : GA.coeffSections O R) (x : Z) :
    valueAt O' ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x)
      (phi A R g O e O' e' he he' σ) = thetaO A R g O e O' e' x (σ.1 (g x)) :=
  valueAt_phiMap A R g O e O' e' he he' σ x

end Global

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
