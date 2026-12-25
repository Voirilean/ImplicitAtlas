import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.LocalGen
import ImplicitAtlas.Impl.Full.HA.OpenEmbeddingSections.Main
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
# Descent sheaf, rank-one trivialization, stalks, and `SheafIdentification`

Pardon, arXiv:1309.2370v6, Definition 4.1.3 (p. 35) and Appendix A.1.2–A.1.3, A.3.5, A.6.2–A.6.7.
Given algebraic fibre data `F : OrientationFibreData A R u` (without `UnitsAt A.lab R`), this
module builds the descent sheaf `descentOpen A R F` of compatible families, proves:

1. `descentOpen_sheaf`: the open sheaf condition `HA.OpenSheafCondition`.
2. `descentOpen_rankOne`: local isomorphism with `HA.constantOpen (ModuleCat.of R R)`.
3. `descentStalk`: canonical stalk isomorphism `HA.openStalk (descentOpen A R F) x ≃ₗ[R] F.fibre x`.
4. `descent_sheafIdentification`: both directions of `SheafIdentification A R O e`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-! ## Topology helper on `RegularZero A I` -/

/-- Every open subset of `RegularZero A I` is the preimage under `pr₂` of an open subset of
`A.Regular I`. -/
theorem exists_open_regular_of_open_regularZero (A : ImplicitAtlas.Full.GA.Atlas X ι d)
    (I : Finset ι) {S : Set (RegularZero A I)} (hS : IsOpen S) :
    ∃ M : Set (A.Regular I), IsOpen M ∧ ∀ z : RegularZero A I, z ∈ S ↔ z.chart ∈ M := by
  let E := RegularZero.graphHomeomorph A I
  have hS' : IsOpen (E ⁻¹' S) := hS.preimage E.continuous
  obtain ⟨T, hTopen, hT⟩ := isOpen_induced_iff.mp hS'
  obtain ⟨M0, hM0open, hM0⟩ := isOpen_induced_iff.mp hTopen
  refine ⟨Subtype.val ⁻¹' M0, hM0open.preimage continuous_subtype_val, fun z => ?_⟩
  have h1 : z ∈ S ↔ E.symm z ∈ E ⁻¹' S := by
    show z ∈ S ↔ E (E.symm z) ∈ S
    rw [E.apply_symm_apply]
  have h2 : E.symm z ∈ E ⁻¹' S ↔ (E.symm z).1 ∈ T := by
    rw [← hT]
    rfl
  have h3 : (E.symm z).1 ∈ T ↔ (E.symm z).1.1 ∈ M0 := by
    rw [← hM0]
    rfl
  exact h1.trans (h2.trans h3)

/-! ## The descent presheaf and its sheaf condition -/

section Sheaf

variable (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
  {u : NormalComparisonLaws A R} (F : OrientationFibreData A R u)

/-- The descent presheaf of compatible families on `X`, without unused `UnitsAt` parameters. -/
def descentOpen : HA.OpenModule R X where
  obj V := ModuleCat.of R (compatibleFamilies A R F V)
  res _ _ h := ModuleCat.ofHom (familyRes A R F h)
  res_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    rfl
  res_comp _ _ _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    rfl

/-- Evaluation of a section of `descentOpen` at a point of its domain. -/
def descentValue (V : Opens X) (x : X) (hx : x ∈ V) :
    (descentOpen A R F).obj V →ₗ[R] F.fibre x :=
  (LinearMap.proj (R := R) (φ := fun y : V => F.fibre y.1) ⟨x, hx⟩).comp
    (compatibleFamilies A R F V).subtype

/-- Sections of `descentOpen` are determined by their fibre values. -/
theorem descentValue_ext (V : Opens X) (a b : (descentOpen A R F).obj V)
    (h : ∀ (x : X) (hx : x ∈ V),
      descentValue A R F V x hx a = descentValue A R F V x hx b) : a = b :=
  Subtype.ext (funext fun x => h x.1 x.2)

/-- `descentOpen` satisfies the open sheaf axiom (Pardon A.1.3). -/
theorem descentOpen_sheaf : HA.OpenSheafCondition (descentOpen A R F) := by
  classical
  intro α U s hcompat
  let W : Opens X := ⨆ a, U a
  let σ : ∀ x : W, F.fibre x.1 := fun x =>
    let ha := Opens.mem_iSup.mp x.2
    (s ha.choose).1 ⟨x.1, ha.choose_spec⟩
  have hσ_eq : ∀ (a : α) (x : X) (hx : x ∈ U a),
      σ ⟨x, le_iSup U a hx⟩ = (s a).1 ⟨x, hx⟩ := by
    intro a x hx
    dsimp only [σ]
    set hmem := Opens.mem_iSup.mp (le_iSup U a hx)
    set b := hmem.choose
    have hxb : x ∈ U b := hmem.choose_spec
    have h0 := congrArg (fun t : compatibleFamilies A R F (U b ⊓ U a) => t.1 ⟨x, ⟨hxb, hx⟩⟩)
      (hcompat b a)
    exact h0
  have hσ_mem : σ ∈ compatibleFamilies A R F W := by
    intro I z0
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp z0.2
    obtain ⟨K, hK, hcyc⟩ := (s a).2 I ⟨z0.1, ha⟩
    have hUa_open : IsOpen (overSet A I (U a)) :=
      (U a).2.preimage (RegularZero.pr₁ A I).continuous
    obtain ⟨M, hMopen, hM⟩ := exists_open_regular_of_open_regularZero A I hUa_open
    have hz0M : z0.1.chart ∈ M := (hM z0.1).mp ha
    obtain ⟨K', hK'c, hK'i, hK'sub⟩ :=
      Glue.SheafCross.exists_compact_nhd_in A I z0.1.chart (interior K.1 ∩ M)
        (isOpen_interior.inter hMopen) ⟨hK, hz0M⟩
    have hK'K : K' ⊆ K.1 := fun y hy => interior_subset (hK'sub hy).1
    refine ⟨⟨K', hK'c⟩, hK'i, fun w => ?_⟩
    obtain ⟨c, hc⟩ := hcyc w
    refine ⟨reliefRestrict (K := K) (K' := ⟨K', hK'c⟩) hK'K c, fun z hz => ?_⟩
    have hzUa : z.1.base ∈ U a := (hM z.1).mpr (hK'sub hz).2
    have hval : chartFamily A R F W σ I z w =
        chartFamily A R F (U a) (s a).1 I ⟨z.1, hzUa⟩ w := by
      show F.identify I z.1.base z.1.chart z.1.foot (σ ⟨z.1.base, z.2⟩) w =
        F.identify I z.1.base z.1.chart z.1.foot ((s a).1 ⟨z.1.base, hzUa⟩) w
      rw [hσ_eq a z.1.base hzUa]
    rw [hval]
    exact represents_restrict (K := K) (K' := ⟨K', hK'c⟩) hK'K hz
      (hc ⟨z.1, hzUa⟩ (hK'K hz))
  refine ⟨⟨σ, hσ_mem⟩, ?_, ?_⟩
  · intro a
    apply descentValue_ext A R F (U a)
    intro x hx
    exact hσ_eq a x hx
  · intro t ht
    apply descentValue_ext A R F W
    intro x hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    have h1 := congrArg (fun g : compatibleFamilies A R F (U a) => g.1 ⟨x, ha⟩) (ht a)
    exact h1.trans (hσ_eq a x ha).symm

end Sheaf

/-! ## Constant sheaf stalk evaluation and local rank-one trivialization -/

section ConstStalk

variable (R : Type) [CommRing R]

/-- Evaluation cocone on stalks of the constant presheaf `constantPresheaf (ModuleCat.of R R)`. -/
def constEvalCocone {Y : Type} [TopologicalSpace Y] (y : Y) :
    Cocone (HA.openAroundDiagram (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) {y}) where
  pt := ModuleCat.of R R
  ι :=
    { app := fun _ => 𝟙 (ModuleCat.of R R)
      naturality := fun _ _ _ => by
        show 𝟙 (ModuleCat.of R R) ≫ 𝟙 (ModuleCat.of R R) = 𝟙 (ModuleCat.of R R)
        exact Category.id_comp _ }

/-- Evaluation map from the stalk of the constant presheaf to `R`. -/
def constEval {Y : Type} [TopologicalSpace Y] (y : Y) :
    HA.openStalk (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) y →ₗ[R] R :=
  (colimit.desc _ (constEvalCocone R y)).hom

theorem constEval_openGerm {Y : Type} [TopologicalSpace Y] (y : Y) (V : Opens Y) (hy : y ∈ V)
    (r : R) :
    constEval R y (HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) V y hy r) = r := by
  have h := ConcreteCategory.congr_hom
    (colimit.ι_desc (constEvalCocone R y) (op ⟨V, Set.singleton_subset_iff.mpr hy⟩)) r
  exact h

/-- Canonical germ in the stalk of the constant presheaf. -/
def constGerm {Y : Type} [TopologicalSpace Y] (y : Y) :
    R →ₗ[R] HA.openStalk (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) y :=
  (HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) ⊤ y trivial).hom

theorem constGerm_eq_openGerm {Y : Type} [TopologicalSpace Y] (y : Y) (V : Opens Y) (hy : y ∈ V)
    (r : R) :
    constGerm R y r = HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) V y hy r :=
  (HA.openGerm_res (HA.constantPresheaf (X := Y) (ModuleCat.of R R))
    (show V ≤ ⊤ from le_top) y hy r).symm

/-- Canonical identification of the stalk of `constantPresheaf R` with `R`. -/
def constStalkEquiv {Y : Type} [TopologicalSpace Y] (y : Y) :
    HA.openStalk (HA.constantPresheaf (X := Y) (ModuleCat.of R R)) y ≃ₗ[R] R :=
  LinearEquiv.ofLinear (constEval R y) (constGerm R y)
    (LinearMap.ext fun r => constEval_openGerm R y ⊤ trivial r)
    (LinearMap.ext fun g => by
      obtain ⟨V, hV, r, rfl⟩ :=
        HA.Impl.AroundKernel.exists_rep (F := HA.constantPresheaf (X := Y) (ModuleCat.of R R))
          (S := {y}) g
      have hy : y ∈ V := Set.singleton_subset_iff.mp hV
      show constGerm R y (constEval R y (HA.openGerm _ V y hy r)) = HA.openGerm _ V y hy r
      rw [constEval_openGerm, constGerm_eq_openGerm])

/-- Push an open subset of `U` into `Opens X`. -/
def openImg {Y : Type} [TopologicalSpace Y] (U : Opens Y) (W : Opens U) : Opens Y :=
  ⟨Subtype.val '' W.1, U.2.isOpenMap_subtype_val W.1 W.2⟩

theorem openImg_le {Y : Type} [TopologicalSpace Y] (U : Opens Y) (W : Opens U) : openImg U W ≤ U :=
  Subtype.coe_image_subset U.1 W.1

theorem openImg_mono {Y : Type} [TopologicalSpace Y] (U : Opens Y) {W W' : Opens U} (h : W' ≤ W) :
    openImg U W' ≤ openImg U W :=
  Set.image_mono h

end ConstStalk

section RankOne

/-- `descentOpen` is locally isomorphic to the constant sheaf `R` (Pardon Def. 4.1.3). -/
theorem descentOpen_rankOne (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) :
    ∀ x0 : X, ∃ (U : Opens X) (_ : x0 ∈ U),
      Nonempty ((HA.restrictOpen (descentOpen A R F) U).diagram ≅
        (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram) := by
  classical
  intro x0
  obtain ⟨I, y0_val, hy0_reg, p0⟩ := A.covering x0
  obtain ⟨U, hx0U, W0, _, _, σ0, hfree, hloc, _⟩ :=
    exists_local_generator A R hm hlines u hF F x0 I ⟨y0_val, hy0_reg⟩ p0
  have hj : Topology.IsOpenEmbedding (HA.openInclusion U) := U.2.isOpenEmbedding_subtypeVal
  have hsheaf : HA.OpenSheafCondition (descentOpen A R F) := descentOpen_sheaf A R F
  -- For each `W : Opens U`, build a linear map `Φ W : constantOpen R W → descentOpen (openImg U W)`.
  let toU (W : Opens U) (x : openImg U W) : W :=
    ⟨⟨x.1, openImg_le U W x.2⟩, by
      rcases x.2 with ⟨y, hyW, hyx⟩
      have heq : y = ⟨x.1, openImg_le U W x.2⟩ := Subtype.ext hyx
      exact heq ▸ hyW⟩
  let Φfun (W : Opens U) (s : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W) :
      ∀ x : openImg U W, F.fibre x.1 := fun x =>
    constEval R (toU W x).1 (s.val (toU W x)) • σ0.1 ⟨x.1, openImg_le U W x.2⟩
  have hΦ_mem : ∀ (W : Opens U) (s : (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W),
      Φfun W s ∈ compatibleFamilies A R F (openImg U W) := by
    intro W s J z0
    let y0 : W := toU W ⟨z0.1.base, z0.2⟩
    obtain ⟨V, hy0V, r, hr⟩ := s.property y0
    let W' : Opens U := W ⊓ V
    have hy0W' : y0.1 ∈ W' := ⟨y0.2, hy0V⟩
    let VX : Opens X := openImg U W'
    have hz0VX : z0.1.base ∈ VX := ⟨y0.1, hy0W', rfl⟩
    have hVX_U : VX ≤ U := openImg_le U W'
    -- `r • σ0` restricted to `VX` is compatible!
    have hrσ : IsRegularSection A J R (overSet A J VX)
        (chartFamily A R F VX (familyRes A R F hVX_U (r • σ0)).1 J) :=
      (familyRes A R F hVX_U (r • σ0)).2 J
    obtain ⟨K, hK, hcyc⟩ := hrσ ⟨z0.1, hz0VX⟩
    have hVX_open : IsOpen (overSet A J VX) := VX.2.preimage (RegularZero.pr₁ A J).continuous
    obtain ⟨M, hMopen, hM⟩ := exists_open_regular_of_open_regularZero A J hVX_open
    have hz0M : z0.1.chart ∈ M := (hM z0.1).mp hz0VX
    obtain ⟨K', hK'c, hK'i, hK'sub⟩ :=
      Glue.SheafCross.exists_compact_nhd_in A J z0.1.chart (interior K.1 ∩ M)
        (isOpen_interior.inter hMopen) ⟨hK, hz0M⟩
    have hK'K : K' ⊆ K.1 := fun y hy => interior_subset (hK'sub hy).1
    refine ⟨⟨K', hK'c⟩, hK'i, fun w => ?_⟩
    obtain ⟨c, hc⟩ := hcyc w
    refine ⟨reliefRestrict (K := K) (K' := ⟨K', hK'c⟩) hK'K c, fun z hz => ?_⟩
    have hzVX : z.1.base ∈ VX := (hM z.1).mpr (hK'sub hz).2
    have htoUV : (toU W ⟨z.1.base, z.2⟩).1 ∈ V := by
      rcases hzVX with ⟨y, hyW', hyz⟩
      have heq : (toU W ⟨z.1.base, z.2⟩).1 = y := Subtype.ext hyz.symm
      rw [heq]
      exact hyW'.2
    have hcoeff : constEval R (toU W ⟨z.1.base, z.2⟩).1 (s.val (toU W ⟨z.1.base, z.2⟩)) = r := by
      rw [hr (toU W ⟨z.1.base, z.2⟩) htoUV, constEval_openGerm]
    have hval : chartFamily A R F (openImg U W) (Φfun W s) J z w =
        chartFamily A R F VX (familyRes A R F hVX_U (r • σ0)).1 J ⟨z.1, hzVX⟩ w := by
      show F.identify J z.1.base z.1.chart z.1.foot (Φfun W s ⟨z.1.base, z.2⟩) w =
        F.identify J z.1.base z.1.chart z.1.foot (r • σ0.1 ⟨z.1.base, hVX_U hzVX⟩) w
      dsimp only [Φfun]
      rw [hcoeff]
    rw [hval]
    exact represents_restrict (K := K) (K' := ⟨K', hK'c⟩) hK'K hz
      (hc ⟨z.1, hzVX⟩ (hK'K hz))
  let Φ (W : Opens U) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W →ₗ[R]
        (descentOpen A R F).obj (openImg U W) :=
    { toFun := fun s => ⟨Φfun W s, hΦ_mem W s⟩
      map_add' := fun s t => by
        apply descentValue_ext A R F (openImg U W)
        intro x hx
        show constEval R (toU W ⟨x, hx⟩).1 (s.val (toU W ⟨x, hx⟩) + t.val (toU W ⟨x, hx⟩)) •
            σ0.1 ⟨x, openImg_le U W hx⟩ =
          constEval R (toU W ⟨x, hx⟩).1 (s.val (toU W ⟨x, hx⟩)) • σ0.1 ⟨x, openImg_le U W hx⟩ +
          constEval R (toU W ⟨x, hx⟩).1 (t.val (toU W ⟨x, hx⟩)) • σ0.1 ⟨x, openImg_le U W hx⟩
        rw [map_add, add_smul]
      map_smul' := fun r s => by
        apply descentValue_ext A R F (openImg U W)
        intro x hx
        show constEval R (toU W ⟨x, hx⟩).1 (r • s.val (toU W ⟨x, hx⟩)) •
            σ0.1 ⟨x, openImg_le U W hx⟩ =
          r • (constEval R (toU W ⟨x, hx⟩).1 (s.val (toU W ⟨x, hx⟩)) •
            σ0.1 ⟨x, openImg_le U W hx⟩)
        rw [map_smul, smul_eq_mul, mul_smul] }
  have hΦ_bij : ∀ W : Opens U, Function.Bijective (Φ W) := by
    intro W
    constructor
    · intro s t hst
      apply Subtype.ext
      funext y
      have hyimg : y.1.1 ∈ openImg U W := ⟨y.1, y.2, rfl⟩
      have heq := congrArg (fun a : compatibleFamilies A R F (openImg U W) => a.1 ⟨y.1.1, hyimg⟩) hst
      have htoU : toU W ⟨y.1.1, hyimg⟩ = y := Subtype.ext (Subtype.ext rfl)
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Φfun] at heq
      rw [htoU] at heq
      have hcoeff : constEval R y.1 (s.val y) = constEval R y.1 (t.val y) :=
        (hfree y.1.1 y.1.2).1 heq
      exact (constStalkEquiv R y.1).injective hcoeff
    · intro σ
      let coeff : ∀ y : W, R := fun y =>
        ((hfree y.1.1 y.1.2).2 (σ.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩)).choose
      have hcoeff : ∀ y : W, coeff y • σ0.1 y.1 = σ.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩ := fun y =>
        ((hfree y.1.1 y.1.2).2 (σ.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩)).choose_spec
      let sfun : HA.GermFamily (HA.constantPresheaf (X := U) (ModuleCat.of R R)) W :=
        fun y => constGerm R y.1 (coeff y)
      have hsfun : HA.LocallyRepresented (HA.constantPresheaf (X := U) (ModuleCat.of R R)) W sfun := by
        intro y
        obtain ⟨V', hyV', hV'W, r, hr⟩ :=
          hloc (openImg U W) (openImg_le U W) σ y.1.1 ⟨y.1, y.2, rfl⟩
        let VU : Opens U := Opens.comap (HA.openInclusion U) V'
        refine ⟨VU, hyV', r, fun y' hy'V => ?_⟩
        have h1 : σ.1 ⟨y'.1.1, ⟨y'.1, y'.2, rfl⟩⟩ = r • σ0.1 y'.1 := hr y'.1.1 hy'V
        have hcr : coeff y' = r := (hfree y'.1.1 y'.1.2).1 ((hcoeff y').trans h1)
        show constGerm R y'.1 (coeff y') = HA.openGerm _ VU y'.1 hy'V r
        rw [hcr, constGerm_eq_openGerm]
      refine ⟨⟨sfun, hsfun⟩, ?_⟩
      apply descentValue_ext A R F (openImg U W)
      intro x hx
      show (constStalkEquiv R (toU W ⟨x, hx⟩).1 ((constStalkEquiv R (toU W ⟨x, hx⟩).1).symm
            (coeff (toU W ⟨x, hx⟩)))) •
          σ0.1 ⟨x, openImg_le U W hx⟩ = σ.1 ⟨x, hx⟩
      rw [(constStalkEquiv R (toU W ⟨x, hx⟩).1).apply_symm_apply]
      exact hcoeff (toU W ⟨x, hx⟩)
  -- Compose with `restrictOpenSection`, which is bijective by `inverseOpenSection_bijective`!
  let Ψ (W : Opens U) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W ⟶
        (HA.restrictOpen (descentOpen A R F) U).obj W :=
    ModuleCat.ofHom (Φ W) ≫
      HA.restrictOpenSection (descentOpen A R F) U W (openImg U W) subset_rfl
  have hΨ_bij : ∀ W : Opens U, Function.Bijective ⇑(Ψ W) := fun W =>
    (HA.Impl.OpenEmbeddingSections.inverseOpenSection_bijective hj hsheaf W).comp (hΦ_bij W)
  let compIso (W : (Opens U)ᵒᵖ) :
      (HA.constantOpen (X := U) (ModuleCat.of R R)).obj W.unop ≅
        (HA.restrictOpen (descentOpen A R F) U).obj W.unop :=
    (LinearEquiv.ofBijective (Ψ W.unop).hom (hΨ_bij W.unop)).toModuleIso
  have hnat : ∀ {W W' : (Opens U)ᵒᵖ} (f : W ⟶ W'),
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram.map f ≫ (compIso W').hom =
        (compIso W).hom ≫ (HA.restrictOpen (descentOpen A R F) U).diagram.map f := by
    intro W W' f
    have hle : W'.unop ≤ W.unop := leOfHom f.unop
    change (HA.constantOpen (X := U) (ModuleCat.of R R)).res W.unop W'.unop hle ≫ Ψ W'.unop =
      Ψ W.unop ≫ (HA.restrictOpen (descentOpen A R F) U).res W.unop W'.unop hle
    have hΦ_nat :
        (HA.constantOpen (X := U) (ModuleCat.of R R)).res W.unop W'.unop hle ≫
          ModuleCat.ofHom (Φ W'.unop) =
        ModuleCat.ofHom (Φ W.unop) ≫
          (descentOpen A R F).res (openImg U W.unop) (openImg U W'.unop) (openImg_mono U hle) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply descentValue_ext A R F (openImg U W'.unop)
      intro x hx
      rfl
    unfold Ψ
    rw [← Category.assoc, hΦ_nat, Category.assoc,
      HA.restrictOpenSection_representative (descentOpen A R F) U W'.unop (openImg_mono U hle)
        subset_rfl,
      Category.assoc,
      HA.restrictOpenSection_res (descentOpen A R F) U hle (openImg U W.unop) subset_rfl]
  let iso : (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram ≅
      (HA.restrictOpen (descentOpen A R F) U).diagram :=
    NatIso.ofComponents compIso (fun f => hnat f)
  exact ⟨U, hx0U, ⟨iso.symm⟩⟩

/-- The glued virtual orientation system `O : OrientationSystem X R`. -/
def descentSystem (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) : OrientationSystem X R where
  openModule := descentOpen A R F
  sheaf := descentOpen_sheaf A R F
  rankOne := descentOpen_rankOne A R hm hlines u hF F

/-! ## Stalk isomorphism and `SheafIdentification` -/

/-- Cocone evaluating germs of `descentOpen` at `x` into `F.fibre x`. -/
def descentStalkCocone (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    {u : NormalComparisonLaws A R} (F : OrientationFibreData A R u) (x : X) :
    Cocone (HA.openAroundDiagram (descentOpen A R F) {x}) where
  pt := F.fibre x
  ι :=
    { app := fun U => ModuleCat.ofHom
        (descentValue A R F U.unop.1 x (Set.singleton_subset_iff.mp U.unop.2))
      naturality := fun _ _ _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro σ
        rfl }

/-- Evaluation map from the stalk of `descentOpen` at `x` to `F.fibre x`. -/
def descentStalkMap (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (x : X) :
    (descentSystem A R hm hlines u hF F).fiber x →ₗ[R] F.fibre x :=
  (colimit.desc _ (descentStalkCocone A R F x)).hom

theorem descentStalkMap_openGerm (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (x : X) (V : Opens X) (hx : x ∈ V)
    (a : (descentOpen A R F).obj V) :
    descentStalkMap A R hm hlines u hF F x (HA.openGerm (descentOpen A R F) V x hx a) =
      a.1 ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (descentStalkCocone A R F x) (op ⟨V, Set.singleton_subset_iff.mpr hx⟩)) a

/-- The stalk of `descentOpen` at `x` is canonically isomorphic to `F.fibre x`. -/
def descentStalk (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (x : X) :
    (descentSystem A R hm hlines u hF F).fiber x ≃ₗ[R] F.fibre x :=
  LinearEquiv.ofBijective (descentStalkMap A R hm hlines u hF F x) (by
    obtain ⟨I, y0_val, hy0_reg, p0⟩ := A.covering x
    obtain ⟨U, hxU, _, _, _, σ0, hfree, hloc, _⟩ :=
      exists_local_generator A R hm hlines u hF F x I ⟨y0_val, hy0_reg⟩ p0
    constructor
    · intro g1 g2 hg
      have hg0 : descentStalkMap A R hm hlines u hF F x (g1 - g2) = 0 := by
        rw [map_sub, hg, sub_self]
      obtain ⟨V, hV, a, ha⟩ :=
        HA.Impl.AroundKernel.exists_rep (F := descentOpen A R F) (S := {x}) (g1 - g2)
      have hxV : x ∈ V := Set.singleton_subset_iff.mp hV
      have ha' : HA.openGerm (descentOpen A R F) V x hxV a = g1 - g2 := ha
      rw [← ha', descentStalkMap_openGerm] at hg0
      let aUV : compatibleFamilies A R F (V ⊓ U) :=
        (descentOpen A R F).res V (V ⊓ U) inf_le_left a
      obtain ⟨V', hxV', hV'VU, r, hr⟩ := hloc (V ⊓ U) inf_le_right aUV x ⟨hxV, hxU⟩
      have hr0 : r = 0 := by
        have h1 : a.1 ⟨x, hxV⟩ = r • σ0.1 ⟨x, hxU⟩ := hr x hxV'
        rw [hg0] at h1
        exact (hfree x hxU).1 (h1.symm.trans (zero_smul R _).symm)
      subst hr0
      have hres0 : (descentOpen A R F).res V V' (hV'VU.trans inf_le_left) a = 0 := by
        apply descentValue_ext A R F V'
        intro x' hx'
        have h1 := hr x' hx'
        rw [zero_smul] at h1
        exact h1
      have hzero : HA.openGerm (descentOpen A R F) V x hxV a = 0 :=
        (HA.Impl.StalkKernel.openGerm_eq_zero_iff (descentOpen A R F) V x hxV a).mpr
          ⟨V', hxV', hV'VU.trans inf_le_left, hres0⟩
      exact sub_eq_zero.mp (ha.symm.trans hzero)
    · intro v
      obtain ⟨r, hr⟩ := (hfree x hxU).2 v
      refine ⟨HA.openGerm (descentOpen A R F) U x hxU (r • σ0), ?_⟩
      rw [descentStalkMap_openGerm]
      exact hr)

theorem descentStalk_openGerm (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (x : X) (V : Opens X) (hx : x ∈ V)
    (a : (descentOpen A R F).obj V) :
    descentStalk A R hm hlines u hF F x (HA.openGerm (descentOpen A R F) V x hx a) =
      a.1 ⟨x, hx⟩ :=
  descentStalkMap_openGerm A R hm hlines u hF F x V hx a

/-- The induced `OrientationIdentification` on `descentSystem`. -/
def descentE (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) :
    OrientationIdentification A R (descentSystem A R hm hlines u hF F) :=
  fun I x y p => (descentStalk A R hm hlines u hF F x).trans (F.identify I x y p)

/-- Both directions of `SheafIdentification` hold for `(descentSystem, descentE)`
(Pardon Def. 4.1.3). -/
theorem descent_sheafIdentification (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) :
    SheafIdentification A R (descentSystem A R hm hlines u hF F)
      (descentE A R hm hlines u hF F) := by
  intro I S hS
  constructor
  -- Forward direction: `IsPulledBackSection → IsRegularSection`
  · intro s hs z0
    obtain ⟨W, hz0W, V, hV, a, ha⟩ := hs z0
    have hW_open_RZ : IsOpen (Subtype.val '' W.1 : Set (RegularZero A I)) :=
      hS.isOpenMap_subtype_val W.1 W.2
    obtain ⟨M, hMopen, hM⟩ := exists_open_regular_of_open_regularZero A I hW_open_RZ
    have hz0M : z0.1.chart ∈ M := (hM z0.1).mp ⟨z0, hz0W, rfl⟩
    obtain ⟨K, hK, hcyc⟩ := a.2 I ⟨z0.1, hV ⟨z0, hz0W⟩⟩
    obtain ⟨K', hK'c, hK'i, hK'sub⟩ :=
      Glue.SheafCross.exists_compact_nhd_in A I z0.1.chart (interior K.1 ∩ M)
        (isOpen_interior.inter hMopen) ⟨hK, hz0M⟩
    have hK'K : K' ⊆ K.1 := fun y hy => interior_subset (hK'sub hy).1
    refine ⟨⟨K', hK'c⟩, hK'i, fun w => ?_⟩
    obtain ⟨c, hc⟩ := hcyc w
    refine ⟨reliefRestrict (K := K) (K' := ⟨K', hK'c⟩) hK'K c, fun z hz => ?_⟩
    have hzW_img : z.1 ∈ Subtype.val '' W.1 := (hM z.1).mpr (hK'sub hz).2
    have hzW : z ∈ W := by
      rcases hzW_img with ⟨z', hz'W, hz'eq⟩
      have heq : z' = z := Subtype.ext hz'eq
      exact heq ▸ hz'W
    have hval : descentE A R hm hlines u hF F I z.1.base z.1.chart z.1.foot (s z) w =
        chartFamily A R F V a.1 I ⟨z.1, hV ⟨z, hzW⟩⟩ w := by
      unfold descentE
      rw [LinearEquiv.trans_apply, ha ⟨z, hzW⟩]
      change F.identify I z.1.base z.1.chart z.1.foot
        (descentStalk A R hm hlines u hF F z.1.base
          (HA.openGerm (descentOpen A R F) V z.1.base (hV ⟨z, hzW⟩) a)) w = _
      rw [descentStalk_openGerm]
      rfl
    rw [hval]
    exact represents_restrict (K := K) (K' := ⟨K', hK'c⟩) hK'K hz
      (hc ⟨z.1, hV ⟨z, hzW⟩⟩ (hK'K hz))
  -- Backward direction: `IsRegularSection → IsPulledBackSection`
  · intro t ht z0
    obtain ⟨U, _, W0, hW0_open, hz0W0, σ0, _, _, hframe⟩ :=
      exists_local_generator A R hm hlines u hF F z0.1.base I z0.1.chart z0.1.foot
    obtain ⟨_, hloc_frame⟩ := hframe z0.1 hz0W0
    obtain ⟨N, hNopen, hz0N, r, hr⟩ := hloc_frame S t ht z0 hz0W0
    let W : Opens S :=
      ⟨{z : S | z.1.chart ∈ N ∩ W0},
        (hNopen.inter hW0_open).preimage
          ((RegularZero.pr₂ A I).continuous.comp continuous_subtype_val)⟩
    have hz0W : z0 ∈ W := ⟨hz0N, hz0W0⟩
    have hWU : ∀ z' : W, z'.1.1.base ∈ U := fun z' => (hframe z'.1.1 z'.2.2).1
    refine ⟨W, hz0W, U, hWU, r • σ0, fun z' => ?_⟩
    obtain ⟨hz'U, htz'⟩ := hr z'.1 z'.2.1 z'.2.2
    rw [LinearEquiv.symm_apply_eq]
    show t z'.1 = F.identify I z'.1.1.base z'.1.1.chart z'.1.1.foot
      (descentStalk A R hm hlines u hF F z'.1.1.base
        (HA.openGerm (descentOpen A R F) U z'.1.1.base (hWU z') (r • σ0)))
    rw [descentStalk_openGerm]
    change t z'.1 = F.identify I z'.1.1.base z'.1.1.chart z'.1.1.foot
      (r • σ0.1 ⟨z'.1.1.base, hWU z'⟩)
    rw [map_smul]
    exact htz'

end RankOne

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation

end
