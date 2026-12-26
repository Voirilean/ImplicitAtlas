import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PCCharts.Duality
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence

/-! # The chain level input of the virtual class (Pardon v6, Definition 5.4.2)

For a locally orientable atlas and a compatible orientation identification all the other
choices exist: the normal product laws, the identification of `H⁰_vir(- rel ∂)` with
`o_{X rel ∂}`, the trace `[E] ↦ 1`, and the finite local sheaf structure of `o_X`.
-/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.SA ImplicitAtlas.Full.DR
open ImplicitAtlas.Full.DR.DualSheaf

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Extending locally constant functions from a compactum -/

theorem exists_extension {X M : Type} [TopologicalSpace X] [T2Space X] [Nonempty M] {K : Set X}
    (hK : IsCompact K) (U : Opens X) (hKU : K ⊆ U.1) (f : LocallyConstant K M) :
    ∃ (V : Opens X) (_ : K ⊆ V.1) (_ : V ≤ U) (g : X → M),
      (∀ x ∈ V, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, y ∈ V → g y = g x) ∧
      ∀ y : K, g y.1 = f y := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : Finite (Set.range f) := f.range_finite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range f)
  let code : Set.range f → ℚ := fun r => ((e r).val : ℚ)
  have hcode : Function.Injective code := fun a b h =>
    e.injective (Fin.ext (by exact Nat.cast_injective h))
  let c : LocallyConstant K ℚ := ⟨fun y => code ⟨f y, y, rfl⟩, by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    obtain ⟨N, hN, hyN, hc⟩ := f.isLocallyConstant.exists_open y
    exact ⟨N, hN, hyN, fun z hz => congrArg code (Subtype.ext (hc z hz))⟩⟩
  obtain ⟨V, hV, hKV, hVU, c', hc', hcK⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.PCCharts.extend_locallyConstant K U.1 hK U.2 hKU c
  let dec : ℚ → M := Function.extend code (fun r => r.1) (fun _ => Classical.arbitrary M)
  let g : X → M := Function.extend (Subtype.val : V → X) (fun y => dec (c' y))
    (fun _ => Classical.arbitrary M)
  have hg : ∀ (x : X) (hx : x ∈ V), g x = dec (c' ⟨x, hx⟩) := fun x hx =>
    Subtype.val_injective.extend_apply (fun y : V => dec (c' y))
      (fun _ => Classical.arbitrary M) ⟨x, hx⟩
  have hdec : ∀ y : K, dec (c y) = f y := fun y =>
    hcode.extend_apply (fun r : Set.range f => r.1) (fun _ => Classical.arbitrary M)
      ⟨f y, y, rfl⟩
  refine ⟨⟨V, hV⟩, hKV, hVU, g, fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨W, hW, hxW, h⟩ := hc' ⟨x, hx⟩
    refine ⟨W, hW, hxW, fun y hy hyV => ?_⟩
    rw [hg y hyV, hg x hx, h ⟨y, hyV⟩ hy]
  · rw [hg y.1 (hKV y.2), hcK y (hKV y.2), hdec]

/-! ## The finite local structure of the orientation sheaf -/

section Sheaf
variable {X R : Type} [TopologicalSpace X] [CommRing R] (O : GA.OrientationSystem X R)
  (U : Opens X)
  (φ : (HA.restrictOpen O.openModule U).diagram ≅
    (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram)

/-- The part of an open of `X` inside `U`. -/
def inU (W : Opens X) : Opens U :=
  ⟨Subtype.val ⁻¹' W.1, W.2.preimage continuous_subtype_val⟩

theorem inU_sub (W : Opens X) : Subtype.val '' (inU U W).1 ⊆ W.1 :=
  Set.image_preimage_subset _ _

/-- The coordinate of a section of the orientation sheaf in the trivialization over `U`. -/
def coord (W : Opens X) : O.openModule.obj W →ₗ[R] LocallyConstant (inU U W) R :=
  (cEquiv (ModuleCat.of R R) (inU U W)).toLinearMap ∘ₗ (φ.hom.app (op (inU U W))).hom ∘ₗ
    (HA.restrictOpenSection O.openModule U (inU U W) W (inU_sub U W)).hom

theorem coord_res {W W' : Opens X} (i : W' ≤ W) (s : O.openModule.obj W) (y : U)
    (hy : y ∈ inU U W') :
    coord O U φ W' (O.openModule.res W W' i s) ⟨y, hy⟩ =
      coord O U φ W s ⟨y, i hy⟩ := by
  have j : inU U W' ≤ inU U W := fun z hz => i hz
  set x := HA.restrictOpenSection O.openModule U (inU U W) W (inU_sub U W) s with hx
  have h1 : HA.restrictOpenSection O.openModule U (inU U W') W' (inU_sub U W')
        (O.openModule.res W W' i s) =
      HA.restrictOpenSection O.openModule U (inU U W') W ((inU_sub U W').trans i) s :=
    ConcreteCategory.congr_hom (HA.restrictOpenSection_representative
      O.openModule U (inU U W') i (inU_sub U W')) s
  have h2 : (HA.restrictOpen O.openModule U).res (inU U W) (inU U W') j x =
      HA.restrictOpenSection O.openModule U (inU U W') W ((inU_sub U W').trans i) s :=
    ConcreteCategory.congr_hom (HA.restrictOpenSection_res
      O.openModule U j W (inU_sub U W)) s
  have h3 : φ.hom.app (op (inU U W'))
        ((HA.restrictOpen O.openModule U).res (inU U W) (inU U W') j x) =
      (HA.constantOpen (X := U) (ModuleCat.of R R)).res (inU U W) (inU U W') j
        (φ.hom.app (op (inU U W)) x) :=
    ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE j).op) x
  change cval (ModuleCat.of R R) (inU U W') y hy
      (φ.hom.app (op (inU U W')) (HA.restrictOpenSection O.openModule U (inU U W') W'
        (inU_sub U W') (O.openModule.res W W' i s))) =
    cval (ModuleCat.of R R) (inU U W) y (i hy) (φ.hom.app (op (inU U W)) x)
  rw [h1, ← h2, h3]
  exact cval_res (ModuleCat.of R R) j y hy _

theorem coord_bijective {W : Opens X} (hW : W ≤ U) :
    Function.Bijective (coord O U φ W) := by
  have e : img U (inU U W) = W := by
    apply le_antisymm
    · exact inU_sub U W
    · intro x hx
      exact ⟨⟨x, hW hx⟩, hx, rfl⟩
  have i : img U (inU U W) ≤ W := le_of_eq e
  have i' : W ≤ img U (inU U W) := le_of_eq e.symm
  have hres : Function.Bijective (O.openModule.res W (img U (inU U W)) i) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨O.openModule.res (img U (inU U W)) W i', fun a => ?_, fun b => ?_⟩
    · have c := ConcreteCategory.congr_hom (O.openModule.res_comp _ _ _ i i') a
      have d := ConcreteCategory.congr_hom (O.openModule.res_id W) a
      exact c.trans d
    · have c := ConcreteCategory.congr_hom (O.openModule.res_comp _ _ _ i' i) b
      have d := ConcreteCategory.congr_hom (O.openModule.res_id (img U (inU U W))) b
      exact c.trans d
  have hsec : Function.Bijective
      (HA.restrictOpenSection O.openModule U (inU U W) W (inU_sub U W)) := by
    have h := HA.restrictOpenSection_representative O.openModule U (inU U W) i
      (show Subtype.val '' (inU U W).1 ⊆ (img U (inU U W)).1 from subset_rfl)
    rw [← h]
    exact (inverseOpenSection_bijective O.sheaf U (inU U W)).comp hres
  have hφ : Function.Bijective (φ.hom.app (op (inU U W))).hom :=
    (φ.app (op (inU U W))).toLinearEquiv.bijective
  exact (cEquiv (ModuleCat.of R R) (inU U W)).bijective.comp (hφ.comp hsec)

theorem vanishing_empty (W : Opens X) (s : O.openModule.obj W) :
    s ∈ VA.vanishingSubmodule O ∅ W := fun _ _ h => absurd h (Set.not_mem_empty _)

/-- A point of a compactum inside `U`, seen in an open neighbourhood. -/
def inPt (K : KSet X) (hK : K.1 ⊆ U.1) (W : HA.OpenAround K.1) : C(K.1, inU U W.1) :=
  ⟨fun y => ⟨⟨y.1, hK y.2⟩, W.2 y.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The coordinates on the neighbourhoods of a compactum form a cocone. -/
def coordCocone (K : KSet X) (hK : K.1 ⊆ U.1) :
    Cocone (HA.openAroundDiagram (VA.vanishingOpen O ∅) K.1) where
  pt := ModuleCat.of R (LocallyConstant K.1 R)
  ι :=
    { app := fun W => ModuleCat.ofHom
        { toFun := fun s => (coord O U φ W.unop.1 s.1).comap (inPt U K hK W.unop)
          map_add' := fun a b => by
            refine LocallyConstant.ext fun y => ?_
            change coord O U φ W.unop.1 (a.1 + b.1) (inPt U K hK W.unop y) = _
            rw [map_add]
            rfl
          map_smul' := fun r a => by
            refine LocallyConstant.ext fun y => ?_
            change coord O U φ W.unop.1 (r • a.1) (inPt U K hK W.unop y) = _
            rw [map_smul]
            rfl }
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        refine LocallyConstant.ext fun y => ?_
        exact coord_res O U φ (show W.unop.1 ≤ V.unop.1 from leOfHom f.unop) s.1
          ⟨y.1, hK y.2⟩ (W.unop.2 y.2) }

/-- Coordinates of the compact sections of `o_X` on a compactum inside `U`. -/
def compactCoord (K : KSet X) (hK : K.1 ⊆ U.1) :
    (VA.orientationSections O ∅).obj K ⟶ ModuleCat.of R (LocallyConstant K.1 R) :=
  colimit.desc (HA.openAroundDiagram (VA.vanishingOpen O ∅) K.1) (coordCocone O U φ K hK)

theorem compactCoord_germ (K : KSet X) (hK : K.1 ⊆ U.1) (W : Opens X) (hW : K.1 ⊆ W.1)
    (s : (VA.vanishingOpen O ∅).obj W) (y : K.1) :
    compactCoord O U φ K hK (germι (VA.vanishingOpen O ∅) K.1 W hW s) y =
      coord O U φ W s.1 ⟨⟨y.1, hK y.2⟩, hW y.2⟩ := by
  have h : compactCoord O U φ K hK (germι (VA.vanishingOpen O ∅) K.1 W hW s) =
      (coordCocone O U φ K hK).ι.app (op ⟨W, hW⟩) s :=
    ConcreteCategory.congr_hom (colimit.ι_desc (coordCocone O U φ K hK) (op ⟨W, hW⟩)) s
  exact congrArg (fun g : LocallyConstant K.1 R => g y) h

theorem compactCoord_bijective [T2Space X] (K : KSet X) (hK : K.1 ⊆ U.1) :
    Function.Bijective (compactCoord O U φ K hK) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨W, hW, s, rfl⟩ := germ_exists (VA.vanishingOpen O ∅) K.1 z
    let W1 : Opens X := W ⊓ U
    have i1 : W1 ≤ W := inf_le_left
    have hW1 : K.1 ⊆ W1.1 := Set.subset_inter hW hK
    let s1 := (VA.vanishingOpen O ∅).res W W1 i1 s
    have e1 : germι (VA.vanishingOpen O ∅) K.1 W1 hW1 s1 =
        germι (VA.vanishingOpen O ∅) K.1 W hW s := germι_res _ _ i1 hW1 s
    rw [← e1] at hz ⊢
    have hzero : ∀ y : K.1, coord O U φ W1 s1.1 ⟨⟨y.1, hK y.2⟩, hW1 y.2⟩ = 0 := by
      intro y
      rw [← compactCoord_germ O U φ K hK W1 hW1 s1 y, hz]
      rfl
    have ho : IsOpen {a : inU U W1 | coord O U φ W1 s1.1 a = 0} :=
      (coord O U φ W1 s1.1).isLocallyConstant.isOpen_fiber 0
    let W2 : Opens X := img U ⟨Subtype.val ''
        {a : inU U W1 | coord O U φ W1 s1.1 a = 0},
      (inU U W1).2.isOpenMap_subtype_val _ ho⟩
    have i2 : W2 ≤ W1 := by
      rintro _ ⟨y, ⟨a, _, rfl⟩, rfl⟩
      exact a.2
    have hW2 : K.1 ⊆ W2.1 := fun x hx =>
      ⟨⟨x, hK hx⟩, ⟨⟨⟨x, hK hx⟩, hW1 hx⟩, hzero ⟨x, hx⟩, rfl⟩, rfl⟩
    have hW2U : W2 ≤ U := i2.trans inf_le_right
    have e2 : (VA.vanishingOpen O ∅).res W1 W2 i2 s1 = 0 := by
      apply Subtype.ext
      change O.openModule.res W1 W2 i2 s1.1 = 0
      apply (coord_bijective O U φ hW2U).1
      rw [map_zero]
      refine LocallyConstant.ext fun a => ?_
      obtain ⟨y, hy⟩ := a
      have hy' : y.1 ∈ W2 := hy
      obtain ⟨y', ⟨b, hb, rfl⟩, e⟩ := hy'
      have : b.1 = y := Subtype.ext e
      subst this
      exact (coord_res O U φ i2 s1.1 b.1 hy).trans hb
    rw [← germι_res (VA.vanishingOpen O ∅) K.1 i2 hW2 s1, e2, map_zero]
  · intro f
    obtain ⟨V, hKV, hVU, g, hg, hgf⟩ := exists_extension K.2 U hK f
    let g' : LocallyConstant (inU U V) R := ⟨fun a => g a.1.1, by
      rw [IsLocallyConstant.iff_exists_open]
      intro a
      obtain ⟨N, hN, haN, hc⟩ := hg a.1.1 a.2
      exact ⟨(fun b : inU U V => b.1.1) ⁻¹' N,
        hN.preimage (continuous_subtype_val.comp continuous_subtype_val), haN,
        fun b hb => hc _ hb b.2⟩⟩
    obtain ⟨s, hs⟩ := (coord_bijective O U φ hVU).2 g'
    refine ⟨germι (VA.vanishingOpen O ∅) K.1 V hKV ⟨s, vanishing_empty O V s⟩, ?_⟩
    refine LocallyConstant.ext fun y => ?_
    rw [compactCoord_germ]
    change coord O U φ V s ⟨⟨y.1, hK y.2⟩, hKV y.2⟩ = f y
    rw [hs]
    exact hgf y

theorem compactCoord_res (K L : KSet X) (hL : L.1 ⊆ K.1) (hK : K.1 ⊆ U.1)
    (z : (VA.orientationSections O ∅).obj K) (y : L.1) :
    compactCoord O U φ L (hL.trans hK) ((VA.orientationSections O ∅).res K L hL z) y =
      compactCoord O U φ K hK z ⟨y.1, hL y.2⟩ := by
  obtain ⟨W, hW, s, rfl⟩ := germ_exists (VA.vanishingOpen O ∅) K.1 z
  have e : (VA.orientationSections O ∅).res K L hL
      (germι (VA.vanishingOpen O ∅) K.1 W hW s) =
      germι (VA.vanishingOpen O ∅) L.1 W (hL.trans hW) s :=
    ConcreteCategory.congr_hom
      (HA.aroundRes_ι (VA.vanishingOpen O ∅) hL (op ⟨W, hW⟩)) s
  rw [e, compactCoord_germ, compactCoord_germ]

end Sheaf

theorem orientation_finiteLocalSheaf {X R : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [CommRing R] (O : GA.OrientationSystem X R) :
    DR.finiteLocalSheaf (VA.orientationSections O ∅) := by
  refine ⟨(ImplicitAtlas.Full.XP.SheafImages.sheaf_equivalence (R := R) (X := X)).1 _
    (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.vanishingOpen_sheaf O ∅), ?_⟩
  intro x
  obtain ⟨U, hx, ⟨φ⟩⟩ := O.rankOne x
  let c : R ≃ₗ[R] (Fin 1 → R) := (LinearEquiv.funUnique (Fin 1) R R).symm
  let E : ∀ K : KSet X, K.1 ⊆ U.1 →
      ((VA.orientationSections O ∅).obj K ≃ₗ[R] LocallyConstant K.1 R) := fun K hK =>
    LinearEquiv.ofBijective (compactCoord O U φ K hK).hom (compactCoord_bijective O U φ K hK)
  let C : ∀ A : Type, ∀ [TopologicalSpace A], LocallyConstant A R ≃ₗ[R]
      LocallyConstant A (Fin 1 → R) := fun A _ =>
    { toFun := fun f => f.map c
      invFun := fun f => f.map c.symm
      map_add' := fun a b => LocallyConstant.ext fun y => map_add c (a y) (b y)
      map_smul' := fun r a => LocallyConstant.ext fun y => map_smul c r (a y)
      left_inv := fun a => LocallyConstant.ext fun y => c.symm_apply_apply (a y)
      right_inv := fun a => LocallyConstant.ext fun y => c.apply_symm_apply (a y) }
  refine ⟨U.1, 1, U.2, hx, fun K hK => (E K hK).trans (C K.1), ?_⟩
  intro K L hL hK z y
  exact congrArg c (compactCoord_res O U φ K L hL hK z y)

/-! ## The trace `[E] ↦ 1` -/

theorem exists_trace (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0, 0} ι) (hu : GA.UnitsAt L R) :
    ∃ τ : (VA.vectorMinus R L Finset.univ).homology 0 →ₗ[R] R, VA.IsObstructionTrace R L τ := by
  have hv := (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass
    R ι L Finset.univ) hu
  obtain ⟨x0, hx0, huniq⟩ := hv.1
  let e1 : R ≃ₗ[R] (VA.vectorChains R L Finset.univ).homology (GA.dimE L Finset.univ) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ x0) (hv.2.1 x0 hx0)
  let e2 : (VA.vectorChains R L Finset.univ).homology (GA.dimE L Finset.univ) ≃ₗ[R]
      (VA.vectorMinus R L Finset.univ).homology 0 :=
    ((VA.vectorChains R L Finset.univ).extendHomologyIso
      (ImplicitAtlas.chainIndex (GA.dimE L Finset.univ : ℤ))
      (VA.vector_top_index L)).symm.toLinearEquiv
  refine ⟨(e1.trans e2).symm.toLinearMap, fun x hx => ?_⟩
  have h : (e1.trans e2) 1 = VA.vectorTop R L x := by
    rw [huniq x hx]
    change e2 ((1 : R) • x0) = e2 x0
    rw [one_smul]
  change (e1.trans e2).symm (VA.vectorTop R L x) = 1
  rw [← h, LinearEquiv.symm_apply_apply]

/-! ## The statement -/

theorem proved : ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
    ImplicitAtlas.Full.SA.VirtualInputStatement A R h O := by
  intro R _ X _ _ _ ι _ _ d A h O hlo e he
  have u := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    ι X d A R
  obtain ⟨j, hj, -⟩ :=
    (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification
      A R h O hlo u e he).1
  obtain ⟨τ, hτ⟩ := exists_trace R A.lab h
  exact ⟨⟨u, e, he, j, hj, τ, hτ, A.boundary_closed, orientation_finiteLocalSheaf O⟩, rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput
