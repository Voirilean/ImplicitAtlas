import ImplicitAtlas.Specs.Full.GW.GWClass
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.VA.OrientedComparison

/-!
# Actual Čech pullback and Gromov–Witten pushforward (Pardon Def. 9.3.1, A.4.21)

Constructs the constant rational compact-set complex `constRationalComplex Y` on a compact
Hausdorff target `Y`, the canonical Čech cohomology pullback `actualPullback` along any
continuous map `f : C(M, Y)` twisted by a global orientation trivialization
`θ : ℚ_M → O.openModule` on a boundaryless space (`B = ∅`), and the resulting Gromov–Witten
pushforward functional `actualGWClass`.  Unlike a free linear map `pull`, `actualPullback` is
canonically determined by `f` and `θ` via `HA.CompactCech.pullback` and
`HA.CompactCech.coefficient`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section

namespace ImplicitAtlas.Full.GW

section ActualPullback

/-- The constant rational compact-set module `α(ℚ_Y)` on a topological space `Y`. -/
def constCompact (Y : Type) [TopologicalSpace Y] : HA.CompactModule ℚ Y :=
  HA.alphaToCompact (HA.constantOpen (X := Y) (ModuleCat.of ℚ ℚ))

/-- The constant rational compact-set cochain complex in degree zero on `Y`, whose compact Čech
cohomology `HA.compactCechH (constRationalComplex Y) d` is `Ȟ^d(Y; ℚ)`. -/
def constRationalComplex (Y : Type) [TopologicalSpace Y] : HA.KComplex ℚ Y :=
  HA.CompactCech.moduleKComplex (constCompact Y)

section MapPull
variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] (f : C(M, Y))

/-- Preimage of an open neighbourhood of `S` is an open neighbourhood of `f ⁻¹' S`. -/
def openAroundPreimage (S : Set Y) : HA.OpenAround S →o HA.OpenAround (f ⁻¹' S) where
  toFun U := ⟨⟨f ⁻¹' U.1.1, U.1.2.preimage f.continuous⟩, Set.preimage_mono U.2⟩
  monotone' _ _ h := show (f ⁻¹' _) ⊆ (f ⁻¹' _) from Set.preimage_mono h

/-- Canonical map on stalks of the constant presheaf induced by a continuous map `f : C(M, Y)`. -/
def constStalkPull (x : M) :
    HA.openStalk (HA.constantPresheaf (X := Y) (ModuleCat.of ℚ ℚ)) (f x) ⟶
      HA.openStalk (HA.constantPresheaf (X := M) (ModuleCat.of ℚ ℚ)) x :=
  colimit.desc (HA.openAroundDiagram (HA.constantPresheaf (X := Y) (ModuleCat.of ℚ ℚ)) {f x})
    { pt := HA.openStalk (HA.constantPresheaf (X := M) (ModuleCat.of ℚ ℚ)) x
      ι :=
        { app := fun U =>
            colimit.ι (HA.openAroundDiagram (HA.constantPresheaf (X := M) (ModuleCat.of ℚ ℚ)) {x})
              (op ⟨⟨f ⁻¹' U.unop.1.1, U.unop.1.2.preimage f.continuous⟩,
                Set.singleton_subset_iff.mpr (U.unop.2 (Set.mem_singleton (f x)))⟩)
          naturality := by
            intro U V i
            let U' : HA.OpenAround ({x} : Set M) :=
              ⟨⟨f ⁻¹' U.unop.1.1, U.unop.1.2.preimage f.continuous⟩,
                Set.singleton_subset_iff.mpr (U.unop.2 (Set.mem_singleton (f x)))⟩
            let V' : HA.OpenAround ({x} : Set M) :=
              ⟨⟨f ⁻¹' V.unop.1.1, V.unop.1.2.preimage f.continuous⟩,
                Set.singleton_subset_iff.mpr (V.unop.2 (Set.mem_singleton (f x)))⟩
            have hle : V' ≤ U' :=
              show (f ⁻¹' V.unop.1.1) ⊆ (f ⁻¹' U.unop.1.1) from
                Set.preimage_mono (show V.unop.1.1 ⊆ U.unop.1.1 from leOfHom i.unop)
            have hw := colimit.w
              (HA.openAroundDiagram (HA.constantPresheaf (X := M) (ModuleCat.of ℚ ℚ)) {x})
              (homOfLE hle).op
            simpa [HA.openAroundDiagram, HA.ModuleDiagram.along, HA.ModuleDiagram.diagram,
              HA.constantPresheaf] using hw } }

theorem constStalkPull_germ (U : Opens Y) (x : M) (hx : f x ∈ U) (a : ℚ) :
    constStalkPull f x
        (HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of ℚ ℚ)) U (f x) hx a) =
      HA.openGerm (HA.constantPresheaf (X := M) (ModuleCat.of ℚ ℚ))
        ⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩ x hx a := by
  have h : HA.openGerm (HA.constantPresheaf (X := Y) (ModuleCat.of ℚ ℚ)) U (f x) hx ≫
      constStalkPull f x =
    HA.openGerm (HA.constantPresheaf (X := M) (ModuleCat.of ℚ ℚ))
      ⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩ x hx := by
    unfold constStalkPull HA.openGerm
    exact colimit.ι_desc _ (op (⟨U, Set.singleton_subset_iff.mpr hx⟩ : HA.OpenAround {f x}))
  exact ConcreteCategory.congr_hom h a

/-- Pullback of sections of the constant sheaf `ℚ_Y → f_* ℚ_M`. -/
def constOpenPullApp (U : Opens Y) :
    (HA.constantOpen (X := Y) (ModuleCat.of ℚ ℚ)).obj U ⟶
      (HA.directOpen f (HA.constantOpen (X := M) (ModuleCat.of ℚ ℚ))).obj U :=
  ModuleCat.ofHom
    { toFun := fun s =>
        ⟨fun x => constStalkPull f x.val (s.val ⟨f x.val, x.property⟩), by
          intro x
          obtain ⟨V, hfx, a, ha⟩ := s.property ⟨f x.val, x.property⟩
          refine ⟨⟨f ⁻¹' V.1, V.2.preimage f.continuous⟩, hfx, a, ?_⟩
          intro y hy
          dsimp only
          rw [ha ⟨f y.val, y.property⟩ hy]
          exact constStalkPull_germ f V y.val hy a⟩
      map_add' := fun s t => by
        apply Subtype.ext
        funext x
        exact map_add (constStalkPull f x.val).hom _ _
      map_smul' := fun r s => by
        apply Subtype.ext
        funext x
        exact map_smul (constStalkPull f x.val).hom r _ }

/-- Natural morphism `ℚ_Y → f_* ℚ_M` of open-set sheaves. -/
def constOpenPull :
    (HA.constantOpen (X := Y) (ModuleCat.of ℚ ℚ)).Hom
      (HA.directOpen f (HA.constantOpen (X := M) (ModuleCat.of ℚ ℚ))) where
  app U := constOpenPullApp f U.unop
  naturality _ _ _ := rfl

/-- Canonical morphism `α(f_* F) → f_* (α F)` on compact sets: preimages of open neighbourhoods of
`K` are open neighbourhoods of `f ⁻¹' K`. -/
def alphaDirectMap (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : HA.OpenModule ℚ M) :
    (HA.alphaToCompact (HA.directOpen f F)).Hom (HA.directCompact f hf (HA.alphaToCompact F)) where
  app K :=
    colimit.desc (HA.openAroundDiagram (HA.directOpen f F) K.unop.1)
      { pt := HA.aroundSections F (f ⁻¹' K.unop.1)
        ι :=
          { app := fun U =>
              colimit.ι (HA.openAroundDiagram F (f ⁻¹' K.unop.1))
                (op (openAroundPreimage f K.unop.1 U.unop))
            naturality := by
              intro U V i
              have hw := colimit.w (HA.openAroundDiagram F (f ⁻¹' K.unop.1))
                (homOfLE ((openAroundPreimage f K.unop.1).monotone (leOfHom i.unop))).op
              simpa [HA.openAroundDiagram, HA.directOpen, HA.ModuleDiagram.along,
                HA.ModuleDiagram.diagram] using hw } }
  naturality K L i := by
    apply colimit.hom_ext
    intro U
    dsimp only
    change (colimit.ι (HA.openAroundDiagram (HA.directOpen f F) K.unop.1) U ≫
        HA.aroundRes (HA.directOpen f F) (leOfHom i.unop)) ≫ _ =
      (colimit.ι (HA.openAroundDiagram (HA.directOpen f F) K.unop.1) U ≫ _) ≫
        HA.aroundRes F (Set.preimage_mono (leOfHom i.unop))
    rw [HA.aroundRes_ι, colimit.ι_desc, colimit.ι_desc, HA.aroundRes_ι]
    rfl

end MapPull

section Trivialization
variable {M : Type} [TopologicalSpace M] (O : GA.OrientationSystem M ℚ)

/-- When `B = ∅`, every section of `O` vacuously vanishes on `B`, yielding a canonical morphism
`O.openModule → VA.vanishingOpen O B`. -/
def toVanishingEmpty {B : Set M} (hB : B = ∅) :
    O.openModule.Hom (VA.vanishingOpen O B) where
  app U := ModuleCat.ofHom
    { toFun := fun a => ⟨a, fun _ _ hx => by rw [hB] at hx; exact hx.elim⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

end Trivialization

section ActualGW
variable {M Y : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- The coefficient K-arrow `constRationalComplex Y → f_* (VA.orientationComplex O B)` induced by
a continuous map `f : C(M, Y)` and a global orientation trivialization `θ : ℚ_M → O.openModule`
when `B = ∅`. -/
def tautCoeffArrow (f : C(M, Y)) (O : GA.OrientationSystem M ℚ) {B : Set M} (hB : B = ∅)
    (θ : (HA.constantOpen (X := M) (ModuleCat.of ℚ ℚ)).Hom O.openModule) :
    HA.KArrow (constRationalComplex Y)
      (HA.directK f (HA.CompactCech.preimage_isCompact f) (VA.orientationComplex O B)) :=
  let preK : KSet Y →o KSet M :=
    ⟨fun L => ⟨f ⁻¹' L.1, HA.CompactCech.preimage_isCompact f L⟩,
      fun _ _ h => show (f ⁻¹' _) ⊆ (f ⁻¹' _) from Set.preimage_mono h⟩
  HA.CompactCech.moduleKArrow
    (HA.alphaToCompactMap (constOpenPull f) ≫
      alphaDirectMap f (HA.CompactCech.preimage_isCompact f)
        (HA.constantOpen (X := M) (ModuleCat.of ℚ ℚ)) ≫
      HA.ModuleDiagram.alongMap preK (HA.alphaToCompactMap (θ ≫ toVanishingEmpty O hB)))

/-- **Definition 9.3.1 (actual pullback, A.4.21)**: the rational Čech cohomology pullback
`Ȟ^d(Y; ℚ) → Ȟ^d(M; o_M)` canonically determined by a continuous map `f : C(M, Y)` and a global
orientation trivialization `θ : ℚ_M → O.openModule` on a boundaryless space (`B = ∅`). -/
def actualPullback (f : C(M, Y)) (O : GA.OrientationSystem M ℚ) {B : Set M} (hB : B = ∅)
    (θ : (HA.constantOpen (X := M) (ModuleCat.of ℚ ℚ)).Hom O.openModule) (d : ℤ) :
    HA.compactCechH (constRationalComplex Y) d →ₗ[ℚ]
      HA.compactCechH (VA.orientationComplex O B) d :=
  (HA.CompactCech.pullback f (VA.orientationComplex O B) d).comp
    (HA.CompactCech.coefficient (tautCoeffArrow f O hB θ) d)

/-- **Definition 9.3.1 (9.3.1)**: the Gromov–Witten rational homology class as the pushforward of
the virtual fundamental class functional `v` along the actual pullback `actualPullback f O hB θ d`. -/
def actualGWClass (f : C(M, Y)) (O : GA.OrientationSystem M ℚ) {B : Set M} (hB : B = ∅)
    (θ : (HA.constantOpen (X := M) (ModuleCat.of ℚ ℚ)).Hom O.openModule) {d : ℤ}
    (v : HA.compactCechH (VA.orientationComplex O B) d →ₗ[ℚ] ℚ) :
    HA.compactCechH (constRationalComplex Y) d →ₗ[ℚ] ℚ :=
  LinearMap.comp v (actualPullback f O hB θ d)

section ActualLaws
variable (f : C(M, Y)) (O : GA.OrientationSystem M ℚ) {B : Set M} (hB : B = ∅)
  (θ : (HA.constantOpen (X := M) (ModuleCat.of ℚ ℚ)).Hom O.openModule) {d : ℤ}
  (v : HA.compactCechH (VA.orientationComplex O B) d →ₗ[ℚ] ℚ)

theorem actualGWClass_apply (η : HA.compactCechH (constRationalComplex Y) d) :
    actualGWClass f O hB θ v η = v (actualPullback f O hB θ d η) := rfl

@[simp] theorem actualGWClass_add (a b : HA.compactCechH (constRationalComplex Y) d) :
    actualGWClass f O hB θ v (a + b) = actualGWClass f O hB θ v a + actualGWClass f O hB θ v b :=
  map_add _ _ _

@[simp] theorem actualGWClass_smul (r : ℚ) (a : HA.compactCechH (constRationalComplex Y) d) :
    actualGWClass f O hB θ v (r • a) = r • actualGWClass f O hB θ v a :=
  map_smul _ _ _

@[simp] theorem actualGWClass_zero : actualGWClass f O hB θ v 0 = 0 := map_zero _

theorem actualGWClass_smul_vfc (r : ℚ) :
    actualGWClass f O hB θ (r • v) = r • actualGWClass f O hB θ v :=
  LinearMap.smul_comp _ _ _

@[simp] theorem actualGWClass_zero_vfc :
    actualGWClass f O hB θ (0 : HA.compactCechH (VA.orientationComplex O B) d →ₗ[ℚ] ℚ) = 0 := by
  simp [actualGWClass]

end ActualLaws

end ActualGW

section GWAtlasHelpers
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- The canonical bijection from the empty-index chart space `ChartSpace data β hs ∅` of a
Gromov–Witten thickening family to the moduli space `StableMapSpace J β g n`. -/
def chartToStableMap {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}
    {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)) :
    ChartSpace data β hs ∅ ≃ StableMapSpace J β g n :=
  (chartPt data β hs ∅).trans (emptyEquiv (J := J) (β := β) (α := FinFam data ∅))

/-- The Gromov–Witten implicit atlas `gwAtlas` of §9.2 has empty boundary (`∂M̄^β_{g,n}(X) = ∅`). -/
theorem gwAtlas_boundary_eq_empty {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}
    {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    {τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)}
    (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I)) (h : ChartLaws data β hs τ)
    (hst : ForgetStableStatement data β) (hb : ForgetBijection hst)
    (hf : FootLaws data β hs h hst hb) (d : ℤ)
    (hA : AtlasLaws data β hs h (gwFootprints data β hs h hst hb hf) d)
    (hc : Covering data β hst) (hcompact : @CompactSpace _ (chartTop data β hs τ ∅)) :
    letI := chartTop data β hs τ ∅
    haveI := hcompact
    haveI := h.t2 ∅
    (gwAtlas data β hs h hst hb hf d hA hc hcompact).boundary = ∅ := by
  letI := chartTop data β hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  ext x
  simp only [GA.Atlas.boundary, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hx

end GWAtlasHelpers

end ActualPullback
end ImplicitAtlas.Full.GW
end
