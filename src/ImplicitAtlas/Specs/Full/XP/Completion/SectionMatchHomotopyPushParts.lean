import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowPertParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.Basic

/-!
# Subgoals for `XT3_SHADOW_PERT_HOMOTOPY_PUSH`

Nerve-pairing route to the invariance of the pushed canonical Steenrod virtual classes of Pardon,
arXiv:1309.2370v6, Prop. 5.3.4, under section homotopies.

1. `SteenrodNerveDetectionStatement`: a Steenrod homology class (Def. A.9.9) vanishes as soon as
   every nerve cocycle of every partition vanishes on its constant-chain coordinate.
2. `SectionMatchNervePairingStatement`: on a nerve cocycle `c`, the canonical Steenrod class of
   the choice data pairs, up to a universal sign, to the value of the virtual fundamental class
   functional (Def. 5.1.1) on the Čech class `c · gen` of the closed nerve cover.
3. `SectionMatchNerveHomotopyStatement`: these values of the virtual fundamental class functional
   agree for the two ends of a section homotopy.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core

/-! ## Coordinates of Steenrod chains on one nerve -/

section Coordinates

variable {X : Type} [TopologicalSpace X]

/-- The coordinates of a Steenrod chain at the constant chain of partitions `P`, as a chain of the
nerve of `P`. -/
def evalCoord (P : Pieces X) (d : ℕ)
    (y : (derivedLimit (nerveSystem ℚ X)).X (-(d : ℤ))) : NerveGroup ℚ P d :=
  nerveCoordinates ℚ P d
    (((nerveComplex ℚ P).XIsoOfEq
        (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp)).hom.hom
      (limitCoordinates (nerveSystem ℚ X) (-(d : ℤ)) y 0 ⟨fun _ => P, monotone_const⟩))

end Coordinates

/-! ## The closed cover of a partition and the Čech cochain of a nerve cocycle -/

section Cover

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- The pieces of `P`, listed in the order which orients the nerve chains. -/
def nerveEnum (P : Pieces X) : Fin P.parts.card ≃ ↥P.parts :=
  (@monoEquivOfFin ↥P.parts _ (nerveOrder P) P.parts.card (Fintype.card_coe _)).toEquiv

/-- The finite compact cover by the closures of the pieces of `P`. -/
def nerveCover (P : Pieces X) : CompactCover X P.parts.card where
  piece i := ⟨closure (nerveEnum P i).val, isClosed_closure.isCompact⟩
  cover x := by
    obtain ⟨E, hE, hx⟩ := P.covers x
    obtain ⟨i, hi⟩ := (nerveEnum P).surjective ⟨E, hE⟩
    refine ⟨i, ?_⟩
    show x ∈ closure (nerveEnum P i).val
    rw [hi]
    exact subset_closure hx

/-- The nerve simplex of a set of indices whose closed pieces have a common point. -/
def cechFace (P : Pieces X) (d : ℕ) (T : Finset (Fin P.parts.card)) (hT : T.card = d + 1)
    (h : ∃ x : X, ∀ i ∈ T, x ∈ closure (nerveEnum P i).val) : nerveFaces P d :=
  ⟨T.map (nerveEnum P).toEmbedding, by rw [Finset.card_map, hT], by
    obtain ⟨x, hx⟩ := h
    refine ⟨x, fun E hE => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hE
    exact hx i hi⟩

open Classical in
/-- The value of a nerve cochain on a Čech simplex of the closed cover. -/
def cechValue (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (T : Finset (Fin P.parts.card)) (hT : T.card = d + 1) : ℚ :=
  if h : ∃ x : X, ∀ i ∈ T, x ∈ closure (nerveEnum P i).val then
    c (Finsupp.single (cechFace P d T hT h) 1)
  else 0

/-- `x` is the Čech cochain `c · g` of the closed nerve cover of `P`, in total degree `q = d`. -/
def NerveRepresents (P : Pieces X) (G : HA.CompactModule ℚ X)
    (g : G.obj ⟨Set.univ, isCompact_univ⟩) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (q : ℤ) (hq : q = (d : ℤ))
    (x : (HA.CompactCech.compactTotal (nerveCover P) (HA.CompactCech.moduleKComplex G)).X q) : Prop :=
  ∀ T : {T : Finset (Fin P.parts.card) // T.card = d + 1},
    (show HA.CompactCech.CechGraded (nerveCover P) (HA.CompactCech.moduleKComplex G) q from x) d T =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (G.obj ((nerveCover P).overlap T.val)) (q - (d : ℤ)) (by omega)).inv.hom
        (cechValue P d c T.val T.property •
          (G.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
            (show ((nerveCover P).overlap T.val).1 ⊆ Set.univ from Set.subset_univ _)).hom g)

/-- The Čech class in the direct limit over finite compact covers of a cocycle on the nerve
cover. -/
def nerveCechClass (P : Pieces X) (F : HA.KComplex ℚ X) (q : ℤ)
    (x : (HA.CompactCech.compactTotal (nerveCover P) F).cycles q) :
    HA.CompactCech.compactCechH F q :=
  (HA.CompactCech.refinementRelations F q).mkQ
    (HA.CompactCech.coverIn F q (nerveCover P)
      (((HA.CompactCech.compactTotal (nerveCover P) F).homologyπ q).hom x))

end Cover

/-! ## The generator as a section vanishing on the (empty) boundary -/

section Generator

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
  {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
  {ι : Type} [DecidableEq ι] [Fintype ι]
  {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
  [CompactSpace ↥A.toGA.boundary]

/-- The generator of the choice data, viewed in the coefficients relative to the boundary. The
boundary of a section atlas is empty. -/
def boundaryGen (D : SectionMatchChoice oB oE s A) :
    (VA.orientationSections D.O A.toGA.boundary).obj ⟨Set.univ, isCompact_univ⟩ :=
  ((HA.alphaToCompactMap (VA.coeffInclusion D.O
      (show A.toGA.boundary ⊆ (∅ : Set ↥(VFC.zeros s)) by
        rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.boundary_eq_empty
          A]))).app (op ⟨Set.univ, isCompact_univ⟩)).hom D.gen

end Generator

/-! ## The three subgoals -/

/-- **Detection on nerves.** A Steenrod homology class whose constant-chain coordinates are
annihilated by all nerve cocycles of all partitions vanishes. -/
def SteenrodNerveDetectionStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (d : ℕ)
    (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ))),
    (∀ (P : Pieces X) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ), c ∘ₗ nerveBoundary ℚ P d = 0 →
        c (evalCoord P d (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y)) = 0) →
      ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y = 0

/-- **Nerve pairing.** The canonical Steenrod class pairs with a nerve cocycle `c` to the value of
the virtual fundamental class functional on the Čech class of `c · gen`, up to a universal sign. -/
def SectionMatchNervePairingStatement : Prop :=
  ∃ sign : ℕ → ℕ → ℤˣ,
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)),
    VFC.orientedPair oB oE →
    ∀ (ι : Type) [DecidableEq ι] [Fintype ι]
      (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
      (A : SectionDataAtlas s ι) [CompactSpace ↥A.toGA.boundary]
      (D : SectionMatchChoice oB oE s A) (d : ℕ) (hdr : d + r = n)
      (hq : (n : ℤ) - r = (d : ℤ))
      (v : HA.CompactCech.compactCechH (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) →ₗ[ℚ] ℚ),
      VA.IsVFCWith A.toGA ℚ D.h' D.O D.e v →
      ∀ (P : Pieces ↥(VFC.zeros s)) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ),
        c ∘ₗ nerveBoundary ℚ P d = 0 →
        ∀ (y : (derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).cycles (-(d : ℤ))),
          ((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).homologyπ (-(d : ℤ))).hom y =
            D.z d hdr →
          ∀ (x : (HA.CompactCech.compactTotal (nerveCover P)
              (VA.orientationComplex D.O A.toGA.boundary)).cycles ((n : ℤ) - r)),
            NerveRepresents P (VA.orientationSections D.O A.toGA.boundary) (boundaryGen D) d c
              ((n : ℤ) - r) hq
              (((HA.CompactCech.compactTotal (nerveCover P)
                (VA.orientationComplex D.O A.toGA.boundary)).iCycles ((n : ℤ) - r)).hom x) →
            c (evalCoord P d
                (((derivedLimit (nerveSystem ℚ ↥(VFC.zeros s))).iCycles (-(d : ℤ))).hom y)) =
              ((sign n r : ℤ) : ℚ) *
                v (nerveCechClass P (VA.orientationComplex D.O A.toGA.boundary) ((n : ℤ) - r) x)

/-- **Homotopy invariance on nerves.** For a section homotopy with compact zero track in `L`, the
virtual fundamental class functionals of the two ends take the same value on the Čech classes of
the pullbacks of a nerve cocycle of `L`. -/
def SectionMatchNerveHomotopyStatement : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)),
    VFC.orientedPair oB oE →
    ∀ (ι₁ ι₂ : Type) [DecidableEq ι₁] [Fintype ι₁] [DecidableEq ι₂] [Fintype ι₂]
      (s₁ s₂ : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s₁)] [CompactSpace ↥(VFC.zeros s₂)]
      (A₁ : SectionDataAtlas s₁ ι₁) [CompactSpace ↥A₁.toGA.boundary]
      (A₂ : SectionDataAtlas s₂ ι₂) [CompactSpace ↥A₂.toGA.boundary]
      (D₁ : SectionMatchChoice oB oE s₁ A₁) (D₂ : SectionMatchChoice oB oE s₂ A₂)
      (d : ℕ) (_hdr : d + r = n) (hq : (n : ℤ) - r = (d : ℤ))
      (H : SectionHomotopy r E),
      (∀ x : B, H.val (x, 0) = s₁ x) →
      (∀ x : B, H.val (x, 1) = s₂ x) →
      compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r) →
      ∀ (L : Set B), IsCompact L →
        (∀ y : B × ℝ, y.2 ∈ Set.Icc (0 : ℝ) 1 →
          H.toMap r y ∈ zeroSectionSet r (E := E) → y.1 ∈ L) →
        ∀ (h1L : VFC.zeros s₁ ⊆ L) (h2L : VFC.zeros s₂ ⊆ L)
          (v₁ : HA.CompactCech.compactCechH (VA.orientationComplex D₁.O A₁.toGA.boundary) ((n : ℤ) - r)
            →ₗ[ℚ] ℚ)
          (v₂ : HA.CompactCech.compactCechH (VA.orientationComplex D₂.O A₂.toGA.boundary) ((n : ℤ) - r)
            →ₗ[ℚ] ℚ),
          VA.IsVFCWith A₁.toGA ℚ D₁.h' D₁.O D₁.e v₁ →
          VA.IsVFCWith A₂.toGA ℚ D₂.h' D₂.O D₂.e v₂ →
          ∀ (P : Pieces ↥L) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ), c ∘ₗ nerveBoundary ℚ P d = 0 →
            ∀ (x₁ : (HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl h1L) P))
                (VA.orientationComplex D₁.O A₁.toGA.boundary)).cycles ((n : ℤ) - r))
              (x₂ : (HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl h2L) P))
                (VA.orientationComplex D₂.O A₂.toGA.boundary)).cycles ((n : ℤ) - r)),
              NerveRepresents (Pieces.comap (VFC.incl h1L) P)
                (VA.orientationSections D₁.O A₁.toGA.boundary) (boundaryGen D₁) d
                (c ∘ₗ nerveMap ℚ (NerveArrow.pull (VFC.incl h1L) P) d) ((n : ℤ) - r) hq
                (((HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl h1L) P))
                  (VA.orientationComplex D₁.O A₁.toGA.boundary)).iCycles ((n : ℤ) - r)).hom x₁) →
              NerveRepresents (Pieces.comap (VFC.incl h2L) P)
                (VA.orientationSections D₂.O A₂.toGA.boundary) (boundaryGen D₂) d
                (c ∘ₗ nerveMap ℚ (NerveArrow.pull (VFC.incl h2L) P) d) ((n : ℤ) - r) hq
                (((HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl h2L) P))
                  (VA.orientationComplex D₂.O A₂.toGA.boundary)).iCycles ((n : ℤ) - r)).hom x₂) →
              v₁ (nerveCechClass (Pieces.comap (VFC.incl h1L) P)
                  (VA.orientationComplex D₁.O A₁.toGA.boundary) ((n : ℤ) - r) x₁) =
                v₂ (nerveCechClass (Pieces.comap (VFC.incl h2L) P)
                  (VA.orientationComplex D₂.O A₂.toGA.boundary) ((n : ℤ) - r) x₂)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
end
