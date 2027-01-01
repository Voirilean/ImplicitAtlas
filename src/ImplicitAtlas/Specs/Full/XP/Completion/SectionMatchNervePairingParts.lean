import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchHomotopyPushParts
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.Flat

/-!
# Subgoals for `XT3_SHADOW_PERT_HOMOTOPY_PUSH_NERVE_PAIR`

Three mutually independent statements whose combination gives
`SectionMatchNervePairingStatement` (Pardon, arXiv:1309.2370v6, Prop. 5.3.4, through the
derived-duality description of the virtual class, Def. 5.4.2 and Lemma A.9.12).

Fix a cochain `c` on the degree `d` nerve of a partition `P`, a section `g` of the coefficient
K-presheaf, and a refinement `P'` of both `P` and the adapted partition of the duality data on
whose closed pieces `g` is constant in the frames. `bChain` is the sum, over the degree `d`
simplices `T` of the nerve of `P'`, of `c (refine_* T)` times the generator of (A.9.17) carried
by `g` on the face `T`.

* `VirtualFunctionalOnCechStatement`: the virtual fundamental class functional on the Čech class
  coming from `H⁰_vir(- rel ∂)` is the trace of the virtual pushforward.
* `CechComparisonStatement`: there is a natural comparison from rigid Čech cohomology to compact
  Čech cohomology, and it sends the image of `bChain` to the Čech class of `c · g` on the closed
  nerve cover of `P`, up to a sign depending only on `d`.
* `DualityOnGeneratorStatement`: `bChain` is a cocycle, and the duality evaluates a Steenrod
  cycle on it to `c` of the constant-chain coordinate of the corresponding class with rational
  coefficients, up to a sign depending only on `d`.

The second and third statements are existential in their signs, chosen before every space and
every piece of data: `CechComparisonAt ε` and `DualityOnGeneratorAt ε` are the same statements
with the sign function `ε` exposed.  The expected values are `1` and `chainSign (-d)`; they have
only been computed on paper.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

/-- `ℚ` as a module over itself, written with exactly the instances that
`VirtualResolution` carries for its coefficient module, so that the two match syntactically. -/
scoped notation "ℚmod" =>
  (@ModuleCat.of ℚ (@CommRing.toRing ℚ Rat.commRing) ℚ
    (@LieRing.toAddCommGroup ℚ (@LieRing.ofAssociativeRing ℚ (@CommRing.toRing ℚ Rat.commRing)))
    (@LieAlgebra.toModule ℚ ℚ Rat.commRing
      (@LieRing.ofAssociativeRing ℚ (@CommRing.toRing ℚ Rat.commRing))
      (@LieAlgebra.ofAssociativeAlgebra ℚ (@CommRing.toRing ℚ Rat.commRing) ℚ Rat.commRing
        (@Algebra.id ℚ (@CommRing.toCommSemiring ℚ Rat.commRing)))))

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
  (IsGenerator kappaIso)

/-! ## The dual chain carried by a nerve cochain -/

section Chain

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod)

/-- The restriction of a global section to a face of the closed cover of a refinement. -/
def faceRes (g : F.obj ⟨Set.univ, isCompact_univ⟩) (P' : S.B.Refines)
    (T : Finset (PieceLabel P'.val)) : F.obj (pieceFace P'.val T) :=
  (F.res ⟨Set.univ, isCompact_univ⟩ (pieceFace P'.val T)
    (show (pieceFace P'.val T).1 ⊆ Set.univ from Set.subset_univ _)).hom g

/-- The section is constant in the frames on every closed piece of `P'`. -/
def ConstantOnPieces (g : F.obj ⟨Set.univ, isCompact_univ⟩) (P' : S.B.Refines) : Prop :=
  ∀ v : PieceLabel P'.val, faceRes S g P' {v} ∈ S.frames.sections (pieceFace P'.val {v})

/-- Constancy on pieces gives constancy on every nonempty set of pieces. -/
theorem faceRes_mem {g : F.obj ⟨Set.univ, isCompact_univ⟩} {P' : S.B.Refines}
    (hsec : ConstantOnPieces S g P') (T : Finset (PieceLabel P'.val)) (hT : T.Nonempty) :
    faceRes S g P' T ∈ S.frames.sections (pieceFace P'.val T) := by
  obtain ⟨v, hv⟩ := hT
  have h : (pieceFace P'.val T).1 ⊆ (pieceFace P'.val {v}).1 := by
    intro x hx
    rw [mem_pieceFace] at hx ⊢
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact hx _ hv
  have e : (F.res (pieceFace P'.val {v}) (pieceFace P'.val T) h).hom (faceRes S g P' {v}) =
      faceRes S g P' T := by
    unfold faceRes
    rw [← ModuleCat.comp_apply, F.res_comp]
  rw [← e]
  exact (S.frames.res (pieceFace P'.val {v}) (pieceFace P'.val T) h ⟨_, hsec v⟩).2

/-- The value of `c` on the image in the nerve of `P` of a simplex of the nerve of `P'`. -/
def faceValue (P : Pieces X) (P' : S.B.Refines) (hP : P ≤ P'.val) (d : ℕ)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (T : {T : Finset (PieceLabel P'.val) // T.card = d + 1}) : ℚ :=
  open Classical in
  if h : ∃ x : X, x ∈ (pieceFace P'.val T.val).1 then
    c (nerveMap ℚ (NerveArrow.refine hP) d
      (Finsupp.single (nerveFace P'.val T h.choose h.choose_spec) 1))
  else 0

/-- The sum of the generators of (A.9.17) weighted by the values of `c`, in degree `- -d`. -/
def bRaw (g : F.obj ⟨Set.univ, isCompact_univ⟩) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (P' : S.B.Refines) (hP : P ≤ P'.val)
    (hsec : ConstantOnPieces S g P') : (complex917 S.B S.frames).X (- -(d : ℤ)) :=
  letI : Fintype (PieceLabel P'.val) := Fintype.ofFinite _
  ∑ T : {T : Finset (PieceLabel P'.val) // T.card = d + 1},
    gen917 S.B S.frames 0 d (-(d : ℤ)) (by simp) (OrderHom.const (Fin 1) P') T
      (faceValue S P P' hP d c T •
        ⟨faceRes S g P' T.val,
          faceRes_mem S hsec T.val (Finset.card_pos.mp (by rw [T.property]; omega))⟩)

/-- `bRaw` in degree `d`. -/
def bChain (g : F.obj ⟨Set.univ, isCompact_univ⟩) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (P' : S.B.Refines) (hP : P ≤ P'.val)
    (hsec : ConstantOnPieces S g P') : (complex917 S.B S.frames).X (d : ℤ) :=
  ((complex917 S.B S.frames).XIsoOfEq (neg_neg (d : ℤ))).hom (bRaw S g d P c P' hP hsec)

end Chain

/-! ## The three subgoals -/

/-- **Virtual class side.** For classes `z` of `H⁰_vir(- rel ∂)` and the compact Čech class `w`
lifting it, the virtual fundamental class functional of `j w` is the trace of the virtual
pushforward of `z`. -/
def VirtualFunctionalOnCechStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ι : Type) [DecidableEq ι] [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d)
    (h : GA.UnitsAt A.lab ℚ) (O : GA.OrientationSystem X ℚ) [CompactSpace ↥A.boundary]
    (I : VirtualInput A ℚ h O), GA.LocallyOrientable A →
    ∀ v : HA.CompactCech.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[ℚ] ℚ,
      VA.IsVFCWith A ℚ h O I.e v →
    ∀ (z : ((VA.virtualRel A ℚ h).obj (VA.fullSupport X)).homology d)
      (w : HA.CompactCech.compactCechH (HA.degreeZero (VA.virtualRel A ℚ h)) d),
      HA.CompactCech.coefficient (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h)) d w =
        HA.CompactCech.coefficient (HA.CompactCech.truncArrow (VA.virtualRel A ℚ h)) d
          (HA.CompactCech.augment (VA.virtualRel A ℚ h) d z) →
      v (HA.CompactCech.coefficient I.j d w) = I.τ (VA.virtualPushClass A ℚ h z)

/-- **Čech comparison** with sign function `ε`. A comparison from rigid to compact Čech
cohomology, natural in the coefficients and compatible with augmentations, which sends the image
of `bChain` under a resolution to `ε d` times the Čech class of `c · g` on the closed nerve
cover. -/
def CechComparisonAt (ε : ℕ → ℤˣ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∃ κ : ∀ (F : HA.KComplex ℚ X) (q : ℤ),
        ((RigidCech.kCech F).homology q) →ₗ[ℚ] HA.CompactCech.compactCechH F q,
      (∀ (F G : HA.KComplex ℚ X) (u : HA.KArrow F G) (q : ℤ) z,
        HA.CompactCech.coefficient u q (κ F q z) =
          κ G q ((HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kMap u) q).hom z)) ∧
      (∀ (F : HA.KComplex ℚ X) (q : ℤ) (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q),
        κ F q ((HomologicalComplex.homologyMap (ImplicitAtlas.Full.SA.kAug F) q).hom z) =
          HA.CompactCech.augment F q z) ∧
      (∀ (F : HA.CompactModule ℚ X), DR.finiteLocalSheaf F →
        ∀ (S : DualSetup F ℚmod)
          (lam : complex917 S.B S.frames ⟶ thickColim (RigidCech.singleK F)),
          IsResolution S lam →
        ∀ (g : F.obj ⟨Set.univ, isCompact_univ⟩) (d : ℕ) (P : Pieces X)
          (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ), c ∘ₗ nerveBoundary ℚ P d = 0 →
        ∀ (P' : S.B.Refines) (hP : P ≤ P'.val) (hsec : ConstantOnPieces S g P')
          (x : (HA.CompactCech.compactTotal (nerveCover P)
            (HA.CompactCech.moduleKComplex F)).cycles (d : ℤ)),
          NerveRepresents P F g d c (d : ℤ) rfl
            (((HA.CompactCech.compactTotal (nerveCover P)
              (HA.CompactCech.moduleKComplex F)).iCycles (d : ℤ)).hom x) →
        ∀ zb : (complex917 S.B S.frames).cycles (d : ℤ),
          (complex917 S.B S.frames).iCycles (d : ℤ) zb = bChain S g d P c P' hP hsec →
            κ (RigidCech.singleK F) (d : ℤ)
                ((HomologicalComplex.homologyMap (lam ≫ alpha (RigidCech.singleK F))
                  (d : ℤ)).hom (((complex917 S.B S.frames).homologyπ (d : ℤ)).hom zb)) =
              ((ε d : ℤˣ) : ℤ) •
                nerveCechClass P (HA.CompactCech.moduleKComplex F) (d : ℤ) x)

/-- **Čech comparison**, with some sign depending only on the degree. -/
def CechComparisonStatement : Prop := ∃ ε : ℕ → ℤˣ, CechComparisonAt ε

/-- **Duality on generators** with sign function `ε`. `bChain` is a cocycle, and a chain duality
pairs a Steenrod cycle with it to `ε d` times the value of `c` on the constant-chain coordinate of
its rational class. -/
def DualityOnGeneratorAt (ε : ℕ → ℤˣ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.CompactModule ℚ X) (S : DualSetup F ℚmod)
    (a : F.obj (VA.fullSupport X)) (hgen : IsGenerator a) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ), c ∘ₗ nerveBoundary ℚ P d = 0 →
    ∀ (P' : S.B.Refines) (hP : P ≤ P'.val) (hsec : ConstantOnPieces S a P')
      (Θ : localSteenrod ℚ S.B ⟶ DR.derivedDual (complex917 S.B S.frames) ℚmod),
      IsChainDuality S Θ →
      (complex917 S.B S.frames).d (d : ℤ) ((d : ℤ) + 1) (bChain S a d P c P' hP hsec) = 0 ∧
      ∀ (z : (localSteenrod ℚ S.B).cycles (-(d : ℤ)))
        (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ))),
        ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y =
            (kappaIso S a hgen (d : ℤ)).hom.hom
              (((localSteenrod ℚ S.B).homologyπ (-(d : ℤ))).hom z) →
        readZero ℚmod (-(d : ℤ))
            ((show DR.HomFamily (complex917 S.B S.frames)
                (DR.coefficientZero ℚmod) (-(d : ℤ)) from
              (Θ.f (-(d : ℤ))).hom (((localSteenrod ℚ S.B).iCycles (-(d : ℤ))).hom z))
              (- -(d : ℤ)) (bRaw S a d P c P' hP hsec)) =
          ((ε d : ℤˣ) : ℤ) •
            c (evalCoord P d
              (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y))

/-- **Duality on generators**, with some sign depending only on the degree. -/
def DualityOnGeneratorStatement : Prop := ∃ ε : ℕ → ℤˣ, DualityOnGeneratorAt ε

/-! ## Expected sign

The expected sign of `DualityOnGeneratorAt` is `chainSign (-d)`, with `d = n - r` (a natural
number under the hypothesis `d + r = n` of the parent statement; there is no case `n < r`).  It is
not part of the statements; the values below record it for small `(n, r)`. -/

example : chainSign (-((1 : ℤ) - 0)) = 1 := by decide
example : chainSign (-((1 : ℤ) - 1)) = 1 := by decide
example : chainSign (-((2 : ℤ) - 0)) = -1 := by decide
example : chainSign (-((3 : ℤ) - 0)) = -1 := by decide

/-- The two one-term complexes used for a module-valued coefficient system agree. -/
example {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (F : HA.CompactModule ℚ X) :
    RigidCech.singleK F = HA.CompactCech.moduleKComplex F := rfl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts
