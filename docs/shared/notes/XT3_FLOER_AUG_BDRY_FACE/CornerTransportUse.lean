/-
Point values under the transport of the augmented virtual cochains: transport along an
`AtlasMap` onto a subatlas, tensor with the fundamental cycle of the additional obstruction
spaces, and enlargement (4.2.14) (`faceComponent`). This is the common shape of `extendMap`
(XT3_FLOER_AUG_BDRY_CORNER_VALUE) and of `faceVirtual` (XT3_FLOER_AUG_BDRY_FACE).
Statements only (card XT3_FLOER_AUG_BDRY_CORNER_TRANSPORT).
Intended path: src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Transport/Defs.lean.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

section Reference

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq μ] {d d' : ℤ}

/-- `A` is identified with the subatlas `f` of the reference atlas `pA`, over `i : X → Z`,
through chart maps `m`. -/
def IsReference (A : GA.Atlas X ι d) (pA : GA.Atlas Z μ d') (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f))) (i : X → Z) : Prop :=
  ∃ h : ∀ I : Finset ι, A.charts.space I ≃ₜ pA.charts.space (I.image f),
    (∀ I y, m I y = h I y) ∧
      IsRestriction A.toPre pA.toPre f (fun x z => z = i x) h

/-- `ResolutionPinning.IntValue` for an arbitrary atlas `A` referred to the atlas `pA`, at the
point `p` of the reference space: `c` is the value at the interior regular point `y` of a
section with value `sx` at `p`, for the obstruction class `w`. -/
def RefValue (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) : Prop :=
  ∃ (g : O.fiber p) (r : R), sx = r ⊗ₜ[ℤ] g ∧
  ∃ (y' : pA.Regular (I.image f)) (_ : y'.val = m I y.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base p))
    (hy' : y'.val ∉ pA.charts.bd (I.image f))
    (φ : C(GA.E A.lab I, GA.E pA.lab (I.image f)))
    (_ : ∀ v (a : ↥I), HEq (φ v ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (v a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE A.lab I = GA.dimE pA.lab (I.image f))
    (χ : C(A.Regular I, pA.Regular (I.image f)))
    (_ : ∀ z, (χ z).val = m I z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hn : GA.regDim A I = GA.regDim pA (I.image f))
    (wz : GA.ObsLine A.lab I ℤ)
    (cz : GA.chartLine A I y ℤ)
    (cR : GA.interiorLine A I y R),
    (interiorLineMap _ _ χ hχ hy hy' hn).hom cz =
        e (I.image f) p y' hf' g ((obsLineMap φ hφ hd).hom wz) ∧
      GA.IsCoeffClass R {0}ᶜ (GA.dimE A.lab I) wz w ∧
      GA.IsCoeffClass R {y}ᶜ (GA.regDim A I)
        ((eqToHom (GA.chartLine_of_not_bd _ I y hy ℤ)).hom cz) cR ∧
      c = r • cR

end Reference

/-- The global degree zero cochain `y0` is closed at `x` with value given by the reference. -/
def HasRefValueAt {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {ι μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq μ] {d d' : ℤ}
    (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (u : GA.NormalProductLaws A R) (pA : GA.Atlas Z μ d') (O : GA.OrientationSystem Z ℤ)
    (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (x : X) (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (y0 : ((virtualRel A R h).obj (fullSupport X)).X 0) : Prop :=
  ∃ z : ((virtualRel A R h).obj (pointK x)).cycles 0,
    (((virtualRel A R h).obj (pointK x)).iCycles 0).hom z =
        (((virtualRel A R h).res (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom y0 ∧
      IsRelValueAt A R h u x z
        (fun I y _ hy w c => RefValue A R pA O e f m p sx I y hy w c)

/-! ## The general statement -/

/-- **Point values under `faceComponent`.**  The source values are referred to `pA`, the target
values to `pB`; `fP, mP` is the reference of the source atlas to `pB` obtained from that of the
target atlas through `φ`, and the two references of the source atlas are assumed to agree at
one interior chart point over `x`. -/
def FaceComponentValueStatement : Prop :=
  ∀ {X Y Z Z' ι κ μ μ' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [TopologicalSpace Z'] [CompactSpace Z'] [T2Space Z']
    [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ]
    [DecidableEq μ'] {d e d' e' : ℤ} (R : Type) [CommRing R]
    (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ e) (hP : GA.UnitsAt P.lab R)
    (hQ : GA.UnitsAt Q.lab R) (S : Set κ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R) (φ : AtlasMap P (Q.restrict S hS))
    (_ : ∀ (I : Finset ι) (K : Finset ↥S) (h : ∀ a, a ∈ I ↔ φ.idx a ∈ K),
      IsHomeomorph (φ.chart I K h) ∧
        ∀ y, y ∈ P.charts.bd I ↔ φ.chart I K h y ∈ (Q.restrict S hS).charts.bd K)
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (hz : CycleProduct.IsFund R Q.lab (Finset.univ \ GA.upSet S Finset.univ) z)
    -- reference of the source
    (pA : GA.Atlas Z μ d') (O : GA.OrientationSystem Z ℤ)
    (eA : GA.OrientationIdentification pA ℤ O) (_ : GA.CompatibleIdentification pA ℤ O eA)
    (_ : GA.LocallyOrientable pA) (fA : ι → μ)
    (mA : ∀ I : Finset ι, C(P.charts.space I, pA.charts.space (I.image fA))) (iA : X → Z)
    (_ : IsReference P pA fA mA iA)
    -- reference of the target
    (pB : GA.Atlas Z' μ' e') (O' : GA.OrientationSystem Z' ℤ)
    (eB : GA.OrientationIdentification pB ℤ O') (_ : GA.CompatibleIdentification pB ℤ O' eB)
    (_ : GA.LocallyOrientable pB) (fB : κ → μ')
    (mB : ∀ K : Finset κ, C(Q.charts.space K, pB.charts.space (K.image fB))) (iB : Y → Z')
    (_ : IsReference Q pB fB mB iB)
    -- the source referred to the target reference
    (fP : ι → μ') (mP : ∀ I : Finset ι, C(P.charts.space I, pB.charts.space (I.image fP)))
    (_ : ∀ a, fP a = fB (φ.idx a).val)
    (_ : ∀ (I : Finset ι) (K : Finset ↥S) (h : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
      (y : P.charts.space I), HEq (mP I y) (mB (GA.upSet S K) (φ.chart I K h y)))
    -- points and values
    (x : X) (x' : Y)
    (_ : ∀ h : ∀ a : ι, a ∈ (∅ : Finset ι) ↔ φ.idx a ∈ (∅ : Finset ↥S),
      HEq (φ.chart ∅ ∅ h (P.base x)) (Q.base x'))
    (sA : R ⊗[ℤ] ↥(O.fiber (iA x))) (sB : R ⊗[ℤ] ↥(O'.fiber (iB x')))
    (_ : ∃ (I : Finset ι) (y : P.Regular I) (_ : GA.Foot P.transitions ∅ I y.val (P.base x))
      (hy : y.val ∉ P.charts.bd I), ∀ (w : GA.ObsLine P.lab I R) (c : GA.interiorLine P I y R),
        RefValue P R pA O eA fA mA (iA x) sA I y hy w c ↔
          RefValue P R pB O' eB fP mP (iB x') sB I y hy w c)
    (uP : GA.NormalProductLaws P R) (uQ : GA.NormalProductLaws Q R)
    (y0 : ((virtualRel P R hP).obj (fullSupport X)).X 0),
    HasRefValueAt P R hP uP pA O eA fA mA x (iA x) sA y0 →
    HasRefValueAt Q R hQ uQ pB O' eB fB mB x' (iB x') sB
      (((faceComponent P Q hP hQ S hS hQS φ z hz.1).f 0).hom y0)

/-! ## The two instances -/

section Flow

/-- **Instance for `extendMap`** (XT3_FLOER_AUG_BDRY_CORNER_VALUE): one reference `pA` on the
closed stratum `≤ s`; the value `sx` is unchanged, with no sign. -/
def ExtendMapValueStatement : Prop :=
  ∀ {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {subB : CornerAtlas D} [∀ t, Finite (subB.index t)] {R : Type} [CommRing R]
    (data : AugmentationData subB R) {t : FlowTriple Q} (s u : D.X.Strata t) (h : s ≤ u)
    {μ : Type} [DecidableEq μ] {d' : ℤ} (pA : GA.Atlas (CornerSpace D t s) μ d')
    (O : GA.OrientationSystem (CornerSpace D t s) ℤ)
    (eA : GA.OrientationIdentification pA ℤ O) (_ : GA.CompatibleIdentification pA ℤ O eA)
    (_ : GA.LocallyOrientable pA)
    (f : cornerIndex D subB.index t s → μ)
    (m : ∀ I : Finset (cornerIndex D subB.index t s),
      C((closedA data t (le_refl s)).charts.space I, pA.charts.space (I.image f)))
    (_ : IsReference (closedA data t (le_refl s)) pA f m Subtype.val)
    (fu : cornerIndex D subB.index t u → μ)
    (mu : ∀ I : Finset (cornerIndex D subB.index t u),
      C((closedA data t h).charts.space I, pA.charts.space (I.image fu)))
    (_ : ∀ a, fu a = f (restrIdx subB.index h a))
    (_ : ∀ (I : Finset (cornerIndex D subB.index t u)) (y : (closedA data t h).charts.space I),
      HEq (mu I y) (m (I.image (restrIdx subB.index h))
        ⟨data.ident.restr t s u h I ⟨y.val, y.property⟩,
          ((subB.atlas t s).chartLevel _ _).property⟩))
    (x : ↥(closedStratum (subB.atlas t u).baseStrata ⟨s, h⟩))
    (x' : ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩))
    (_ : x'.val.val = x.val.val)
    (_ : (subB.atlas t u).baseStrata.level x.val = ⟨s, h⟩)
    (sx : R ⊗[ℤ] ↥(O.fiber x'.val))
    (uP : GA.NormalProductLaws (closedA data t h) R)
    (uQ : GA.NormalProductLaws (closedA data t (le_refl s)) R)
    (y0 : (relV data t h).X 0),
    HasRefValueAt (closedA data t h) R (data.units t u) uP pA O eA fu mu x x'.val sx y0 →
    HasRefValueAt (closedA data t (le_refl s)) R (data.units t s) uQ pA O eA f m x' x'.val sx
      (((extendMap data t (le_refl s) h).f 0).hom y0)

/-- **Instance for `faceVirtual`** (XT3_FLOER_AUG_BDRY_FACE): references `pA` on `X` and `pB`
on the face of `T`; the face sign `faceSignValue = 1` does not appear. -/
def FaceVirtualValueStatement : Prop :=
  ∀ {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {subB : CornerAtlas D} [∀ t, Finite (subB.index t)] {R : Type} [CommRing R]
    (data : AugmentationData subB R) {T X : FlowTriple Q} (d : FaceDatum T X)
    (s : D.X.Strata X)
    {μ μ' : Type} [DecidableEq μ] [DecidableEq μ'] {d' e' : ℤ}
    (pA : GA.Atlas (CornerSpace D X s) μ d') (O : GA.OrientationSystem (CornerSpace D X s) ℤ)
    (eA : GA.OrientationIdentification pA ℤ O) (_ : GA.CompatibleIdentification pA ℤ O eA)
    (_ : GA.LocallyOrientable pA)
    (fA : cornerIndex D subB.index X s → μ)
    (mA : ∀ I : Finset (cornerIndex D subB.index X s),
      C((closedA data X (le_refl s)).charts.space I, pA.charts.space (I.image fA)))
    (_ : IsReference (closedA data X (le_refl s)) pA fA mA Subtype.val)
    (pB : GA.Atlas (CornerSpace D T (faceStratum D.X d s)) μ' e')
    (O' : GA.OrientationSystem (CornerSpace D T (faceStratum D.X d s)) ℤ)
    (eB : GA.OrientationIdentification pB ℤ O') (_ : GA.CompatibleIdentification pB ℤ O' eB)
    (_ : GA.LocallyOrientable pB)
    (fB : cornerIndex D subB.index T (faceStratum D.X d s) → μ')
    (mB : ∀ K : Finset (cornerIndex D subB.index T (faceStratum D.X d s)),
      C((closedA data T (le_refl (faceStratum D.X d s))).charts.space K,
        pB.charts.space (K.image fB)))
    (_ : IsReference (closedA data T (le_refl (faceStratum D.X d s))) pB fB mB Subtype.val)
    (fP : cornerIndex D subB.index X s → μ')
    (mP : ∀ I : Finset (cornerIndex D subB.index X s),
      C((closedA data X (le_refl s)).charts.space I, pB.charts.space (I.image fP)))
    (_ : ∀ a, fP a = fB (faceIdx subB.index d s a))
    (_ : ∀ (I : Finset (cornerIndex D subB.index X s))
      (y : (closedA data X (le_refl s)).charts.space I),
      HEq (mP I y) (mB (I.image (faceIdx subB.index d s))
        ⟨data.ident.face d s I y.val,
          ((subB.atlas T (faceStratum D.X d s)).chartLevel _ _).property⟩))
    (x : ↥(closedStratum (subB.atlas X s).baseStrata ⟨s, le_refl s⟩))
    (_ : (subB.atlas X s).baseStrata.level x.val = ⟨s, le_refl s⟩)
    (x' : ↥(closedStratum (subB.atlas T (faceStratum D.X d s)).baseStrata
      ⟨faceStratum D.X d s, le_refl _⟩))
    (_ : x'.val.val = D.X.toFModuleData.faceMap d x.val.val)
    (sA : R ⊗[ℤ] ↥(O.fiber x.val)) (sB : R ⊗[ℤ] ↥(O'.fiber x'.val))
    (_ : ∃ (I : Finset (cornerIndex D subB.index X s))
      (y : (closedA data X (le_refl s)).Regular I)
      (_ : GA.Foot (closedA data X (le_refl s)).transitions ∅ I y.val
        ((closedA data X (le_refl s)).base x))
      (hy : y.val ∉ (closedA data X (le_refl s)).charts.bd I),
      ∀ (w : GA.ObsLine (closedA data X (le_refl s)).lab I R)
        (c : GA.interiorLine (closedA data X (le_refl s)) I y R),
        RefValue (closedA data X (le_refl s)) R pA O eA fA mA x.val sA I y hy w c ↔
          RefValue (closedA data X (le_refl s)) R pB O' eB fP mP x'.val sB I y hy w c)
    (uP : GA.NormalProductLaws (closedA data X (le_refl s)) R)
    (uQ : GA.NormalProductLaws (closedA data T (le_refl (faceStratum D.X d s))) R)
    (y0 : (relV data X (le_refl s)).X 0),
    HasRefValueAt (closedA data X (le_refl s)) R (data.units X s) uP pA O eA fA mA x x.val sA
      y0 →
    HasRefValueAt (closedA data T (le_refl (faceStratum D.X d s))) R
      (data.units T (faceStratum D.X d s)) uQ pB O' eB fB mB x' x'.val sB
      (((faceVirtual data d (le_refl s)).f 0).hom y0)

/-- The reference of the closed stratum atlas of a `GeomContext` into the atlas `c.Atl`,
induced by `c.restriction`; the source hypothesis of the two instances above. -/
def GeomReferenceStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s : c.F.X.Strata t),
    IsReference (closedA c.data t (le_refl s)) (c.Atl.atlas t s).atlas
      (Resolution.incIdx c.e t s)
      (fun I => ⟨fun y => c.hc t s I y.val, (c.hc t s I).continuous.comp continuous_subtype_val⟩)
      Subtype.val

end Flow

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass in
/-- The conclusion of `CornerValueStatement` is `HasRefValueAt`. -/
example (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) (p : ℕ) (hp : 1 ≤ p)
    (τ : BarFlag (c.F.X.Strata t) p) (hτ : τ (Fin.last p) = c.top t h) (hc : (τ 0).codim = p)
    (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))
    (β : flagSum (bdDiag (c.coh t)) 0)
    (u0 : GA.NormalProductLaws (closedA c.data t (le_refl (τ 0))) c.R) :
    (∃ z : ((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
        (c.data.units t (τ 0))).obj (pointK x)).cycles 0,
      (((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
          (c.data.units t (τ 0))).obj (pointK x)).iCycles 0).hom z =
        (((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
            (c.data.units t (τ 0))).res (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom
          (((extendMap c.data t (le_refl (τ 0))
              (τ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
            (cornerComponent c t p hp τ hc β)) ∧
      IsRelValueAt (closedA c.data t (le_refl (τ 0))) c.R (c.data.units t (τ 0)) u0 x z
        (fun I y _ hy w l => ResolutionPinning.IntValue c.data (τ 0)
          (c.Atl.atlas t (τ 0)).atlas (c.ω.O t (τ 0))
          (c.ω.isOrientation t (τ 0)) (Resolution.incIdx c.e t (τ 0))
          (fun I => ⟨fun y => c.hc t (τ 0) I y.val,
            (c.hc t (τ 0) I).continuous.comp continuous_subtype_val⟩) x
          (cornerSign c t p •
            ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h p τ hτ x.val)) I y hy w l)) ↔
    HasRefValueAt (closedA c.data t (le_refl (τ 0))) c.R (c.data.units t (τ 0)) u0
      (c.Atl.atlas t (τ 0)).atlas (c.ω.O t (τ 0)) (c.ω.isOrientation t (τ 0))
      (Resolution.incIdx c.e t (τ 0))
      (fun I => ⟨fun y => c.hc t (τ 0) I y.val,
        (c.hc t (τ 0) I).continuous.comp continuous_subtype_val⟩) x x.val
      (cornerSign c t p • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h p τ hτ x.val))
      (((extendMap c.data t (le_refl (τ 0))
          (τ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
        (cornerComponent c t p hp τ hc β)) := Iff.rfl

/-- `RefValue` specializes to `ResolutionPinning.IntValue`. -/
example {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
    {subB : CornerAtlas D} [∀ t, Finite (subB.index t)] {R : Type} [CommRing R]
    (data : AugmentationData subB R) {t : FlowTriple Q} (s : D.X.Strata t)
    {μ : Type} [DecidableEq μ] {d' : ℤ} (pA : GA.Atlas (CornerSpace D t s) μ d')
    (O : GA.OrientationSystem (CornerSpace D t s) ℤ)
    (eA : GA.OrientationIdentification pA ℤ O)
    (f : cornerIndex D subB.index t s → μ)
    (m : ∀ I : Finset (cornerIndex D subB.index t s),
      C((closedA data t (le_refl s)).charts.space I, pA.charts.space (I.image f)))
    (x : ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩))
    (sx : R ⊗[ℤ] ↥(O.fiber x.val))
    (I : Finset (cornerIndex D subB.index t s))
    (y : (closedA data t (le_refl s)).Regular I)
    (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I)
    (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
    (c : GA.interiorLine (closedA data t (le_refl s)) I y R) :
    RefValue (closedA data t (le_refl s)) R pA O eA f m x.val sx I y hy w c ↔
      ResolutionPinning.IntValue data s pA O eA f m x sx I y hy w c := Iff.rfl

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass in
/-- `ExtendMapValueStatement` applies to the data of a `GeomContext`. -/
example (H : ExtendMapValueStatement) (c : GeomContext) (t : FlowTriple c.P)
    (s u : c.F.X.Strata t) (h : s ≤ u)
    (G : GeomReferenceStatement)
    (fu : cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u → cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s)
    (mu : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t h).charts.space I, (c.Atl.atlas t s).atlas.charts.space (I.image fu)))
    (hfu : ∀ a, fu a = Resolution.incIdx c.e t s (restrIdx c.subB.index h a))
    (hmu : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
      (y : (closedA c.data t h).charts.space I),
      HEq (mu I y) (c.hc t s (I.image (restrIdx c.subB.index h))
        (c.data.ident.restr t s u h I ⟨y.val, y.property⟩)))
    (x : ↥(VA.closedStratum (c.subB.atlas t u).baseStrata ⟨s, h⟩))
    (x' : ↥(VA.closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl s⟩))
    (hxx : x'.val.val = x.val.val)
    (hx : (c.subB.atlas t u).baseStrata.level x.val = ⟨s, h⟩)
    (sx : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x'.val))
    (uP : GA.NormalProductLaws (closedA c.data t h) c.R)
    (uQ : GA.NormalProductLaws (closedA c.data t (le_refl s)) c.R)
    (y0 : (relV c.data t h).X 0)
    (hy0 : HasRefValueAt (closedA c.data t h) c.R (c.data.units t u) uP (c.Atl.atlas t s).atlas
      (c.ω.O t s) (c.ω.isOrientation t s) fu mu x x'.val sx y0) :
    HasRefValueAt (closedA c.data t (le_refl s)) c.R (c.data.units t s) uQ (c.Atl.atlas t s).atlas
      (c.ω.O t s) (c.ω.isOrientation t s) (Resolution.incIdx c.e t s)
      (fun I => ⟨fun y => c.hc t s I y.val, (c.hc t s I).continuous.comp continuous_subtype_val⟩)
      x' x'.val sx (((extendMap c.data t (le_refl s) h).f 0).hom y0) :=
  H c.data s u h (c.Atl.atlas t s).atlas (c.ω.O t s) (c.ω.isOrientation t s)
    (c.ω.orientationCompatible t s) (c.ω.locallyOrientable t s) (Resolution.incIdx c.e t s)
    _ (G c t s) fu mu hfu hmu x x' hxx hx sx uP uQ y0 hy0

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

end
