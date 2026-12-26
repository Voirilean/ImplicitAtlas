import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Specs.Full.GA.OrientationExistence

/-!
# Pardon §5.1–5.2: the virtual fundamental class as a functional

arXiv:1309.2370v6, Definition 5.1.1, (5.1.1)–(5.1.4), Lemmas 5.2.1–5.2.6 and Remark 5.2.7
(pp. 40–43).

SPEC file (card VA05). `[X]^vir` is a functional on `Ȟ^d(X; o_{X rel ∂})`, characterized by
the finite formula on every finite covering subatlas: the VA04 comparison, the whole-space
relative pushforward (4.2.12) and the identification `[E] ↦ 1`. All theorems of §5.2 are
stated here; none is assumed.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.GA

/-- The chart identifications (4.1.3) of an orientation system: the frames
`e_I(x, y) : o_{X,x} ≅ Hom(o_{E_I}, o_{X_I^reg,y})`. -/
abbrev ChartIdentification {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas X ι d) (R : Type) [CommRing R]
    (O : OrientationSystem X R) :=
  OrientationIdentification A R O

/-- `S` indexes a covering subatlas (Pardon 5.1.1). -/
abbrev CoversBy {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas X ι d) (S : Set ι) : Prop :=
  IsSubatlas A S

end ImplicitAtlas.Full.GA

namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- `x ↦ τ(p(c⁻¹ x))`: comparison, pushforward, then the identification `[E] ↦ 1`. -/
def evaluateCycle {R U V W : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (c : U ≃ₗ[R] V) (push : U →ₗ[R] W) (traceE : W →ₗ[R] R) : V →ₗ[R] R :=
  traceE ∘ₗ push ∘ₗ (c.symm : V →ₗ[R] U)

/-! ## The finite formula (5.1.1) -/

section Trace
variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι)

theorem vector_top_index :
    (chainIndex (GA.dimE L Finset.univ : ℤ)).f (GA.dimE L Finset.univ) = 0 := by
  change (GA.dimE L Finset.univ : ℤ) - (GA.dimE L Finset.univ : ℤ) = 0
  omega

/-- The class in `H⁰` of the reindexed complex of a top class of the twisted chains of `E`. -/
def vectorTop :
    (vectorChains R L Finset.univ).homology (GA.dimE L Finset.univ) →ₗ[R]
      (vectorMinus R L Finset.univ).homology 0 :=
  (((vectorChains R L Finset.univ).extendHomologyIso
    (chainIndex (GA.dimE L Finset.univ : ℤ)) (vector_top_index L)).inv).hom

/-- `[E] ↦ 1` of Definition 4.2.4 on `H⁰`. -/
def IsObstructionTrace (τ : (vectorMinus R L Finset.univ).homology 0 →ₗ[R] R) : Prop :=
  ∀ x, IsVectorFundamental R L Finset.univ x → τ (vectorTop R L x) = 1

end Trace

section Push
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- (4.2.12) on cohomology of degree `d` (virtual degree `d`, obstruction degree `0`). -/
def virtualPushClass :
    ((virtualRel A R h).obj (fullSupport X)).homology d →ₗ[R]
      (vectorMinus R A.lab Finset.univ).homology 0 :=
  ((translateHomologyIso ((virtualRel A R h).obj (fullSupport X)) d).inv ≫
    HomologicalComplex.homologyMap (virtualPush A R h) 0).hom

end Push

section Functional
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)

/-- **Definition 5.1.1, one finite subatlas.** `v` is the composite (5.1.1) for the subatlas
`S`: there are the VA04 identification `j` for the frames restricted to `S`, the comparison
`c` given by the formula of (A.5.1), and `[E_S] ↦ 1`, with `v = τ ∘ (4.2.12) ∘ c⁻¹`. -/
def finiteFormula (e : GA.ChartIdentification A R O) (S : Finset ι)
    (_hS : GA.CoversBy A (↑S : Set ι))
    (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R) : Prop :=
  ∃ (hv : GA.RestrictionValid A (↑S : Set ι))
    (u : GA.NormalProductLaws (A.restrict (↑S : Set ι) hv) R)
    (j : HA.KArrow
      (HA.degreeZero (virtualRel (A.restrict (↑S : Set ι) hv) R
        (unitsAt_restrict A (↑S : Set ι) hv R h)))
      (orientationComplex O A.boundary))
    (c : ((virtualRel (A.restrict (↑S : Set ι) hv) R
        (unitsAt_restrict A (↑S : Set ι) hv R h)).obj (fullSupport X)).homology d ≃ₗ[R]
      HA.compactCechH (orientationComplex O A.boundary) d)
    (τ : (vectorMinus R (A.restrict (↑S : Set ι) hv).lab Finset.univ).homology 0 →ₗ[R] R),
    IsRelativeOrientationIdentification (A.restrict (↑S : Set ι) hv) R
      (unitsAt_restrict A (↑S : Set ι) hv R h) O u
      (restrictFrames A (↑S : Set ι) hv R O e) j ∧
    comparisonSquare (virtualRel (A.restrict (↑S : Set ι) hv) R
      (unitsAt_restrict A (↑S : Set ι) hv R h)) (orientationComplex O A.boundary) j d c ∧
    IsObstructionTrace R (A.restrict (↑S : Set ι) hv).lab τ ∧
    v = evaluateCycle c (virtualPushClass (A.restrict (↑S : Set ι) hv) R
      (unitsAt_restrict A (↑S : Set ι) hv R h)) τ

/-- **Definition 5.1.1** for fixed frames: every finite covering subatlas gives `v`. -/
def IsVFCWith (e : GA.ChartIdentification A R O)
    (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R) : Prop :=
  GA.CompatibleIdentification A R O e ∧ GA.FiniteSubatlasExists A ∧
    ∀ (S : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)), finiteFormula A R h O e S hS v

/-- `v = [X]^vir` for some compatible frames of `O`. -/
def IsVFC (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R) : Prop :=
  ∃ e : GA.ChartIdentification A R O, IsVFCWith A R h O e v

/-- Existence and uniqueness of `[X]^vir` (5.1.4). To be proved. -/
def functionalExistence : Prop :=
  GA.LocallyOrientable A →
    ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      ∃! v, IsVFCWith A R h O e v

/-! ## Changes of subatlas, of charts and of frames -/

/-- **Lemma 5.2.1.** Passing to any covering subatlas preserves `[X]^vir`. To be proved. -/
def SubatlasInvarianceStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
    ∀ (S : Set ι) (hv : GA.RestrictionValid A S)
      (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R),
      IsVFCWith A R h O e v ↔
        IsVFCWith (A.restrict S hv) R (unitsAt_restrict A S hv R h) O
          (restrictFrames A S hv R O e) v

/-- The frames `e'` on the shrunken atlas are the restrictions of `e` along the inclusions
of the regular loci. -/
def FramesShrink (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh)
    (e : GA.ChartIdentification A R O)
    (e' : GA.ChartIdentification (A.shrink Sh hv) R O) : Prop :=
  ∀ (I : Finset ι) (g : C((A.shrink Sh hv).Regular I, A.Regular I))
    (inj : Function.Injective g)
    (hbd : ∀ y, y.val ∈ (A.shrink Sh hv).charts.bd I ↔ (g y).val ∈ A.charts.bd I)
    (hn : GA.regDim (A.shrink Sh hv) I = GA.regDim A I),
    (∀ y, (g y).val = y.val.val) →
    ∀ (x : X) (y : (A.shrink Sh hv).Regular I)
      (p : GA.Foot (A.shrink Sh hv).transitions ∅ I y.val ((A.shrink Sh hv).base x))
      (p' : GA.Foot A.transitions ∅ I (g y).val (A.base x))
      (s : O.fiber x) (w : GA.ObsLine A.lab I R),
      chartPush (A.shrink Sh hv) A R I g inj hbd hn y (e' I x y p s w) = e I x (g y) p' s w

/-- **Lemma 5.2.2.** Shrinking the charts preserves `[X]^vir`. The boundary of the shrunken
atlas is `∂X` by definition, so both functionals live on the same group. To be proved. -/
def ShrinkInvarianceStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
    ∀ (Sh : GA.Shrinking A) (hv : GA.ShrinkValid Sh),
      (∃ e' : GA.ChartIdentification (A.shrink Sh hv) R O,
        GA.CompatibleIdentification (A.shrink Sh hv) R O e' ∧ FramesShrink A R O Sh hv e e') ∧
      ∀ e' : GA.ChartIdentification (A.shrink Sh hv) R O,
        GA.CompatibleIdentification (A.shrink Sh hv) R O e' → FramesShrink A R O Sh hv e e' →
        ∀ v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R,
          IsVFCWith A R h O e v → IsVFCWith (A.shrink Sh hv) R h O e' v

/-- **Change of the orientation identification.** Two choices of `(o_X, e)` differ by a
morphism of coefficient sheaves carrying `e` to `e'`, and the two functionals correspond
under the induced map on `Ȟ^d(X; o_{X rel ∂})`. To be proved. -/
def IdentificationChangeStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ (O' : GA.OrientationSystem X R) (e : GA.ChartIdentification A R O)
      (e' : GA.ChartIdentification A R O'),
      GA.CompatibleIdentification A R O e → GA.CompatibleIdentification A R O' e' →
      ∃ φ : O.openModule.Hom O'.openModule,
        (∀ U : (Opens X)ᵒᵖ, Function.Bijective (φ.app U).hom) ∧
        (∀ (I : Finset ι) (x : X) (y : A.Regular I)
          (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (s : O.fiber x),
          e' I x y p (HA.aroundStalkMap φ {x} s) = e I x y p s) ∧
        ∀ v v', IsVFCWith A R h O e v → IsVFCWith A R h O' e' v' →
          ∀ a, v' (HA.coefficient (HA.CompactCech.moduleKArrow
            (HA.alphaToCompactMap (mapVanishing φ A.boundary))) d a) = v a

/-- **Lemma 5.2.6.** If `X = X_∅^reg`, then `[X]^vir` is computed by the empty subatlas,
where (5.1.1) is Poincaré–Lefschetz duality followed by the augmentation, that is, the usual
fundamental class. To be proved. -/
def RegularFundamentalStatement : Prop :=
  A.charts.reg ∅ = Set.univ → GA.LocallyOrientable A →
    ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
      GA.CoversBy A (↑(∅ : Finset ι) : Set ι) ∧
      ∀ (hS : GA.CoversBy A (↑(∅ : Finset ι) : Set ι))
        (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R),
        finiteFormula A R h O e ∅ hS v ↔ IsVFCWith A R h O e v

end Functional

/-! ## Enlargement: (5.1.2) -/

section Enlarge
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)

/-- **(5.1.2).** For a finite covering subatlas `S` of a finite atlas, the exterior product
with the fundamental cycle of the added obstruction spaces (4.2.14) commutes with the
identifications `H⁰_vir(- rel ∂) ≅ o_{X rel ∂}`. Together with
`VA.EnlargementPushStatement` this is the diagram (5.1.3). To be proved. -/
def EnlargementComparisonStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
    ∀ (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
      (u : GA.NormalProductLaws A R) (u' : GA.NormalProductLaws (A.restrict S g) R)
      (j : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
      (j' : HA.KArrow (HA.degreeZero (virtualRel (A.restrict S g) R
        (unitsAt_restrict A S g R h))) (orientationComplex O A.boundary)),
      IsRelativeOrientationIdentification A R h O u e j →
      IsRelativeOrientationIdentification (A.restrict S g) R (unitsAt_restrict A S g R h) O u'
        (restrictFrames A S g R O e) j' →
      ∀ (K : KSet X)
        (x : ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K).cycles 0)
        (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).cycles 0)
        (w : ((virtualRel A R h).obj K).cycles 0)
        (t : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homology
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
        (hk : (chainIndex (GA.dimE A.lab
            (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).f
          (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) = 0),
        IsVectorFundamental R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) t →
        ((vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ 0).hom
            z =
          (((vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendHomologyIso
            (chainIndex (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
            hk).inv).hom t →
        (((virtualRel A R h).obj K).iCycles 0).hom w =
          ((extendVirtualRel A R h S g (unitsAt_restrict A S g R h) K).f 0).hom
            (HA.tensorIn ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj K)
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) 0 0 0
              (by omega)
              ((((virtualRel (A.restrict S g) R
                  (unitsAt_restrict A S g R h)).obj K).iCycles 0).hom x ⊗ₜ[R]
                ((vectorMinus R A.lab
                  (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles 0).hom z)) →
        zerothMap j K ((((virtualRel A R h).obj K).homologyπ 0).hom w) =
          zerothMap j' K ((((virtualRel (A.restrict S g) R
            (unitsAt_restrict A S g R h)).obj K).homologyπ 0).hom x)

end Enlarge

/-! ## Disjoint unions (Lemma 5.2.3) -/

section Union
variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (C : GA.Atlas Z ι d)
  (R : Type) [CommRing R]

/-- The frames of `C` restrict along the embedding `j : X → Z` to the frames of `A`, where
`θ` restricts sections of `o_Z` to `o_X` and `g` is the map of the regular loci. -/
def FramesAlong (hl : A.lab = C.lab) (O : GA.OrientationSystem X R)
    (O' : GA.OrientationSystem Z R) (e : GA.ChartIdentification A R O)
    (e' : GA.ChartIdentification C R O') (j : C(X, Z))
    (θ : O'.openModule.Hom (HA.directOpen j O.openModule))
    (g : ∀ I : Finset ι, C(A.Regular I, C.Regular I)) : Prop :=
  ∀ (I : Finset ι) (inj : Function.Injective (g I))
    (hbd : ∀ y, y.val ∈ A.charts.bd I ↔ (g I y).val ∈ C.charts.bd I)
    (hn : GA.regDim A I = GA.regDim C I)
    (x : X) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
    (p' : GA.Foot C.transitions ∅ I (g I y).val (C.base (j x)))
    (U : Opens Z) (hU : j x ∈ U) (a : O'.openModule.obj U) (w : GA.ObsLine A.lab I R),
    chartPush A C R I (g I) inj hbd hn y
        (e I x y p (HA.openGerm O.openModule (Opens.comap j U) x hU
          ((θ.app (op U)).hom a)) w) =
      e' I (j x) (g I y) p' (HA.openGerm O'.openModule U (j x) hU a)
        (cast (congrArg (fun L => ↥(GA.ObsLine L I R)) hl) w)

end Union

section UnionStatement

/-- **Lemma 5.2.3.** For atlases over the same labels and of the same dimension,
`[X ⊔ Y]^vir = [X]^vir ⊕ [Y]^vir` with `o_{X⊔Y} = i_{X*} o_X ⊕ i_{Y*} o_Y`. To be proved. -/
def DisjointUnionStatement (R : Type) [CommRing R] : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (d : ℤ) (lab : GA.Labels.{0,0} ι)
    (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (P : GA.PreAtlas X lab) (Q : GA.PreAtlas Y lab) (hP : P.Valid d) (hQ : Q.Valid d)
    (hU : (P.union Q).Valid d) (h : GA.UnitsAt lab R)
    (O : GA.OrientationSystem X R) (O' : GA.OrientationSystem Y R)
    (e : GA.ChartIdentification (GA.Atlas.ofPre P hP) R O)
    (e' : GA.ChartIdentification (GA.Atlas.ofPre Q hQ) R O'),
    GA.LocallyOrientable (GA.Atlas.ofPre P hP) → GA.LocallyOrientable (GA.Atlas.ofPre Q hQ) →
    GA.CompatibleIdentification (GA.Atlas.ofPre P hP) R O e →
    GA.CompatibleIdentification (GA.Atlas.ofPre Q hQ) R O' e' →
    let A := GA.Atlas.ofPre P hP
    let B := GA.Atlas.ofPre Q hQ
    let C := GA.Atlas.ofPre (P.union Q) hU
    let inl : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩
    let inr : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩
    ∃ (O'' : GA.OrientationSystem (X ⊕ Y) R) (e'' : GA.ChartIdentification C R O'')
      (θ : O''.openModule.Hom (HA.directOpen inl O.openModule))
      (θ' : O''.openModule.Hom (HA.directOpen inr O'.openModule))
      (θr : (vanishingOpen O'' C.boundary).Hom
        (HA.directOpen inl (vanishingOpen O A.boundary)))
      (θr' : (vanishingOpen O'' C.boundary).Hom
        (HA.directOpen inr (vanishingOpen O' B.boundary))),
      GA.CompatibleIdentification C R O'' e'' ∧
      θr ≫ directOpenMap inl (vanishingIncl O A.boundary) =
        vanishingIncl O'' C.boundary ≫ θ ∧
      θr' ≫ directOpenMap inr (vanishingIncl O' B.boundary) =
        vanishingIncl O'' C.boundary ≫ θ' ∧
      (∀ g : ∀ I, C(A.Regular I, C.Regular I), (∀ I y, (g I y).val = Sum.inl y.val) →
        FramesAlong A C R rfl O O'' e e'' inl θ g) ∧
      (∀ g : ∀ I, C(B.Regular I, C.Regular I), (∀ I y, (g I y).val = Sum.inr y.val) →
        FramesAlong B C R rfl O' O'' e' e'' inr θ' g) ∧
      ∀ (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
        (w : HA.compactCechH (orientationComplex O' B.boundary) d →ₗ[R] R)
        (u : HA.compactCechH (orientationComplex O'' C.boundary) d →ₗ[R] R),
        IsVFCWith A R h O e v → IsVFCWith B R h O' e' w → IsVFCWith C R h O'' e'' u →
        ∀ (a'' : HA.compactCechH (orientationComplex O'' C.boundary) d)
          (a : HA.compactCechH (orientationComplex O A.boundary) d)
          (b : HA.compactCechH (orientationComplex O' B.boundary) d),
          PushCorresponds inl (vanishingOpen O A.boundary) d
            (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θr)) d a'') a →
          PushCorresponds inr (vanishingOpen O' B.boundary) d
            (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θr')) d a'') b →
          u a'' = v a + w b

/-- **Lemma A.4.8** for a map with finite fibres which is a closed embedding: cohomology of
`f_* F` on `X` and of `F` on `Y` correspond bijectively through preimages of compact covers.
To be proved. -/
def PushCorrespondenceStatement (R : Type) [CommRing R] : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y, X)),
    Topology.IsClosedEmbedding f →
    ∀ (F : HA.OpenModule R Y), HA.OpenSheafCondition F → ∀ q : ℤ,
      (∀ a', ∃! a, PushCorresponds f F q a' a) ∧ (∀ a, ∃! a', PushCorresponds f F q a' a)

end UnionStatement

/-! ## The boundary (Lemmas 5.2.4, 5.2.5 and Remark 5.2.7)

The statements are for finite atlases, where (4.4.2) is available from VA04; by Lemma 5.2.1
an atlas with a finite covering subatlas has the same functional as that subatlas. -/

section Boundary
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.ChartIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.ChartIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)

/-- From coefficients vanishing on `B` to all of `o_{∂X}`. -/
def fromVanishing (B : Set ↥A.boundary) (q : ℤ) :
    HA.compactCechH (orientationComplex Obd B) q →ₗ[R]
      HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact Obd.openModule)) q :=
  HA.coefficient (HA.CompactCech.moduleKArrow
    (HA.alphaToCompactMap (vanishingIncl Obd B))) q

/-- **Lemma 5.2.4.** `δ^∨ [X]^vir = [∂X]^vir`. To be proved.

Sign convention of this library: the virtual chain differential is `∂` (`virtualBd` is
regraded without a sign), the Čech total differential is `D = δ + (-1)^p d`, and the pair
sequence satisfies `∂b = -ι a`.  With these, `v b' = (-1)^(d-1) w a`: the boundary complex
`virtualBoundary` carries `-∂` while the relative virtual chains of the boundary atlas carry
`+∂`, and the comparison between them is `(-1)^q`. -/
def BoundaryClassStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
      (w : HA.compactCechH
        (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1) →ₗ[R] R),
      IsVFCWith A R h O e v → IsVFCWith (GA.boundaryAtlas A hb) R h Obd eb w →
      ∀ (a : HA.compactCechH
          (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1))
        (a' : HA.compactCechH
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) (d - 1))
        (b : HA.compactCechH (orientationComplex O A.boundary) (d - 1 + 1))
        (b' : HA.compactCechH (orientationComplex O A.boundary) d),
        PushCorresponds (GA.boundaryInclusion A) Obd.openModule (d - 1) a'
          (fromVanishing A R Obd _ (d - 1) a) →
        CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) (d - 1) a' b →
        HEq b b' → v b' = HA.shiftSign R (d - 1) * w a

/-- **Lemma 5.2.5.** `(∂X → X)_* [∂X]^vir = 0`. To be proved. -/
def BoundaryPushZeroStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ w : HA.compactCechH
        (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1) →ₗ[R] R,
      IsVFCWith (GA.boundaryAtlas A hb) R h Obd eb w →
      ∀ (c : HA.compactCechH (orientationComplex O ∅) (d - 1))
        (a : HA.compactCechH
          (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1)),
        PushCorresponds (GA.boundaryInclusion A) Obd.openModule (d - 1)
          (HA.coefficient (HA.CompactCech.moduleKArrow
            (orientationShortComplex A R O hb Obd e he eb heb).v) (d - 1) c)
          (fromVanishing A R Obd _ (d - 1) a) →
        w a = 0

/-- **Remark 5.2.7**, for a given cobordism `Y` whose boundary splits into the clopen parts
`P` and `Q`: the two parts of `[∂Y]^vir` have opposite pushforwards to `Y`; with the
orientation of one end reversed, the two ends have equal classes in `Y`, hence equal
pushforwards along every map which extends to `Y`. Which atlas computes each part is Lemma
5.2.3. No perturbation is assumed to exist. To be proved. -/
def CobordismStatement : Prop :=
  GA.LocallyOrientable A →
    ∀ w : HA.compactCechH
        (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1) →ₗ[R] R,
      IsVFCWith (GA.boundaryAtlas A hb) R h Obd eb w →
      ∀ (P Q : Set ↥A.boundary), IsClopen P → Q = Pᶜ →
      ∀ (hP : (GA.boundaryAtlas A hb).boundary ⊆ P)
        (hQ : (GA.boundaryAtlas A hb).boundary ⊆ Q)
        (c : HA.compactCechH (orientationComplex O ∅) (d - 1))
        (aP : HA.compactCechH (orientationComplex Obd Q) (d - 1))
        (aQ : HA.compactCechH (orientationComplex Obd P) (d - 1)),
        PushCorresponds (GA.boundaryInclusion A) Obd.openModule (d - 1)
          (HA.coefficient (HA.CompactCech.moduleKArrow
            (orientationShortComplex A R O hb Obd e he eb heb).v) (d - 1) c)
          (fromVanishing A R Obd Q (d - 1) aP + fromVanishing A R Obd P (d - 1) aQ) →
        w (HA.coefficient (HA.CompactCech.moduleKArrow
            (HA.alphaToCompactMap (coeffInclusion Obd hQ))) (d - 1) aP) =
          -w (HA.coefficient (HA.CompactCech.moduleKArrow
            (HA.alphaToCompactMap (coeffInclusion Obd hP))) (d - 1) aQ)

end Boundary

end ImplicitAtlas.Full.VA
end
