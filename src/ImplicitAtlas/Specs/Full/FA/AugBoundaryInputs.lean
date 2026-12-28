/-
The three geometric inputs of XT3_FLOER_AUG_SIGNED_BDRY_CLASS
(Pardon arXiv:1309.2370v6, Theorem 7.5.1, (6.2.3)-(6.2.6), (7.2.4)-(7.2.5)), stated as
cohomological facts about the augmented boundary complexes.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.CoherentOrientation
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA

/-- The geometric data of XT3_FLOER_AUG_SIGNED_BDRY_CLASS (without the F-modules). -/
structure GeomContext where
  Z : SemiBase.{0}
  P : Generators.{0, 0} Z
  H : Type
  [group : Group H]
  F : EquivariantFlowCategoryDiagram Z P H
  Atl : EquivariantCornerAtlas F
  B : ∀ t : FlowTriple P, Set (Atl.index t)
  ω : CornerAtlas.EquivariantCoherentOrientation F Atl
  subB : CornerAtlas F.toFlowCategoryDiagram
  [fin : ∀ t, Finite (subB.index t)]
  e : ∀ t, subB.index t ≃ ↥(B t)
  hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
    (subB.atlas t s).atlas.charts.space I ≃ₜ
      (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s))
  restriction : ∀ (t : FlowTriple P) (s : F.X.Strata t),
    IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
      (Resolution.incIdx e t s) (fun x y => x = y) (hc t s)
  level : ∀ (t : FlowTriple P) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
    (y : (subB.atlas t s).atlas.charts.space I),
    ((subB.atlas t s).chartLevel I y).1 = ((Atl.atlas t s).chartLevel _ (hc t s I y)).1
  R : Type
  [ring : CommRing R]
  data : AugmentationData subB R
  hc_restr : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
    (y : (subB.atlas t s').atlas.charts.space I)
    (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
    (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
    HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
      (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩)
  hc_face : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
    (y : (subB.atlas U s).atlas.charts.space I),
    HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
      (Atl.identification.face d s _ (hc U s I y))
  hc_prod : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U)
    (sV : F.X.Strata V)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
    (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
    (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
    HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
      (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2))
  coh : ∀ t, Coherent data t
  oc : ∀ t, ObsCoherent data t
  pc : ∀ t, PushCoherent data t
  faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), ResolutionPinning.FaceData data coh oc pc d
  prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
    ResolutionPinning.ProdData data coh oc pc d

attribute [instance] GeomContext.group GeomContext.fin GeomContext.ring

/-! ## Relative classes on the closed strata -/

section Residue

variable {R : Type} [CommRing R] {V : Type} [PartialOrder V] [Fintype V] (G : Diagram R V)

/-- The restriction of the degree one cochain `κ` to the closed set `≤ s`, relative to its
boundary, is a coboundary. -/
noncomputable def ResidueZero (s : V) (κ : flagSum G (0 + 1)) : Prop :=
  ∃ (a : flagSum (restrictDiagram (restrictDiagram G (inP (fun x => x ≤ s)))
      (frontierInP (fun x => x ≤ s))) (0 + 1))
    (b : flagSum (restrictDiagram G (inP (fun x => x ≤ s))) 0),
    resInr G (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0 + 1) κ =
      inclSum (restrictDiagram G (inP (fun x => x ≤ s))) (frontierInP (fun x => x ≤ s)) (0 + 1) a +
        flagD (restrictDiagram G (inP (fun x => x ≤ s))) 0 b

end Residue

namespace GeomContext

variable (c : GeomContext)

/-- The top stratum. -/
noncomputable abbrev top (t : FlowTriple c.P) (h : c.F.X.Supp t) : c.F.X.Strata t :=
  FModule.Strata.top c.F.X t h

theorem codim_top (t : FlowTriple c.P) (h : c.F.X.Supp t) : (c.top t h).codim = 0 :=
  (FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl

/-- The boundary diagram over the strata below the top one. -/
noncomputable abbrev below (t : FlowTriple c.P) (h : c.F.X.Supp t) :
    Diagram c.R {a : c.F.X.Strata t // a ≠ c.top t h} :=
  restrictDiagram (bdDiag (c.coh t)) (belowTop (c.top t h))

/-- The inclusion of the part below the top stratum into `C_vir(∂X)⁺`. -/
noncomputable abbrev incl (t : FlowTriple c.P) (h : c.F.X.Supp t) (q : ℤ) :
    flagSum (c.below t h) q →ₗ[c.R] flagSum (bdDiag (c.coh t)) q :=
  inclSum (bdDiag (c.coh t)) (belowTop (c.top t h)) q

/-- The signed fundamental section `(-1)^{vdim} ω` on the top stratum. -/
noncomputable def sigma (t : FlowTriple c.P) (h : c.F.X.Supp t) :
    ↥(GA.coeffSections (c.ω.O t (c.top t h)) c.R) :=
  ((t.vdim.negOnePow : ℤˣ) : ℤ) •
    GA.oneSection (c.ω.O t (c.top t h)) c.R (c.ω.ω t h) (c.ω.ω_section t h)

/-- The virtual boundary arrow of the atlas of the top stratum. -/
noncomputable abbrev vArrow (t : FlowTriple c.P) (h : c.F.X.Supp t) :=
  (VA.virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
    (c.data.units t (c.top t h))).app ⟨Set.univ, isCompact_univ⟩

/-- `(μ, x)` is a cycle of the cone of `C_vir(∂X)⁺ → C_vir(X rel ∂)⁺` in the class of the
fundamental section: it is cohomologous to the image of a global cycle of the cone of the top atlas
whose pointwise values are those of `(-1)^{vdim} ω`. -/
noncomputable def IsBasicClass (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (x : (augRel (c.coh t)).X 0) : Prop :=
  ((augBd (c.coh t)).d 1 2).hom μ = 0 ∧
  ((augRel (c.coh t)).d 0 1).hom x = ((augArrow (c.coh t)).f 1).hom μ ∧
  ∃ (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0),
    (∀ z : ↥(VA.closedStratum (c.subB.atlas t (c.top t h)).baseStrata ⟨c.top t h, le_refl _⟩),
      VA.IsConeValueAt (closedA c.data t (le_refl (c.top t h))) c.R
        (c.data.units t (c.top t h)) u W z
        (fun I y _ hy w l => ResolutionPinning.IntValue c.data (c.top t h)
          (c.Atl.atlas t (c.top t h)).atlas (c.ω.O t (c.top t h))
          (c.ω.isOrientation t (c.top t h)) (Resolution.incIdx c.e t (c.top t h))
          (fun I => ⟨fun y => c.hc t (c.top t h) I y.val,
            (c.hc t (c.top t h) I).continuous.comp continuous_subtype_val⟩) z
          (GA.sectionValue (c.ω.O t (c.top t h)) c.R z.val (c.sigma t h)) I y hy w l)
        (fun I y _ w l => ResolutionPinning.BdValue c.data (c.top t h)
          (c.Atl.atlas t (c.top t h)).atlas (c.ω.O t (c.top t h))
          (c.ω.isOrientation t (c.top t h)) (Resolution.incIdx c.e t (c.top t h))
          (fun I => ⟨fun y => c.hc t (c.top t h) I y.val,
            (c.hc t (c.top t h) I).continuous.comp continuous_subtype_val⟩) z
          (GA.sectionValue (c.ω.O t (c.top t h)) c.R z.val (c.sigma t h)) I y w l)) ∧
    ∃ (b : (augBd (c.coh t)).X 0) (r : (augRel (c.coh t)).X (-1)),
      ((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 =
        -μ - ((augBd (c.coh t)).d 0 1).hom b ∧
      ((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).2 =
        x + ((augArrow (c.coh t)).f 0).hom b + ((augRel (c.coh t)).d (-1) 0).hom r

end GeomContext

open GeomContext

/-! ## Statement C: top degree classes of the boundary -/

/-- **Statement C.**  A degree one cocycle of `C_vir(∂X)⁺` comes from the strata below the top
one, and a cocycle there vanishes in cohomology if its relative restrictions to all closed
codimension one strata do. -/
noncomputable def StratumClassStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t),
    (∀ μ : (augBd (c.coh t)).X 1, ((augBd (c.coh t)).d 1 2).hom μ = 0 →
      ∃ (κ : flagSum (c.below t h) (0 + 1)) (w : flagSum (bdDiag (c.coh t)) 0),
        flagD (c.below t h) (0 + 1) κ = 0 ∧
          (μ : flagSum (bdDiag (c.coh t)) (0 + 1)) =
            c.incl t h (0 + 1) κ + flagD (bdDiag (c.coh t)) 0 w) ∧
    (∀ κ : flagSum (c.below t h) (0 + 1), flagD (c.below t h) (0 + 1) κ = 0 →
      (∀ s : {a : c.F.X.Strata t // a ≠ c.top t h}, s.1.codim = 1 →
        ResidueZero (c.below t h) s κ) →
      ∃ w : flagSum (c.below t h) 0, κ = flagD (c.below t h) 0 w)

/-! ## Statement D: the residue of the fundamental class on a face stratum -/

/-- **Statement D.**  On the face stratum of `T`, the boundary part `κ₀` of the basic class of `T`
is `-(-1)^{k + gr p}` times the push forward of the basic class of the face `X`. -/
noncomputable def FaceResidueStatement : Prop :=
  ∀ (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X) (hT : c.F.X.Supp T)
    (hX : c.F.X.Supp X)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0),
    c.IsBasicClass T hT μ₀ x₀ →
    ∀ (μX : (augBd (c.coh X)).X 1) (xX : (augRel (c.coh X)).X 0),
    c.IsBasicClass X hX μX xX →
    ∀ (ν : flagSum (c.below X hX) (0 + 1)), c.incl X hX (0 + 1) ν = μX →
    ∀ (κ₀ : flagSum (c.below T hT) (0 + 1)), flagD (c.below T hT) (0 + 1) κ₀ = 0 →
    ∀ (w : flagSum (bdDiag (c.coh T)) 0),
      (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
        c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w →
    ∀ (f : flagSum (c.below T hT) (0 + 1)),
      c.incl T hT (0 + 1) f = ((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom xX →
    ∀ hs : faceStratum c.F.X d (c.top X hX) ≠ c.top T hT,
      ResidueZero (c.below T hT) ⟨faceStratum c.F.X d (c.top X hX), hs⟩
        (κ₀ + SystemLift.eps T d.k.val • f)

/-! ## Statement E: the residue of the fundamental class on a product stratum -/

/-- **Statement E.**  On the product stratum of `T`, the boundary part `κ₀` of the basic class of
`T` is `(-1)^{k + gr p}` times the exterior product of the basic classes of the factors. -/
noncomputable def ProdResidueStatement : Prop :=
  ∀ (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B) (hT : c.F.X.Supp T)
    (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0),
    c.IsBasicClass T hT μ₀ x₀ →
    ∀ (μA : (augBd (c.coh A)).X 1) (xA : (augRel (c.coh A)).X 0),
    c.IsBasicClass A hA μA xA →
    ∀ (μB : (augBd (c.coh B)).X 1) (xB : (augRel (c.coh B)).X 0),
    c.IsBasicClass B hB μB xB →
    ∀ (νA : flagSum (c.below A hA) (0 + 1)), c.incl A hA (0 + 1) νA = μA →
    ∀ (νB : flagSum (c.below B hB) (0 + 1)), c.incl B hB (0 + 1) νB = μB →
    ∀ (κ₀ : flagSum (c.below T hT) (0 + 1)), flagD (c.below T hT) (0 + 1) κ₀ = 0 →
    ∀ (w : flagSum (bdDiag (c.coh T)) 0),
      (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
        c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w →
    ∀ (f : flagSum (c.below T hT) (0 + 1)),
      c.incl T hT (0 + 1) f =
        ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
          (HA.tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
            (xA ⊗ₜ[c.R] xB)) →
    ∀ hs : prodStratum c.F.X d (c.top A hA) (c.top B hB) ≠ c.top T hT,
      ResidueZero (c.below T hT) ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩
        (κ₀ - SystemLift.eps T d.k.val • f)

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
end
