/-
FA04 support: the terms and structure maps of the homotopy diagrams (7.3.3)–(7.3.4).

Pardon, arXiv:1309.2370v6, Definition 7.3.1.  For `s ≼ t ∈ S_X(σ,p,q)` the term is
`C_vir(X(σ,p,q)_{≤ s} rel ∂; A(σ,p,q)_{≥ t})`, shifted by `codim s`.  Here it is built from the
closed stratum `≤ s` of the atlas `A_{≥ t}` of `X_{≤ t}`.  Increasing `s` is the pushforward
between closed strata (`StratumTotal.pushOp`); decreasing `t` is the identification of
Definition 7.2.4 (i) followed by (4.2.14) with the fixed fundamental cycles of the new
obstruction spaces.  In (7.3.4) the term `s = t = s_top` is replaced by the cochains of the
boundary, and the map into it is the pushforward into the boundary of the closed stratum.
-/
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Specs.Full.VA.VirtualExtension
import ImplicitAtlas.Specs.Full.VA.VectorFundamental
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Restrict
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Shift
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Main

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}

/-! ### Finiteness -/

/-- The strata of `X(σ,p,q)` form a finite poset (Definition 7.2.4). -/
instance instFintypeStrata (t : FlowTriple P) : Fintype (D.X.Strata t) :=
  haveI := D.strataFinite t
  Fintype.ofFinite _

/-- If every `Ā(σ,p,q)` is finite, the index sets (7.2.1) are finite. -/
theorem finite_cornerIndex (Abar : FlowTriple P → Type) [∀ t, Finite (Abar t)] (t : FlowTriple P)
    (s : D.X.Strata t) : Finite (cornerIndex D Abar t s) := by
  have : Finite {x : CornerSlot t // x.OccursAbove D.X s} :=
    Finite.of_surjective
      (fun a : Σ u : {u : D.X.Strata t // s ≤ u}, Fin u.1.1.m =>
        (⟨a.1.1.1.slot a.2, a.1.1, a.1.2, a.2, rfl⟩ :
          {x : CornerSlot t // x.OccursAbove D.X s}))
      (by
        rintro ⟨x, u, hu, i, hi⟩
        exact ⟨⟨⟨u, hu⟩, i⟩, Subtype.ext hi⟩)
  unfold cornerIndex
  infer_instance

instance instFintypeCornerIndex (Abar : FlowTriple P → Type) [∀ t, Finite (Abar t)]
    (t : FlowTriple P) (s : D.X.Strata t) : Fintype (cornerIndex D Abar t s) :=
  haveI := finite_cornerIndex (D := D) Abar t s
  Fintype.ofFinite _

/-! ### Fundamental cycles -/

/-- A cycle of `C_•(E;A)_I` of degree zero (in the grading of (4.2.7)) representing the
fundamental class of the obstruction space. -/
structure VectorCycle (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι)
    (I : Finset ι) where
  val : (vectorMinus R L I).X 0
  closed : ((vectorMinus R L I).d 0 1).hom val = 0
  fundamental : ∃ c : (vectorChains R L I).cycles (GA.dimE L I),
    ((vectorChains R L I).iCycles (GA.dimE L I)).hom c =
        (vectorMinusIso R L I (GA.dimE L I)).hom.hom
          (HA.castX (vectorMinus R L I)
            (show (0 : ℤ) = (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) by omega) val) ∧
      IsVectorFundamental R L I (((vectorChains R L I).homologyπ (GA.dimE L I)).hom c)

/-- A chain over one index, moved along an equality of labels. -/
def castSeed {R : Type} [CommRing R] {l l' : IndexLabel} (h : l = l')
    (x : (vectorMinus R (CycleProduct.unitLabels l) Finset.univ).X 0) :
    (vectorMinus R (CycleProduct.unitLabels l') Finset.univ).X 0 := by
  subst h
  exact x

theorem castSeed_heq {R : Type} [CommRing R] {l l' : IndexLabel} (h : l = l')
    (x : (vectorMinus R (CycleProduct.unitLabels l) Finset.univ).X 0) :
    HEq (castSeed h x) x := by
  subst h
  rfl

theorem isFund_castSeed {R : Type} [CommRing R] {l l' : IndexLabel} (h : l = l')
    (x : (vectorMinus R (CycleProduct.unitLabels l) Finset.univ).X 0)
    (hx : CycleProduct.IsFund R (CycleProduct.unitLabels l) Finset.univ x) :
    CycleProduct.IsFund R (CycleProduct.unitLabels l') Finset.univ (castSeed h x) := by
  subst h
  exact hx

/-! ### The input data -/

/-- The data of Definition 7.3.1: an atlas on a flow category diagram with finite base index sets,
its identifications, unit group orders, and one fixed fundamental cycle `[E_a]` for every base
index `a` (Definition 7.5.3 (iii)).  The cycles of the obstruction spaces which are added along the
identifications are exterior products of these (`restrCycle`, `faceCycle`), and the orientation
signs are fixed values (`Signs`); neither is data.  The validity fields are the atlas axioms of the
closed strata (Definition 6.1.6) and of the subatlases (Definition 5.1.1). -/
structure AugmentationData (A : CornerAtlas D) [∀ t, Finite (A.index t)] (R : Type)
    [CommRing R] where
  ident : CornerIdentification A
  valid : ∀ (t : FlowTriple P) (u : D.X.Strata t), ClosedStratumValid (A.atlas t u)
  units : ∀ (t : FlowTriple P) (u : D.X.Strata t), GA.UnitsAt (A.atlas t u).atlas.lab R
  restrValid : ∀ (t : FlowTriple P) (s u u' : D.X.Strata t) (hs : s ≤ u') (h : u' ≤ u),
    GA.RestrictionValid (closedAtlas (A.atlas t u') (valid t u') ⟨s, hs⟩)
      (Set.range (restrIdx A.index h))
  faceValid : ∀ {T X : FlowTriple P} (d : FaceDatum T X) (s u : D.X.Strata X) (h : s ≤ u),
    GA.RestrictionValid
      (closedAtlas (A.atlas T (faceStratum D.X d u)) (valid T _)
        ⟨faceStratum D.X d s, faceStratum_mono D.X d h⟩)
      (Set.range (faceIdx A.index d u))
  /-- The label `(Γ_a, E_a, ρ_a)` of a base index `a ∈ Ā(σ,p,q)`. -/
  baseLabel : ∀ t : FlowTriple P, A.index t → IndexLabel
  /-- Every position of a base index in a corner index set carries its base label. -/
  baseLabel_spec : ∀ (t : FlowTriple P) (u : D.X.Strata t) (c : cornerIndex D A.index t u),
    labelAt (A.atlas t u).atlas.lab c = baseLabel c.1.1.triple c.2
  /-- The chosen fundamental cycle `[E_a]` of one base index. -/
  seed : ∀ (t : FlowTriple P) (a : A.index t),
    VectorCycle R (CycleProduct.unitLabels (baseLabel t a)) Finset.univ

/-! ### The fundamental cycles of the added obstruction spaces -/

section Cycles

variable {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R)

/-- The fixed cycle of the corner index `c`, over the label which `c` has in the atlas. -/
def AugmentationData.seedAt (t : FlowTriple P) (u : D.X.Strata t)
    (c : cornerIndex D A.index t u) :
    (vectorMinus R (CycleProduct.unitLabels (labelAt (A.atlas t u).atlas.lab c))
      Finset.univ).X 0 :=
  castSeed (data.baseLabel_spec t u c).symm (data.seed _ c.2).val

theorem AugmentationData.seedAt_heq (t : FlowTriple P) (u : D.X.Strata t)
    (c : cornerIndex D A.index t u) : HEq (data.seedAt t u c) (data.seed _ c.2).val :=
  castSeed_heq _ _

theorem AugmentationData.seedAt_isFund (t : FlowTriple P) (u : D.X.Strata t)
    (c : cornerIndex D A.index t u) :
    CycleProduct.IsFund R
      (CycleProduct.unitLabels (labelAt (A.atlas t u).atlas.lab c)) Finset.univ
      (data.seedAt t u c) :=
  isFund_castSeed _ _ (((CycleProduct.proved.2 R).1 _ _ _ _).2
    ⟨(data.seed _ c.2).closed, (data.seed _ c.2).fundamental⟩)

/-- The fundamental cycle `[E_I]` of a finite set of corner indices: the exterior product of the
fixed cycles `[E_a]` (Definition 7.5.3 (iii)). -/
def AugmentationData.cycleOn (t : FlowTriple P) (u : D.X.Strata t)
    (I : Finset (cornerIndex D A.index t u)) : VectorCycle R (A.atlas t u).atlas.lab I :=
  have h : CycleProduct.IsFund R (A.atlas t u).atlas.lab I
      (CycleProduct.cycleProd R (A.atlas t u).atlas.lab (data.seedAt t u) I) :=
    ((CycleProduct.proved.2 R).2 _ _ _).1 (data.units t u) I
      (fun c _ => data.seedAt_isFund t u c)
  { val := CycleProduct.cycleProd R (A.atlas t u).atlas.lab (data.seedAt t u) I
    closed := (((CycleProduct.proved.2 R).1 _ _ _ _).1 h).1
    fundamental := (((CycleProduct.proved.2 R).1 _ _ _ _).1 h).2 }

/-- The fundamental cycle of the obstruction spaces added when `u` decreases to `u'`. -/
def AugmentationData.restrCycle (t : FlowTriple P) (u' u : D.X.Strata t) (h : u' ≤ u) :
    VectorCycle R (A.atlas t u').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ) :=
  data.cycleOn t u' _

/-- The fundamental cycle of the obstruction spaces added along a face map. -/
def AugmentationData.faceCycle {T X : FlowTriple P} (d : FaceDatum T X) (u : D.X.Strata X) :
    VectorCycle R (A.atlas T (faceStratum D.X d u)).atlas.lab
      (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ) :=
  data.cycleOn T (faceStratum D.X d u) _

end Cycles

variable {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P)

/-! ### The terms -/

/-- The atlas `A_{≥ u}` restricted to `X_{≤ s}`. -/
abbrev closedA {s u : D.X.Strata t} (h : s ≤ u) :
    GA.Atlas ↥(closedStratum (A.atlas t u).baseStrata ⟨s, h⟩) (cornerIndex D A.index t u)
      ((A.atlas t u).baseStrata.dim ⟨s, h⟩) :=
  closedAtlas (A.atlas t u) (data.valid t u) ⟨s, h⟩

/-- `C^•_vir(X_{≤ s} rel ∂; A_{≥ u})`. -/
def relV {s u : D.X.Strata t} (h : s ≤ u) : HA.ComplexOf R :=
  (virtualRel (closedA data t h) R (data.units t u)).obj (fullSupport _)

/-- The boundary cochains of `X_{≤ s}` for `A_{≥ u}`: `C^{• - 1}_vir(∂X_{≤ s}; A_{≥ u})`. -/
def bdV {s u : D.X.Strata t} (h : s ≤ u) : HA.ComplexOf R :=
  (virtualBd (closedA data t h) R (data.units t u)).obj (fullSupport _)

/-- The term `(s,u)` of (7.3.3): the relative cochains shifted by `codim s`. -/
def relTerm {s u : D.X.Strata t} (h : s ≤ u) : HA.ComplexOf R :=
  shiftCx (s.codim : ℤ) (relV data t h)

/-- The term `(s,u)` of (7.3.4). -/
def bdTerm {s u : D.X.Strata t} (h : s ≤ u) : HA.ComplexOf R :=
  if s.codim = 0 ∧ u.codim = 0 then bdV data t h else relTerm data t h

theorem bdTerm_top {s u : D.X.Strata t} (h : s ≤ u) (ht : s.codim = 0 ∧ u.codim = 0) :
    bdTerm data t h = bdV data t h := if_pos ht

theorem bdTerm_of_not {s u : D.X.Strata t} (h : s ≤ u) (ht : ¬ (s.codim = 0 ∧ u.codim = 0)) :
    bdTerm data t h = relTerm data t h := if_neg ht

/-! ### Decreasing `u`: identification and enlargement -/

/-- Definition 7.2.4 (i): `A_{≥ u}` on `X_{≤ s}` is a subatlas of `A_{≥ u'}` for `u' ≼ u`. -/
def restrMap {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u) :
    AtlasMap (closedA data t (hs.trans h))
      ((closedA data t hs).restrict (Set.range (restrIdx A.index h))
        (data.restrValid t s u u' hs h)) :=
  restrictAtlasMap (A.atlas t u) (A.atlas t u') (data.valid t u) (data.valid t u')
    ⟨s, hs.trans h⟩ ⟨s, hs⟩ ((A.atlas t u).closedStratumPre ⟨u', h⟩)
    (fun I => ⟨fun y => ⟨y.val, le_trans y.property
      (show (⟨s, hs.trans h⟩ : {v // v ≤ u}) ≤ ⟨u', h⟩ from hs)⟩,
      continuous_subtype_val.subtype_mk _⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ hy => hy)
    (fun I J y x hf => (foot_closed (A.atlas t u) (data.valid t u) ⟨u', h⟩ I J _ _).2
      ((foot_closed (A.atlas t u) (data.valid t u) ⟨s, hs.trans h⟩ I J y x).1 hf))
    (restrIdx A.index h) (fun x y => y.1 = x.1.1) (data.ident.restr t u' u h)
    (data.ident.restr_isRestriction t u' u h)
    (fun I y => (data.ident.restr_level t u' u h I _).trans_le y.property)
    (by rw [A.baseStrata_eq, A.baseStrata_eq]; rfl)
    (data.restrValid t s u u' hs h)

/-- The structure map of (7.3.3) decreasing `u` to `u'`. -/
def extendMap {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u) :
    relV data t (hs.trans h) ⟶ relV data t hs :=
  virtualTransport (restrMap data t hs h) R (data.units t u) (fun a => data.units t u' a.val) ≫
    tensorCycle _ _ (data.restrCycle t u' u h).val (data.restrCycle t u' u h).closed ≫
    extendVirtualRel (closedA data t hs) R (data.units t u') (Set.range (restrIdx A.index h))
      (data.restrValid t s u u' hs h) (fun a => data.units t u' a.val) (fullSupport _)

/-! ### Increasing `s`: pushforward -/

theorem codim_dim {s s' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u) :
    (A.atlas t u).baseStrata.dim ⟨s', h'⟩ =
      (A.atlas t u).baseStrata.dim ⟨s, h.trans h'⟩ + ((s.codim : ℤ) - s'.codim) := by
  rw [A.baseStrata_eq]
  change (D.stratification t).dim s' = (D.stratification t).dim s + ((s.codim : ℤ) - s'.codim)
  rw [D.stratification_dim, D.stratification_dim]
  ring

/-- The pushforward between the closed strata `≤ s` and `≤ s'`. -/
def pushHom {s s' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u) :
    relTerm data t (h.trans h') ⟶ relTerm data t h' :=
  shiftHom (s.codim : ℤ) (s'.codim : ℤ)
    (fun m m' e => pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
      (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim)
      (codim_dim t h h') m m' e)
    (fun m m' n n' e e1 hn x => by
      subst hn
      have e2 : n' = m' + 1 := by omega
      subst e2
      change ((HA.totalDiagram _).d m' (m' + 1)).hom _ = _
      erw [HA.totalDiagram_d]
      refine (pushOp_d (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
        (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim)
        (codim_dim t h h') m m' e x).trans ?_
      refine congrArg (pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
        (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim)
        (codim_dim t h h') (m + 1) (m' + 1) e1) ?_
      change _ = ((HA.totalDiagram _).d m (m + 1)).hom x
      erw [HA.totalDiagram_d]
      rfl)

/-- The structure map of (7.3.3) increasing `s` to `s'`: the identity if `s = s'`, and the
pushforward otherwise. -/
def pushMap {s s' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u) :
    relTerm data t (h.trans h') ⟶ relTerm data t h' :=
  if e : s = s' then eqToHom (by subst e; rfl) else pushHom data t h h'

/-! ### The structure maps of (7.3.3) -/

/-- The map `(a,b) → (c,d)` of (7.3.3) for `a ≼ c ≼ d ≼ b`: first decrease `b` to `d`, then
increase `a` to `c`. -/
def relMap {a b c d : D.X.Strata t} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    relTerm data t h ⟶ relTerm data t i :=
  shiftMap (extendMap data t (l.trans i) r) (a.codim : ℤ) ≫ pushMap data t l i

/-! ### The pushforward into the boundary -/

section Boundary

variable {a c u : D.X.Strata t} (hac : a < c) (hcu : c ≤ u) (hc : c.codim = 0)

include hc

theorem codim_top_dim :
    (A.atlas t u).baseStrata.dim ⟨c, hcu⟩ =
      (A.atlas t u).baseStrata.dim ⟨a, hac.le.trans hcu⟩ + (a.codim : ℤ) := by
  rw [codim_dim t hac.le hcu, hc]
  simp

/-- The vertexwise pushforward into the boundary of the closed stratum `c`. -/
def bdVertex (I J : Finset (cornerIndex D A.index t u)) (m m' : ℤ)
    (e : m' = m + (a.codim : ℤ)) :
    ((partialRel (closedA data t (hac.le.trans hcu)) R I J).obj (fullSupport _)).X m →ₗ[R]
      ((boundaryK (closedA data t hcu) R I J).obj (fullSupport _)).X m' :=
  regradeShift (fun i => ((fixStratumBdy (A.atlas t u) (data.valid t u)
      (t := ⟨a, hac.le.trans hcu⟩) (s := ⟨c, hcu⟩) hac I J R (fullSupport _)).f i).hom)
    ((A.atlas t u).baseStrata.dim ⟨a, hac.le.trans hcu⟩ +
      (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ))
    ((A.atlas t u).baseStrata.dim ⟨c, hcu⟩ +
      (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ)) m m'
    (by rw [codim_top_dim t hac hcu hc]; omega)

theorem bdVertex_d (I J : Finset (cornerIndex D A.index t u)) (m m' m1 m1' : ℤ)
    (e : m' = m + (a.codim : ℤ)) (e1 : m1' = m1 + (a.codim : ℤ)) (hm : m1 = m + 1)
    (x : ((partialRel (closedA data t (hac.le.trans hcu)) R I J).obj (fullSupport _)).X m) :
    ((boundaryK (closedA data t hcu) R I J).obj (fullSupport _)).d m' m1'
        (bdVertex data t hac hcu hc I J m m' e x) =
      bdVertex data t hac hcu hc I J m1 m1' e1
        (((partialRel (closedA data t (hac.le.trans hcu)) R I J).obj (fullSupport _)).d m m1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((fixStratumBdy (A.atlas t u) (data.valid t u) (t := ⟨a, hac.le.trans hcu⟩) (s := ⟨c, hcu⟩)
      hac I J R (fullSupport _)).comm i j) y) _ _ _ _ _ _ _ _ hm x

theorem bdVertex_transfer {I J I' J' : Finset (cornerIndex D A.index t u)} (x1 : I ⊆ I')
    (x2 : I' ⊆ J') (x3 : J' ⊆ J) (m m' : ℤ) (e : m' = m + (a.codim : ℤ))
    (z : ((partialRel (closedA data t (hac.le.trans hcu)) R I J).obj (fullSupport _)).X m) :
    ((boundaryTransfer (closedA data t hcu) R I J x1 x2 x3).app (fullSupport _)).f m'
        (bdVertex data t hac hcu hc I J m m' e z) =
      bdVertex data t hac hcu hc I' J' m m' e
        (((relTransfer (closedA data t (hac.le.trans hcu)) R I J x1 x2 x3).app
          (fullSupport _)).f m z) := by
  refine regradeShift_natural _ _
    (twistedTransfer (closedA data t (hac.le.trans hcu)) R I J x1 x2 x3 (fullSupport _))
    (boundaryChainTransfer (closedA data t hcu) R I J x1 x2 x3 (fullSupport _))
    (fun i y => ?_) _ _ _ _ _ z
  have e' : fixStratumBdy (A.atlas t u) (data.valid t u) (t := ⟨a, hac.le.trans hcu⟩)
        (s := ⟨c, hcu⟩) hac I J R (fullSupport _) ≫
      boundaryChainTransfer (closedA data t hcu) R I J x1 x2 x3 (fullSupport _) =
      twistedTransfer (closedA data t (hac.le.trans hcu)) R I J x1 x2 x3 (fullSupport _) ≫
        fixStratumBdy (A.atlas t u) (data.valid t u) (t := ⟨a, hac.le.trans hcu⟩)
          (s := ⟨c, hcu⟩) hac I' J' R (fullSupport _) := by
    unfold fixStratumBdy twistedTransfer boundaryChainTransfer
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold rawStratumBdy boundaryRawTransfer rawTransfer
    erw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y

/-- The map of total complexes into the boundary cochains, of degree `codim a`. -/
def bdFlag (m m' : ℤ) (e : m' = m + (a.codim : ℤ)) :
    HA.flagSum (relDiagram (closedA data t (hac.le.trans hcu)) R (data.units t u)
        (fullSupport _)) m →ₗ[R]
      HA.flagSum (bdDiagram (closedA data t hcu) R (data.units t u) (fullSupport _)) m' :=
  flagShift _ _ (a.codim : ℤ) (fun I J _ m m' e => bdVertex data t hac hcu hc I J m m' e) m m' e

/-- The structure map of (7.3.4) into the boundary term. -/
def bdPush : relTerm data t (hac.le.trans hcu) ⟶ bdV data t hcu :=
  unshiftHom (C := relV data t (hac.le.trans hcu)) (D := bdV data t hcu) (a.codim : ℤ)
    (fun m m' e => bdFlag data t hac hcu hc m m' e)
    (fun m m' n n' e e1 hn x => by
      subst hn
      have e2 : n' = m' + 1 := by omega
      subst e2
      change ((HA.totalDiagram _).d m' (m' + 1)).hom _ = _
      erw [HA.totalDiagram_d]
      refine (flagShift_flagD (a.codim : ℤ) _
        (fun I J _ m m' m1 m1' e e1 hm y => bdVertex_d data t hac hcu hc I J m m' m1 m1' e e1 hm y)
        (fun I J I' J' e0 e' x1 x2 p p' ep y => ?_) m m' (m + 1) (m' + 1) (by omega) rfl rfl
        x).trans ?_
      · change transitionWeight (A.atlas t u).atlas.lab R (data.units t u) J J' •
            ((boundaryTransfer (closedA data t hcu) R I J x1 e' x2).app (fullSupport _)).f p'
              (bdVertex data t hac hcu hc I J p p' ep y) =
          bdVertex data t hac hcu hc I' J' p p' ep
            (transitionWeight (A.atlas t u).atlas.lab R (data.units t u) J J' •
              ((relTransfer (closedA data t (hac.le.trans hcu)) R I J x1 e' x2).app
                (fullSupport _)).f p y)
        rw [map_smul, bdVertex_transfer]
      · refine congrArg (bdFlag data t hac hcu hc (m + 1) (m' + 1) (by omega)) ?_
        change _ = ((HA.totalDiagram _).d m (m + 1)).hom x
        erw [HA.totalDiagram_d]
        rfl)

end Boundary

end ImplicitAtlas.Full.FA.AugmentedFlow
end
