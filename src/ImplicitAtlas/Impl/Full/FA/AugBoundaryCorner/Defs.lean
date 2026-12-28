/-
Definitions and statements of the corner-value lemma for the boundary of the augmented
virtual cochains (used by XT3_FLOER_AUG_BDRY_FACE and XT3_FLOER_AUG_BDRY_PROD).
Intended path: src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Defs.lean.
-/
import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

section Value

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The interior clause of `VA.IsConeValueAt`, for a cycle of the relative virtual cochains
at the point `x` (no boundary summand). -/
def IsRelValueAt (u : GA.NormalProductLaws A R) (x : X)
    (z : ((virtualRel A R h).obj (pointK x)).cycles 0)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop) : Prop :=
  ∀ (I : Finset ι) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
    (hy : y.val ∉ A.charts.bd I)
    (hN : (chainIndex (chainShift A)).f
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
    (b : (sliceChains A R I (pointK x)).X
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
    (zx : ((virtualRel A R h).obj (pointK x)).cycles 0),
    (((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx =
      ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
        (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R I (pointK x)).f _).hom b)) →
    (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom z =
      (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom zx →
    ∀ (w : GA.ObsLine A.lab I R) (l : GA.interiorLine A I y R), int I y p hy w l →
    ∀ (v : GA.ObsLine A.lab (Finset.univ \ I) R)
      (ζ : (slicePair A R I y).cycles
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))),
      ((slicePair A R I y).iCycles
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
        ((evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport A I (pointK x)) (y, 0)
            (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom b →
      ((slicePair A R I y).homologyπ
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
        HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
          (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I)) (l ⊗ₜ[R] v)

end Value

/-- The iterated boundary orientation of `ω(t)` along a chain of strata ending at the top one:
`d` is applied to the top section, then to the result, and so on down to `τ 0`. -/
def cornerSection (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) :
    (p : ℕ) → (τ : BarFlag (c.F.X.Strata t) p) → τ (Fin.last p) = c.top t h →
      ∀ x : CornerSpace c.F.toFlowCategoryDiagram t (τ 0), ↥((c.ω.O t (τ 0)).fiber x)
  | 0, τ, hτ =>
      have e : τ 0 = c.top t h := hτ
      e ▸ c.ω.ω t h
  | p + 1, τ, hτ => fun x =>
      c.ω.d t (τ (Fin.succ 0))
        (cornerSection c t h p ((Fin.succOrderEmb (p + 1)).trans τ) hτ)
        (τ 0) (τ.monotone (Fin.zero_le _)) x.val x.property

/-- The sign `-(-1)^{p(p-1)/2} (-1)^{vdim t}` of the value at a corner of codimension `p`. -/
def cornerSign (c : GeomContext) (t : FlowTriple c.P) (p : ℕ) : ℤ :=
  -((-1 : ℤ) ^ (p * (p - 1) / 2)) * ((t.vdim.negOnePow : ℤˣ) : ℤ)

/-- The component of a total degree `0` cochain of `C_vir(∂X)⁺` at a chain of length `p ≥ 1`
starting at a stratum of codimension `p`, as a degree `0` relative cochain of that stratum. -/
def cornerComponent (c : GeomContext) (t : FlowTriple c.P) (p : ℕ) (hp : 1 ≤ p)
    (τ : BarFlag (c.F.X.Strata t) p) (hc : (τ 0).codim = p)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    (relV c.data t (τ.monotone (Fin.zero_le (Fin.last p)))).X 0 :=
  have hnot : ¬ ((τ 0).codim = 0 ∧ (τ (Fin.last p)).codim = 0) := fun H => by
    have := H.1; omega
  ((relV c.data t (τ.monotone (Fin.zero_le (Fin.last p)))).XIsoOfEq
      (show (0 : ℤ) + (p : ℤ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
    (((eqToHom (bdTerm_of_not c.data t (τ.monotone (Fin.zero_le (Fin.last p))) hnot)).f
        (0 + (p : ℤ))).hom
      (DirectSum.component c.R (BarFlag (c.F.X.Strata t) p)
        (fun σ => (flagValue (bdDiag (c.coh t)) σ).X (0 + (p : ℤ))) τ
        (DirectSum.component c.R ℕ
          (fun k => flagColumn (bdDiag (c.coh t)) k (0 + (k : ℤ))) p β)))

/-- **The corner value lemma.**  Let `W` represent `(-1)^{vdim} ω` on the top atlas and let `β`
be a degree `0` cochain of the boundary with `bdTop W.1 + D β` supported below the top stratum.
Then at every interior point of a codimension `p ≥ 1` stratum `τ 0`, the component of `β` on a
chain `τ 0 < ⋯ < top` of length `p`, enlarged to the atlas of `τ 0`, is a cycle whose value is
`-(-1)^{p(p-1)/2} (-1)^{vdim}` times the iterated boundary of `ω` along the chain. -/
def CornerValueStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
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
          (GA.sectionValue (c.ω.O t (c.top t h)) c.R z.val (c.sigma t h)) I y w l)) →
    ∀ (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)),
    c.incl t h (0 + 1) κ =
      -(@id (flagSum (bdDiag (c.coh t)) (0 + 1))
          (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom
            (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1)) -
        flagD (bdDiag (c.coh t)) 0 β →
    ∀ (p : ℕ) (hp : 1 ≤ p) (τ : BarFlag (c.F.X.Strata t) p)
      (hτ : τ (Fin.last p) = c.top t h) (hc : (τ 0).codim = p)
      (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩)),
      (c.subB.atlas t (τ 0)).baseStrata.level x.val = ⟨τ 0, le_refl _⟩ →
    ∀ (u0 : GA.NormalProductLaws (closedA c.data t (le_refl (τ 0))) c.R),
    ∃ z : ((virtualRel (closedA c.data t (le_refl (τ 0))) c.R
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
            ((1 : c.R) ⊗ₜ[ℤ] cornerSection c t h p τ hτ x.val)) I y hy w l)

/-- Companion: at an interior point of a stratum the value determines the class. -/
def RelValueUniqueStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s : c.F.X.Strata t)
    (u0 : GA.NormalProductLaws (closedA c.data t (le_refl s)) c.R)
    (x : ↥(VA.closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl _⟩)),
    (c.subB.atlas t s).baseStrata.level x.val = ⟨s, le_refl _⟩ →
    ∀ (sx : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val))
      (z z' : ((virtualRel (closedA c.data t (le_refl s)) c.R
        (c.data.units t s)).obj (pointK x)).cycles 0),
    (∀ z₀ ∈ ({z, z'} : Set _),
      IsRelValueAt (closedA c.data t (le_refl s)) c.R (c.data.units t s) u0 x z₀
        (fun I y _ hy w l => ResolutionPinning.IntValue c.data s
          (c.Atl.atlas t s).atlas (c.ω.O t s)
          (c.ω.isOrientation t s) (Resolution.incIdx c.e t s)
          (fun I => ⟨fun y => c.hc t s I y.val,
            (c.hc t s I).continuous.comp continuous_subtype_val⟩) x sx I y hy w l)) →
    (((virtualRel (closedA c.data t (le_refl s)) c.R
        (c.data.units t s)).obj (pointK x)).homologyπ 0).hom z =
      (((virtualRel (closedA c.data t (le_refl s)) c.R
        (c.data.units t s)).obj (pointK x)).homologyπ 0).hom z'

/-- Single point version of the enlargement: for `x` in the open stratum `s`, the map
`C_vir(X_{≤ s} rel ∂; A_{≥ u}) → C_vir(X_{≤ s} rel ∂; A_{≥ s})` is injective on `H^0` at `x`,
stated on a global cochain `y` whose restriction to `x` is closed. -/
def ExtendMapPointInjectiveStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s u : c.F.X.Strata t) (h : s ≤ u)
    (x : ↥(VA.closedStratum (c.subB.atlas t u).baseStrata ⟨s, h⟩))
    (x' : ↥(VA.closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl s⟩)),
    x'.val.val = x.val.val →
    (c.subB.atlas t u).baseStrata.level x.val = ⟨s, h⟩ →
    ∀ y : (relV c.data t h).X 0,
      (((virtualRel (closedA c.data t h) c.R (c.data.units t u)).obj (pointK x)).d 0 1).hom
          ((((virtualRel (closedA c.data t h) c.R (c.data.units t u)).res
            (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom y) = 0 →
      (∃ b' : ((virtualRel (closedA c.data t (le_refl s)) c.R
            (c.data.units t s)).obj (pointK x')).X (-1),
          (((virtualRel (closedA c.data t (le_refl s)) c.R
              (c.data.units t s)).obj (pointK x')).d (-1) 0).hom b' =
            (((virtualRel (closedA c.data t (le_refl s)) c.R (c.data.units t s)).res
              (fullSupport _) (pointK x') (Set.subset_univ _)).f 0).hom
              (((extendMap c.data t (le_refl s) h).f 0).hom y)) →
      ∃ b : ((virtualRel (closedA c.data t h) c.R (c.data.units t u)).obj (pointK x)).X (-1),
        (((virtualRel (closedA c.data t h) c.R (c.data.units t u)).obj (pointK x)).d (-1) 0).hom b =
          (((virtualRel (closedA c.data t h) c.R (c.data.units t u)).res
            (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom y

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
