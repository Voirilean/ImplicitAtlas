/-
Statements of the three flat children of `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP`
(the induction step of the corner value lemma for the boundary of the augmented virtual
cochains, Pardon, arXiv:1309.2370v6, §7.3 (7.3.4)–(7.3.5)):
1. `StepAlgStatement`: algebraic tower of local cone 0-cycles and boundary-sum decompositions.
2. `StepCornerStatement`: chart-level corner excision descent across codimension-one faces.
3. `StepFinalStatement`: final interior face step and enlargement transport to the stratum atlas.
Shared by the three children and by the sorry-free reduction of the parent card.
-/
import ImplicitAtlas.Specs.Full.FA.AugCornerValueParts
import ImplicitAtlas.Specs.Full.FA.AugCornerTransport
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Flow

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedVariables false

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

/-! ## Boundary pushforward over arbitrary compact sets -/

section PushBdy

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
  (K0 : KSet ↥(closedStratum SA.baseStrata t)) (K1 : KSet ↥(closedStratum SA.baseStrata s))
  (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
    (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ K0.1)

include hts hK in
theorem pushBdy_supp (I J : Finset ι) (p : ↥(deform (closedAtlas SA hv t) I J))
    (hp : inclStratum SA hv I J hts.le p ∈ supp (closedAtlas SA hv s) I J K1) :
    p ∈ supp (closedAtlas SA hv t) I J K0 := by
  obtain ⟨h0, x, hx, hf⟩ := hp
  have hf' := (foot_closed SA hv s _ _ _ _).1 hf
  have hlev : SA.baseStrata.level x.val ≤ t := by
    rw [← level_of_base SA J _ x.val hf']
    exact p.val.2.2.property
  exact ⟨h0, ⟨x.val, hlev⟩, hK x hx hlev, (foot_closed SA hv t _ _ _ _).2 hf'⟩

def pushBdyRaw (I J : Finset ι) :
    HA.singularPair R (supp (closedAtlas SA hv t) I J K0)ᶜ ⟶
      HA.singularPair R (boundarySupport (closedAtlas SA hv s) I J K1)ᶜ :=
  HA.pairMap R _ _ (inclStratumBdy SA hv hts I J)
    (fun p hp hq => hp (pushBdy_supp SA hv hts K0 K1 hK I J p hq))

theorem pushBdyRaw_equivariant (I J : Finset ι) (g : GA.Gamma SA.atlas.lab Finset.univ) :
    deformChainAct (closedAtlas SA hv t) R I J K0 g ≫ pushBdyRaw SA hv R hts K0 K1 hK I J =
      pushBdyRaw SA hv R hts K0 K1 hK I J ≫
        boundaryChainAct (closedAtlas SA hv s) R I J K1 g := by
  unfold pushBdyRaw deformChainAct boundaryChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

def pushBdyFix (I J : Finset ι) :
    twistedChains (closedAtlas SA hv t) R I J K0 ⟶
      boundaryChains (closedAtlas SA hv s) R I J K1 :=
  fixedMap R SA.atlas.lab Finset.univ _ (deformChainAct (closedAtlas SA hv t) R I J K0)
    _ (boundaryChainAct (closedAtlas SA hv s) R I J K1)
    (pushBdyRaw SA hv R hts K0 K1 hK I J) (pushBdyRaw_equivariant SA hv R hts K0 K1 hK I J)

def pushBdyVert (k : ℤ) (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + k)
    (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv t) R I J).obj K0).X m →ₗ[R]
      ((boundaryK (closedAtlas SA hv s) R I J).obj K1).X m' :=
  regradeShift (fun i => ((pushBdyFix SA hv R hts K0 K1 hK I J).f i).hom)
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega)

/-- Pushforward of relative virtual cochains of closed stratum `t` into boundary virtual cochains
of closed stratum `s` (`t < s`), over compatible compact sets `K0`, `K1`. -/
def pushBdy (k : ℤ) (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + k)
    (h : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq : q' = q + k) :
    ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q →ₗ[R]
      ((virtualBd (closedAtlas SA hv s) R h).obj K1).X q' :=
  flagShift _ _ k (fun I J _ m m' e => pushBdyVert SA hv R hts K0 K1 hK k hk I J m m' e) q q' hq

omit [Fintype ι] in
theorem pointK_compat {t s : S} (x0 : ↥(closedStratum SA.baseStrata t))
    (x1 : ↥(closedStratum SA.baseStrata s)) (h01 : x0.val = x1.val) :
    ∀ z ∈ (pointK x1).1, ∀ hz : SA.baseStrata.level z.val ≤ t,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ (pointK x0).1 := by
  intro z hz _
  change z = x1 at hz
  subst hz
  exact Subtype.ext h01.symm

end PushBdy

/-! ## Local boundary cone value predicate -/

/-- The boundary clause of `VA.IsConeValueAt`, stated directly for a local cone `0`-cycle `Wx`
at `x` (without requiring a global cone cycle). -/
def IsLocalConeBdValueAt {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (u : GA.NormalProductLaws A R) (x : X)
    (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop) : Prop :=
  ∀ (I : Finset ι) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x))
    (hM : (chainIndex (chainShift A)).f
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 1)
    (a : (boundarySliceChains A R I (pointK x)).X
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
    (Wx' : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
    (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx').1 =
      ((HA.vertexIncl (bdDiagram A R h (pointK x)) I).f (0 + 1)).hom
        (((boundaryChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hM).inv.hom
          (((boundarySliceChainMap A R I (pointK x)).f _).hom a)) →
    ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx =
      ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx' →
    ∀ (w : GA.ObsLine A.lab I R) (c : GA.boundaryLine A I y.val y.property R),
      bdv I y p w c →
    ∀ (v : GA.ObsLine A.lab (Finset.univ \ I) R)
      (ζ : (boundarySlicePair A R I y).cycles
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))),
      ((boundarySlicePair A R I y).iCycles
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
        ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
            (obsCross A R u I w v) ≫
          toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
            (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom a →
      ((boundarySlicePair A R I y).homologyπ
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
        HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
          (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I)) (c ⊗ₜ[R] v)

/-- Boundary analogue of `CornerTransport.RefValue`: the boundary value at a boundary regular point
of an atlas `A` referred to `pA` through `(f, m)`. -/
def RefBdValue {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {ι μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq μ] {d d' : ℤ}
    (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f)))
    (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (I : Finset ι) (y : GA.BoundaryRegular A I)
    (w : GA.ObsLine A.lab I R) (c : GA.boundaryLine A I y.val y.property R) : Prop :=
  ∃ (g : O.fiber p) (r : R), sx = r ⊗ₜ[ℤ] g ∧
  ∃ (y' : pA.Regular (I.image f)) (_ : y'.val = m I y.val.val)
    (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base p))
    (hy' : y'.val ∈ pA.charts.bd (I.image f))
    (φ : C(GA.E A.lab I, GA.E pA.lab (I.image f)))
    (_ : ∀ v (a : ↥I), HEq (φ v ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (v a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE A.lab I = GA.dimE pA.lab (I.image f))
    (χ : C(GA.BoundaryRegular A I, GA.BoundaryRegular pA (I.image f)))
    (_ : ∀ z, (χ z).val.val = m I z.val.val)
    (hχ : Set.MapsTo χ {(⟨y.val, y.property⟩ : GA.BoundaryRegular A I)}ᶜ
      {(⟨y', hy'⟩ : GA.BoundaryRegular pA (I.image f))}ᶜ)
    (hn : GA.regDim A I = GA.regDim pA (I.image f))
    (wz : GA.ObsLine A.lab I ℤ)
    (cz : GA.chartLine A I y.val ℤ)
    (cR : GA.boundaryLine A I y.val y.property R),
    (boundaryLineMap _ _ χ y.property hy' hχ hn).hom cz =
        e (I.image f) p y' hf' g ((obsLineMap φ hφ hd).hom wz) ∧
      GA.IsCoeffClass R {0}ᶜ (GA.dimE A.lab I) wz w ∧
      GA.IsCoeffClass R {(⟨y.val, y.property⟩ : GA.BoundaryRegular A I)}ᶜ
        (GA.regDim A I - 1)
        ((eqToHom (GA.chartLine_of_bd _ I y.val y.property ℤ)).hom cz) cR ∧
      c = r • cR

/-- Index map referring `closedA c.data t hsu` (`s ≤ u`) into `(c.Atl.atlas t s).atlas`. -/
def cornerRefIdx (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t} (hsu : s ≤ u) :
    cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u →
      cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t s :=
  fun a => Resolution.incIdx c.e t s (restrIdx c.subB.index hsu a)

/-- Characterization of the canonical chart reference maps from `closedA c.data t hsu` to
`(c.Atl.atlas t s).atlas`. -/
def IsCornerRefMap (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t} (hsu : s ≤ u)
    (mu : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hsu).charts.space I,
        (c.Atl.atlas t s).atlas.charts.space (I.image (cornerRefIdx c t hsu)))) : Prop :=
  ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
    (y : (closedA c.data t hsu).charts.space I)
    (hl : (c.Atl.atlas t u).chartLevel (I.image (Resolution.incIdx c.e t u))
      (c.hc t u I y.val) ≤ ⟨s, hsu⟩),
    HEq (mu I y) (c.Atl.identification.restr t s u hsu
      (I.image (Resolution.incIdx c.e t u)) ⟨c.hc t u I y.val, hl⟩)

/-- Local boundary cone value of `Wx` on `closedA c.data t hsu` at `x`, referred to `c.Atl.atlas t s`
with orientation value `sx`. -/
structure HasCornerBdValueAt (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t} (hsu : s ≤ u)
    (uA : GA.NormalProductLaws (closedA c.data t hsu) c.R)
    (x : ↥(VA.closedStratum (c.subB.atlas t u).baseStrata ⟨s, hsu⟩))
    (hx : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s)
    (sx : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber ⟨x.val.val, hx⟩))
    (Wx : (HA.cone ((virtualBoundaryArrow (closedA c.data t hsu) c.R
      (c.data.units t u)).app (pointK x))).cycles 0) : Prop where
  exists_ref :
    ∃ mu : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
        C((closedA c.data t hsu).charts.space I,
          (c.Atl.atlas t s).atlas.charts.space (I.image (cornerRefIdx c t hsu))),
      IsCornerRefMap c t hsu mu ∧
      IsLocalConeBdValueAt (closedA c.data t hsu) c.R (c.data.units t u) uA x Wx
        (fun I y _ w cc => RefBdValue (closedA c.data t hsu) c.R (c.Atl.atlas t s).atlas
          (c.ω.O t s) (c.ω.isOrientation t s) (cornerRefIdx c t hsu) mu ⟨x.val.val, hx⟩ sx I y w cc)

theorem HasCornerBdValueAt.congr {c : GeomContext} {t : FlowTriple c.P}
    {s u : c.F.X.Strata t} {hsu : s ≤ u}
    {uA : GA.NormalProductLaws (closedA c.data t hsu) c.R}
    {x : ↥(VA.closedStratum (c.subB.atlas t u).baseStrata ⟨s, hsu⟩)}
    {hx : (c.F.toFlowCategoryDiagram.stratification t).level x.val.val ≤ s}
    {sx sx' : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber ⟨x.val.val, hx⟩)}
    {Wx : (HA.cone ((virtualBoundaryArrow (closedA c.data t hsu) c.R
      (c.data.units t u)).app (pointK x))).cycles 0}
    (hsx : sx = sx')
    (H : HasCornerBdValueAt c t hsu uA x hx sx Wx) :
    HasCornerBdValueAt c t hsu uA x hx sx' Wx := by
  subst hsx
  exact H

/-! ## Suffix chains, points in closed strata, saturated codimension, and tower signs -/

/-- The suffix of a chain `τ` of length `p + 1` having length `k ≤ p + 1`. -/
def tailFlag {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) (k : ℕ)
    (hk : k ≤ p + 1) : BarFlag S k where
  toFun i := τ ⟨p + 1 - k + i.1, by omega⟩
  inj' i j h := Fin.ext (by
    have h' := congrArg Fin.val (τ.injective h)
    simp only [Fin.val_mk] at h'
    omega)
  map_rel_iff' {i j} := by
    change τ ⟨p + 1 - k + i.1, _⟩ ≤ τ ⟨p + 1 - k + j.1, _⟩ ↔ i ≤ j
    rw [τ.le_iff_le]
    exact ⟨fun h => Nat.le_of_add_le_add_left (Fin.le_def.mp h),
      fun h => Fin.le_def.mpr (Nat.add_le_add_left h _)⟩

theorem tailFlag_last {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) (k : ℕ)
    (hk : k ≤ p + 1) : tailFlag τ k hk (Fin.last k) = τ (Fin.last (p + 1)) := by
  apply congrArg τ
  ext
  simp
  omega

theorem tailFlag_le_last {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) (k : ℕ)
    (hk : k ≤ p + 1) : tailFlag τ k hk 0 ≤ τ (Fin.last (p + 1)) :=
  tailFlag_last τ k hk ▸ (tailFlag τ k hk).monotone (Fin.zero_le (Fin.last k))

theorem tailFlag_zero_le {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) (k : ℕ)
    (hk : k ≤ p + 1) : τ 0 ≤ tailFlag τ k hk 0 :=
  τ.monotone (Fin.zero_le _)

theorem tailFlag_lt_step {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) (k : ℕ)
    (hk : k < p + 1) : tailFlag τ (k + 1) (by omega) 0 < tailFlag τ k (by omega) 0 :=
  τ.strictMono (show (⟨p + 1 - (k + 1) + 0, by omega⟩ : Fin (p + 2)) <
    ⟨p + 1 - k + 0, by omega⟩ by simp [Fin.lt_def]; omega)

theorem tailFlag_zero_lt {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) (k : ℕ)
    (hk : k ≤ p) : τ 0 < tailFlag τ k (by omega) 0 :=
  τ.strictMono (show (0 : Fin (p + 2)) < ⟨p + 1 - k + 0, by omega⟩ by simp [Fin.lt_def]; omega)

theorem tailFlag_succ {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) (k : ℕ)
    (hk : k + 1 ≤ p + 1) :
    (Fin.succOrderEmb (k + 1)).trans (tailFlag τ (k + 1) hk) = tailFlag τ k (by omega) := by
  ext i
  change τ ⟨p + 1 - (k + 1) + (i.1 + 1), _⟩ = τ ⟨p + 1 - k + i.1, _⟩
  apply congrArg τ
  ext
  simp
  omega

theorem tailFlag_full {S : Type} [PartialOrder S] {p : ℕ} (τ : BarFlag S (p + 1)) :
    tailFlag τ (p + 1) le_rfl = τ := by
  ext i
  change τ ⟨p + 1 - (p + 1) + i.1, _⟩ = τ i
  apply congrArg τ
  ext
  simp

/-- Embed a point `x` of `X_t` with `level x ≤ s` into `closedStratum (c.subB.atlas t u) ⟨s, hsu⟩`. -/
def closedPt (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t} (hsu : s ≤ u)
    (p : c.F.X.obj t) (hp : (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s) :
    ↥(VA.closedStratum (c.subB.atlas t u).baseStrata ⟨s, hsu⟩) :=
  ⟨⟨p, hp.trans hsu⟩, by
    change (c.subB.atlas t u).baseStrata.level ⟨p, hp.trans hsu⟩ ≤ ⟨s, hsu⟩
    rw [c.subB.baseStrata_eq]
    exact hp⟩

theorem saturated_codim (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
    (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1) :
    ∀ (i : Fin (p + 2)), (τ i).codim = p + 1 - i.1 := by
  have hle : ∀ (j : ℕ) (hj : j < p + 2), (τ ⟨j, hj⟩).codim ≤ p + 1 - j := by
    intro j
    induction j with
    | zero => intro _; simpa using hc.le
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := FModule.Strata.codim_strictAnti
        (τ.strictMono (show (⟨j, by omega⟩ : Fin (p + 2)) < ⟨j + 1, hj⟩ by simp [Fin.lt_def]))
      omega
  have hge : ∀ (d : ℕ) (hd : d ≤ p + 1), d ≤ (τ ⟨p + 1 - d, by omega⟩).codim := by
    intro d
    induction d with
    | zero => intro _; omega
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := FModule.Strata.codim_strictAnti
        (τ.strictMono (show (⟨p + 1 - (d + 1), by omega⟩ : Fin (p + 2)) <
          ⟨p + 1 - d, by omega⟩ by simp [Fin.lt_def]; omega))
      omega
  intro ⟨j, hj⟩
  have h1 := hle j hj
  have h2 := hge (p + 1 - j) (by omega)
  have heq : (⟨p + 1 - (p + 1 - j), by omega⟩ : Fin (p + 2)) = ⟨j, hj⟩ := by
    ext; simp; omega
  rw [heq] at h2
  simp only [Fin.val_mk]
  omega

theorem tailFlag_codim (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1))
    (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
    (k : ℕ) (hk : k ≤ p + 1) :
    (tailFlag τ k hk 0).codim = k := by
  have h0 := saturated_codim c t h τ hτ hc ⟨p + 1 - k, by omega⟩
  simp only [Fin.val_mk] at h0
  change (τ ⟨p + 1 - k + 0, _⟩).codim = k
  simp only [Nat.add_zero]
  omega

/-- Uniform sign sequence along the tower `k = 0, ..., p + 1`:
`stepSign 0 = (-1)^{vdim t}`, and `stepSign (k + 1) = cornerSign (k + 1)`. -/
def stepSign (c : GeomContext) (t : FlowTriple c.P) : ℕ → ℤ
  | 0 => ((t.vdim.negOnePow : ℤˣ) : ℤ)
  | k + 1 => cornerSign c t (k + 1)

/-- Ratio sign `σ_k ∈ {±1}` between consecutive tower levels: `σ_0 = -1`, `σ_k = (-1)^k` for `k ≥ 1`. -/
def stepSigma (R : Type) [CommRing R] : ℕ → R
  | 0 => (-1 : R)
  | k + 1 => (-1 : R) ^ (k + 1)

theorem stepSigma_sq (R : Type) [CommRing R] (k : ℕ) :
    stepSigma R k * stepSigma R k = 1 := by
  cases k with
  | zero => simp [stepSigma]
  | succ k => simp [stepSigma, ← mul_pow]

theorem stepSign_succ (c : GeomContext) (t : FlowTriple c.P) (k : ℕ) :
    (stepSign c t (k + 1) : c.R) = stepSigma c.R k * (stepSign c t k : c.R) := by
  cases k with
  | zero => simp [stepSign, stepSigma, cornerSign]
  | succ k =>
    have htri : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
      have : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      omega
    have hpow : (-1 : ℤ) ^ ((k + 2) * (k + 1) / 2) =
        (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ ((k + 1) * k / 2) := by
      rw [htri, pow_add, mul_comm]
    have hZ : stepSign c t (k + 2) = (-1 : ℤ) ^ (k + 1) * stepSign c t (k + 1) := by
      simp only [stepSign, cornerSign, Nat.add_sub_cancel]
      rw [hpow]
      ring
    have hR := congrArg (Int.cast (R := c.R)) hZ
    simpa [stepSigma] using hR

/-! ## Shared boundary-decomposition structures and statements of the three flat children -/

/-- The codimension-one boundary-sum decomposition of `W1.1` into `σ • pushBdy (W0.2)` plus
pushforwards from the other codimension-≥1 faces `s < s1, s ≠ s0` containing `p`. -/
structure HasCornerBdDecomp (c : GeomContext) (t : FlowTriple c.P) {s0 s1 u : c.F.X.Strata t}
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hp0 : (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s0)
    (σ : c.R)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs1 p (hp0.trans hlt.le))))).cycles 0)
    (W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hp0)))).cycles 0) : Prop where
  exists_decomp :
    ∃ rest : ∀ s : {s : c.F.X.Strata t // s < s1 ∧ s ≠ s0 ∧
        (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s},
      ((virtualRel (closedA c.data t (s.2.1.le.trans hs1)) c.R
        (c.data.units t u)).obj
        (pointK (closedPt c t (s.2.1.le.trans hs1) p s.2.2.2))).X
        (1 - ((s.1.codim : ℤ) - s1.codim)),
      (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
          (c.data.units t u)).app
          (pointK (closedPt c t hs1 p (hp0.trans hlt.le))))).iCycles 0).hom W1).1 =
        σ • pushBdy (c.subB.atlas t u) (c.data.valid t u) c.R
              (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt
              (pointK (closedPt c t hs0 p hp0))
              (pointK (closedPt c t hs1 p (hp0.trans hlt.le)))
              (pointK_compat _ _ _ rfl)
              ((s0.codim : ℤ) - s1.codim) (codim_dim t hlt.le hs1)
              (c.data.units t u) 0 (0 + 1) (by omega)
              ((((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
                (c.data.units t u)).app
                (pointK (closedPt c t hs0 p hp0)))).iCycles 0).hom W0).2) +
        ∑ s : {s : c.F.X.Strata t // s < s1 ∧ s ≠ s0 ∧
            (c.F.toFlowCategoryDiagram.stratification t).level p ≤ s},
          pushBdy (c.subB.atlas t u) (c.data.valid t u) c.R
            (t := ⟨s.1, s.2.1.le.trans hs1⟩) (s := ⟨s1, hs1⟩) s.2.1
            (pointK (closedPt c t (s.2.1.le.trans hs1) p s.2.2.2))
            (pointK (closedPt c t hs1 p (hp0.trans hlt.le)))
            (pointK_compat _ _ _ rfl)
            ((s.1.codim : ℤ) - s1.codim) (codim_dim t s.2.1.le hs1)
            (c.data.units t u) (1 - ((s.1.codim : ℤ) - s1.codim)) (0 + 1) (by omega)
            (rest s)

/-- The final-step single-summand boundary relation at an interior point `x'` of `s0 < s1 ≤ u`:
there exists a local relative `0`-cycle `ztop` representing `res y0` whose pushforward gives
`W1.1 = σ • pushBdy (iCycles ztop)`. -/
structure HasCornerFinalDecomp (c : GeomContext) (t : FlowTriple c.P) {s0 s1 u : c.F.X.Strata t}
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (x' : ↥(VA.closedStratum (c.subB.atlas t s0).baseStrata ⟨s0, le_refl s0⟩))
    (σ : c.R)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app
      (pointK (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le))))).cycles 0)
    (y0 : (relV c.data t hs0).X 0) : Prop where
  exists_ztop :
    ∃ ztop : ((virtualRel (closedA c.data t hs0) c.R
        (c.data.units t u)).obj
        (pointK (closedPt c t hs0 x'.val.val x'.val.property))).cycles 0,
      (((virtualRel (closedA c.data t hs0) c.R
          (c.data.units t u)).obj
          (pointK (closedPt c t hs0 x'.val.val x'.val.property))).iCycles 0).hom ztop =
        (((virtualRel (closedA c.data t hs0) c.R
          (c.data.units t u)).res (fullSupport _)
          (pointK (closedPt c t hs0 x'.val.val x'.val.property))
          (Set.subset_univ _)).f 0).hom y0 ∧
      (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
          (c.data.units t u)).app
          (pointK (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le))))).iCycles 0).hom
          W1).1 =
        σ • pushBdy (c.subB.atlas t u) (c.data.valid t u) c.R
              (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt
              (pointK (closedPt c t hs0 x'.val.val x'.val.property))
              (pointK (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le)))
              (pointK_compat _ _ _ rfl)
              ((s0.codim : ℤ) - s1.codim) (codim_dim t hlt.le hs1)
              (c.data.units t u) 0 (0 + 1) (by omega)
              ((((virtualRel (closedA c.data t hs0) c.R
                (c.data.units t u)).obj
                (pointK (closedPt c t hs0 x'.val.val x'.val.property))).iCycles 0).hom
                ztop)

/-- **Child 1 (Algebraic tower):** From `ConeValueHyp`, `BetaEq`, and `ClosureAt`, constructs at
an interior point `x` of `τ 0` the tower of local cone `0`-cycles `W_0, ..., W_p` on
`closedA (s_k ≤ τ (Fin.last (p+1)))` satisfying the base boundary value at `k = 0`, the
boundary-sum decomposition `HasCornerBdDecomp` at each `k < p`, and the single-summand final
boundary relation `HasCornerFinalDecomp` at `k = p`. -/
def StepAlgStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0), ConeValueHyp c t h u W →
    ∀ (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0 + 1)),
      BetaEq c t h W β κ → ClosureAt c t h u W β κ →
      ∀ (p : ℕ) (hp : 1 ≤ p) (τ : BarFlag (c.F.X.Strata t) (p + 1))
        (hτ : τ (Fin.last (p + 1)) = c.top t h) (hc : (τ 0).codim = p + 1)
        (x : ↥(VA.closedStratum (c.subB.atlas t (τ 0)).baseStrata ⟨τ 0, le_refl _⟩))
        (hx : (c.subB.atlas t (τ 0)).baseStrata.level x.val = ⟨τ 0, le_refl _⟩),
        ∃ Wk : ∀ k : Fin (p + 1),
              (HA.cone ((virtualBoundaryArrow
                (closedA c.data t (tailFlag_le_last τ k.1 (by omega))) c.R
                (c.data.units t (τ (Fin.last (p + 1))))).app
                (pointK (closedPt c t (tailFlag_le_last τ k.1 (by omega)) x.val.val
                  (x.val.property.trans (tailFlag_zero_le τ k.1 (by omega))))))).cycles 0,
          -- Base case k = 0: boundary value on top atlas
          (∀ uTop : GA.NormalProductLaws
              (closedA c.data t (tailFlag_le_last τ 0 (by omega))) c.R,
            HasCornerBdValueAt c t (tailFlag_le_last τ 0 (by omega)) uTop
              (closedPt c t (tailFlag_le_last τ 0 (by omega)) x.val.val
                (x.val.property.trans (tailFlag_zero_le τ 0 (by omega))))
              (x.val.property.trans (tailFlag_zero_le τ 0 (by omega)))
              ((stepSign c t 0 : c.R) ⊗ₜ[ℤ]
                cornerSection c t h 0 (tailFlag τ 0 (by omega))
                  ((tailFlag_last τ 0 (by omega)).trans hτ)
                  ⟨x.val.val, x.val.property.trans (tailFlag_zero_le τ 0 (by omega))⟩)
              (Wk ⟨0, by omega⟩)) ∧
          -- Inductive boundary-sum decomposition for k < p
          (∀ (k : ℕ) (hk : k < p),
            HasCornerBdDecomp c t
              (tailFlag_lt_step τ k (Nat.lt_succ_of_lt hk))
              (by
                rw [tailFlag_codim c t h τ hτ hc (k + 1) (Nat.succ_le_succ hk.le),
                  tailFlag_codim c t h τ hτ hc k (Nat.le_trans hk.le (Nat.le_succ p))])
              (tailFlag_le_last τ k (Nat.le_trans hk.le (Nat.le_succ p)))
              (tailFlag_le_last τ (k + 1) (Nat.succ_le_succ hk.le))
              x.val.val
              (x.val.property.trans (tailFlag_zero_le τ (k + 1) (Nat.succ_le_succ hk.le)))
              (stepSigma c.R k)
              (Wk ⟨k, Nat.lt_succ_of_lt hk⟩)
              (Wk ⟨k + 1, Nat.succ_lt_succ hk⟩)) ∧
          -- Final step k = p: single summand with ztop = res (cornerComponent β τ)
          HasCornerFinalDecomp c t
            (tailFlag_zero_lt τ p le_rfl)
            (by rw [hc, tailFlag_codim c t h τ hτ hc p (by omega)])
            (tailFlag_le_last τ p (by omega))
            (τ.monotone (Fin.zero_le (Fin.last (p + 1))))
            x
            (stepSigma c.R p)
            (Wk ⟨p, by omega⟩)
            (cornerComponent c t (p + 1) (by omega) τ hc β)

/-- **Child 2 (Corner excision descent):** For a codimension-one incidence `s0 < s1 ≤ u` and a
corner point `x` with `level x < s0`, if a local cone `0`-cycle `W1` on `closedA (s1 ≤ u)` has
boundary value `r1 ⊗ₜ sec1 x` and satisfies `HasCornerBdDecomp` with `W0`, then `W0` has boundary
value `(σ * r1) ⊗ₜ d sec1 x` on `closedA (s0 ≤ u)`. -/
def StepCornerStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level p < s0)
    (u1 : GA.NormalProductLaws (closedA c.data t hs1) c.R)
    (u0 : GA.NormalProductLaws (closedA c.data t hs0) c.R)
    (r1 : c.R) (sec1 : ∀ z : CornerSpace c.F.toFlowCategoryDiagram t s1, ↥((c.ω.O t s1).fiber z))
    (σ : c.R) (hσ : σ * σ = 1)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).cycles 0)
    (W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0),
    HasCornerBdDecomp c t hlt hcodim hs1 hs0 p hx_lt.le σ W1 W0 →
    HasCornerBdValueAt c t hs1 u1 (closedPt c t hs1 p (hx_lt.le.trans hlt.le))
      (hx_lt.le.trans hlt.le) (r1 ⊗ₜ[ℤ] sec1 ⟨p, hx_lt.le.trans hlt.le⟩) W1 →
    HasCornerBdValueAt c t hs0 u0
      (closedPt c t hs0 p hx_lt.le) hx_lt.le
      ((σ * r1) ⊗ₜ[ℤ] c.ω.d t s1 sec1 s0 hlt.le p hx_lt.le) W0

/-- **Child 3 (Final interior face step + enlargement transport):** For a codimension-one incidence
`s0 < s1 ≤ u` and an interior point `x` of `s0` (`level x = s0`), if a local cone `0`-cycle `W1`
on `closedA (s1 ≤ u)` has boundary value `r1 ⊗ₜ sec1 x` and satisfies `HasCornerFinalDecomp` with
`y0`, then `extendMap y0` has `IsRelValueAt` on `closedA (le_refl s0)` with value
`(σ * r1) ⊗ₜ d sec1 x`. -/
def StepFinalStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (x' : ↥(VA.closedStratum (c.subB.atlas t s0).baseStrata ⟨s0, le_refl s0⟩))
    (hx_eq : (c.subB.atlas t s0).baseStrata.level x'.val = ⟨s0, le_refl s0⟩)
    (u1 : GA.NormalProductLaws (closedA c.data t hs1) c.R)
    (u0 : GA.NormalProductLaws (closedA c.data t (le_refl s0)) c.R)
    (r1 : c.R) (sec1 : ∀ z : CornerSpace c.F.toFlowCategoryDiagram t s1, ↥((c.ω.O t s1).fiber z))
    (σ : c.R) (hσ : σ * σ = 1)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app
      (pointK (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le))))).cycles 0)
    (y0 : (relV c.data t hs0).X 0),
    HasCornerFinalDecomp c t hlt hcodim hs1 hs0 x' σ W1 y0 →
    HasCornerBdValueAt c t hs1 u1
      (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le))
      (x'.val.property.trans hlt.le)
      (r1 ⊗ₜ[ℤ] sec1 ⟨x'.val.val, x'.val.property.trans hlt.le⟩) W1 →
    ∃ z : ((virtualRel (closedA c.data t (le_refl s0)) c.R
        (c.data.units t s0)).obj (pointK x')).cycles 0,
      (((virtualRel (closedA c.data t (le_refl s0)) c.R
          (c.data.units t s0)).obj (pointK x')).iCycles 0).hom z =
        (((virtualRel (closedA c.data t (le_refl s0)) c.R
            (c.data.units t s0)).res (fullSupport _) (pointK x') (Set.subset_univ _)).f 0).hom
          (((extendMap c.data t (le_refl s0) hs0).f 0).hom y0) ∧
      IsRelValueAt (closedA c.data t (le_refl s0)) c.R (c.data.units t s0) u0 x' z
        (fun I y _ hy w l => ResolutionPinning.IntValue c.data s0
          (c.Atl.atlas t s0).atlas (c.ω.O t s0)
          (c.ω.isOrientation t s0) (Resolution.incIdx c.e t s0)
          (fun I => ⟨fun y => c.hc t s0 I y.val,
            (c.hc t s0 I).continuous.comp continuous_subtype_val⟩) x'
          ((σ * r1) ⊗ₜ[ℤ] c.ω.d t s1 sec1 s0 hlt.le x'.val.val x'.val.property) I y hy w l)

theorem cornerSection_tailFlag_succ (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1)) (hτ : τ (Fin.last (p + 1)) = c.top t h)
    (k : ℕ) (hk : k + 1 ≤ p + 1) (x : c.F.X.obj t)
    (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ tailFlag τ (k + 1) hk 0) :
    c.ω.d t (tailFlag τ k (by omega) 0)
      (cornerSection c t h k (tailFlag τ k (by omega)) ((tailFlag_last τ k (by omega)).trans hτ))
      (tailFlag τ (k + 1) hk 0) (tailFlag_lt_step τ k (by omega)).le x hx =
    cornerSection c t h (k + 1) (tailFlag τ (k + 1) hk)
      ((tailFlag_last τ (k + 1) hk).trans hτ) ⟨x, hx⟩ := by
  have aux : ∀ (σ : BarFlag (c.F.X.Strata t) k) (hσ : σ (Fin.last k) = c.top t h)
      (heq : (Fin.succOrderEmb (k + 1)).trans (tailFlag τ (k + 1) hk) = σ)
      (hle : tailFlag τ (k + 1) hk 0 ≤ σ 0),
      c.ω.d t (σ 0) (cornerSection c t h k σ hσ) (tailFlag τ (k + 1) hk 0) hle x hx =
        cornerSection c t h (k + 1) (tailFlag τ (k + 1) hk)
          ((tailFlag_last τ (k + 1) hk).trans hτ) ⟨x, hx⟩ := by
    rintro _ _ rfl _
    rfl
  exact aux _ _ (tailFlag_succ τ k hk) _

theorem cornerSection_tailFlag_top (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    {p : ℕ} (τ : BarFlag (c.F.X.Strata t) (p + 1)) (hτ : τ (Fin.last (p + 1)) = c.top t h)
    (x : c.F.X.obj t)
    (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ τ 0) :
    c.ω.d t (tailFlag τ p (by omega) 0)
      (cornerSection c t h p (tailFlag τ p (by omega)) ((tailFlag_last τ p (by omega)).trans hτ))
      (τ 0) (tailFlag_zero_lt τ p le_rfl).le x hx =
    cornerSection c t h (p + 1) τ hτ ⟨x, hx⟩ := by
  have aux : ∀ (σ : BarFlag (c.F.X.Strata t) p) (hσ : σ (Fin.last p) = c.top t h)
      (heq : (Fin.succOrderEmb (p + 1)).trans τ = σ)
      (hle : τ 0 ≤ σ 0),
      c.ω.d t (σ 0) (cornerSection c t h p σ hσ) (τ 0) hle x hx =
        cornerSection c t h (p + 1) τ hτ ⟨x, hx⟩ := by
    rintro _ _ rfl _
    rfl
  exact aux _ _ (by simpa [tailFlag_full] using tailFlag_succ τ p le_rfl) _

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
