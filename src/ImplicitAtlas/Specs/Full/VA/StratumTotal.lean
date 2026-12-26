import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
Definition 6.2.2 and Proposition 6.2.3 (pp. 49–50): the stratified virtual cochain complex
`C_vir(K, S; A)` (6.2.4), its differential (6.2.5), the comparison map (6.2.6)–(6.2.7) and the
statements of Proposition 6.2.3.

The orientation data of Definition 6.1.6 are carried by `StratifiedAtlas` abstractly.  Two facts
which Pardon obtains from the compatibility of the coboundary maps with the geometric boundary
maps and from Lemma 6.1.5 do not follow from these data and are therefore explicit hypotheses:
`CoboundaryAnticommute` (needed for `d² = 0`) and, for the trivializations `StratumFrames` of
`o_s` on the top strata, `InteriorFacesCancel` (needed for (6.2.7) to be a chain map).
-/
open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
open scoped Classical
open StratumTotal

/-- One degree of the stratified total complex (6.2.4): the sum over the strata of the cochains of
the stratum, tensored with its orientation line. -/
abbrev stratumTerm (R : Type) [CommRing R] (Y : Type) [Fintype Y]
    (F : Y → CochainComplex (ModuleCat.{0} R) ℤ) (O : Y → ModuleCat.{0} R) (q : ℤ) : Type :=
  ⨁ s : Y, (↥((F s).X q) ⊗[R] ↥(O s))

/-- The two components of (6.2.7): the sum over the boundary strata of dimension `d - 1` and the
sum over the strata of dimension `d`. -/
def strataProjection {X S : Type} [TopologicalSpace X] [PartialOrder S] [Fintype S]
    (σ : Stratification X S) (d : ℤ) {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
    (b : S → M) (a : S → N) : M × N :=
  (∑ s ∈ Finset.univ.filter (fun s => s ∈ σ.boundary ∧ σ.dim s = d - 1), b s,
   ∑ s ∈ Finset.univ.filter (fun s => σ.dim s = d), a s)

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-! ## The geometric hypotheses on the orientation data -/

/-- The coboundary maps anticommute across every interval of codimension two (for every stratum
which occurs at a regular point of some chart).  In Pardon this follows from the compatibility of
the coboundary maps with the geometric boundary maps (diagram (6.1.1) and
`NormalOrientationCompatibility.boundaryIso_anticomm`) and Lemma 6.1.5. -/
def CoboundaryAnticommute : Prop :=
  ∀ s u : S, SA.baseStrata.dim u = SA.baseStrata.dim s + 2 →
    (∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s) →
    ∀ v : (SA.orientData.line s).carrier,
      (∑ t : S, if h : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
          (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) then
        SA.orientData.coboundary h.2.1 h.2.2 (SA.orientData.coboundary h.1.1 h.1.2 v) else 0) = 0

/-- An integer function on the regular chart points of `X_{≤ s}`, locally constant, invariant
under the chart groups and compatible with the footprint maps. -/
structure StratumWeight (s : S) where
  val : ∀ J : Finset ι,
    {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s} → ℤ
  locallyConstant : ∀ J, IsLocallyConstant (val J)
  invariant : ∀ (J : Finset ι) (g : GA.Gamma SA.atlas.lab J)
    (x y : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s}),
    y.1 = SA.atlas.charts.act J g x.1 → val J y = val J x
  footprint : ∀ (I J : Finset ι)
    (y : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s})
    (x : {x : SA.atlas.charts.space I // x ∈ SA.atlas.charts.reg I ∧ SA.chartLevel I x ≤ s}),
    GA.Foot SA.atlas.transitions I J y.1 x.1 → val J y = val I x

namespace StratumWeight
variable {SA} {s t : S}

theorem ext' {w w' : StratumWeight SA s} (h : ∀ J x, w.val J x = w'.val J x) : w = w' := by
  cases w
  cases w'
  simp only [StratumWeight.mk.injEq]
  funext J x
  exact h J x

instance : Zero (StratumWeight SA s) :=
  ⟨{ val := fun _ _ => 0
     locallyConstant := fun _ => IsLocallyConstant.const 0
     invariant := fun _ _ _ _ _ => rfl
     footprint := fun _ _ _ _ _ => rfl }⟩

instance : Add (StratumWeight SA s) :=
  ⟨fun w w' =>
    { val := fun J x => w.val J x + w'.val J x
      locallyConstant := fun J => (w.locallyConstant J).add (w'.locallyConstant J)
      invariant := fun J g x y h =>
        congrArg₂ (· + ·) (w.invariant J g x y h) (w'.invariant J g x y h)
      footprint := fun I J y x h =>
        congrArg₂ (· + ·) (w.footprint I J y x h) (w'.footprint I J y x h) }⟩

instance : AddCommMonoid (StratumWeight SA s) where
  add_assoc a b c := ext' fun _ _ => add_assoc _ _ _
  zero_add a := ext' fun _ _ => zero_add _
  add_zero a := ext' fun _ _ => add_zero _
  add_comm a b := ext' fun _ _ => add_comm _ _
  nsmul := nsmulRec

/-- Value at a point, as an additive map in the weight. -/
def eval (J : Finset ι)
    (x : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s}) :
    StratumWeight SA s →+ ℤ where
  toFun w := w.val J x
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction to a smaller closed stratum. -/
def restrict (hst : s ≤ t) : StratumWeight SA t →+ StratumWeight SA s where
  toFun w :=
    { val := fun J x => w.val J ⟨x.1, x.2.1, x.2.2.trans hst⟩
      locallyConstant := fun J => (w.locallyConstant J).comp_continuous
        (Continuous.subtype_mk continuous_subtype_val _)
      invariant := fun J g x y h => w.invariant J g _ _ h
      footprint := fun I J y x h => w.footprint I J _ _ h }
  map_zero' := rfl
  map_add' _ _ := rfl

end StratumWeight

/-- Trivializations `o_s ≅ ℤ` over the charts of the top-dimensional strata: the identification
`o_{(X_J)_{≤ s}} ⊗ o_s = o_{X_J}` used in (6.2.7).  It is locally constant, not necessarily
constant. -/
structure StratumFrames where
  frame : ∀ (t : S), SA.baseStrata.dim t = d → ∀ J : Finset ι,
    {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ t} →
    ((SA.orientData.line t).carrier ≃ₗ[ℤ] ℤ)
  locallyConstant : ∀ (t : S) (ht : SA.baseStrata.dim t = d) (J : Finset ι)
    (v : (SA.orientData.line t).carrier), IsLocallyConstant (fun x => frame t ht J x v)
  invariant : ∀ (t : S) (ht : SA.baseStrata.dim t = d) (J : Finset ι)
    (g : GA.Gamma SA.atlas.lab J)
    (x y : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ t}),
    y.1 = SA.atlas.charts.act J g x.1 → frame t ht J y = frame t ht J x
  footprint : ∀ (t : S) (ht : SA.baseStrata.dim t = d) (I J : Finset ι)
    (y : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ t})
    (x : {x : SA.atlas.charts.space I // x ∈ SA.atlas.charts.reg I ∧ SA.chartLevel I x ≤ t}),
    GA.Foot SA.atlas.transitions I J y.1 x.1 → frame t ht J y = frame t ht I x

/-- The weight `x ↦ frame(x) v`, additive in `v`. -/
def StratumFrames.weight (F : StratumFrames SA) (t : S)
    (ht : SA.baseStrata.dim t = d) : (SA.orientData.line t).carrier →+ StratumWeight SA t where
  toFun v :=
    { val := fun J x => F.frame t ht J x v
      locallyConstant := fun J => F.locallyConstant t ht J v
      invariant := fun J g x y h => DFunLike.congr_fun (F.invariant t ht J g x y h) v
      footprint := fun I J y x h => DFunLike.congr_fun (F.footprint t ht I J y x h) v }
  map_zero' := StratumWeight.ext' fun _ _ => map_zero _
  map_add' _ _ := StratumWeight.ext' fun _ _ => map_add _ _ _

/-- The two top strata adjacent to an interior stratum of codimension one induce opposite
orientations on it.  In Pardon this follows from Lemma 6.1.5 (v) and the same compatibility. -/
def InteriorFacesCancel (F : StratumFrames SA) : Prop :=
  ∀ (r : S) (hr : SA.baseStrata.dim r = d - 1), r ∉ SA.baseStrata.boundary →
    ∀ (J : Finset ι)
      (x : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ r})
      (v : (SA.orientData.line r).carrier),
      (∑ t : S, if h : r ≤ t ∧ SA.baseStrata.dim t = d then
        F.frame t h.2 J ⟨x.1, x.2.1, x.2.2.trans h.1⟩
          (SA.orientData.coboundary h.1 (by omega) v) else 0) = 0

/-! ## The operators between strata -/

variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
  (K : KSet X)

/-- The relative interval diagram of the atlas on `X_{≤ s}` over `K ∩ X_{≤ s}`. -/
abbrev stratumDiagram (s : S) : HA.Diagram R (Finset ι) :=
  relDiagram (closedAtlas SA hv s) R h (closedK SA K s)

/-- A weight read on the deformation spaces of `X_{≤ s}`. -/
def onDeform {s : S} (w : StratumWeight SA s) (I J : Finset ι) :
    ↥(deform (closedAtlas SA hv s) I J) → R :=
  fun p => (w.val J ⟨p.val.2.2.val, p.property.2.1, p.val.2.2.property⟩ : R)

theorem onDeform_lc {s : S} (w : StratumWeight SA s) (I J : Finset ι) :
    IsLocallyConstant (onDeform SA hv R w I J) :=
  (IsLocallyConstant.comp_continuous (w.locallyConstant J)
    (Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _)).comp
    (fun n : ℤ => (n : R))

theorem onDeform_inv {s : S} (w : StratumWeight SA s) (I J : Finset ι)
    (g : GA.Gamma SA.atlas.lab Finset.univ) (p : ↥(deform (closedAtlas SA hv s) I J)) :
    onDeform SA hv R w I J (deformAct (closedAtlas SA hv s) I J g p) =
      onDeform SA hv R w I J p :=
  congrArg (fun n : ℤ => (n : R))
    (w.invariant J (GA.gammaRes SA.atlas.lab (Finset.subset_univ J) g) _ _ rfl)

theorem onDeform_map {s : S} (w : StratumWeight SA s) {I J I' J' : Finset ι} (a : I ⊆ I')
    (b : I' ⊆ J') (c : J' ⊆ J) (p : ↥(deform (closedAtlas SA hv s) I J)) :
    onDeform SA hv R w I' J' (deformMap (closedAtlas SA hv s) I J a b c p) =
      onDeform SA hv R w I J p :=
  congrArg (fun n : ℤ => (n : R))
    (w.footprint J' J _ _ ((foot_closed SA hv s _ _ _ _).1
      (Foot_deformMap (closedAtlas SA hv s) I J a b c p))).symm

/-! ### Pushforward between strata (6.2.5) -/

def pushComp {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (I J : Finset ι) (m m' : ℤ)
    (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m →ₗ[R]
      ((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).X m' :=
  regradeShift (fun i => ((fixStratum SA hv I J R K hst).f i).hom)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega)

/-- The pushforward `C_vir(X_{≤ s} rel ∂) → C_vir(X_{≤ t} rel ∂)`, raising the degree by
`dim t - dim s`. -/
def pushOp {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (q q' : ℤ) (hq : q' = q + k) :
    HA.flagSum (stratumDiagram SA hv R h K s) q →ₗ[R]
      HA.flagSum (stratumDiagram SA hv R h K t) q' :=
  flagShift _ _ k (fun I J _ m m' e => pushComp SA hv R K hst k hk I J m m' e) q q' hq

theorem pushComp_d {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (I J : Finset ι) (m m' m1 m1' : ℤ)
    (e : m' = m + k) (e1 : m1' = m1 + k) (hm : m1 = m + 1)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    ((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).d m' m1'
        (pushComp SA hv R K hst k hk I J m m' e x) =
      pushComp SA hv R K hst k hk I J m1 m1' e1
        (((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d m m1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((fixStratum SA hv I J R K hst).comm i j) y) _ _ _ _ _ _ _ _ hm x

theorem relTransfer_pushComp {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) {I J I' J' : Finset ι} (a : I ⊆ I')
    (b : I' ⊆ J') (c : J' ⊆ J) (m m' : ℤ) (e : m' = m + k)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    ((relTransfer (closedAtlas SA hv t) R I J a b c).app (closedK SA K t)).f m'
        (pushComp SA hv R K hst k hk I J m m' e x) =
      pushComp SA hv R K hst k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv s) R I J a b c).app (closedK SA K s)).f m x) := by
  refine regradeShift_natural _ _ (twistedTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s))
    (twistedTransfer (closedAtlas SA hv t) R I J a b c (closedK SA K t)) (fun i y => ?_) _ _ _ _ _ x
  have e' : fixStratum SA hv I J R K hst ≫
      twistedTransfer (closedAtlas SA hv t) R I J a b c (closedK SA K t) =
      twistedTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s) ≫
        fixStratum SA hv I' J' R K hst := by
    unfold fixStratum twistedTransfer
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    exact (rawTransfer_rawStratum SA hv I J R K a b c hst).symm
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y

theorem pushOp_d {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagD (stratumDiagram SA hv R h K t) q' (pushOp SA hv R h K hst k hk q q' hq x) =
      pushOp SA hv R h K hst k hk (q+1) (q'+1) (by omega)
        (HA.flagD (stratumDiagram SA hv R h K s) q x) := by
  refine flagShift_flagD k _ (fun I J _ m m' m1 m1' e e1 hm y =>
    pushComp_d SA hv R K hst k hk I J m m' m1 m1' e e1 hm y) ?_ q q' (q+1) (q'+1) hq rfl rfl x
  intro a b c e hab hce l r m m' em y
  change transitionWeight SA.atlas.lab R h b e •
      ((relTransfer (closedAtlas SA hv t) R a b l hce r).app (closedK SA K t)).f m'
        (pushComp SA hv R K hst k hk a b m m' em y) =
    pushComp SA hv R K hst k hk c e m m' em
      (transitionWeight SA.atlas.lab R h b e •
        ((relTransfer (closedAtlas SA hv s) R a b l hce r).app (closedK SA K s)).f m y)
  rw [map_smul, relTransfer_pushComp]

theorem pushOp_comp {s t u : S} (hst : s ≤ t) (htu : t ≤ u) (k k' k'' : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k)
    (hk' : SA.baseStrata.dim u = SA.baseStrata.dim t + k')
    (hk'' : SA.baseStrata.dim u = SA.baseStrata.dim s + k'') (q q' q'' : ℤ) (hq : q' = q + k)
    (hq' : q'' = q' + k') (hq'' : q'' = q + k'')
    (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    pushOp SA hv R h K htu k' hk' q' q'' hq' (pushOp SA hv R h K hst k hk q q' hq x) =
      pushOp SA hv R h K (hst.trans htu) k'' hk'' q q'' hq'' x := by
  refine flagShift_comp k k' k'' _ _ _ (by omega) ?_ q q' q'' hq hq' hq'' x
  intro a b _ m m' m'' e e' e'' y
  refine regradeShift_comp _ _ _ (fun i z => ?_) _ _ _ _ _ _ _ _ _ y
  have c : fixStratum SA hv a b R K hst ≫ fixStratum SA hv a b R K htu =
      fixStratum SA hv a b R K (hst.trans htu) := by
    unfold fixStratum
    erw [fixedMap_comp]
    apply RelativePartial.fixedCongr
    exact rawStratum_comp SA hv a b R K hst htu
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) c) z

/-! ### The total differential -/

/-- The base change of the orientation line `o_s`. -/
abbrev lineR (s : S) : ModuleCat.{0} R := (SA.orientData.line s).baseChange R

/-- The coboundary map over `R`. -/
def coboundaryR {s t : S} (hst : s ≤ t) (hd : SA.baseStrata.dim t = SA.baseStrata.dim s + 1) :
    lineR SA R s →ₗ[R] lineR SA R t :=
  LinearMap.baseChange R (SA.orientData.coboundary hst hd).toLinearMap

theorem coboundaryR_tmul {s t : S} (hst : s ≤ t)
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim s + 1) (r : R)
    (v : (SA.orientData.line s).carrier) :
    coboundaryR SA R hst hd (r ⊗ₜ[ℤ] v) = r ⊗ₜ[ℤ] SA.orientData.coboundary hst hd v := rfl

/-- The summand of the stratum `s` in total degree `q`. -/
abbrev stratumSummand (s : S) (q : ℤ) : Type :=
  HA.flagSum (stratumDiagram SA hv R h K s) q ⊗[R] lineR SA R s

instance (s : S) (q : ℤ) : AddCommGroup (stratumSummand SA hv R h K s q) :=
  Module.addCommMonoidToAddCommGroup R

/-- The degree `q` term of `C_vir(K, S; A)` (6.2.4). -/
abbrev StratumTerm (q : ℤ) : Type := ⨁ s : S, stratumSummand SA hv R h K s q

theorem stratumTerm_eq (q : ℤ) :
    StratumTerm SA hv R h K q =
      stratumTerm R S (fun s => (virtualRel (closedAtlas SA hv s) R h).obj (closedK SA K s))
        (fun s => lineR SA R s) q := rfl

/-- The inclusion of the summand of the stratum `s`. -/
abbrev stratumIn (s : S) (q : ℤ) :
    stratumSummand SA hv R h K s q →ₗ[R] StratumTerm SA hv R h K q :=
  DirectSum.lof R S (fun s => stratumSummand SA hv R h K s q) s

/-- The differential on one summand: the internal differential plus `(-1)^q` times the sum of the
codimension-one pushforwards tensored with the coboundary maps. -/
def stratumDAt (s : S) (q : ℤ) :
    stratumSummand SA hv R h K s q →ₗ[R] StratumTerm SA hv R h K (q+1) :=
  (stratumIn SA hv R h K s (q+1)).comp
      (TensorProduct.map (HA.flagD (stratumDiagram SA hv R h K s) q) LinearMap.id) +
    HA.shiftSign R q • ∑ t : S,
      if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
        (stratumIn SA hv R h K t (q+1)).comp
          (TensorProduct.map (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl)
            (coboundaryR SA R h'.1 h'.2))
      else 0

/-- The differential of Definition 6.2.2. -/
def stratumD (q : ℤ) : StratumTerm SA hv R h K q →ₗ[R] StratumTerm SA hv R h K (q+1) :=
  DirectSum.toModule R S _ fun s => stratumDAt SA hv R h K s q

theorem stratumD_in (s : S) (q : ℤ) (z : stratumSummand SA hv R h K s q) :
    stratumD SA hv R h K q (stratumIn SA hv R h K s q z) = stratumDAt SA hv R h K s q z := by
  simp only [stratumD, stratumIn, DirectSum.toModule_lof]

theorem stratumD_tmul (s : S) (q : ℤ) (γ : HA.flagSum (stratumDiagram SA hv R h K s) q)
    (v : lineR SA R s) :
    stratumD SA hv R h K q (stratumIn SA hv R h K s q (γ ⊗ₜ[R] v)) =
      stratumIn SA hv R h K s (q+1) (HA.flagD (stratumDiagram SA hv R h K s) q γ ⊗ₜ[R] v) +
        HA.shiftSign R q • ∑ t : S,
          if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
            stratumIn SA hv R h K t (q+1) (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ ⊗ₜ[R]
              coboundaryR SA R h'.1 h'.2 v)
          else 0 := by
  rw [stratumD_in]
  simp only [stratumDAt, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coeFn_sum,
    Finset.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.zero_apply]

/-- `d² = 0` (Definition 6.2.2). -/
theorem stratumD_sq (hA : CoboundaryAnticommute SA) (q : ℤ) (x : StratumTerm SA hv R h K q) :
    stratumD SA hv R h K (q+1) (stratumD SA hv R h K q x) = 0 := by
  have key : (stratumD SA hv R h K (q+1)).comp (stratumD SA hv R h K q) = 0 := by
    refine DirectSum.linearMap_ext R fun s => ?_
    refine line_ext fun γ v => ?_
    change stratumD SA hv R h K (q+1) (stratumD SA hv R h K q
      (stratumIn SA hv R h K s q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) = 0
    by_cases hne : ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
        x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s
    swap
    · have hγ : γ = 0 := by
        refine flagSum_eq_zero (fun a b _ m y => ?_) q γ
        haveI : IsEmpty ↥(deform (closedAtlas SA hv s) a b) :=
          ⟨fun p => hne ⟨b, p.val.2.2.val, p.property.2.1, p.val.2.2.property⟩⟩
        exact partialRel_eq_zero_of_isEmpty (closedAtlas SA hv s) R a b _ m y
      rw [hγ, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
    · rw [stratumD_tmul, map_add, map_smul, map_sum, stratumD_tmul, HA.flagD_sq,
        TensorProduct.zero_tmul, map_zero, zero_add]
      have inner : ∀ t : S,
          stratumD SA hv R h K (q+1)
            (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
              stratumIn SA hv R h K t (q+1) (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ ⊗ₜ[R]
                coboundaryR SA R h'.1 h'.2 ((1 : R) ⊗ₜ[ℤ] v))
            else 0) =
          (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
            stratumIn SA hv R h K t (q+1+1)
              (pushOp SA hv R h K h'.1 1 h'.2 (q+1) (q+1+1) rfl
                (HA.flagD (stratumDiagram SA hv R h K s) q γ) ⊗ₜ[R]
                coboundaryR SA R h'.1 h'.2 ((1 : R) ⊗ₜ[ℤ] v))
          else 0) +
          HA.shiftSign R (q+1) • ∑ u : S,
            (if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) then
              stratumIn SA hv R h K u (q+1+1)
                (pushOp SA hv R h K (h'.1.1.trans h'.2.1) 2 (by omega) q (q+1+1) (by omega) γ ⊗ₜ[R]
                  ((1 : R) ⊗ₜ[ℤ] SA.orientData.coboundary h'.2.1 h'.2.2
                    (SA.orientData.coboundary h'.1.1 h'.1.2 v)))
            else 0) := by
        intro t
        by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
        · rw [dif_pos h1, dif_pos h1, stratumD_tmul, pushOp_d]
          congr 2
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h2 : t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1
          · rw [dif_pos h2, dif_pos ⟨h1, h2⟩,
              pushOp_comp SA hv R h K h1.1 h2.1 1 1 2 h1.2 h2.2 (by omega) q (q+1) (q+1+1) rfl rfl
                (by omega)]
            rfl
          · rw [dif_neg h2, dif_neg (fun c => h2 c.2)]
        · rw [dif_neg h1, dif_neg h1, map_zero, zero_add,
            Finset.sum_eq_zero (fun u _ => dif_neg (fun c => h1 c.1)), smul_zero]
      rw [Finset.sum_congr rfl fun t _ => inner t, Finset.sum_add_distrib, ← Finset.smul_sum]
      have last : (∑ t : S, ∑ u : S,
          (if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
              (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) then
            stratumIn SA hv R h K u (q+1+1)
              (pushOp SA hv R h K (h'.1.1.trans h'.2.1) 2 (by omega) q (q+1+1) (by omega) γ ⊗ₜ[R]
                ((1 : R) ⊗ₜ[ℤ] SA.orientData.coboundary h'.2.1 h'.2.2
                  (SA.orientData.coboundary h'.1.1 h'.1.2 v)))
          else 0)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : s ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim s + 2
        · let L : lineR SA R u →ₗ[R] StratumTerm SA hv R h K (q+1+1) :=
            (stratumIn SA hv R h K u (q+1+1)).comp ((TensorProduct.mk R _ _)
              (pushOp SA hv R h K hu.1 2 hu.2 q (q+1+1) (by omega) γ))
          let incU : (SA.orientData.line u).carrier →+ lineR SA R u :=
            (TensorProduct.mk ℤ R (SA.orientData.line u).carrier 1).toAddMonoidHom
          have e : ∀ t : S,
              (if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                  (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) then
                stratumIn SA hv R h K u (q+1+1)
                  (pushOp SA hv R h K (h'.1.1.trans h'.2.1) 2 (by omega) q (q+1+1) (by omega) γ ⊗ₜ[R]
                    ((1 : R) ⊗ₜ[ℤ] SA.orientData.coboundary h'.2.1 h'.2.2
                      (SA.orientData.coboundary h'.1.1 h'.1.2 v)))
              else 0) =
              L (incU (if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                  (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) then
                SA.orientData.coboundary h'.2.1 h'.2.2
                  (SA.orientData.coboundary h'.1.1 h'.1.2 v) else 0)) := by
            intro t
            split_ifs
            · rfl
            · rw [map_zero, map_zero]
          rw [Finset.sum_congr rfl fun t _ => e t, ← map_sum L, ← map_sum incU,
            hA s u hu.2 hne v, map_zero, map_zero]
        · refine Finset.sum_eq_zero fun t _ => dif_neg fun c => hu ⟨c.1.1.trans c.2.1, by omega⟩
      rw [last, smul_zero, add_zero, HA.shiftSign_succ, neg_smul, neg_add_cancel]
  exact LinearMap.congr_fun key x

/-- **Definition 6.2.2**: the stratified virtual cochain complex `C_vir(K, S; A)`. -/
def stratumTotal (hA : CoboundaryAnticommute SA) : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun q => ModuleCat.of R (StratumTerm SA hv R h K q))
    (fun q => ModuleCat.ofHom (stratumD SA hv R h K q))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact stratumD_sq SA hv R h K hA q x)

theorem stratumTotal_d (hA : CoboundaryAnticommute SA) (q : ℤ) :
    (stratumTotal SA hv R h K hA).d q (q+1) = ModuleCat.ofHom (stratumD SA hv R h K q) :=
  CochainComplex.of_d _ _ _ q

/-- The assertion that the differential of Definition 6.2.2 squares to zero. -/
def StratumSquareZeroStatement : Prop :=
  CoboundaryAnticommute SA → ∀ (K : KSet X) (q : ℤ) (x : StratumTerm SA hv R h K q),
    stratumD SA hv R h K (q+1) (stratumD SA hv R h K q x) = 0

theorem stratumSquareZeroStatement_holds : StratumSquareZeroStatement SA hv R h :=
  fun hA K q x => stratumD_sq SA hv R h K hA q x

/-! ## The comparison map (6.2.6)–(6.2.7) -/

/-- The value of a top-dimensional stratum: the weighted pushforward into the whole space, followed
by the inclusion of relative into absolute cochains, on one chart interval. -/
def topComp {s : S} (w : StratumWeight SA s) (k : ℤ) (hk : SA.baseStrata.dim s + k = d)
    (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m →ₗ[R]
      ((partialAbs SA.atlas R I J).obj K).X m' :=
  (((partialIncl SA.atlas R I J).app K).f m').hom.comp
    (regradeShift (fun i => ((fixTop SA hv I J R K s (onDeform SA hv R w I J)
        (onDeform_lc SA hv R w I J) (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
      (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
      (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega))

/-- The weighted pushforward of the cochains of `X_{≤ s}` to the absolute cochains of `X`. -/
def topOp {s : S} (w : StratumWeight SA s) (k : ℤ) (hk : SA.baseStrata.dim s + k = d)
    (q q' : ℤ) (hq : q' = q + k) :
    HA.flagSum (stratumDiagram SA hv R h K s) q →ₗ[R]
      HA.flagSum (absDiagram SA.atlas R h K) q' :=
  flagShift _ _ k (fun I J _ m m' e => topComp SA hv R K w k hk I J m m' e) q q' hq

/-- The value of a boundary stratum of codimension one: the weighted pushforward into the boundary
summand of the cone, with the sign `(-1)^m` of the cochain degree `m` of the vertex. -/
def bdyComp {s : S} (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s) (k : ℤ)
    (hk : SA.baseStrata.dim s + 1 + k = d) (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m →ₗ[R]
      ((partialAbs SA.atlas R I J).obj K).X m' :=
  HA.shiftSign R m •
    ((LinearMap.inl R (((boundaryK SA.atlas R I J).obj K).X (m'+1))
        (((partialRel SA.atlas R I J).obj K).X m')).comp
      (regradeShift (fun i => ((fixBdy SA hv I J R K hs (onDeform SA hv R w I J)
          (onDeform_lc SA hv R w I J) (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
        (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega)))

def bdyOp {s : S} (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s) (k : ℤ)
    (hk : SA.baseStrata.dim s + 1 + k = d) (q q' : ℤ) (hq : q' = q + k) :
    HA.flagSum (stratumDiagram SA hv R h K s) q →ₗ[R]
      HA.flagSum (absDiagram SA.atlas R h K) q' :=
  flagShift _ _ k (fun I J _ m m' e => bdyComp SA hv R K hs w k hk I J m m' e) q q' hq

/-! ### Linearity in the weight -/

theorem onDeform_add {s : S} (w w' : StratumWeight SA s) (I J : Finset ι)
    (p : ↥(deform (closedAtlas SA hv s) I J)) :
    onDeform SA hv R (w + w') I J p = onDeform SA hv R w I J p + onDeform SA hv R w' I J p :=
  Int.cast_add _ _

theorem topComp_add {s : S} (w w' : StratumWeight SA s) (k : ℤ)
    (hk : SA.baseStrata.dim s + k = d) (I J : Finset ι) (m m' : ℤ) (e : m' = m + k)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    topComp SA hv R K (w + w') k hk I J m m' e x =
      topComp SA hv R K w k hk I J m m' e x + topComp SA hv R K w' k hk I J m m' e x := by
  unfold topComp
  simp only [LinearMap.comp_apply]
  rw [← map_add]
  refine congrArg (((partialIncl SA.atlas R I J).app K).f m').hom ?_
  refine regradeShift_add _ _ _ (fun i y => ?_) _ _ _ _ _ x
  unfold fixTop
  refine fixedMap_f_add R _ _ _ _ _ _ ?_ i y
  exact weightedPush_add _ _ _ _ _ _ _ _ _ _ (onDeform_add SA hv R w w' I J)

theorem bdyComp_add {s : S} (hs : s ∈ SA.baseStrata.boundary) (w w' : StratumWeight SA s) (k : ℤ)
    (hk : SA.baseStrata.dim s + 1 + k = d) (I J : Finset ι) (m m' : ℤ) (e : m' = m + k)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    bdyComp SA hv R K hs (w + w') k hk I J m m' e x =
      bdyComp SA hv R K hs w k hk I J m m' e x + bdyComp SA hv R K hs w' k hk I J m m' e x := by
  refine smul_inl_comp_add _ _ _ _ x ?_
  refine regradeShift_add _ _ _ (fun i y => ?_) _ _ _ _ _ x
  unfold fixBdy
  refine fixedMap_f_add R _ _ _ _ _ _ ?_ i y
  exact weightedPush_add _ _ _ _ _ _ _ _ _ _ (onDeform_add SA hv R w w' I J)

def topOpHom (s : S) (k : ℤ) (hk : SA.baseStrata.dim s + k = d) (q q' : ℤ) (hq : q' = q + k) :
    StratumWeight SA s →+ (HA.flagSum (stratumDiagram SA hv R h K s) q →ₗ[R]
      HA.flagSum (absDiagram SA.atlas R h K) q') :=
  AddMonoidHom.mk' (fun w => topOp SA hv R h K w k hk q q' hq) fun w w' => by
    refine LinearMap.ext fun x => ?_
    exact flagShift_add k _ _ _
      (fun a b _ m m' e y => topComp_add SA hv R K w w' k hk a b m m' e y) q q' hq x

def bdyOpHom (s : S) (hs : s ∈ SA.baseStrata.boundary) (k : ℤ)
    (hk : SA.baseStrata.dim s + 1 + k = d) (q q' : ℤ) (hq : q' = q + k) :
    StratumWeight SA s →+ (HA.flagSum (stratumDiagram SA hv R h K s) q →ₗ[R]
      HA.flagSum (absDiagram SA.atlas R h K) q') :=
  AddMonoidHom.mk' (fun w => bdyOp SA hv R h K hs w k hk q q' hq) fun w w' => by
    refine LinearMap.ext fun x => ?_
    exact flagShift_add k _ _ _
      (fun a b _ m m' e y => bdyComp_add SA hv R K hs w w' k hk a b m m' e y) q q' hq x

/-! ### The projection -/

variable (F : StratumFrames SA)

/-- The top-dimensional part of (6.2.7) on the stratum `s`, as a function of `v ∈ o_s`. -/
def topPart (s : S) (q : ℤ) : (SA.orientData.line s).carrier →+
    (HA.flagSum (stratumDiagram SA hv R h K s) q →ₗ[R]
      HA.flagSum (absDiagram SA.atlas R h K) q) :=
  if ht : SA.baseStrata.dim s = d then
    (topOpHom SA hv R h K s 0 (by omega) q q (by omega)).comp (F.weight SA s ht)
  else 0

/-- The boundary part of (6.2.7) on the stratum `s`: the frames of the adjacent top strata read
through the coboundary maps. -/
def bdyPart (s : S) (q : ℤ) : (SA.orientData.line s).carrier →+
    (HA.flagSum (stratumDiagram SA hv R h K s) q →ₗ[R]
      HA.flagSum (absDiagram SA.atlas R h K) q) :=
  if hs : s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1 then
    ∑ t : S, if h' : s ≤ t ∧ SA.baseStrata.dim t = d then
      (bdyOpHom SA hv R h K s hs.1 0 (by omega) q q (by omega)).comp
        (((StratumWeight.restrict h'.1).comp (F.weight SA t h'.2)).comp
          (SA.orientData.coboundary h'.1 (by omega)).toLinearMap.toAddMonoidHom)
    else 0
  else 0

def topSummand (s : S) (q : ℤ) : stratumSummand SA hv R h K s q →ₗ[R]
    HA.flagSum (absDiagram SA.atlas R h K) q :=
  liftLine (topPart SA hv R h K F s q)

def bdySummand (s : S) (q : ℤ) : stratumSummand SA hv R h K s q →ₗ[R]
    HA.flagSum (absDiagram SA.atlas R h K) q :=
  liftLine (bdyPart SA hv R h K F s q)

/-- **(6.2.6)–(6.2.7)** in degree `q`. -/
def stratumProjection (q : ℤ) : StratumTerm SA hv R h K q →ₗ[R]
    HA.flagSum (absDiagram SA.atlas R h K) q :=
  (∑ s ∈ Finset.univ.filter
      (fun s => s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1),
    (bdySummand SA hv R h K F s q).comp
      (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s)) +
  ∑ s ∈ Finset.univ.filter (fun s => SA.baseStrata.dim s = d),
    (topSummand SA hv R h K F s q).comp
      (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s)

/-- The projection is given by the two sums of (6.2.7). -/
theorem stratumProjection_eq_strataProjection (q : ℤ) (x : StratumTerm SA hv R h K q) :
    stratumProjection SA hv R h K F q x =
      (strataProjection SA.baseStrata d
        (fun s => bdySummand SA hv R h K F s q
          (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x))
        (fun s => topSummand SA hv R h K F s q
          (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x))).1 +
      (strataProjection SA.baseStrata d
        (fun s => bdySummand SA hv R h K F s q
          (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x))
        (fun s => topSummand SA hv R h K F s q
          (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s x))).2 := by
  simp only [stratumProjection, strataProjection, LinearMap.add_apply, LinearMap.coeFn_sum,
    Finset.sum_apply, LinearMap.comp_apply]

theorem bdySummand_of_not (s : S) (q : ℤ)
    (hs : ¬ (s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1))
    (z : stratumSummand SA hv R h K s q) : bdySummand SA hv R h K F s q z = 0 := by
  have e : bdySummand SA hv R h K F s q = 0 := by
    refine line_ext fun γ v => ?_
    rw [bdySummand, liftLine_tmul, one_smul, bdyPart, dif_neg hs]
    rfl
  rw [e]
  rfl

theorem topSummand_of_not (s : S) (q : ℤ) (hs : ¬ SA.baseStrata.dim s = d)
    (z : stratumSummand SA hv R h K s q) : topSummand SA hv R h K F s q z = 0 := by
  have e : topSummand SA hv R h K F s q = 0 := by
    refine line_ext fun γ v => ?_
    rw [topSummand, liftLine_tmul, one_smul, topPart, dif_neg hs]
    rfl
  rw [e]
  rfl

theorem stratumProjection_in (s : S) (q : ℤ) (z : stratumSummand SA hv R h K s q) :
    stratumProjection SA hv R h K F q (stratumIn SA hv R h K s q z) =
      bdySummand SA hv R h K F s q z + topSummand SA hv R h K F s q z := by
  have hc : ∀ (t : S) (f : stratumSummand SA hv R h K t q →ₗ[R]
        HA.flagSum (absDiagram SA.atlas R h K) q), t ≠ s →
      f (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) t
        (stratumIn SA hv R h K s q z)) = 0 := by
    intro t f hts
    rw [DirectSum.component.of, dif_neg (Ne.symm hts), map_zero]
  have hself : DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s
      (stratumIn SA hv R h K s q z) = z := by
    rw [DirectSum.component.of, dif_pos rfl]
  simp only [stratumProjection, LinearMap.add_apply, LinearMap.coeFn_sum, Finset.sum_apply,
    LinearMap.comp_apply]
  congr 1
  · rw [Finset.sum_eq_single s (fun t _ hts => hc t _ hts) ?_, hself]
    intro hs
    rw [hself]
    exact bdySummand_of_not SA hv R h K F s q (fun c => hs (Finset.mem_filter.mpr
      ⟨Finset.mem_univ s, c⟩)) z
  · rw [Finset.sum_eq_single s (fun t _ hts => hc t _ hts) ?_, hself]
    intro hs
    rw [hself]
    exact topSummand_of_not SA hv R h K F s q (fun c => hs (Finset.mem_filter.mpr
      ⟨Finset.mem_univ s, c⟩)) z

/-! ### Compatibility of the operators with the differentials -/

theorem topComp_d {s : S} (w : StratumWeight SA s) (k : ℤ) (hk : SA.baseStrata.dim s + k = d)
    (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k) (hm : m1 = m + 1)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    ((partialAbs SA.atlas R I J).obj K).d m' m1' (topComp SA hv R K w k hk I J m m' e x) =
      topComp SA hv R K w k hk I J m1 m1' e1
        (((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d m m1 x) := by
  unfold topComp
  simp only [LinearMap.comp_apply]
  have c := ConcreteCategory.congr_hom (((partialIncl SA.atlas R I J).app K).comm m' m1')
  refine Eq.trans (c _) (congrArg (((partialIncl SA.atlas R I J).app K).f m1').hom ?_)
  exact regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((fixTop SA hv I J R K s _ _ _).comm i j) y) _ _ _ _ _ _ _ _ hm x

theorem relTransfer_top {s : S} (w : StratumWeight SA s) (k : ℤ)
    (hk : SA.baseStrata.dim s + k = d) {I J I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (m m' : ℤ) (e : m' = m + k)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    ((absTransfer SA.atlas R I J a b c).app K).f m' (topComp SA hv R K w k hk I J m m' e x) =
      topComp SA hv R K w k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv s) R I J a b c).app (closedK SA K s)).f m x) := by
  unfold topComp
  simp only [LinearMap.comp_apply]
  have q := ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f m') (incl_transfer SA.atlas R I J a b c K))
  refine Eq.trans (q _) (congrArg (((partialIncl SA.atlas R I' J').app K).f m').hom ?_)
  refine regradeShift_natural _ _ (twistedTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s))
    (twistedTransfer SA.atlas R I J a b c K) (fun i y => ?_) _ _ _ _ _ x
  have e' : fixTop SA hv I J R K s (onDeform SA hv R w I J) (onDeform_lc SA hv R w I J)
        (fun g p => onDeform_inv SA hv R w I J g p) ≫
      twistedTransfer SA.atlas R I J a b c K =
      twistedTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s) ≫
        fixTop SA hv I' J' R K s (onDeform SA hv R w I' J') (onDeform_lc SA hv R w I' J')
          (fun g p => onDeform_inv SA hv R w I' J' g p) := by
    unfold fixTop twistedTransfer
    erw [fixedMap_comp, fixedMap_comp]
    apply RelativePartial.fixedCongr
    exact (rawTransfer_rawTop SA hv I J R K a b c s _ _ _ _
      (onDeform_map SA hv R w a b c)).symm
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y

theorem absMap_top {s : S} (w : StratumWeight SA s) (k : ℤ) (hk : SA.baseStrata.dim s + k = d)
    (a b c e : Finset ι) (hab : a ≤ b) (hce : c ≤ e) (l : a ≤ c) (r : e ≤ b) (m m' : ℤ)
    (em : m' = m + k)
    (y : ((partialRel (closedAtlas SA hv s) R a b).obj (closedK SA K s)).X m) :
    ((absDiagram SA.atlas R h K).map hab hce l r).f m' (topComp SA hv R K w k hk a b m m' em y) =
      topComp SA hv R K w k hk c e m m' em
        (((stratumDiagram SA hv R h K s).map hab hce l r).f m y) := by
  change transitionWeight SA.atlas.lab R h b e •
      ((absTransfer SA.atlas R a b l hce r).app K).f m' (topComp SA hv R K w k hk a b m m' em y) =
    topComp SA hv R K w k hk c e m m' em
      (transitionWeight SA.atlas.lab R h b e •
        ((relTransfer (closedAtlas SA hv s) R a b l hce r).app (closedK SA K s)).f m y)
  rw [map_smul, relTransfer_top]

/-- The top-dimensional part of (6.2.7) commutes with the differentials. -/
theorem topOp_d {s : S} (w : StratumWeight SA s) (k : ℤ) (hk : SA.baseStrata.dim s + k = d)
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagD (absDiagram SA.atlas R h K) q' (topOp SA hv R h K w k hk q q' hq x) =
      topOp SA hv R h K w k hk (q+1) (q'+1) (by omega)
        (HA.flagD (stratumDiagram SA hv R h K s) q x) :=
  flagShift_flagD k _ (fun I J _ m m' m1 m1' e e1 hm y =>
      topComp_d SA hv R K w k hk I J m m' m1 m1' e e1 hm y)
    (fun a b c e hab hce l r m m' em y =>
      absMap_top SA hv R h K w k hk a b c e hab hce l r m m' em y)
    q q' (q+1) (q'+1) hq rfl rfl x

theorem bdyComp_d {s : S} (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s)
    (hk : SA.baseStrata.dim s + 1 + 0 = d) (hk1 : SA.baseStrata.dim s + (0+1) = d)
    (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + 0) (e1 : m1' = m1 + 0)
    (e2 : m1' = m + (0+1)) (hm : m1 = m + 1)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    ((partialAbs SA.atlas R I J).obj K).d m' m1' (bdyComp SA hv R K hs w 0 hk I J m m' e x) =
      bdyComp SA hv R K hs w 0 hk I J m1 m1' e1
          (((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d m m1 x) +
        HA.shiftSign R m • topComp SA hv R K w (0+1) hk1 I J m m1' e2 x := by
  have em : m' = m := by omega
  have em1 : m1 = m + 1 := hm
  have em1' : m1' = m + 1 := by omega
  subst em
  subst em1
  subst em1'
  set z := regradeShift (fun i => ((fixBdy SA hv I J R K hs (onDeform SA hv R w I J)
      (onDeform_lc SA hv R w I J) (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m' (m'+1) (by omega) x with hz
  set z' := regradeShift (fun i => ((fixBdy SA hv I J R K hs (onDeform SA hv R w I J)
      (onDeform_lc SA hv R w I J) (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) (m'+1) (m'+1+1) (by omega)
    (((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d m' (m'+1) x) with hz'
  have hbd : ((boundaryK SA.atlas R I J).obj K).d (m'+1) (m'+1+1) z = z' := by
    refine regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
      ((fixBdy SA hv I J R K hs _ _ _).comm i j) y) _ _ _ _ _ _ _ _ rfl x
  have hincl : ((boundaryArrow SA.atlas R I J).app K).f (m'+1) z =
      regradeShift (fun i => ((fixTop SA hv I J R K s (onDeform SA hv R w I J)
          (onDeform_lc SA hv R w I J) (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
        (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m' (m'+1) (by omega) x := by
    refine Eq.trans (regradeShift_natural _ (fun i => ((fixTop SA hv I J R K s
          (onDeform SA hv R w I J) (onDeform_lc SA hv R w I J)
          (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom) (𝟙 _)
        (boundaryChainIncl SA.atlas R I J K) (fun i y => ?_) _ _ _ _ _ x) ?_
    · have c : fixBdy SA hv I J R K hs (onDeform SA hv R w I J) (onDeform_lc SA hv R w I J)
            (fun g p => onDeform_inv SA hv R w I J g p) ≫ boundaryChainIncl SA.atlas R I J K =
          fixTop SA hv I J R K s (onDeform SA hv R w I J) (onDeform_lc SA hv R w I J)
            (fun g p => onDeform_inv SA hv R w I J g p) := by
        unfold fixBdy fixTop boundaryChainIncl
        erw [fixedMap_comp]
        apply RelativePartial.fixedCongr
        exact rawBdy_rawBoundaryIncl SA hv I J R K hs _ _
      exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) c) y
    · rw [CategoryTheory.Functor.map_id]
      rfl
  have h1 : bdyComp SA hv R K hs w 0 hk I J m' m' e x =
      HA.shiftSign R m' • ((z, 0) : ↥(((boundaryK SA.atlas R I J).obj K).X (m'+1)) ×
        ↥(((partialRel SA.atlas R I J).obj K).X m')) := rfl
  have h2 : bdyComp SA hv R K hs w 0 hk I J (m'+1) (m'+1) e1
        (((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d m' (m'+1) x) =
      HA.shiftSign R (m'+1) • ((z', 0) : ↥(((boundaryK SA.atlas R I J).obj K).X (m'+1+1)) ×
        ↥(((partialRel SA.atlas R I J).obj K).X (m'+1))) := rfl
  have h3 : topComp SA hv R K w (0+1) hk1 I J m' (m'+1) e2 x =
      ((0, ((boundaryArrow SA.atlas R I J).app K).f (m'+1) z) :
        ↥(((boundaryK SA.atlas R I J).obj K).X (m'+1+1)) ×
        ↥(((partialRel SA.atlas R I J).obj K).X (m'+1))) := by
    rw [hincl]
    unfold topComp
    simp only [LinearMap.comp_apply]
    exact partialIncl_apply SA.atlas R I J K (m'+1) _
  have hd0 : ((partialRel SA.atlas R I J).obj K).d m' (m'+1) 0 = 0 := map_zero _
  have h4 := partialAbs_d SA.atlas R I J K m' z 0
  rw [hbd, hd0, add_zero] at h4
  rw [h1, h2, h3, HA.shiftSign_succ]
  refine (map_smul (((partialAbs SA.atlas R I J).obj K).d m' (m'+1)).hom _ _).trans ?_
  refine (congrArg (HA.shiftSign R m' • ·) h4).trans ?_
  change HA.shiftSign R m' • ((-z', ((boundaryArrow SA.atlas R I J).app K).f (m'+1) z) :
        ↥(((boundaryK SA.atlas R I J).obj K).X (m'+1+1)) ×
        ↥(((partialRel SA.atlas R I J).obj K).X (m'+1))) =
    (-HA.shiftSign R m') • ((z', 0) : ↥(((boundaryK SA.atlas R I J).obj K).X (m'+1+1)) ×
        ↥(((partialRel SA.atlas R I J).obj K).X (m'+1))) +
    HA.shiftSign R m' • ((0, ((boundaryArrow SA.atlas R I J).app K).f (m'+1) z) :
        ↥(((boundaryK SA.atlas R I J).obj K).X (m'+1+1)) ×
        ↥(((partialRel SA.atlas R I J).obj K).X (m'+1)))
  rw [neg_smul, ← smul_neg, ← smul_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · exact (add_zero _).symm
  · show _ = -(0 : ↥(((partialRel SA.atlas R I J).obj K).X (m'+1))) + _
    rw [neg_zero, zero_add]

theorem relTransfer_bdy {s : S} (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s) (k : ℤ)
    (hk : SA.baseStrata.dim s + 1 + k = d) {I J I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (m m' : ℤ) (e : m' = m + k)
    (x : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m) :
    ((absTransfer SA.atlas R I J a b c).app K).f m' (bdyComp SA hv R K hs w k hk I J m m' e x) =
      bdyComp SA hv R K hs w k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv s) R I J a b c).app (closedK SA K s)).f m x) := by
  set z := regradeShift (fun i => ((fixBdy SA hv I J R K hs (onDeform SA hv R w I J)
      (onDeform_lc SA hv R w I J) (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega) x with hz
  set z' := regradeShift (fun i => ((fixBdy SA hv I' J' R K hs (onDeform SA hv R w I' J')
      (onDeform_lc SA hv R w I' J') (fun g p => onDeform_inv SA hv R w I' J' g p)).f i).hom)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega)
    (((relTransfer (closedAtlas SA hv s) R I J a b c).app (closedK SA K s)).f m x) with hz'
  have hb : ((boundaryTransfer SA.atlas R I J a b c).app K).f (m'+1) z = z' := by
    refine regradeShift_natural _ _ (twistedTransfer (closedAtlas SA hv s) R I J a b c
      (closedK SA K s)) (boundaryChainTransfer SA.atlas R I J a b c K) (fun i y => ?_) _ _ _ _ _ x
    have e' : fixBdy SA hv I J R K hs (onDeform SA hv R w I J) (onDeform_lc SA hv R w I J)
          (fun g p => onDeform_inv SA hv R w I J g p) ≫
        boundaryChainTransfer SA.atlas R I J a b c K =
        twistedTransfer (closedAtlas SA hv s) R I J a b c (closedK SA K s) ≫
          fixBdy SA hv I' J' R K hs (onDeform SA hv R w I' J') (onDeform_lc SA hv R w I' J')
            (fun g p => onDeform_inv SA hv R w I' J' g p) := by
      unfold fixBdy twistedTransfer boundaryChainTransfer
      erw [fixedMap_comp, fixedMap_comp]
      apply RelativePartial.fixedCongr
      exact (rawTransfer_rawBdy SA hv I J R K a b c hs _ _ _ _
        (onDeform_map SA hv R w a b c)).symm
    exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y
  have h1 : bdyComp SA hv R K hs w k hk I J m m' e x =
      HA.shiftSign R m • ((z, 0) : ↥(((boundaryK SA.atlas R I J).obj K).X (m'+1)) ×
        ↥(((partialRel SA.atlas R I J).obj K).X m')) := rfl
  have h2 : bdyComp SA hv R K hs w k hk I' J' m m' e
        (((relTransfer (closedAtlas SA hv s) R I J a b c).app (closedK SA K s)).f m x) =
      HA.shiftSign R m • ((z', 0) : ↥(((boundaryK SA.atlas R I' J').obj K).X (m'+1)) ×
        ↥(((partialRel SA.atlas R I' J').obj K).X m')) := rfl
  rw [h1, h2]
  refine (map_smul (((absTransfer SA.atlas R I J a b c).app K).f m').hom _ _).trans
    (congrArg (HA.shiftSign R m • ·) ?_)
  refine (absTransfer_apply SA.atlas R I J a b c K m' z 0).trans (Prod.ext hb ?_)
  exact map_zero (((relTransfer SA.atlas R I J a b c).app K).f m').hom

/-- The boundary part of (6.2.7) commutes with the differentials up to the pushforward to the
whole space. -/
theorem bdyOp_d {s : S} (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s)
    (hk : SA.baseStrata.dim s + 1 + 0 = d) (hk1 : SA.baseStrata.dim s + (0+1) = d) (q : ℤ)
    (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagD (absDiagram SA.atlas R h K) q
        (bdyOp SA hv R h K hs w 0 hk q q (by omega) x) =
      bdyOp SA hv R h K hs w 0 hk (q+1) (q+1) (by omega)
          (HA.flagD (stratumDiagram SA hv R h K s) q x) +
        HA.shiftSign R q • topOp SA hv R h K w (0+1) hk1 q (q+1) (by omega) x := by
  refine flagShift_flagD_homotopy 0 _ _ (fun I J _ m m' m1 m1' e e1 e2 hm y =>
      bdyComp_d SA hv R K hs w hk hk1 I J m m' m1 m1' e e1 e2 hm y)
    (fun a b c e hab hce l r m m' em y => ?_) q q (q+1) (q+1) (by omega) rfl rfl x
  change transitionWeight SA.atlas.lab R h b e •
      ((absTransfer SA.atlas R a b l hce r).app K).f m'
        (bdyComp SA hv R K hs w 0 hk a b m m' em y) =
    bdyComp SA hv R K hs w 0 hk c e m m' em
      (transitionWeight SA.atlas.lab R h b e •
        ((relTransfer (closedAtlas SA hv s) R a b l hce r).app (closedK SA K s)).f m y)
  rw [map_smul, relTransfer_bdy]

/-! ### Compatibility with the pushforwards between strata -/

theorem topOp_pushOp {s t : S} (hst : s ≤ t) (w : StratumWeight SA t) (k k' k'' : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (hk' : SA.baseStrata.dim t + k' = d)
    (hk'' : SA.baseStrata.dim s + k'' = d) (q q' q'' : ℤ) (hq : q' = q + k) (hq' : q'' = q' + k')
    (hq'' : q'' = q + k'') (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    topOp SA hv R h K w k' hk' q' q'' hq' (pushOp SA hv R h K hst k hk q q' hq x) =
      topOp SA hv R h K (StratumWeight.restrict hst w) k'' hk'' q q'' hq'' x := by
  refine flagShift_comp k k' k'' _ _ _ (by omega) ?_ q q' q'' hq hq' hq'' x
  intro a b _ m m' m'' e e' e'' y
  unfold topComp pushComp
  refine congrArg (((partialIncl SA.atlas R a b).app K).f m'').hom ?_
  refine regradeShift_comp _ _ _ (fun i z => ?_) _ _ _ _ _ _ _ _ _ y
  have c : fixStratum SA hv a b R K hst ≫
        fixTop SA hv a b R K t (onDeform SA hv R w a b) (onDeform_lc SA hv R w a b)
          (fun g p => onDeform_inv SA hv R w a b g p) =
      fixTop SA hv a b R K s (onDeform SA hv R (StratumWeight.restrict hst w) a b)
        (onDeform_lc SA hv R (StratumWeight.restrict hst w) a b)
        (fun g p => onDeform_inv SA hv R (StratumWeight.restrict hst w) a b g p) := by
    unfold fixStratum fixTop
    erw [fixedMap_comp]
    apply RelativePartial.fixedCongr
    exact rawStratum_rawTop SA hv a b R K hst _ _ _ _ (fun _ => rfl)
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) c) z

theorem bdyOp_pushOp {s t : S} (hst : s ≤ t) (ht : t ∈ SA.baseStrata.boundary)
    (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA t)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + 1)
    (hk' : SA.baseStrata.dim t + 1 + 0 = d) (hk'' : SA.baseStrata.dim s + 1 + 1 = d) (q : ℤ)
    (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    bdyOp SA hv R h K ht w 0 hk' (q+1) (q+1) (by omega)
        (pushOp SA hv R h K hst 1 hk q (q+1) rfl x) =
      - bdyOp SA hv R h K hs (StratumWeight.restrict hst w) 1 hk'' q (q+1) rfl x := by
  refine Eq.trans (flagShift_comp 1 0 1 _ _
    (fun a b _ m m' e => - bdyComp SA hv R K hs (StratumWeight.restrict hst w) 1 hk'' a b m m' e)
    (by omega) ?_ q (q+1) (q+1) rfl (by omega) rfl x) ?_
  · intro a b _ m m' m'' e e' e'' y
    have em : m'' = m' := by omega
    subst em
    subst e
    set z := regradeShift (fun i => ((fixBdy SA hv a b R K ht (onDeform SA hv R w a b)
        (onDeform_lc SA hv R w a b) (fun g p => onDeform_inv SA hv R w a b g p)).f i).hom)
      (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
      (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) (m+1) (m+1+1) (by omega)
      (pushComp SA hv R K hst 1 hk a b m (m+1) rfl y) with hz
    set z' := regradeShift (fun i => ((fixBdy SA hv a b R K hs
        (onDeform SA hv R (StratumWeight.restrict hst w) a b)
        (onDeform_lc SA hv R (StratumWeight.restrict hst w) a b)
        (fun g p => onDeform_inv SA hv R (StratumWeight.restrict hst w) a b g p)).f i).hom)
      (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
      (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m+1+1) (by omega) y with hz'
    have hzz : z = z' := by
      refine regradeShift_comp _ _ _ (fun i u => ?_) _ _ _ _ _ _ _ _ _ y
      have c : fixStratum SA hv a b R K hst ≫
            fixBdy SA hv a b R K ht (onDeform SA hv R w a b) (onDeform_lc SA hv R w a b)
              (fun g p => onDeform_inv SA hv R w a b g p) =
          fixBdy SA hv a b R K hs (onDeform SA hv R (StratumWeight.restrict hst w) a b)
            (onDeform_lc SA hv R (StratumWeight.restrict hst w) a b)
            (fun g p => onDeform_inv SA hv R (StratumWeight.restrict hst w) a b g p) := by
        unfold fixStratum fixBdy
        erw [fixedMap_comp]
        apply RelativePartial.fixedCongr
        exact rawStratum_rawBdy SA hv a b R K hst ht hs _ _ _ _ (fun _ => rfl)
      exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) c) u
    have h1 : bdyComp SA hv R K ht w 0 hk' a b (m+1) (m+1) e'
          (pushComp SA hv R K hst 1 hk a b m (m+1) rfl y) =
        HA.shiftSign R (m+1) • ((z, 0) : ↥(((boundaryK SA.atlas R a b).obj K).X (m+1+1)) ×
          ↥(((partialRel SA.atlas R a b).obj K).X (m+1))) := rfl
    have h2 : bdyComp SA hv R K hs (StratumWeight.restrict hst w) 1 hk'' a b m (m+1) e'' y =
        HA.shiftSign R m • ((z', 0) : ↥(((boundaryK SA.atlas R a b).obj K).X (m+1+1)) ×
          ↥(((partialRel SA.atlas R a b).obj K).X (m+1))) := rfl
    refine h1.trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg h2).symm
    rw [hzz, HA.shiftSign_succ]
    exact neg_smul _ _
  · exact flagShift_neg 1 _ _ (fun a b _ m m' e y => rfl) q (q+1) rfl x

/-! ### The projection is a chain map -/

/-- The weight of the top stratum `u` read on `X_{≤ s}` (zero unless `s ≤ u` and `dim u = d`). -/
def faceWeight (s u : S) (v : (SA.orientData.line u).carrier) : StratumWeight SA s :=
  if h' : s ≤ u ∧ SA.baseStrata.dim u = d then
    StratumWeight.restrict h'.1 (F.weight SA u h'.2 v)
  else 0

theorem faceWeight_val (s u : S) (v : (SA.orientData.line u).carrier) (J : Finset ι)
    (x : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s}) :
    (faceWeight SA F s u v).val J x =
      if h' : s ≤ u ∧ SA.baseStrata.dim u = d then
        F.frame u h'.2 J ⟨x.1, x.2.1, x.2.2.trans h'.1⟩ v else 0 := by
  unfold faceWeight
  split_ifs <;> rfl

theorem bdyPart_apply (s : S) (hs : s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1)
    (q : ℤ) (v : (SA.orientData.line s).carrier)
    (γ : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    bdyPart SA hv R h K F s q v γ =
      ∑ t : S, if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
        bdyOp SA hv R h K hs.1 (faceWeight SA F s t (SA.orientData.coboundary h'.1 h'.2 v)) 0
          (by omega) q q (by omega) γ
      else 0 := by
  rw [bdyPart, dif_pos hs, AddMonoidHom.finset_sum_apply, LinearMap.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = d
  · have h2 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 := ⟨h1.1, by omega⟩
    rw [dif_pos h1, dif_pos h2]
    unfold faceWeight
    rw [dif_pos h1]
    rfl
  · rw [dif_neg h1, dif_neg (fun c => h1 ⟨c.1, by omega⟩)]
    rfl

theorem topPart_pushOp {s t : S} (hst : s ≤ t)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + 1) (q : ℤ)
    (v : (SA.orientData.line t).carrier) (γ : HA.flagSum (stratumDiagram SA hv R h K s) q)
    (hs : SA.baseStrata.dim t = d → SA.baseStrata.dim s + (0+1) = d) :
    topPart SA hv R h K F t (q+1) v (pushOp SA hv R h K hst 1 hk q (q+1) rfl γ) =
      if ht : SA.baseStrata.dim t = d then
        topOp SA hv R h K (faceWeight SA F s t v) (0+1) (hs ht) q (q+1) (by omega) γ
      else 0 := by
  unfold topPart
  by_cases ht : SA.baseStrata.dim t = d
  · rw [dif_pos ht, dif_pos ht]
    unfold faceWeight
    rw [dif_pos ⟨hst, ht⟩]
    exact topOp_pushOp SA hv R h K hst _ 1 0 (0+1) hk _ (hs ht) q (q+1) (q+1) rfl (by omega)
      (by omega) γ
  · rw [dif_neg ht, dif_neg ht]
    rfl

/-- **(6.2.6) is a chain map** (Definition 6.2.2, by Lemma 6.1.5 and the compatibility of the
coboundary maps). -/
theorem stratumProjection_d (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F) (q : ℤ)
    (x : StratumTerm SA hv R h K q) :
    HA.flagD (absDiagram SA.atlas R h K) q (stratumProjection SA hv R h K F q x) =
      stratumProjection SA hv R h K F (q+1) (stratumD SA hv R h K q x) := by
  have key : (HA.flagD (absDiagram SA.atlas R h K) q).comp (stratumProjection SA hv R h K F q) =
      (stratumProjection SA hv R h K F (q+1)).comp (stratumD SA hv R h K q) := by
    refine DirectSum.linearMap_ext R fun s => ?_
    refine line_ext fun γ v => ?_
    change HA.flagD (absDiagram SA.atlas R h K) q (stratumProjection SA hv R h K F q
        (stratumIn SA hv R h K s q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      stratumProjection SA hv R h K F (q+1) (stratumD SA hv R h K q
        (stratumIn SA hv R h K s q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))))
    have ev : ∀ (s : S) (q : ℤ) (γ : HA.flagSum (stratumDiagram SA hv R h K s) q)
        (v : (SA.orientData.line s).carrier),
        stratumProjection SA hv R h K F q
          (stratumIn SA hv R h K s q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))) =
        bdyPart SA hv R h K F s q v γ + topPart SA hv R h K F s q v γ := by
      intro s q γ v
      rw [stratumProjection_in]
      unfold bdySummand topSummand
      erw [liftLine_tmul, liftLine_tmul, one_smul, one_smul]
    by_cases hne : ∃ (J : Finset ι) (x : SA.atlas.charts.space J), SA.chartLevel J x ≤ s
    swap
    · have hγ : γ = 0 := by
        refine flagSum_eq_zero (fun a b _ m y => ?_) q γ
        haveI : IsEmpty ↥(deform (closedAtlas SA hv s) a b) :=
          ⟨fun p => hne ⟨b, p.val.2.2.val, p.val.2.2.property⟩⟩
        exact partialRel_eq_zero_of_isEmpty (closedAtlas SA hv s) R a b _ m y
      rw [hγ, TensorProduct.zero_tmul, map_zero, map_zero, map_zero, map_zero, map_zero]
    · rw [ev, stratumD_tmul, map_add (stratumProjection SA hv R h K F (q+1)),
        map_smul (stratumProjection SA hv R h K F (q+1)),
        map_sum (stratumProjection SA hv R h K F (q+1)), ev, map_add]
      have inner : ∀ t : S, stratumProjection SA hv R h K F (q+1)
          (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
            stratumIn SA hv R h K t (q+1) (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ ⊗ₜ[R]
              coboundaryR SA R h'.1 h'.2 ((1 : R) ⊗ₜ[ℤ] v))
          else 0) =
          if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
            bdyPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ) +
              topPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ)
          else 0 := by
        intro t
        by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
        · rw [dif_pos h1, dif_pos h1, coboundaryR_tmul, ev]
        · rw [dif_neg h1, dif_neg h1, map_zero]
      rw [Finset.sum_congr rfl fun t _ => inner t]
      -- the differential of the value of the summand `s` itself
      have dtop : HA.flagD (absDiagram SA.atlas R h K) q (topPart SA hv R h K F s q v γ) =
          topPart SA hv R h K F s (q+1) v
            (HA.flagD (stratumDiagram SA hv R h K s) q γ) := by
        unfold topPart
        by_cases ht : SA.baseStrata.dim s = d
        · rw [dif_pos ht, dif_pos ht]
          exact topOp_d SA hv R h K (F.weight SA s ht v) 0 (by omega) q q (by omega) γ
        · rw [dif_neg ht, dif_neg ht]
          exact map_zero _
      -- pushforwards of boundary values vanish unless the target is a boundary stratum
      have bzero : ∀ t : S, ¬ (t ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim t = d - 1) →
          ∀ (w : (SA.orientData.line t).carrier)
            (y : HA.flagSum (stratumDiagram SA hv R h K t) (q+1)),
            bdyPart SA hv R h K F t (q+1) w y = 0 := by
        intro t ht w y
        rw [bdyPart, dif_neg ht]
        rfl
      have tzero : ∀ t : S, ¬ SA.baseStrata.dim t = d →
          ∀ (w : (SA.orientData.line t).carrier)
            (y : HA.flagSum (stratumDiagram SA hv R h K t) (q+1)),
            topPart SA hv R h K F t (q+1) w y = 0 := by
        intro t ht w y
        rw [topPart, dif_neg ht]
        rfl
      by_cases hsb : s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1
      · -- boundary stratum of codimension one
        have hterm : ∀ t : S,
            (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
              bdyPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                  (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ) +
                topPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                  (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ)
            else 0) =
            (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
              topOp SA hv R h K (faceWeight SA F s t (SA.orientData.coboundary h'.1 h'.2 v)) (0+1)
                (by omega) q (q+1) (by omega) γ
            else 0) := by
          intro t
          by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
          · have ht : SA.baseStrata.dim t = d := by omega
            rw [dif_pos h1, dif_pos h1, bzero t (fun c => by omega), zero_add,
              topPart_pushOp SA hv R h K F h1.1 h1.2 q _ γ (fun _ => by omega), dif_pos ht]
          · rw [dif_neg h1, dif_neg h1]
        rw [Finset.sum_congr rfl fun t _ => hterm t, dtop, bdyPart_apply SA hv R h K F s hsb,
          bdyPart_apply SA hv R h K F s hsb, map_sum]
        have hsplit : ∀ t : S,
            HA.flagD (absDiagram SA.atlas R h K) q
              (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
                bdyOp SA hv R h K hsb.1
                  (faceWeight SA F s t (SA.orientData.coboundary h'.1 h'.2 v)) 0 (by omega) q q
                  (by omega) γ
              else 0) =
            (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
              bdyOp SA hv R h K hsb.1
                (faceWeight SA F s t (SA.orientData.coboundary h'.1 h'.2 v)) 0 (by omega) (q+1)
                (q+1) (by omega) (HA.flagD (stratumDiagram SA hv R h K s) q γ)
            else 0) + HA.shiftSign R q •
              (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
                topOp SA hv R h K (faceWeight SA F s t (SA.orientData.coboundary h'.1 h'.2 v))
                  (0+1) (by omega) q (q+1) (by omega) γ
              else 0) := by
          intro t
          by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
          · rw [dif_pos h1, dif_pos h1, dif_pos h1]
            exact bdyOp_d SA hv R h K hsb.1 _ (by omega) (by omega) q γ
          · rw [dif_neg h1, dif_neg h1, dif_neg h1, map_zero, smul_zero, add_zero]
        rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib, ← Finset.smul_sum]
        abel
      · have dbdy : bdyPart SA hv R h K F s q v γ = 0 := by
          rw [bdyPart, dif_neg hsb]
          rfl
        have dbdy' : bdyPart SA hv R h K F s (q+1) v
            (HA.flagD (stratumDiagram SA hv R h K s) q γ) = 0 := by
          rw [bdyPart, dif_neg hsb]
          rfl
        rw [dbdy, dbdy', map_zero, zero_add, zero_add, dtop]
        refine (add_zero _).symm.trans (congrArg _ (Eq.symm ?_))
        refine (congrArg (HA.shiftSign R q • ·) ?_).trans (smul_zero _)
        by_cases hsi : SA.baseStrata.dim s = d - 1
        · -- interior stratum of codimension one: the two faces cancel
          have hsint : s ∉ SA.baseStrata.boundary := fun c => hsb ⟨c, hsi⟩
          have hterm : ∀ t : S,
              (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
                bdyPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                    (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ) +
                  topPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                    (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ)
              else 0) =
              topOpHom SA hv R h K s (0+1) (by omega) q (q+1) (by omega)
                (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
                  faceWeight SA F s t (SA.orientData.coboundary h'.1 h'.2 v) else 0) γ := by
            intro t
            by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
            · have ht : SA.baseStrata.dim t = d := by omega
              rw [dif_pos h1, dif_pos h1, bzero t (fun c => by omega), zero_add,
                topPart_pushOp SA hv R h K F h1.1 h1.2 q _ γ (fun _ => by omega), dif_pos ht]
              rfl
            · rw [dif_neg h1, dif_neg h1, map_zero]
              rfl
          have hW : (∑ t : S, if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
              faceWeight SA F s t (SA.orientData.coboundary h'.1 h'.2 v) else 0) = 0 := by
            refine StratumWeight.ext' fun J x => ?_
            change StratumWeight.eval J x _ = 0
            rw [map_sum]
            refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (hI s hsi hsint J x v)
            by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = d
            · have h2 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 := ⟨h1.1, by omega⟩
              rw [dif_pos h1, dif_pos h2]
              change (faceWeight SA F s t _).val J x = _
              rw [faceWeight_val, dif_pos h1]
            · rw [dif_neg h1, dif_neg (fun c => h1 ⟨c.1, by omega⟩), map_zero]
          rw [Finset.sum_congr rfl fun t _ => hterm t, ← LinearMap.sum_apply,
            ← map_sum (topOpHom SA hv R h K s (0+1) (by omega) q (q+1) (by omega)), hW, map_zero]
          rfl
        by_cases hsc : s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 2
        · -- boundary stratum of codimension two
          have hsd : SA.baseStrata.dim s + 1 + 1 = d := by omega
          have hterm : ∀ t : S,
              (if h' : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
                bdyPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                    (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ) +
                  topPart SA hv R h K F t (q+1) (SA.orientData.coboundary h'.1 h'.2 v)
                    (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ)
              else 0) =
              - bdyOpHom SA hv R h K s hsc.1 1 hsd q (q+1) rfl
                (∑ u : S, if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                    (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) ∧
                    t ∈ SA.baseStrata.boundary then
                  faceWeight SA F s u (SA.orientData.coboundary h'.2.1.1 h'.2.1.2
                    (SA.orientData.coboundary h'.1.1 h'.1.2 v))
                else 0) γ := by
            intro t
            by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
            swap
            · rw [dif_neg h1, Finset.sum_eq_zero (fun u _ => dif_neg (fun c => h1 c.1)), map_zero]
              exact neg_zero.symm
            rw [dif_pos h1, tzero t (by omega), add_zero]
            by_cases htb : t ∈ SA.baseStrata.boundary
            swap
            · rw [bzero t (fun c => htb c.1),
                Finset.sum_eq_zero (fun u _ => dif_neg (fun c => htb c.2.2)), map_zero]
              exact neg_zero.symm
            have htb' : t ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim t = d - 1 :=
              ⟨htb, by omega⟩
            rw [bdyPart_apply SA hv R h K F t htb', map_sum, LinearMap.sum_apply,
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases h2 : t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1
            swap
            · rw [dif_neg h2, dif_neg (fun c => h2 c.2.1), map_zero]
              exact neg_zero.symm
            rw [dif_pos h2, dif_pos ⟨h1, h2, htb⟩,
              bdyOp_pushOp SA hv R h K h1.1 htb hsc.1 _ h1.2 (by omega) hsd q γ]
            have hr : StratumWeight.restrict h1.1
                (faceWeight SA F t u (SA.orientData.coboundary h2.1 h2.2
                  (SA.orientData.coboundary h1.1 h1.2 v))) =
                faceWeight SA F s u (SA.orientData.coboundary h2.1 h2.2
                  (SA.orientData.coboundary h1.1 h1.2 v)) := by
              have hu : SA.baseStrata.dim u = d := by omega
              refine StratumWeight.ext' fun J x => ?_
              change (faceWeight SA F t u _).val J ⟨x.1, x.2.1, x.2.2.trans h1.1⟩ = _
              rw [faceWeight_val, faceWeight_val, dif_pos ⟨h2.1, hu⟩,
                dif_pos ⟨h1.1.trans h2.1, hu⟩]
            rw [hr]
            rfl
          have hW : (∑ t : S, ∑ u : S,
              if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                  (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) ∧
                  t ∈ SA.baseStrata.boundary then
                faceWeight SA F s u (SA.orientData.coboundary h'.2.1.1 h'.2.1.2
                  (SA.orientData.coboundary h'.1.1 h'.1.2 v))
              else 0) = 0 := by
            refine StratumWeight.ext' fun J x => ?_
            change StratumWeight.eval J x _ = 0
            rw [map_sum]
            simp only [map_sum]
            -- all faces between `s` and the top strata
            let G : S → S → ℤ := fun t u =>
              if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                  (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) then
                (faceWeight SA F s u (SA.orientData.coboundary h'.2.1 h'.2.2
                  (SA.orientData.coboundary h'.1.1 h'.1.2 v))).val J x
              else 0
            have hall : (∑ t : S, ∑ u : S, G t u) = 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun u _ => ?_
              by_cases hu : s ≤ u ∧ SA.baseStrata.dim u = d
              swap
              · refine Finset.sum_eq_zero fun t _ => ?_
                simp only [G]
                split_ifs with c
                · rw [faceWeight_val, dif_neg hu]
                · rfl
              let ev : (SA.orientData.line u).carrier →+ ℤ :=
                (F.frame u hu.2 J ⟨x.1, x.2.1, x.2.2.trans hu.1⟩).toLinearMap.toAddMonoidHom
              have e : ∀ t : S, G t u = ev
                  (if h' : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                      (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1) then
                    SA.orientData.coboundary h'.2.1 h'.2.2
                      (SA.orientData.coboundary h'.1.1 h'.1.2 v)
                  else 0) := by
                intro t
                simp only [G]
                split_ifs with c
                · rw [faceWeight_val, dif_pos hu]
                  rfl
                · exact (map_zero ev).symm
              rw [Finset.sum_congr rfl fun t _ => e t, ← map_sum ev,
                hA s u (by omega) ⟨J, x.1, x.2.1, x.2.2⟩ v, map_zero]
            have hint : ∀ t : S, t ∉ SA.baseStrata.boundary → (∑ u : S, G t u) = 0 := by
              intro t htb
              by_cases h1 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
              swap
              · exact Finset.sum_eq_zero fun u _ => dif_neg fun c => h1 c.1
              have htd : SA.baseStrata.dim t = d - 1 := by omega
              refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_)
                (hI t htd htb J ⟨x.1, x.2.1, x.2.2.trans h1.1⟩
                  (SA.orientData.coboundary h1.1 h1.2 v))
              by_cases h2 : t ≤ u ∧ SA.baseStrata.dim u = d
              · have h3 : t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1 :=
                  ⟨h2.1, by omega⟩
                simp only [G]
                rw [dif_pos ⟨h1, h3⟩, dif_pos h2, faceWeight_val,
                  dif_pos ⟨h1.1.trans h2.1, h2.2⟩]
              · simp only [G]
                rw [dif_neg (fun c => h2 ⟨c.2.1, by omega⟩), dif_neg h2]
            refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hall
            by_cases htb : t ∈ SA.baseStrata.boundary
            · refine Finset.sum_congr rfl fun u _ => ?_
              simp only [G]
              by_cases c : (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) ∧
                  (t ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t + 1)
              · rw [dif_pos c, dif_pos ⟨c.1, c.2, htb⟩]
                rfl
              · rw [dif_neg c, dif_neg (fun c' => c ⟨c'.1, c'.2.1⟩), map_zero]
            · rw [hint t htb]
              exact Finset.sum_eq_zero fun u _ => by
                rw [dif_neg (fun c => htb c.2.2), map_zero]
          rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_neg_distrib,
            ← LinearMap.sum_apply, ← map_sum (bdyOpHom SA hv R h K s hsc.1 1 hsd q (q+1) rfl), hW,
            map_zero]
          exact neg_zero
        · -- no other stratum contributes
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h1
          · have ht : ¬ SA.baseStrata.dim t = d := fun c => hsi (by omega)
            have htb : ¬ (t ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim t = d - 1) :=
              fun c => hsc ⟨SA.baseStrata.boundary_downward h1.1 c.1, by omega⟩
            rw [bzero t htb, tzero t ht, add_zero]
          · rfl
  exact LinearMap.congr_fun key x

/-- **(6.2.6)** as a map of cochain complexes. -/
def stratumProjectionMap (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F) :
    stratumTotal SA hv R h K hA ⟶ (virtualAbs SA.atlas R h).obj K where
  f q := ModuleCat.ofHom (stratumProjection SA hv R h K F q)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [stratumTotal_d]
    change (((HA.totalDiagram (absDiagram SA.atlas R h K)).d i (i+1)).hom)
        (stratumProjection SA hv R h K F i x) =
      stratumProjection SA hv R h K F (i+1) (stratumD SA hv R h K i x)
    rw [HA.totalDiagram_d]
    exact stratumProjection_d SA hv R h K F hA hI i x

/-! ## Proposition 6.2.3: the comparison with a closed stratum -/

/-- The component of (6.2.6) for `X_{≤ s}` on a boundary stratum `t` of codimension one in `s`,
before the coboundary map `o_t → o_s` is applied: the inclusion into the boundary summand of the
cone, with the sign `(-1)^m` of the cochain degree `m` of the vertex. -/
def lowBdyOp {t s : S} (hts : t < s) (hd : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (q : ℤ) : HA.flagSum (stratumDiagram SA hv R h K t) q →ₗ[R]
      HA.flagSum (absDiagram (closedAtlas SA hv s) R h (closedK SA K s)) q :=
  flagShift _ _ 0 (fun I J _ m m' e =>
    HA.shiftSign R m •
      ((LinearMap.inl R (((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1))
          (((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m')).comp
        (regradeShift (fun i => ((fixStratumBdy SA hv hts I J R K).f i).hom)
          (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
          (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega))))
    q q (by omega)

/-- The middle left vertex of the diagram of Proposition 6.2.3 in degree `q`: the projection of
`C_vir(K, S; A)` to the strata `t ≤ s` followed by (6.2.6) for `X_{≤ s}`, with values in
`C_vir(K ∩ X_{≤ s}; A) ⊗ o_s`. -/
def lowProj (s : S) (q : ℤ) : StratumTerm SA hv R h K q →ₗ[R]
    HA.flagSum (absDiagram (closedAtlas SA hv s) R h (closedK SA K s)) q ⊗[R] lineR SA R s :=
  (TensorProduct.map
      (HA.flagSumMap (inclDiagramHom (closedAtlas SA hv s) R h (closedK SA K s)) q)
      LinearMap.id).comp
      (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) s) +
  ∑ t : S, if h' : t ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim t + 1 then
    (TensorProduct.map
        (lowBdyOp SA hv R h K (lt_of_le_of_ne h'.1 (by rintro rfl; omega)) h'.2 q)
        (coboundaryR SA R h'.1 h'.2)).comp
      (DirectSum.component R S (fun s => stratumSummand SA hv R h K s q) t)
  else 0

/-- The lower square of Proposition 6.2.3 at the cochain level: on the summand of `s` itself the
map is the inclusion of relative into absolute cochains of `X_{≤ s}`. -/
theorem lowProj_in (s : S) (q : ℤ) (z : stratumSummand SA hv R h K s q) :
    lowProj SA hv R h K s q (stratumIn SA hv R h K s q z) =
      TensorProduct.map
        (HA.flagSumMap (inclDiagramHom (closedAtlas SA hv s) R h (closedK SA K s)) q)
        LinearMap.id z := by
  rw [lowProj, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coeFn_sum, Finset.sum_apply,
    Finset.sum_eq_zero, add_zero]
  · rw [DirectSum.component.of, dif_pos rfl]
  · intro t _
    split_ifs with h'
    · have hne : s ≠ t := by
        rintro rfl
        omega
      rw [LinearMap.comp_apply, DirectSum.component.of, dif_neg hne, map_zero]
    · rfl

/-- Contraction of the orientation line along a trivialization. -/
def contractLine {M : Type} [AddCommGroup M] [Module R M] {L : Type} [AddCommGroup L]
    (lam : L ≃ₗ[ℤ] ℤ) : M ⊗[R] (R ⊗[ℤ] L) →ₗ[R] M :=
  liftLine (R := R) (M := M) (N := M) (L := L)
    { toFun := fun v => ((lam v : ℤ) : R) • LinearMap.id
      map_zero' := by
        change ((lam 0 : ℤ) : R) • (LinearMap.id : M →ₗ[R] M) = 0
        rw [map_zero, Int.cast_zero, zero_smul]
      map_add' := fun a b => by
        change ((lam (a + b) : ℤ) : R) • (LinearMap.id : M →ₗ[R] M) =
          ((lam a : ℤ) : R) • LinearMap.id + ((lam b : ℤ) : R) • LinearMap.id
        rw [map_add, Int.cast_add, add_smul] }

/-! ## The statements of Proposition 6.2.3 -/

variable (F : StratumFrames SA)

/-- **Proposition 6.2.3, first assertion**: (6.2.6) is a quasi-isomorphism.  To be proved. -/
def StratumQuasiIsoStatement : Prop :=
  GA.LocallyOrientable SA.atlas →
    ∀ (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F) (K : KSet X),
      QuasiIso (stratumProjectionMap SA hv R h K F hA hI)

/-- **Proposition 6.2.3, the diagram of sheaves in degree zero.**  For every closed stratum `X_{≤ s}`
and every trivialization `lam` of `o_s` there are isomorphisms of stalks `o_X ≅ o_{X_{≤ s}}`, such
that for every compactum `K` the projection to the strata below `s`, followed by (6.2.6) for
`X_{≤ s}`, is a cochain map `g` compatible with (6.2.6) for `X` and the identifications of
Proposition 4.3.3.  The square with the relative cochains of `X_{≤ s}` is `lowProj_in`.
To be proved. -/
def StratumOrientationSquareStatement : Prop :=
  GA.LocallyOrientable SA.atlas →
  ∀ (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F)
    (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws SA.atlas R)
    (e : GA.OrientationIdentification SA.atlas R O),
    GA.CompatibleIdentification SA.atlas R O e →
  ∀ j : HA.KArrow (HA.degreeZero (virtualAbs SA.atlas R h)) (orientationComplex O ∅),
    IsAbsoluteOrientationIdentification SA.atlas R h O u e j →
  ∀ (s : S) (O' : GA.OrientationSystem ↥(closedStratum SA.baseStrata s) R)
    (u' : GA.NormalProductLaws (closedAtlas SA hv s) R)
    (e' : GA.OrientationIdentification (closedAtlas SA hv s) R O'),
    GA.CompatibleIdentification (closedAtlas SA hv s) R O' e' →
  ∀ j' : HA.KArrow (HA.degreeZero (virtualAbs (closedAtlas SA hv s) R h)) (orientationComplex O' ∅),
    IsAbsoluteOrientationIdentification (closedAtlas SA hv s) R h O' u' e' j' →
  ∀ lam : (SA.orientData.line s).carrier ≃ₗ[ℤ] ℤ,
    ∃ ν : ∀ x : ↥(closedStratum SA.baseStrata s), O.fiber x.val ≃ₗ[R] O'.fiber x,
      ∀ K : KSet X,
        ∃ g : stratumTotal SA hv R h K hA ⟶
            (virtualAbs (closedAtlas SA hv s) R h).obj (closedK SA K s),
          (∀ (q : ℤ) (x : StratumTerm SA hv R h K q),
            (g.f q).hom x = contractLine R lam (lowProj SA hv R h K s q x)) ∧
          ∀ (z : (stratumTotal SA hv R h K hA).homology 0)
            (x : ↥(closedStratum SA.baseStrata s)) (hx : x.val ∈ K.1),
            valueAt O' ∅ (closedK SA K s) x hx
                (zerothMap j' (closedK SA K s) (HomologicalComplex.homologyMap g 0 z)) =
              ν x (valueAt O ∅ K x.val hx
                (zerothMap j K (HomologicalComplex.homologyMap
                  (stratumProjectionMap SA hv R h K F hA hI) 0 z)))

/-- The last remark of Proposition 6.2.3: for `K` inside the open stratum `X^s` the lower strata
contribute nothing, so that `C_vir(K ∩ X_{≤ s} rel ∂; A) → C_vir(K ∩ X_{≤ s}, S_{≤ s}; A)` is an
isomorphism.  To be proved. -/
def StratumSupportStatement : Prop :=
  ∀ (K : KSet X) (s : S), K.1 ⊆ openStratum SA.baseStrata s →
    ∀ t : S, t < s → ∀ (q : ℤ) (x : HA.flagSum (stratumDiagram SA hv R h K t) q), x = 0

end ImplicitAtlas.Full.VA
end
