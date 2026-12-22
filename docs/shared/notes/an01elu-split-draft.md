# AN01ELU split draft: MarkedStableCurve / MarkedRelabel / FloerUniversalCurve

Pardon arXiv:1309.2370v6 pp.103-104 Def. 10.3.1 (iv), 10.3.2 (v), p.168, C.1.4. Reference drafts that passed lake lean type-checking as one concatenated probe (job 39630f9b-bcc0-460e-9c4b-cf8fa20818e0, session 3345cbe1-c51f-4709-9948-1885c46797ae). Child cards: AN01ELA (MarkedStableCurve.lean), AN01ELB (MarkedRelabel.lean, depends on AN01ELA); parent AN01ELU (FloerUniversalCurve.lean) is the sink and keeps its locked target.

## Child AN01ELA target (src/Targets/AN01ELA.lean draft)

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.MarkedStableCurve

/-! AN01ELA: marked stable genus-zero nodal curve families (Pardon Def. 10.3.1 (iv),
10.3.2 (v), C.1.4). Acceptance target for the public interface of `MarkedStableCurve.lean`. -/

open scoped Manifold ContDiff

noncomputable section

open ImplicitAtlas.Full.AN

section Marks

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]

example (F : MarkedNodalFamily r Mbar C) : F.family.proj = F.proj := rfl

example (F : MarkedNodalFamily r Mbar C) (s : Mbar) : F.proj (F.end0 s) = s := F.proj_end0 s

example (F : MarkedNodalFamily r Mbar C) (s : Mbar) : F.proj (F.end1 s) = s := F.proj_end1 s

example (F : MarkedNodalFamily r Mbar C) (i : Fin r) (s : Mbar) : F.proj (F.extra i s) = s :=
  F.proj_extra i s

example (F : MarkedNodalFamily r Mbar C) (s : Mbar) : F.end0 s ≠ F.end1 s := F.end0_ne_end1 s

example (F : MarkedNodalFamily r Mbar C) (i j : Fin r) (h : i ≠ j) (s : Mbar) :
    F.extra i s ≠ F.extra j s := F.extra_ne h s

example (F : MarkedNodalFamily r Mbar C) (i : Fin r) (s : Mbar) : F.extra i s ∈ F.family.fibre s :=
  Set.mem_preimage.2 (Set.mem_singleton_iff.2 (F.proj_extra i s))

end Marks

section Geometry

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) :
    F.IsStable G ↔ ∀ s, F.IsStableAt G s := Iff.rfl

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) :
    F.IsStableGenusZero G ↔ F.IsStable G ∧ F.IsGenusZero G := Iff.rfl

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) (s : Mbar)
    (z : (G.norm s).surface.carrier) (h : F.IsStableAt G s) :
    3 ≤ Nat.card {w : (G.norm s).surface.carrier //
      w ∈ (G.norm s).surface.branchOf z ∧ F.isSpecial G s w} := h z

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) (s : Mbar)
    (z : (G.norm s).surface.carrier) (h : z ∈ F.nodeLifts G s) :
    ((G.norm s).ν z).val ∉ F.family.smoothLocus IM IC := h

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) (s : Mbar)
    (h : F.IsGenusZeroAt G s) : IsConnected (F.family.fibre s) := by
  obtain ⟨hrat, hconn, hcount⟩ := h
  exact hconn

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) (s : Mbar)
    (h : F.IsGenusZeroAt G s) :
    Nat.card {z : (G.norm s).surface.carrier // z ∈ F.nodeLifts G s} + 2 =
      2 * Nat.card {K : Set (G.norm s).surface.carrier // K ∈ F.branches G s} := by
  obtain ⟨hrat, hconn, hcount⟩ := h
  exact hcount

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) (s : Mbar)
    (z : (G.norm s).surface.carrier) (h : F.IsGenusZeroAt G s) :
    ∃ (φ : riemannSphereSurface.carrier → (G.norm s).surface.carrier)
      (ψ : (G.norm s).surface.carrier → riemannSphereSurface.carrier),
      riemannSphereSurface.BiholoOnto (G.norm s).surface φ ψ
        ((G.norm s).surface.branchOf z) := by
  obtain ⟨hrat, hconn, hcount⟩ := h
  exact hrat z

end Geometry

section Pullback

variable {r : ℕ} {Mbar C C' B : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  [TopologicalSpace C'] [TopologicalSpace B]

example (F : MarkedNodalFamily r Mbar C) (b : B → Mbar) (hb : Continuous b) (s : B) (i : Fin r) :
    (F.pullback b hb).proj ((F.pullback b hb).extra i s) = s := (F.pullback b hb).proj_extra i s

example (F : MarkedNodalFamily r Mbar C) (b : B → Mbar) (hb : Continuous b) (s : B) :
    ((F.pullback b hb).end0 s : B × C) = (s, F.end0 (b s)) := rfl

example (F : MarkedNodalFamily r Mbar C) (b : B → Mbar) (hb : Continuous b)
    (F' : MarkedNodalFamily r B C') (e : MarkedNodalFamily.Iso (F.pullback b hb) F') (c' : C') :
    (F.pullback b hb).proj (e.toFun c') = F'.proj c' := e.proj c'

example (F : MarkedNodalFamily r Mbar C) (b : B → Mbar) (hb : Continuous b)
    (F' : MarkedNodalFamily r B C') (e : MarkedNodalFamily.Iso (F.pullback b hb) F') (i : Fin (2 + r)) (s : B) :
    e.toFun (F'.family.mark i s) = ⟨(s, F.family.mark i (b s)), F.family.mark_section i (b s)⟩ :=
  e.mark i s

example (F : MarkedNodalFamily r Mbar C) (b : B → Mbar) (hb : Continuous b)
    (F' : MarkedNodalFamily r B C') (e : F.IsoOver F' b hb) (c : {p : B × C // F.proj p.2 = b p.1}) :
    (e : MarkedNodalFamily.Iso (F.pullback b hb) F').toFun
      ((e : MarkedNodalFamily.Iso (F.pullback b hb) F').invFun c) = c :=
  (e : MarkedNodalFamily.Iso (F.pullback b hb) F').right_inv c

end Pullback

section Biholo

variable {r : ℕ} {Mbar C Mbar' C' : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  [TopologicalSpace Mbar'] [TopologicalSpace C']
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]
  {EM' : Type} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] {HM' : Type} [TopologicalSpace HM']
  {EC' : Type} [NormedAddCommGroup EC'] [NormedSpace ℝ EC'] {HC' : Type} [TopologicalSpace HC']
  {IM' : ModelWithCorners ℝ EM' HM'} {IC' : ModelWithCorners ℝ EC' HC'}
  [ChartedSpace HM' Mbar'] [ChartedSpace HC' C']

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (F' : MarkedNodalFamily r Mbar' C') (G' : NodalGeometry F'.family IM' IC') (b : Mbar' → Mbar)
    (hb : Continuous b) (e : F.BiholoOver G F' G' b hb) (c' : C') :
    (e.toFun c' : Mbar' × C).2 ∈ F.family.smoothLocus IM IC ↔
      c' ∈ F'.family.smoothLocus IM' IC' := e.smoothLocus c'

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (F' : MarkedNodalFamily r Mbar' C') (G' : NodalGeometry F'.family IM' IC') (b : Mbar' → Mbar)
    (hb : Continuous b) (e : F.BiholoOver G F' G' b hb) (s : Mbar') (z : (G'.norm s).surface.carrier) :
    ((G.norm (b s)).ν (e.lift s z)).val = (e.toFun ((G'.norm s).ν z).val : Mbar' × C).2 :=
  e.lift_ν s z

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (F' : MarkedNodalFamily r Mbar' C') (G' : NodalGeometry F'.family IM' IC') (b : Mbar' → Mbar)
    (hb : Continuous b) (e : F.BiholoOver G F' G' b hb) (s : Mbar') :
    (G'.norm s).surface.Holo (G.norm (b s)).surface (e.lift s) := e.lift_holo s

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (F' : MarkedNodalFamily r Mbar' C') (G' : NodalGeometry F'.family IM' IC') (b : Mbar' → Mbar)
    (hb : Continuous b) (e : F.BiholoOver G F' G' b hb) : MarkedNodalFamily.Iso (F.pullback b hb) F' := e.toIso

end Biholo
```

## Child AN01ELA Specs draft (src/ImplicitAtlas/Specs/Full/AN/Floer/MarkedStableCurve.lean)

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.AN.NodalFamily
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

/-!
# Marked stable genus-zero nodal curve families

Pardon, arXiv:1309.2370v6, Def. 10.3.1 (iv) and Def. 10.3.2 (v) (pp. 103–104), C.1.4 (p. 168):
the geometric input for the universal curve `C_{0,2+r} → M_{0,2+r}` — a nodal curve family
with two ordered end sections and `r` extra markings, its special points, branches, stability,
the dual tree, pullbacks and marking-preserving isomorphisms of nodal curves.
-/

noncomputable section

open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.AN

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]

/-- A nodal curve family with two ordered end sections `end0 = x⁻`, `end1 = x⁺` and `r`
extra markings: the fibre over a point of `M_{0,2+r}` is a stable genus-zero curve
with `2 + r` marks. -/
structure MarkedNodalFamily (r : ℕ) (Mbar C : Type) [TopologicalSpace Mbar] [TopologicalSpace C]
  where
  /-- The underlying marked projection with `2 + r` marks. -/
  family : NodalCurveFamily Mbar C (2 + r)

namespace MarkedNodalFamily

variable (F : MarkedNodalFamily r Mbar C)

/-- Projection onto the base. -/
def proj (F : MarkedNodalFamily r Mbar C) : C → Mbar := F.family.proj

/-- The negative end `x⁻`: the first ordered marking. -/
def end0 (F : MarkedNodalFamily r Mbar C) : Mbar → C := F.family.mark ⟨0, by omega⟩

/-- The positive end `x⁺`: the second ordered marking. -/
def end1 (F : MarkedNodalFamily r Mbar C) : Mbar → C := F.family.mark ⟨1, by omega⟩

/-- The `i`-th extra marking `(u|Cα)⁻¹(Dα)`. -/
def extra (F : MarkedNodalFamily r Mbar C) (i : Fin r) : Mbar → C :=
  F.family.mark ⟨2 + i.val, by have := i.isLt; omega⟩

theorem proj_end0 (F : MarkedNodalFamily r Mbar C) (s : Mbar) : F.proj (F.end0 s) = s :=
  F.family.mark_section _ s

theorem proj_end1 (F : MarkedNodalFamily r Mbar C) (s : Mbar) : F.proj (F.end1 s) = s :=
  F.family.mark_section _ s

theorem proj_extra (F : MarkedNodalFamily r Mbar C) (i : Fin r) (s : Mbar) :
    F.proj (F.extra i s) = s :=
  F.family.mark_section _ s

theorem end0_ne_end1 (F : MarkedNodalFamily r Mbar C) (s : Mbar) : F.end0 s ≠ F.end1 s :=
  fun h => by simpa using F.family.distinct s h

theorem extra_ne (F : MarkedNodalFamily r Mbar C) {i j : Fin r} (h : i ≠ j) (s : Mbar) :
    F.extra i s ≠ F.extra j s := by
  intro h'
  apply h
  have h2 := F.family.distinct s h'
  have h3 : 2 + i.val = 2 + j.val := Fin.ext_iff.mp h2
  exact Fin.ext (by omega)

end MarkedNodalFamily

section Geometry

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]

/-- Two points of a normalizing surface lie on the same branch (irreducible component) when
some connected subset contains both. -/
def NormalizingSurface.sameBranch (S : NormalizingSurface) (z w : S.carrier) : Prop :=
  ∃ K : Set S.carrier, IsConnected K ∧ z ∈ K ∧ w ∈ K

/-- The branch (irreducible component) through `z`. -/
def NormalizingSurface.branchOf (S : NormalizingSurface) (z : S.carrier) : Set S.carrier :=
  {w | S.sameBranch z w}

/-- A map between normalizing surfaces is holomorphic at `z`: real differentiable, with
differential intertwining the complex structures (same convention as
`NodalGeometry.compatible`). -/
def NormalizingSurface.HoloAt (S S' : NormalizingSurface) (f : S.carrier → S'.carrier)
    (z : S.carrier) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z ∧
    ∀ v : TangentSpace 𝓘(ℝ, ℂ) z,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (S.j z v) = S'.j (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v)

/-- A holomorphic map between normalizing surfaces. -/
def NormalizingSurface.Holo (S S' : NormalizingSurface) (f : S.carrier → S'.carrier) : Prop :=
  ∀ z, S.HoloAt S' f z

/-- `f` with inverse `g` is a biholomorphism from `S` onto the subset `T` of `S'`:
`f` is injective, maps into `T`, `g` is its inverse on `T`, and both are holomorphic
(on `T` for `g`). -/
def NormalizingSurface.BiholoOnto (S S' : NormalizingSurface) (f : S.carrier → S'.carrier)
    (g : S'.carrier → S.carrier) (T : Set S'.carrier) : Prop :=
  S.Holo S' f ∧ (∀ z, f z ∈ T) ∧ Function.Injective f ∧ (∀ w ∈ T, f (g w) = w) ∧
    ∀ w ∈ T, S'.HoloAt S g w

/-- A point of the normalization over `s` is special if it lies over a node or over a marking. -/
def MarkedNodalFamily.isSpecial (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (s : Mbar) (z : (G.norm s).surface.carrier) : Prop :=
  ((G.norm s).ν z).val ∉ F.family.smoothLocus IM IC ∨
    ∃ i : Fin (2 + r), ((G.norm s).ν z).val = F.family.mark i s

/-- Node lifts over `s`: the points of the normalization lying over a node. -/
def MarkedNodalFamily.nodeLifts (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (s : Mbar) : Set (G.norm s).surface.carrier :=
  {z | ((G.norm s).ν z).val ∉ F.family.smoothLocus IM IC}

/-- The branches (irreducible components) of the normalization over `s`. -/
def MarkedNodalFamily.branches (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (s : Mbar) : Set (Set (G.norm s).surface.carrier) :=
  {K | ∃ z : (G.norm s).surface.carrier, K = (G.norm s).surface.branchOf z}

/-- Stability over `s`: every branch carries at least three special points
(markings or node lifts). -/
def MarkedNodalFamily.IsStableAt (F : MarkedNodalFamily r Mbar C)
    (G : NodalGeometry F.family IM IC) (s : Mbar) : Prop :=
  ∀ z : (G.norm s).surface.carrier,
    3 ≤ Nat.card {w : (G.norm s).surface.carrier //
      w ∈ (G.norm s).surface.branchOf z ∧ F.isSpecial G s w}

/-- Genus zero over `s`: every branch is rational (biholomorphic to the Riemann sphere), the
fibre is connected, and the dual graph is a tree (`#node lifts + 2 = 2 * #branches`). -/
def MarkedNodalFamily.IsGenusZeroAt (F : MarkedNodalFamily r Mbar C)
    (G : NodalGeometry F.family IM IC) (s : Mbar) : Prop :=
  (∀ z : (G.norm s).surface.carrier,
      ∃ (φ : riemannSphereSurface.carrier → (G.norm s).surface.carrier)
        (ψ : (G.norm s).surface.carrier → riemannSphereSurface.carrier),
        riemannSphereSurface.BiholoOnto (G.norm s).surface φ ψ
          ((G.norm s).surface.branchOf z)) ∧
  IsConnected (F.family.fibre s) ∧
  Nat.card {z : (G.norm s).surface.carrier // z ∈ F.nodeLifts G s} + 2 =
    2 * Nat.card {K : Set (G.norm s).surface.carrier // K ∈ F.branches G s}

/-- Stability over every point of the base. -/
def MarkedNodalFamily.IsStable (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC) :
    Prop :=
  ∀ s, F.IsStableAt G s

/-- Genus zero over every point of the base. -/
def MarkedNodalFamily.IsGenusZero (F : MarkedNodalFamily r Mbar C)
    (G : NodalGeometry F.family IM IC) : Prop :=
  ∀ s, F.IsGenusZeroAt G s

/-- Stable genus-zero marked curve family. -/
def MarkedNodalFamily.IsStableGenusZero (F : MarkedNodalFamily r Mbar C)
    (G : NodalGeometry F.family IM IC) : Prop :=
  F.IsStable G ∧ F.IsGenusZero G

end Geometry

section Pullback

variable {B : Type} [TopologicalSpace B]

/-- Pullback of the marked family along `b : B → Mbar`. -/
def MarkedNodalFamily.pullback (F : MarkedNodalFamily r Mbar C) (b : B → Mbar) (hb : Continuous b) :
    MarkedNodalFamily r B {p : B × C // F.proj p.2 = b p.1} where
  family :=
    { proj := fun p => (p : B × C).1
      mark := fun i s => ⟨(s, F.family.mark i (b s)), F.family.mark_section i (b s)⟩
      mark_section := fun _ _ => rfl
      distinct := fun s i j h => F.family.distinct (b s)
        (congrArg (fun p : {p : B × C // F.proj p.2 = b p.1} => (p : B × C).2) h)
      proj_continuous := continuous_fst.comp continuous_subtype_val
      mark_continuous := fun i =>
        (continuous_id.prod_mk ((F.family.mark_continuous i).comp hb)).subtype_mk _ }

variable {Mbar' C' : Type} [TopologicalSpace Mbar'] [TopologicalSpace C']

/-- Marking-preserving isomorphism of marked nodal families over the same base: a
homeomorphism of the total spaces compatible with the projection and all `2 + r` markings. -/
structure MarkedNodalFamily.Iso (F : MarkedNodalFamily r Mbar C)
    (F' : MarkedNodalFamily r Mbar C') where
  /-- The isomorphism of total spaces. -/
  toFun : C' → C
  /-- Its inverse. -/
  invFun : C → C'
  left_inv : ∀ c', invFun (toFun c') = c'
  right_inv : ∀ c, toFun (invFun c) = c
  continuous_toFun : Continuous toFun
  continuous_invFun : Continuous invFun
  /-- Compatibility with the projections. -/
  proj : ∀ c', F.proj (toFun c') = F'.proj c'
  /-- Compatibility with the markings. -/
  mark : ∀ i s, toFun (F'.family.mark i s) = F.family.mark i s

/-- Isomorphism over a base map `b : Mbar' → Mbar`: an isomorphism of the pullback family
`F.pullback b` with `F'`, both over `Mbar'`. -/
def MarkedNodalFamily.IsoOver (F : MarkedNodalFamily r Mbar C) (F' : MarkedNodalFamily r Mbar' C')
    (b : Mbar' → Mbar) (hb : Continuous b) : Type :=
  MarkedNodalFamily.Iso (F.pullback b hb) F'

section
variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]
variable {EM' : Type} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] {HM' : Type} [TopologicalSpace HM']
  {EC' : Type} [NormedAddCommGroup EC'] [NormedSpace ℝ EC'] {HC' : Type} [TopologicalSpace HC']
  {IM' : ModelWithCorners ℝ EM' HM'} {IC' : ModelWithCorners ℝ EC' HC'}
  [ChartedSpace HM' Mbar'] [ChartedSpace HC' C']

/-- Isomorphism of nodal curves over `b` (Def. 10.3.2 (v), C.1.4): a marking-preserving
homeomorphism of the pullback onto `F'` that identifies nodes with nodes, and whose lift to
the normalizations commutes with the normalization maps and is biholomorphic on every branch
(in particular the node pairings correspond). -/
structure MarkedNodalFamily.BiholoOver (F : MarkedNodalFamily r Mbar C)
    (G : NodalGeometry F.family IM IC) (F' : MarkedNodalFamily r Mbar' C')
    (G' : NodalGeometry F'.family IM' IC') (b : Mbar' → Mbar) (hb : Continuous b) extends
    MarkedNodalFamily.Iso (F.pullback b hb) F' where
  /-- Smooth loci correspond. -/
  smoothLocus : ∀ c', (toFun c' : Mbar' × C).2 ∈ F.family.smoothLocus IM IC ↔
    c' ∈ F'.family.smoothLocus IM' IC'
  /-- Lift to the normalizations. -/
  lift : ∀ s : Mbar', (G'.norm s).surface.carrier → (G.norm (b s)).surface.carrier
  /-- Its inverse. -/
  retr : ∀ s : Mbar', (G.norm (b s)).surface.carrier → (G'.norm s).surface.carrier
  lift_left_inv : ∀ s z, retr s (lift s z) = z
  lift_right_inv : ∀ s z, lift s (retr s z) = z
  /-- The lift commutes with the normalization maps. -/
  lift_ν : ∀ s z, ((G.norm (b s)).ν (lift s z)).val = (toFun ((G'.norm s).ν z).val : Mbar' × C).2
  /-- The lift is biholomorphic on branches: holomorphic with holomorphic inverse. -/
  lift_holo : ∀ s, (G'.norm s).surface.Holo (G.norm (b s)).surface (lift s)
  retr_holo : ∀ s, (G.norm (b s)).surface.Holo (G'.norm s).surface (retr s)

end

end Pullback

end ImplicitAtlas.Full.AN
```

## Child AN01ELB target (src/Targets/AN01ELB.lean draft)

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.MarkedRelabel

/-! AN01ELB: symmetric group relabeling action on marked nodal families (Pardon Def. 10.3.1 (ii),
(iv), 10.3.2 (v)). Acceptance target for the public interface of `MarkedRelabel.lean`. -/

open scoped Manifold ContDiff

noncomputable section

open ImplicitAtlas.Full.AN

section

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) : ContMDiff IM IM ∞ (A.base σ) :=
  A.base_smooth σ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) : ContMDiff IC IC ∞ (A.total σ) :=
  A.total_smooth σ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C) :
    F.proj (A.total σ c) = A.base σ (F.proj c) := A.proj σ c

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (s : Mbar) :
    A.total σ (F.end0 s) = F.end0 (A.base σ s) := A.end0 σ s

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (s : Mbar) :
    A.total σ (F.end1 s) = F.end1 (A.base σ s) := A.end1 σ s

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (i : Fin r) (s : Mbar) :
    A.total σ (F.extra i s) = F.extra (σ i) (A.base σ s) := A.extra σ i s

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C) :
    c ∈ F.family.smoothLocus IM IC ↔ A.total σ c ∈ F.family.smoothLocus IM IC :=
  A.smoothLocus σ c

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C)
    (v : F.family.vertical IM IC c) :
    mfderiv IC IC (A.total σ) c v.val ∈ F.family.vertical IM IC (A.total σ c) :=
  A.vertical σ c v

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ : Equiv.Perm (Fin r)) (c : C)
    (h : c ∈ F.family.smoothLocus IM IC) (v : F.family.vertical IM IC c) :
    mfderiv IC IC (A.total σ) c (G.j c h v).val =
      (G.j (A.total σ c) ((A.smoothLocus σ c).mp h)
        ⟨mfderiv IC IC (A.total σ) c v.val, A.vertical σ c v⟩).val :=
  A.complex σ c h v

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ τ : Equiv.Perm (Fin r)) :
    A.base (σ * τ) = A.base σ ∘ A.base τ := A.mul_base σ τ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) (σ τ : Equiv.Perm (Fin r)) :
    A.total (σ * τ) = A.total σ ∘ A.total τ := A.mul_total σ τ

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) : A.base 1 = id := A.one_base

example (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
    (A : MarkedRelabelAction F G) : A.total 1 = id := A.one_total

end
```

## Child AN01ELB Specs draft (src/ImplicitAtlas/Specs/Full/AN/Floer/MarkedRelabel.lean)

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.AN.NodalFamily
import ImplicitAtlas.Specs.Full.AN.Floer.MarkedStableCurve

/-!
# Symmetric group relabeling action on marked nodal families

Pardon, arXiv:1309.2370v6, Def. 10.3.1 (ii), (iv) and Def. 10.3.2 (v) (p. 104): the symmetric
group `S_r` acts on the universal curve `C_{0,2+r} → M_{0,2+r}` by permuting the `r` extra
markings, fixing the two ordered ends, smoothly on base and total space, with complex-linear
vertical differential.
-/

noncomputable section

open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.AN

variable {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]

/-- Smooth action of the symmetric group `S_r = Equiv.Perm (Fin r)` on the base and the total space of
a marked nodal family, compatible with the projection, fixing the two ordered ends, permuting
the extra labels, preserving the smooth locus, with vertical differential preserving the
complex structure (Def. 10.3.1 (iv)). -/
structure MarkedRelabelAction (F : MarkedNodalFamily r Mbar C) (G : NodalGeometry F.family IM IC)
  where
  /-- Action on the base. -/
  base : Equiv.Perm (Fin r) → Mbar → Mbar
  /-- Action on the total space. -/
  total : Equiv.Perm (Fin r) → C → C
  /-- Smoothness on the base. -/
  base_smooth : ∀ σ, ContMDiff IM IM ∞ (base σ)
  /-- Smoothness on the total space. -/
  total_smooth : ∀ σ, ContMDiff IC IC ∞ (total σ)
  /-- The action on the total space covers the action on the base. -/
  proj : ∀ σ c, F.proj (total σ c) = base σ (F.proj c)
  /-- The negative end is fixed. -/
  end0 : ∀ σ s, total σ (F.end0 s) = F.end0 (base σ s)
  /-- The positive end is fixed. -/
  end1 : ∀ σ s, total σ (F.end1 s) = F.end1 (base σ s)
  /-- The extra labels are permuted. -/
  extra : ∀ σ i s, total σ (F.extra i s) = F.extra (σ i) (base σ s)
  /-- The smooth locus (equivalently, the set of nodes) is preserved. -/
  smoothLocus : ∀ σ c, c ∈ F.family.smoothLocus IM IC ↔ total σ c ∈ F.family.smoothLocus IM IC
  /-- The differential maps vertical vectors to vertical vectors. -/
  vertical : ∀ σ c (v : F.family.vertical IM IC c),
    mfderiv IC IC (total σ) c v.val ∈ F.family.vertical IM IC (total σ c)
  /-- The vertical differential is complex linear with respect to `j`. -/
  complex : ∀ σ c (h : c ∈ F.family.smoothLocus IM IC) (v : F.family.vertical IM IC c),
    mfderiv IC IC (total σ) c (G.j c h v).val =
      (G.j (total σ c) ((smoothLocus σ c).mp h)
        ⟨mfderiv IC IC (total σ) c v.val, vertical σ c v⟩).val
  /-- Group law on the base. -/
  mul_base : ∀ σ τ, base (σ * τ) = base σ ∘ base τ
  /-- Group law on the total space. -/
  mul_total : ∀ σ τ, total (σ * τ) = total σ ∘ total τ
  /-- The identity acts trivially on the base. -/
  one_base : base 1 = id
  /-- The identity acts trivially on the total space. -/
  one_total : total 1 = id

end ImplicitAtlas.Full.AN
```

## Parent AN01ELU Specs draft (src/ImplicitAtlas/Specs/Full/AN/Floer/FloerUniversalCurve.lean, probe only; the parent target is locked and uses #check of FloerUniversalCurve, .family, .geometry, .relabel, .IsUniversal)

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.AN.NodalFamily
import ImplicitAtlas.Specs.Full.AN.Floer.MarkedStableCurve
import ImplicitAtlas.Specs.Full.AN.Floer.MarkedRelabel

noncomputable section

open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.AN

section

variable (r : ℕ) (Mbar C : Type) [TopologicalSpace Mbar] [TopologicalSpace C]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  (IM : ModelWithCorners ℝ EM HM) (IC : ModelWithCorners ℝ EC HC)
  [ChartedSpace HM Mbar] [ChartedSpace HC C]

/-- The universal curve `C_{0,2+r} → M_{0,2+r}` (Def. 10.3.1 (iv), 10.3.2 (v)): a stable
genus-zero marked nodal family in a real finite-dimensional smooth model, carrying the
`S_r`-relabeling action. -/
structure FloerUniversalCurve where
  family : MarkedNodalFamily r Mbar C
  geometry : NodalGeometry family.family IM IC
  relabel : MarkedRelabelAction family geometry

/-- Universal property (Def. 10.3.2 (v), C.1.4): every stable genus-zero marked nodal family is,
over a unique base map, isomorphic to the pullback of the universal family. Existence of a
universal family is a separate theorem. -/
def FloerUniversalCurve.IsUniversal {r : ℕ} {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
    {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
    {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
    {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
    [ChartedSpace HM Mbar] [ChartedSpace HC C] (U : FloerUniversalCurve r Mbar C IM IC) : Prop :=
  U.family.IsStableGenusZero U.geometry ∧
    ∀ {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
      {EM' : Type} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] {HM' : Type} [TopologicalSpace HM']
      {EC' : Type} [NormedAddCommGroup EC'] [NormedSpace ℝ EC'] {HC' : Type} [TopologicalSpace HC']
      {IM' : ModelWithCorners ℝ EM' HM'} {IC' : ModelWithCorners ℝ EC' HC'}
      [ChartedSpace HM' B] [ChartedSpace HC' D]
      (F' : MarkedNodalFamily r B D) (G' : NodalGeometry F'.family IM' IC'),
      F'.IsStableGenusZero G' → ∃! b : B → Mbar, ∃ hb : Continuous b, Nonempty (U.family.BiholoOver U.geometry F' G' b hb)

example (r : ℕ) (Mbar C : Type) [TopologicalSpace Mbar] [TopologicalSpace C]
    {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
    {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
    (IM : ModelWithCorners ℝ EM HM) (IC : ModelWithCorners ℝ EC HC)
    [ChartedSpace HM Mbar] [ChartedSpace HC C]
    (U : FloerUniversalCurve r Mbar C IM IC) :
    Prop := FloerUniversalCurve.IsUniversal U

end

end ImplicitAtlas.Full.AN
```
