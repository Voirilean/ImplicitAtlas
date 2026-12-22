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
extra markings. The geometry and the predicate `IsStableGenusZero` are supplied separately. -/
structure MarkedNodalFamily (r : ℕ) (Mbar C : Type) [TopologicalSpace Mbar] [TopologicalSpace C]
    where
  /-- The underlying marked projection with `2 + r` marks. -/
  family : NodalCurveFamily Mbar C (2 + r)

namespace MarkedNodalFamily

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
  by
  intro h
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val (F.family.distinct s h)
  exact Nat.zero_ne_one h01

theorem extra_ne (F : MarkedNodalFamily r Mbar C) {i j : Fin r} (h : i ≠ j) (s : Mbar) :
    F.extra i s ≠ F.extra j s := by
  intro h'
  apply h
  have h2 : 2 + i.val = 2 + j.val := congrArg Fin.val (F.family.distinct s h')
  exact Fin.ext (Nat.add_left_cancel h2)

theorem end0_ne_extra (F : MarkedNodalFamily r Mbar C) (i : Fin r) (s : Mbar) :
    F.end0 s ≠ F.extra i s := by
  intro h
  have h0 : 0 = 2 + i.val := congrArg Fin.val (F.family.distinct s h)
  omega

theorem end1_ne_extra (F : MarkedNodalFamily r Mbar C) (i : Fin r) (s : Mbar) :
    F.end1 s ≠ F.extra i s := by
  intro h
  have h1 : 1 = 2 + i.val := congrArg Fin.val (F.family.distinct s h)
  omega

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
      distinct := fun s _ _ h => F.family.distinct (b s)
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
homeomorphism from `F'` onto the pullback that identifies nodes with nodes, and whose lift to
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
