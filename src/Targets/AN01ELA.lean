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

