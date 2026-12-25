import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Model.Coordinates
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Model.Raw

/-!
# C.11.2: the conjugated graph model and the zero reference graph

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), proof of Lemma C.11.2 (pp. 188--191).

The raw complex structure `raw.j` on `RawModel V = PlaneCoord × V × V` (see `Model.Raw`)
is transported to the Euclidean ball model `BallModel n` through a fixed anisotropic
linear chart `L` (see `Model.Coordinates`).  This file packages the resulting
periodic-coefficient graph chart:

* `GraphPDE K R t f` is the first order graph equation
  `∂₁ f + K(t + q₀ - 1/2, f q) ∂₀ f + R(t + q₀ - 1/2, f q) = 0` on the interior of
  the unit square;
* `GraphDiscModel K R` collects the conjugated complex structure `j`, the linear
  embedding `emb` and projection `proj` of the fibre `V`, the reference disc `u`,
  and the fact that every solution of the graph equation defines a local disc for
  the ball complex structure `j t`, together with the zero reference graph;
* `graphDiscModel` constructs a `GraphDiscModel K R` from the smooth, periodic,
  `K² = -id` data of `K` and `R`.

No ellipticity or decay estimate is asserted or used here.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

section Defs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The affine graph equation of Pardon C.11.2 in the periodic coefficient chart.
On the interior of the square, a `V`-valued function `f` is required to satisfy
`∂₁ f + K (t + q₀ - 1/2, f q) ∂₀ f + R (t + q₀ - 1/2, f q) = 0`. -/
def GraphPDE (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V) (t : ℝ)
    (f : PlaneCoord → V) : Prop :=
  ∀ q ∈ interior localSquare,
    fderiv ℝ f q (planeDir 1) +
      K (t + (q 0 - 1/2), f q) (fderiv ℝ f q (planeDir 0)) +
      R (t + (q 0 - 1/2), f q) = 0

/-- The conjugated local graph model of Pardon C.11.2.

The continuous linear equivalence `L : PlaneCoord × V × V ≃L[ℝ] BallModel n` is the
anisotropic chart of `graphCoordinates`; `j` is the conjugated raw complex structure
`L ∘ raw.j t (L.symm z) ∘ L.symm`, `emb` and `proj` are the linear embedding of the
first fibre and its projection, `u` is the linear reference disc
`q ↦ L (q - localCentre, 0, 0)`, and every solution `f` of the graph equation with
`‖f‖ < η` gives a local disc `q ↦ u q + emb (f q)` for `j t`. -/
structure GraphDiscModel {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V) where
  /-- The linear fibre radius on which `K` and `R` are assumed smooth. -/
  δ : ℝ
  δpos : 0 < δ
  /-- The graph amplitude bound in the first fibre. -/
  η : ℝ
  ηpos : 0 < η
  /-- Dimension parameter of the ball model. -/
  n : ℕ
  /-- The fixed anisotropic linear chart with the raw model space. -/
  L : RawModel V ≃L[ℝ] BallModel n
  /-- The inverse chart takes the ball of radius `3/2` into the fibre ball of radius
  `δ`. -/
  fibreBound : ∀ z : BallModel n, ‖z‖ < (3/2 : ℝ) → ‖(L.symm z).2.1‖ < δ
  /-- The graph chart contracts the square and the fibre ball of radius `η` into the
  unit ball. -/
  graphBound : ∀ q ∈ localSquare, ∀ v : V, ‖v‖ < η →
    ‖L (q - localCentre, v, 0)‖ < 1
  /-- The conjugated period-one family of ball complex structures. -/
  j : ℝ → BallModel n → BallModel n →L[ℝ] BallModel n
  j_periodic : ∀ (t : ℝ) (z : BallModel n), j (t + 1) z = j t z
  j_smooth : ContDiffOn ℝ ∞ (fun q : ℝ × BallModel n => j q.1 q.2)
    {q : ℝ × BallModel n | ‖q.2‖ < (3/2 : ℝ)}
  j_square : ∀ (t : ℝ) (z : BallModel n), ‖z‖ < (3/2 : ℝ) →
    ∀ v : BallModel n, j t z (j t z v) = -v
  j_apply_raw : ∀ (t : ℝ) (p : RawModel V), ‖p.2.1‖ < δ →
    j t (L p) = L.toContinuousLinearMap.comp
      ((rawJAt K R (t + p.1 0) p.2.1).comp L.symm.toContinuousLinearMap)
  /-- Linear embedding of the first fibre into the ball model. -/
  emb : V →L[ℝ] BallModel n
  emb_eq : ∀ v : V, emb v = L (0, v, 0)
  /-- Linear projection of the ball model onto the first fibre. -/
  proj : BallModel n →L[ℝ] V
  proj_eq : ∀ z : BallModel n, proj z = (L.symm z).2.1
  leftInv : ∀ v : V, proj (emb v) = v
  /-- The linear reference disc at the centre of the square. -/
  u : PlaneCoord → BallModel n
  u_eq : ∀ q : PlaneCoord, u q = L (q - localCentre, 0, 0)
  u_smooth : ∀ x ∈ localSquare, ContDiffAt ℝ ∞ u x
  /-- The zero graph is a local disc for every time. -/
  ref_disc : ∀ t : ℝ, IsLocalDisc (j t) u
  /-- Every solution of the graph equation with amplitude less than `η` is a local
  disc for the conjugated ball complex structure. -/
  graph_disc : ∀ (t : ℝ) (f : PlaneCoord → V),
    (∀ x ∈ localSquare, ContDiffAt ℝ ∞ f x) →
    (∀ x ∈ localSquare, ‖f x‖ < η) →
    GraphPDE K R t f →
    IsLocalDisc (j t) (fun x => u x + emb (f x))

end Defs

section Helpers
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear inclusion of the base plane into `RawModel V`. -/
private def baseIncl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    PlaneCoord →L[ℝ] RawModel V :=
  (ContinuousLinearMap.id ℝ PlaneCoord).prod
    ((0 : PlaneCoord →L[ℝ] V).prod (0 : PlaneCoord →L[ℝ] V))

/-- Linear inclusion of the first fibre into `RawModel V`. -/
private def fibreIncl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    V →L[ℝ] RawModel V :=
  (0 : V →L[ℝ] PlaneCoord).prod
    ((ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] V))

@[simp] private theorem baseIncl_apply (q : PlaneCoord) :
    baseIncl V q = (q, (0 : V), 0) := by
  simp [baseIncl, ContinuousLinearMap.prod_apply]

@[simp] private theorem fibreIncl_apply (v : V) :
    fibreIncl V v = ((0 : PlaneCoord), v, 0) := by
  simp [fibreIncl, ContinuousLinearMap.prod_apply]

private theorem rawRot_planeDir_one : rawRot (planeDir 1) = -planeDir 0 := by
  ext i
  fin_cases i <;> simp [rawRot_coord0, rawRot_coord1, planeDir, EuclideanSpace.single_apply]

/-- Derivative of the affine graph map `q ↦ L (base (q - localCentre) + fibre (f q))`. -/
private theorem hasFDerivAt_graphMap {n : ℕ} (L : RawModel V ≃L[ℝ] BallModel n)
    {f : PlaneCoord → V} {D : PlaneCoord →L[ℝ] V} {x : PlaneCoord}
    (hf : HasFDerivAt f D x) :
    HasFDerivAt
      (fun y : PlaneCoord =>
        L (baseIncl V (y - localCentre) + fibreIncl V (f y)))
      (L.toContinuousLinearMap.comp (baseIncl V + (fibreIncl V).comp D)) x := by
  have hbase : HasFDerivAt (fun y : PlaneCoord => baseIncl V (y - localCentre))
      (baseIncl V) x := by
    have hsub : HasFDerivAt (fun y : PlaneCoord => y - localCentre)
        (ContinuousLinearMap.id ℝ PlaneCoord) x :=
      (ContinuousLinearMap.id ℝ PlaneCoord).hasFDerivAt.sub_const localCentre
    simpa using (baseIncl V).hasFDerivAt.comp x hsub
  have hfib : HasFDerivAt (fun y : PlaneCoord => fibreIncl V (f y))
      ((fibreIncl V).comp D) x :=
    (fibreIncl V).hasFDerivAt.comp x hf
  have hsum : HasFDerivAt
      (fun y : PlaneCoord => baseIncl V (y - localCentre) + fibreIncl V (f y))
      (baseIncl V + (fibreIncl V).comp D) x := hbase.add hfib
  have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp x hsum
  simpa [Function.comp] using hcomp

end Helpers

section Model
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- The conjugated ball complex structure is a unit-ball structure at each time. -/
theorem GraphDiscModel.isUnitBallStructure {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (M : GraphDiscModel K R) (t : ℝ) : IsUnitBallStructure (M.j t) := by
  refine ⟨?_, ?_⟩
  · have hslice : ContDiff ℝ ∞ (fun z : BallModel M.n => (t, z)) := by fun_prop
    have hmaps : Set.MapsTo (fun z : BallModel M.n => (t, z)) (Metric.ball 0 1)
        {q : ℝ × BallModel M.n | ‖q.2‖ < (3/2 : ℝ)} := by
      intro z hz
      simp only [Metric.mem_ball, dist_zero_right] at hz
      simp only [Set.mem_setOf_eq]
      linarith
    have hcomp := M.j_smooth.comp hslice.contDiffOn hmaps
    simpa [Function.comp] using hcomp
  · intro z hz v
    have hz' : ‖z‖ < (3/2 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      linarith
    exact M.j_square t z hz' v

/-- The graph chart sends `u q + emb v` to `L (q - localCentre, v, 0)`. -/
theorem GraphDiscModel.graph_eq {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (M : GraphDiscModel K R) (q : PlaneCoord) (v : V) :
    M.u q + M.emb v = M.L (q - localCentre, v, 0) := by
  rw [M.u_eq, M.emb_eq, ← map_add]
  congr 1
  ext <;> simp

/-- The graph of a function of amplitude `< η` is contained in the unit ball. -/
theorem GraphDiscModel.graph_norm_lt_one {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (M : GraphDiscModel K R) {q : PlaneCoord} (hq : q ∈ localSquare) {v : V}
    (hv : ‖v‖ < M.η) : ‖M.u q + M.emb v‖ < 1 := by
  rw [M.graph_eq]
  exact M.graphBound q hq v hv

/-- The projection recovers the fibre coordinate on a graph. -/
theorem GraphDiscModel.proj_graph {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (M : GraphDiscModel K R) (q : PlaneCoord) (v : V) :
    M.proj (M.u q + M.emb v) = v := by
  rw [M.graph_eq, M.proj_eq]
  simp

/-- On a graph point of the unit ball, the fibre coordinate lies in the `δ`-ball. -/
theorem GraphDiscModel.fibre_norm_lt_delta {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (M : GraphDiscModel K R) {q : PlaneCoord} (hq : q ∈ localSquare) {v : V}
    (hv : ‖v‖ < M.η) : ‖v‖ < M.δ := by
  have h1 : ‖M.u q + M.emb v‖ < 1 := M.graph_norm_lt_one hq hv
  have h2 := M.fibreBound (M.u q + M.emb v) (by linarith)
  rw [← M.proj_eq, M.proj_graph q v] at h2
  exact h2

end Model


section Construction
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- Pardon C.11.2: existence of the conjugated graph model.

The construction uses the actual witnesses of `graphCoordinates` (the fixed anisotropic
chart `L`) and of `rawGraphStructure` (the raw period-one complex structure `raw.j`).
No auxiliary geometric hypothesis is introduced. -/
theorem graphDiscModel (δ : ℝ) (hδ : 0 < δ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V)
    (hc : ContDiffOn ℝ ∞ K {p : ℝ × V | ‖p.2‖ < δ} ∧
    ContDiffOn ℝ ∞ R {p : ℝ × V | ‖p.2‖ < δ} ∧
    (∀ t z, ‖z‖ < δ → K (t+1,z) = K (t,z)) ∧
    (∀ t z, ‖z‖ < δ → R (t+1,z) = R (t,z)) ∧
    (∀ t z, ‖z‖ < δ → ∀ v, K (t,z) (K (t,z) v) = -v) ∧
    (∀ t, R (t,0) = 0)) : Nonempty (GraphDiscModel K R) := by
  classical
  obtain ⟨C⟩ := graphCoordinates (V := V) δ hδ
  obtain ⟨raw⟩ := rawGraphStructure (V := V) δ hδ K R hc
  let L : RawModel V ≃L[ℝ] BallModel C.n := C.L
  let j : ℝ → BallModel C.n → BallModel C.n →L[ℝ] BallModel C.n :=
    fun t z => L.toContinuousLinearMap.comp
      ((raw.j t (L.symm z)).comp L.symm.toContinuousLinearMap)
  let emb : V →L[ℝ] BallModel C.n := L.toContinuousLinearMap.comp (fibreIncl V)
  let proj : BallModel C.n →L[ℝ] V := rawFibreFst.comp L.symm.toContinuousLinearMap
  let u : PlaneCoord → BallModel C.n := fun q => L (baseIncl V (q - localCentre))
  have graph_eq : ∀ (x : PlaneCoord) (v : V),
      u x + emb v = L (x - localCentre, v, 0) := by
    intro x v
    simp only [u, emb, ContinuousLinearMap.comp_apply, baseIncl_apply, fibreIncl_apply]
    change L.toContinuousLinearMap (x - localCentre, (0 : V), 0) +
        L.toContinuousLinearMap ((0 : PlaneCoord), v, 0) =
      L.toContinuousLinearMap (x - localCentre, v, 0)
    rw [← map_add]
    have harg : (x - localCentre, (0 : V), (0 : V)) +
        ((0 : PlaneCoord), v, (0 : V)) = (x - localCentre, v, (0 : V)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    rw [harg]
  have emb_eq : ∀ v : V, emb v = L (0, v, 0) := by
    intro v
    simp [emb, fibreIncl_apply]
  have proj_eq : ∀ z : BallModel C.n, proj z = (L.symm z).2.1 := by
    intro z
    simp [proj, rawFibreFst]
  have leftInv : ∀ v : V, proj (emb v) = v := by
    intro v
    change rawFibreFst (L.symm (L (fibreIncl V v))) = v
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [fibreIncl_apply]
    rfl
  have u_eq : ∀ q : PlaneCoord, u q = L (q - localCentre, 0, 0) := by
    intro q
    simp [u, baseIncl_apply]
  have hu_contDiff : ContDiff ℝ ∞ u := by
    have h1 : ContDiff ℝ ∞ (fun q : PlaneCoord => q - localCentre) :=
      contDiff_id.sub contDiff_const
    have h2 : ContDiff ℝ ∞ (fun q : PlaneCoord => baseIncl V (q - localCentre)) :=
      (baseIncl V).contDiff.comp h1
    have h3 : ContDiff ℝ ∞ (fun q : PlaneCoord => L (baseIncl V (q - localCentre))) :=
      L.toContinuousLinearMap.contDiff.comp h2
    simpa [u] using h3
  have hu_smooth : ∀ x ∈ localSquare, ContDiffAt ℝ ∞ u x := fun x _ => hu_contDiff.contDiffAt
  have hj_periodic : ∀ (t : ℝ) (z : BallModel C.n), j (t + 1) z = j t z := by
    intro t z
    change L.toContinuousLinearMap.comp
        ((raw.j (t + 1) (L.symm z)).comp L.symm.toContinuousLinearMap) =
      L.toContinuousLinearMap.comp
        ((raw.j t (L.symm z)).comp L.symm.toContinuousLinearMap)
    rw [raw.periodic t (L.symm z)]
  have hj_smooth : ContDiffOn ℝ ∞ (fun q : ℝ × BallModel C.n => j q.1 q.2)
      {q : ℝ × BallModel C.n | ‖q.2‖ < (3/2 : ℝ)} := by
    let Φ : (ℝ × BallModel C.n) →L[ℝ] (ℝ × RawModel V) :=
      (ContinuousLinearMap.fst ℝ ℝ (BallModel C.n)).prod
        ((L.symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ ℝ (BallModel C.n)))
    have hΦmaps : Set.MapsTo Φ {q : ℝ × BallModel C.n | ‖q.2‖ < (3/2 : ℝ)}
        {q : ℝ × RawModel V | ‖q.2.2.1‖ < δ} := by
      intro q hq
      simp only [Set.mem_setOf_eq] at hq ⊢
      have := C.fibreBound q.2 hq
      simpa [Φ] using this
    have hraw_smooth : ContDiffOn ℝ ∞
        (fun q : ℝ × BallModel C.n => raw.j q.1 (L.symm q.2))
        {q : ℝ × BallModel C.n | ‖q.2‖ < (3/2 : ℝ)} := by
      have hcomp := raw.smooth.comp Φ.contDiff.contDiffOn hΦmaps
      simpa [Φ, Function.comp] using hcomp
    apply contDiffOn_clm_of_apply (V := BallModel C.n) (W := BallModel C.n)
    intro w
    have hrawapp : ContDiffOn ℝ ∞
        (fun q : ℝ × BallModel C.n => raw.j q.1 (L.symm q.2) (L.symm w))
        {q : ℝ × BallModel C.n | ‖q.2‖ < (3/2 : ℝ)} :=
      hraw_smooth.clm_apply (contDiffOn_const (c := L.symm w))
    have hLapp : ContDiffOn ℝ ∞
        (fun q : ℝ × BallModel C.n => L (raw.j q.1 (L.symm q.2) (L.symm w)))
        {q : ℝ × BallModel C.n | ‖q.2‖ < (3/2 : ℝ)} :=
      L.toContinuousLinearMap.contDiff.comp_contDiffOn hrawapp
    refine hLapp.congr ?_
    intro q hq
    rfl
  have hj_square : ∀ (t : ℝ) (z : BallModel C.n), ‖z‖ < (3/2 : ℝ) →
      ∀ v : BallModel C.n, j t z (j t z v) = -v := by
    intro t z hz v
    have hzδ : ‖(L.symm z).2.1‖ < δ := C.fibreBound z hz
    change L (raw.j t (L.symm z)
      (L.symm (L (raw.j t (L.symm z) (L.symm v))))) = -v
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [raw.square t (L.symm z) hzδ (L.symm v)]
    simp
  have hj_apply_raw : ∀ (t : ℝ) (p : RawModel V), ‖p.2.1‖ < δ →
      j t (L p) = L.toContinuousLinearMap.comp
        ((rawJAt K R (t + p.1 0) p.2.1).comp L.symm.toContinuousLinearMap) := by
    intro t p hp
    change L.toContinuousLinearMap.comp
        ((raw.j t (L.symm (L p))).comp L.symm.toContinuousLinearMap) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [raw.j_apply]
    simp [hp]
  have hgraph_disc : ∀ (t : ℝ) (f : PlaneCoord → V),
      (∀ x ∈ localSquare, ContDiffAt ℝ ∞ f x) →
      (∀ x ∈ localSquare, ‖f x‖ < C.η) →
      GraphPDE K R t f →
      IsLocalDisc (j t) (fun x => u x + emb (f x)) := by
    intro t f hf_smooth hf_norm hf_pde
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (hu_smooth x hx).add (emb.contDiff.comp_contDiffAt x (hf_smooth x hx))
    · intro x hx
      change u x + emb (f x) ∈ Metric.ball (0 : BallModel C.n) 1
      rw [Metric.mem_ball, dist_zero_right, graph_eq x (f x)]
      exact C.graphBound x hx (f x) (hf_norm x hx)
    · intro x hx
      have hxmem : x ∈ localSquare := interior_subset hx
      have hfx_smooth : ContDiffAt ℝ ∞ f x := hf_smooth x hxmem
      have hfd : DifferentiableAt ℝ f x := hfx_smooth.differentiableAt (by simp)
      have hfd_eq : ∀ (v : PlaneCoord),
          fderiv ℝ (fun y => u y + emb (f y)) x v
            = L (v, fderiv ℝ f x v, 0) := by
        intro v
        have hfun : (fun y : PlaneCoord => u y + emb (f y)) =
            fun y : PlaneCoord =>
              L (baseIncl V (y - localCentre) + fibreIncl V (f y)) := by
          funext y
          change L.toContinuousLinearMap (baseIncl V (y - localCentre)) +
              L.toContinuousLinearMap (fibreIncl V (f y)) =
            L.toContinuousLinearMap (baseIncl V (y - localCentre) + fibreIncl V (f y))
          rw [map_add]
        have hF := hasFDerivAt_graphMap L hfd.hasFDerivAt
        rw [hfun, hF.fderiv]
        simp only [baseIncl_apply, fibreIncl_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.comp_apply]
        have harg : (v, (0 : V), (0 : V)) +
            ((0 : PlaneCoord), (fderiv ℝ f x) v, (0 : V)) =
            (v, fderiv ℝ f x v, (0 : V)) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
        rw [harg]
        rfl
      rw [hfd_eq (planeDir 0), hfd_eq (planeDir 1)]
      have hgraph := graph_eq x (f x)
      have hnorm1 : ‖u x + emb (f x)‖ < 1 := by
        rw [hgraph]
        exact C.graphBound x hxmem (f x) (hf_norm x hxmem)
      have hsymm : L.symm (u x + emb (f x)) = (x - localCentre, f x, 0) := by
        rw [hgraph]
        simp
      have hfxδ : ‖f x‖ < δ := by
        have hfb := C.fibreBound (u x + emb (f x)) (by linarith)
        rw [hsymm] at hfb
        simpa using hfb
      set s : ℝ := t + (x 0 - 1/2) with hs
      have hjx : j t (u x + emb (f x))
            (L (planeDir 1, fderiv ℝ f x (planeDir 1), 0))
          = L (rawJAt K R s (f x)
              (planeDir 1, fderiv ℝ f x (planeDir 1), 0)) := by
        change L (raw.j t (L.symm (u x + emb (f x)))
          (L.symm (L (planeDir 1, fderiv ℝ f x (planeDir 1), 0)))) = _
        rw [hsymm, ContinuousLinearEquiv.symm_apply_apply]
        rw [raw.j_apply]
        have hcond : ‖(((x - localCentre, f x, 0)) : RawModel V).2.1‖ < δ := by
          simpa using hfxδ
        simp only [hcond, if_true]
        have hbase0 : (x - localCentre) 0 = x 0 - 1/2 := by
          simp [localCentre]
        rw [hbase0]
      have hrawval : rawJAt K R s (f x)
            (planeDir 1, fderiv ℝ f x (planeDir 1), 0)
          = (-planeDir 0,
              -(K (s, f x) (fderiv ℝ f x (planeDir 1) + R (s, f x))),
              0) := by
        rw [rawJAt_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact rawRot_planeDir_one
        · dsimp only
          have h0 : planeDir 1 0 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
          have h1 : planeDir 1 1 = 1 := by simp [planeDir, EuclideanSpace.single_apply]
          rw [h0, h1, zero_smul, one_smul, sub_zero, map_add]
          abel
        · dsimp only
          simp
      rw [hjx, hrawval]
      have hD0eq : fderiv ℝ f x (planeDir 0)
          = K (s, f x) (fderiv ℝ f x (planeDir 1) + R (s, f x)) := by
        have hpde : fderiv ℝ f x (planeDir 1) +
            K (s, f x) (fderiv ℝ f x (planeDir 0)) + R (s, f x) = 0 := hf_pde x hx
        have hKsq := hc.2.2.2.2.1 s (f x) hfxδ
        have hKpde : K (s, f x)
            (fderiv ℝ f x (planeDir 1) +
              K (s, f x) (fderiv ℝ f x (planeDir 0)) + R (s, f x)) = 0 := by
          rw [hpde, map_zero]
        have hexp : K (s, f x)
            (fderiv ℝ f x (planeDir 1) + K (s, f x) (fderiv ℝ f x (planeDir 0)) +
              R (s, f x))
            = K (s, f x) (fderiv ℝ f x (planeDir 1)) +
              (-(fderiv ℝ f x (planeDir 0))) + K (s, f x) (R (s, f x)) := by
          simp only [map_add, hKsq (fderiv ℝ f x (planeDir 0))]
        have h0 : K (s, f x) (fderiv ℝ f x (planeDir 1)) +
            (-(fderiv ℝ f x (planeDir 0))) + K (s, f x) (R (s, f x)) = 0 := by
          rwa [hexp] at hKpde
        have hsum : fderiv ℝ f x (planeDir 0)
            = K (s, f x) (fderiv ℝ f x (planeDir 1)) +
              K (s, f x) (R (s, f x)) := by
          calc fderiv ℝ f x (planeDir 0)
              = fderiv ℝ f x (planeDir 0) +
                  (K (s, f x) (fderiv ℝ f x (planeDir 1)) +
                    (-(fderiv ℝ f x (planeDir 0))) +
                    K (s, f x) (R (s, f x))) := by rw [h0, add_zero]
            _ = K (s, f x) (fderiv ℝ f x (planeDir 1)) +
                  K (s, f x) (R (s, f x)) := by abel
        rw [hsum, map_add]
      rw [hD0eq]
      rw [← map_add]
      have hz : (planeDir 0,
            K (s, f x) (fderiv ℝ f x (planeDir 1) + R (s, f x)), (0 : V)) +
          (-planeDir 0,
            -(K (s, f x) (fderiv ℝ f x (planeDir 1) + R (s, f x))), (0 : V)) = 0 := by
        rw [Prod.mk_add_mk]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change planeDir 0 + -planeDir 0 = (0 : PlaneCoord)
          simp
        · change K (s, f x) (fderiv ℝ f x (planeDir 1) + R (s, f x)) +
              -(K (s, f x) (fderiv ℝ f x (planeDir 1) + R (s, f x))) = (0 : V)
          abel
        · change (0 : V) + 0 = 0
          simp
      rw [hz, map_zero]
  have hzero_pde : ∀ t : ℝ, GraphPDE K R t (fun _ : PlaneCoord => (0 : V)) := by
    intro t x hx
    simp [hc.2.2.2.2.2]
  have href_disc : ∀ t : ℝ, IsLocalDisc (j t) u := by
    intro t
    have h0sm : ∀ x ∈ localSquare, ContDiffAt ℝ ∞ (fun _ : PlaneCoord => (0 : V)) x := by
      intro x hx
      exact contDiffAt_const
    have h0norm : ∀ x ∈ localSquare, ‖(fun _ : PlaneCoord => (0 : V)) x‖ < C.η := by
      intro x hx
      simpa using C.ηpos
    have hdisc := hgraph_disc t (fun _ : PlaneCoord => (0 : V)) h0sm h0norm (hzero_pde t)
    simpa using hdisc
  refine ⟨{
    δ := δ
    δpos := hδ
    η := C.η
    ηpos := C.ηpos
    n := C.n
    L := L
    fibreBound := by
      intro z hz
      exact C.fibreBound z hz
    graphBound := by
      intro q hq v hv
      exact C.graphBound q hq v hv
    j := j
    j_periodic := hj_periodic
    j_smooth := hj_smooth
    j_square := hj_square
    j_apply_raw := hj_apply_raw
    emb := emb
    emb_eq := emb_eq
    proj := proj
    proj_eq := proj_eq
    leftInv := leftInv
    u := u
    u_eq := u_eq
    u_smooth := hu_smooth
    ref_disc := href_disc
    graph_disc := hgraph_disc }⟩

end Construction

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
