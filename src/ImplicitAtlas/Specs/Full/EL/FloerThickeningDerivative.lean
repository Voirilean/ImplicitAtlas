import ImplicitAtlas.Specs.Full.EL.FloerEnds
import ImplicitAtlas.Specs.Full.EL.FloerDerivative

/-!
Fixed-parameter linearizations, Pardon (C.5.4–8), (C.13.10–11).
The first-order datum always stores the *unthickened* differential expression.
In particular its coreZ includes the torsion and Hamiltonian corrections.
-/
noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι → ℝ)

namespace Thickening

/-- In holomorphic coordinates on a branch record both real columns.
The output frame of EL04 reads off the projected value on the first axis. -/
def project (J : Matrix ι ι ℝ) : (Fin 2 → V) →ₗ[ℝ] V where
  toFun U := (1/2 : ℝ) • (U 0 + J.mulVec (U 1))
  map_add' U W := by simp only [Pi.add_apply, Matrix.mulVec_add, smul_add]; abel
  map_smul' c U := by
    simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply, ← smul_add]
    exact smul_comm _ _ _

variable (L : LinearizedDatum ι)

/-- The chart of each selected intersection is fixed, with locally
independent slots even when two distinct thickening labels coincide. -/
def marks (i : Fin L.r) : PlaneCoord :=
  L.data.S.chart (L.crossing i).chart (L.crossing i).pt

/-- Real tensors before projection. At fixed α, w, y, ℓ only the mark
slots, target coordinate and coefficient can vary in the linearization.
Use the total λ (sum over β) and the finite-dimensional total E of EL04. -/
structure ChartData where
  T : FloerTarget
  n : ℕ
  σ : FloerHamiltonianSimplex T.σ n
  u : L.data.Surf → T.M
  base : L.data.A → T.M
  basis : T.E ≃L[ℝ] V
  time : L.data.A → PlaneCoord → ℝ
  ell : L.data.Surf → FloerSimplex n
  mode : FloerHamiltonianConvention
  Γ : L.data.A → FloerSimplex n → V → V →L[ℝ] V →L[ℝ] V
  neck : Set L.data.Surf
  e₀ : L.E
  tensor : L.data.A → (Fin L.r → PlaneCoord) → PlaneCoord → V → L.E →L[ℝ] (Fin 2 → V)
  normal : Fin L.r → (V × ℝ × (Fin n → ℝ)) → PlaneCoord
  Z : L.data.A → PlaneCoord → Matrix ι ι ℝ
  /-- The value of `u` at the node which a bubble end stands for (the centre of its disc). -/
  endValue : L.data.E → T.M
  /-- The coordinates of the tangent space at `endValue e` given by the limit (disc) frame of the
  bubble end `e`. -/
  endCoords : ∀ e : L.data.E, TangentSpace T.I (endValue e) ≃L[ℝ] V

namespace ChartData
variable {L} (g : ChartData L)

abbrev chart (a : L.data.A) := extChartAt g.T.I (g.base a)
def point (a : L.data.A) (m : V) := (g.chart a).symm (g.basis.symm m)
def val (a : L.data.A) (y : PlaneCoord) :=
  g.basis (g.chart a (g.u ((L.data.S.chart a).symm y)))
def parameter (a : L.data.A) (y : PlaneCoord) :=
  g.ell ((L.data.S.chart a).symm y)
def coords (a : L.data.A) (x : g.T.M) :=
  g.basis.toContinuousLinearMap.comp (mfderiv g.T.I 𝓘(ℝ, g.T.E) (g.chart a) x)
def frame (a : L.data.A) (m : V) :=
  (mfderiv 𝓘(ℝ, g.T.E) g.T.I (g.chart a).symm (g.basis.symm m)).comp
    g.basis.symm.toContinuousLinearMap

def J (a : L.data.A) (y : PlaneCoord) (m : V) :=
  (g.coords a (g.point a m)).comp
    (((g.σ.almostComplex (g.parameter a y)).endo (g.point a m)).comp (g.frame a m))

def field (a : L.data.A) (y : PlaneCoord) (m : V) :=
  g.coords a (g.point a m) (hamiltonianField g.T.σ
    (fun x => g.σ.hamiltonian (g.parameter a y) x (g.time a y : FloerTime)) (g.point a m))

/-- The defining equations of the transverse slice are evaluated on
(u,t,ℓ). Thus the derivative in the moving slot includes dt and dℓ,
whereas the variation of u below has neither component. -/
def graph (a : L.data.A) (y : PlaneCoord) :=
  (g.val a y, g.time a y, (g.parameter a y).val)

def Crosses (i : Fin L.r) : Prop :=
  let a := (L.crossing i).chart
  let z := marks L i
  let N := g.normal i
  let A := fderiv ℝ (N ∘ g.graph a) z
  ContDiffAt ℝ ∞ N (g.graph a z) ∧ N (g.graph a z) = 0 ∧
    Function.Bijective A ∧ ∀ v : V, A (L.proj i v) = fderiv ℝ N (g.graph a z) (v,0,0)

theorem displacement (i : Fin L.r) (hi : g.Crosses i) (v : V) (h : PlaneCoord) :
    fderiv ℝ (g.normal i ∘ g.graph (L.crossing i).chart) (marks L i) h +
      fderiv ℝ (g.normal i) (g.graph (L.crossing i).chart (marks L i)) (v,0,0) = 0 ↔
      h = -(L.proj i v) := by
  rw [← hi.2.2.2 v, add_eq_zero_iff_eq_neg, ← map_neg]
  exact hi.2.2.1.1.eq_iff

/-- (C.5.4–5). In coordinate directions Γ(du,ξ)+T(ξ,du)=Γ(ξ,du).
The rotation is encoded by project. Time is in turns. -/
def principal (a : L.data.A) (y : PlaneCoord) (v : V) (dv : Fin 2 → V) (j : Fin 2) :=
  let m := g.val a y
  let B := g.Γ a (g.parameter a y) m
  let du := fderiv ℝ (g.val a) y (planeDir j)
  dv j + B du v + (B v du - B du v) +
    g.mode.coeff • (fderiv ℝ (g.time a) y (planeDir j) •
      (fderiv ℝ (g.field a y) m v + B v (g.field a y m)))

/-- (C.5.6) prior to inserting the signed displacement. -/
def moving (a : L.data.A) (y : PlaneCoord) (i : Fin L.r) (h : PlaneCoord) :=
  fderiv ℝ (fun xs => g.tensor a xs y (g.val a y) g.e₀) (marks L)
    (Pi.single i h)

/-- (C.5.7). Spatial differentiation only, with its output connection. -/
def spatial (a : L.data.A) (y : PlaneCoord) (v : V) (j : Fin 2) :=
  let m := g.val a y
  let f := fun z => g.tensor a (marks L) y z g.e₀ j
  fderiv ℝ f m v + g.Γ a (g.parameter a y) m v (f m)

/-- (C.5.8). No derivative in the simplex or gluing parameter. -/
def coefficient (a : L.data.A) (y : PlaneCoord) (b : L.E) :=
  g.tensor a (marks L) y (g.val a y) b

def total (a : L.data.A) (y : PlaneCoord) (v : V) (dv : Fin 2 → V)
    (w : Fin L.r → V) (b : L.E) :=
  project (L.fibre.J a y) (g.principal a y v dv +
    (∑ i, g.moving a y i (-(L.proj i (w i)))) + g.spatial a y v + g.coefficient a y b)

/-- Coordinate tests. The support cutoff is imposed on the underlying
tensor in a neighbourhood of the varying slots. The resulting multiplier
is smooth, respects the two cocycles and vanishes on every collar. -/
structure Legal : Prop where
  inside : ∀ a, ∀ y ∈ (L.data.S.chart a).target,
    g.u ((L.data.S.chart a).symm y) ∈ (g.chart a).source
  smoothGraph : ∀ a, ContDiffOn ℝ ∞ (g.graph a) (L.data.S.chart a).target
  sameTime : ∀ a b, ∀ y ∈ L.data.S.overlap a b,
    (g.time a y : FloerTime) = (g.time b (L.data.S.change a b y) : FloerTime)
  sameBundle : ∀ a b, ∀ y ∈ L.data.S.overlap a b, ∀ v,
    let x := g.u ((L.data.S.chart a).symm y)
    g.coords b x v = (L.data.src.trans a b ((L.data.S.chart a).symm y)).mulVec (g.coords a x v)
  smoothConnection : ∀ a, ∀ y ∈ (L.data.S.chart a).target,
    ContDiffAt ℝ ∞ (fun t : PlaneCoord × V => g.Γ a (g.parameter a t.1) t.2) (y, g.val a y)
  changeConnection : ∀ a b, ∀ y ∈ L.data.S.overlap a b, ∀ v w,
    let f := fun m => g.basis (g.chart b (g.point a m))
    let m := g.val a y
    let A := fderiv ℝ f m
    let p := g.parameter a y
    A (g.Γ a p m v w) = fderiv ℝ (fderiv ℝ f) m v w + g.Γ b p (f m) (A v) (A w)
  mainCollar : ∀ e, (L.data.endData e).spectral.isMain →
    ∃ i : Fin (g.n+1), ∀ y ∈ (L.data.endData e).collar,
      let a := (L.data.endData e).chartIdx
      let z := (L.data.endData e).change y
      g.σ.hamiltonian (g.parameter a z) = g.σ.hamiltonian (FloerSimplex.vertex i) ∧
      g.σ.almostComplex (g.parameter a z) = g.σ.almostComplex (FloerSimplex.vertex i)
  smoothTensor : ∀ a, ∀ y ∈ (L.data.S.chart a).target,
    ContDiffAt ℝ ∞ (fun t => g.tensor a t.1 t.2.1 t.2.2)
      (marks L, y, g.val a y)
  neckOpen : ∀ a, IsOpen {y | y ∈ (L.data.S.chart a).target ∧
    (L.data.S.chart a).symm y ∈ g.neck}
  offNeck : ∀ a, ∀ y ∈ (L.data.S.chart a).target, (L.data.S.chart a).symm y ∈ g.neck →
    ∀ᶠ xs in 𝓝 (marks L), ∀ m, g.basis.symm m ∈ (g.chart a).target → g.tensor a xs y m = 0
  collar : ∀ e, ∀ y ∈ (L.data.endData e).collar,
    let a := (L.data.endData e).chartIdx
    let z := (L.data.endData e).change y
    (L.data.S.chart a).symm z ∈ g.neck
  transverse : ∀ i, g.Crosses i
  complex : ∀ a, ∀ y ∈ (L.data.S.chart a).target, ∀ v,
    g.J a y (g.val a y) v = (L.fibre.J a y).mulVec v
  complexConnection : ∀ a, ∀ y ∈ (L.data.S.chart a).target, ∀ v w,
    let m := g.val a y
    fderiv ℝ (g.J a y) m v w + g.Γ a (g.parameter a y) m v (g.J a y m w) =
      g.J a y m (g.Γ a (g.parameter a y) m v w)
  principal_eq : ∀ a, ∀ y ∈ (L.data.S.chart a).target, ∀ v dv,
    project (L.fibre.J a y) (g.principal a y v dv) = (L.data.op a).onJet y v dv
  moving_eq : ∀ a, ∀ y ∈ (L.data.S.chart a).target, ∀ i h,
    project (L.fibre.J a y) (g.moving a y i h) = L.dLam i h a y
  spatial_eq : ∀ a, ∀ y ∈ (L.data.S.chart a).target, ∀ v,
    project (L.fibre.J a y) (g.spatial a y v) = (g.Z a y).mulVec v
  coefficient_eq : ∀ a, ∀ y ∈ (L.data.S.chart a).target, ∀ b,
    project (L.fibre.J a y) (g.coefficient a y b) = L.lam b a y
  smoothZ : ∀ a i j, IsChartClassicallySmooth (L.data.S.chart a).target (fun y => g.Z a y i j)
  naturalZ : ∀ a b, ∀ y ∈ L.data.S.overlap a b,
    g.Z b (L.data.S.change a b y) * L.data.src.trans a b ((L.data.S.chart a).symm y) =
      L.data.tgt.trans a b ((L.data.S.chart a).symm y) * g.Z a y
  collarZ : ∀ e, ∀ y ∈ (L.data.endData e).collar,
    g.Z (L.data.endData e).chartIdx ((L.data.endData e).change y) = 0

theorem split_total (h : g.Legal) (a : L.data.A) {y : PlaneCoord}
    (hy : y ∈ (L.data.S.chart a).target) (v : V) (dv : Fin 2 → V)
    (w : Fin L.r → V) (b : L.E) :
    g.total a y v dv w b =
      (L.data.op a).onJet y v dv + (g.Z a y).mulVec v + L.finiteTerms w b a y := by
  simp only [total, map_add, map_sum, h.principal_eq a y hy, h.spatial_eq a y hy,
    h.moving_eq a y hy, h.coefficient_eq a y hy, LinearizedDatum.finiteTerms,
    Pi.add_apply, Finset.sum_apply]
  abel

/-- The value of `u` at a branch of a node: at a core point, resp. the node value of a bubble
end. -/
def branchValue : RowNodeBranch L.data → g.T.M
  | .core pt _ _ _ => g.u pt
  | .bubbleEnd e _ => g.endValue e

/-- The frame of the common tangent fibre used at a branch: the chart coordinates at a core point,
resp. the limit frame of a bubble end. -/
def branchCoords : RowNodeBranch L.data → (g.T.E →L[ℝ] V)
  | .core pt chart _ _ => g.coords chart (g.u pt)
  | .bubbleEnd e _ => (g.endCoords e).toContinuousLinearMap

/-- The neck condition at a branch.  A bubble end lies beyond its collar, which is in the neck
(`Legal.collar`). -/
def branchInNeck : RowNodeBranch L.data → Prop
  | .core pt _ _ _ => pt ∈ g.neck
  | .bubbleEnd _ _ => True

/-- At nodes identify the actual tangent fibres before imposing matching.
Selected transverse marks belong to the smooth locus. -/
def Nodal {b : ℕ} (n : Fin b → RowNode L.data) : Prop :=
  ∀ j, let N := n j
       g.branchValue N.plus = g.branchValue N.minus ∧ g.branchInNeck N.plus ∧
       g.branchInNeck N.minus ∧
       (∀ v, N.glue.mulVec (g.branchCoords N.plus v) = g.branchCoords N.minus v) ∧
       ∀ i, N.plus.site ≠ Sum.inl (L.crossing i).pt ∧ N.minus.site ≠ Sum.inl (L.crossing i).pt

end ChartData
end Thickening

variable {L : LinearizedDatum ι} {k b : ℕ} {δb δm : ℝ}
  {g : Thickening.ChartData L} {n : Fin b → RowNode L.data}

/-- A simultaneous realization, specified by the EL04 representative
relations. The spatial multiplier acts by the prescribed matrix only on
the core. Neither compactness nor Fredholmness enters the structure. -/
structure ThickeningModel (g : Thickening.ChartData L) (k : ℕ) (δb δm : ℝ)
    (n : Fin b → RowNode L.data) where
  R : ComparisonRealization L.data k δb δm
  ev : RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n
  fin : FiniteTermMap L R.relTW (fun η => η) ev.marks.evCross
  spatial : R.XsW →L[ℝ] R.XtW
  spec : ∀ w s η, R.relSW w s → R.relTW (spatial w) η →
    (∀ a, ∀ᵐ y ∂(volume.restrict (L.data.puncturedTarget a)),
      η.1 a y = (g.Z a y).mulVec (s.1 a y)) ∧
      ∀ e, ∀ᵐ y ∂(volume.restrict (L.data.endData e).region.strip), η.2 e y = 0

namespace ThickeningModel
variable (M : ThickeningModel g k δb δm n)

/-- Only the source is constrained. For a smooth cylinder use b=nD=nH=0. -/
abbrev W := ↥(RowEvaluations.subspace L M.ev)

/-- With no matching or tangency constraints the vector component
is unrestricted, as on the smooth domain of (C.13.10–11). -/
theorem smooth_source (hb : b = 0) (hd : L.nD = 0) (hh : L.nH = 0) :
    (RowEvaluations.subspace L M.ev) = ⊤ := by
  apply top_unique
  intro w _
  constructor
  · intro j
    exact Fin.elim0 (Fin.cast hb j)
  · rintro (j | j)
    · exact Fin.elim0 (Fin.cast hd j)
    · exact Fin.elim0 (Fin.cast hh j)

def vec : L.E × M.W →L[ℝ] M.R.XsW :=
  (RowEvaluations.subspace L M.ev).subtypeL.comp (ContinuousLinearMap.snd ℝ L.E M.W)

def hol : L.E × M.W →L[ℝ] M.R.XtW := M.R.opW.comp M.vec

def finite : L.E × M.W →L[ℝ] M.R.XtW :=
  M.fin.toFun.comp (M.vec.prod (ContinuousLinearMap.fst ℝ L.E M.W))

def change : L.E × M.W →L[ℝ] M.R.XtW := M.spatial.comp M.vec + M.finite

def path (t : ℝ) : L.E × M.W →L[ℝ] M.R.XtW := M.hol + t • M.change

theorem path_continuous : Continuous M.path :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem path_zero : M.path 0 = M.hol := by simp [path]

theorem path_one (c : L.E) (w : M.W) :
    M.path 1 (c,w) = M.R.opW w.val + (M.spatial w.val + M.fin.toFun (w.val,c)) := by
  rw [path, one_smul]
  rfl

theorem hol_E (c : L.E) : M.hol (c,0) = 0 :=
  M.R.opW.map_zero

end ThickeningModel

/-- The parameter ℓ, the connections, all charts, the weighted spaces,
and even the finite source summand are shared by the two operators. -/
def IsThickenedFloerPair (M : ThickeningModel g k δb δm n)
    (D Dhol : L.E × M.W →L[ℝ] M.R.XtW) : Prop :=
  g.Legal ∧ g.Nodal n ∧ D = M.path 1 ∧ Dhol = M.hol

theorem IsThickenedFloerPair.difference {M : ThickeningModel g k δb δm n}
    {D Dhol : L.E × M.W →L[ℝ] M.R.XtW} (h : IsThickenedFloerPair M D Dhol) :
    D - Dhol = M.change := by
  rw [h.2.2.1, h.2.2.2, ThickeningModel.path, one_smul, add_sub_cancel_left]

/-- On a smooth trajectory presentation, the EL04 dictionary tests the
unthickened output against the very same weak graph as FloerDerivative.
No identification of abstract model spaces is required. -/
theorem IsThickenedFloerPair.weakGraph
    {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ms : FloerSourceModel x W} {mt : FloerTargetModel x Y} {A : W →L[ℝ] Y}
    (hd : RealizesFloerDerivativeOn ms mt A) (bridge : FloerDerivativeWeakBridge)
    {C : FloerConnectionData x.raw} {d : FloerEL04Dictionary x.raw L.data}
    (ha : L.data.Admissible x.raw.k δb x.raw.δ) (hc : d.MatchesDerivative C)
    {M : ThickeningModel g x.raw.k δb x.raw.δ n}
    {D Dhol : L.E × M.W →L[ℝ] M.R.XtW} (h : IsThickenedFloerPair M D Dhol)
    {z : L.E × M.W} {w : W} {ξ : FloerAlong x.raw} {η : FloerForms x.raw}
    {s : SrcTuple L.data} {t : TgtTuple L.data}
    (hx : ms.rel w ξ) (hy : η ∈ mt.choice.targetCarrier)
    (hs : M.R.relSW (M.vec z) s) (ht : M.R.relTW (Dhol z) t)
    (hxs : d.SrcCorr δb x.raw.δ ξ s) (hyt : d.TgtCorr η t) :
    mt.rel (A w) η := by
  apply (hd.weakImage_iff bridge ha hc hx hy (M.R.classSW.rep_mem _ _ hs)
    (M.R.classTW.rep_mem _ _ ht) hxs hyt).mp
  rw [h.2.2.2] at ht
  exact M.R.realizesW _ _ _ hs ht

/-- Outstanding obligations for every legal presentation. The compact
perturbation is a *particular* multiplier plus the two finite terms. -/
def FloerThickeningAnalysis : Prop :=
  FloerDerivativeWeakBridge ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι)
    (g : Thickening.ChartData L) (k : ℕ) (δb δm : ℝ) (b : ℕ)
    (n : Fin b → RowNode L.data),
    L.data.Admissible k δb δm → g.Legal → g.Nodal n →
      (∃ (M : ThickeningModel g k δb δm n) (D Dhol : L.E × M.W →L[ℝ] M.R.XtW),
        IsThickenedFloerPair M D Dhol) ∧
      ∀ (M : ThickeningModel g k δb δm n) (D Dhol : L.E × M.W →L[ℝ] M.R.XtW),
        IsThickenedFloerPair M D Dhol →
          FiniteDimensional ℝ ↥(LinearMap.range M.finite.toLinearMap) ∧
          IsCompactOperator M.spatial ∧ IsCompactOperator (D - Dhol) ∧
          fredholmCondition Dhol ∧ fredholmCondition D ∧
          operatorIndex D = operatorIndex Dhol ∧
          operatorIndex Dhol = operatorIndex (M.R.opW.comp (RowEvaluations.subspace L M.ev).subtypeL) +
            (Module.finrank ℝ L.E : ℤ) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            fredholmCondition (M.path t) ∧ operatorIndex (M.path t) = operatorIndex Dhol

end ImplicitAtlas.Full.EL
end
