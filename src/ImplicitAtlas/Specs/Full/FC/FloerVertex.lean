import ImplicitAtlas.Impl.Full.FC.FloerVertex.ExtendSeries
import ImplicitAtlas.Impl.Full.FC.SphereCoefficients.Algebra

/-! Pardon Definitions 10.2.1, 10.4.1, §8.7.4, (7.7.3).
A vertex is an actual regular Hamiltonian flow. Each connected component
has its own genuine capped-orbit torsors, ordinary Floer atlas and MF
resolution; its coefficients are extended by zero into the single
global spherical-group Novikov ring. No Floer homology calculation is
part of the lifting data. -/
noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.FC
open FA
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- Actual chart pullback of the WT tangent two-form, not arbitrary
chart coefficients. Only the chart target is geometrically used. -/
def omegaCharts (X : WT.ClosedTarget) : AT.LocalTwoForm (VFC.Rn X.dim) X.space :=
  fun p y =>
    let I := 𝓘(ℝ,VFC.Rn X.dim)
    let ψ := (extChartAt I p).symm
    let d := mfderivWithin I I ψ (extChartAt I p).target y
    { toFun := fun u => (X.omega (ψ y) (d u)).comp d.toLinearMap
      map_add' := by intro u w; ext z; simp
      map_smul' := by intro r u; ext z; simp }

structure Vertex (X : WT.ClosedTarget) where
  H : ℝ → X.space → ℝ
  periodic : AT.periodicHamiltonian (VFC.Rn X.dim) H
  flow : ℝ → X.space → X.space
  solves : AT.solvesHamilton (VFC.Rn X.dim) (omegaCharts X) H flow
  regular : HF.timeOneRegular (VFC.Rn X.dim) flow

/-- Actual null-homotopic time-one fixed points, identified with
the HF01 periodic loops through their starting points below. -/
abbrev orbits (X : WT.ClosedTarget) (v : Vertex X) :=
  ↥(HF.contractibleFixed (v.flow 1) (HF.periodLoop v.flow))

/-- The actual connected component data over this vertex. Ordinary
charts, coherent orientations and the saturated MF resolution use
one same ordinary parameter and flow-category diagram. -/
structure VertexComponent (X : WT.ClosedTarget) (v : Vertex X)
    (hs : SphereComparisonStatement X) where
  Y : Type
  [topY : TopologicalSpace Y]
  [chartY : ChartedSpace (VFC.Rn X.dim) Y]
  [connectedY : ConnectedSpace Y]
  M : GW.ClosedSymplectic (VFC.Rn X.dim) Y
  x : Y
  incl : C(Y,X.space)
  incl_smooth : ContMDiff 𝓘(ℝ,VFC.Rn X.dim) 𝓘(ℝ,VFC.Rn X.dim) ∞ incl
  range_connected : Set.range incl = connectedComponent (incl x)
  symp_actual : ∀ p (u w : TangentSpace 𝓘(ℝ,VFC.Rn X.dim) p),
    M.symp.omega p u w = X.toClosed.symp.omega (incl p)
      (mfderiv 𝓘(ℝ,VFC.Rn X.dim) 𝓘(ℝ,VFC.Rn X.dim) incl p u)
      (mfderiv 𝓘(ℝ,VFC.Rn X.dim) 𝓘(ℝ,VFC.Rn X.dim) incl p w)
  Bm : ℕ → Type
  Cm : ℕ → Type
  [topB : ∀ r, TopologicalSpace (Bm r)]
  [topC : ∀ r, TopologicalSpace (Cm r)]
  EBm : ℕ → Type
  [normB : ∀ r, NormedAddCommGroup (EBm r)]
  [realB : ∀ r, NormedSpace ℝ (EBm r)]
  HBm : ℕ → Type
  [topHB : ∀ r, TopologicalSpace (HBm r)]
  ECm : ℕ → Type
  [normC : ∀ r, NormedAddCommGroup (ECm r)]
  [realC : ∀ r, NormedSpace ℝ (ECm r)]
  HCm : ℕ → Type
  [topHC : ∀ r, TopologicalSpace (HCm r)]
  IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)
  ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)
  [chartB : ∀ r, ChartedSpace (HBm r) (Bm r)]
  [chartC : ∀ r, ChartedSpace (HCm r) (Cm r)]
  U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)
  universal : ∀ r hr, (U r hr).IsUniversal
  B : HF.Ordinary.Parameter M
  D : B.Diagram
  R : HF.Ordinary.Realization B D
  A : EquivariantCornerAtlas D
  orient : CornerAtlas.EquivariantCoherentOrientation D A
  charts : ∀ t s, HF.Ordinary.Charts U R A t s
  oriented : ∀ t s, HF.Ordinary.Oriented orient (charts t s)
  cover : HF.CoverStatement M
  flow_statement : HF.FlowStatement M
  sphereIso : HF.sphereGroup B.disk x ≃+ HF.sphereGroup B.disk (incl x)
  sphere_actual : ∀ a, (sphereIso a).val = AN.SingHom.homologyMap incl 2 a.val
  capIso : HF.capChangeGroup Y ≃+ HF.sphereGroup B.disk x
  c : HF.sphereGroup B.disk x →+ ℤ
  a : HF.sphereGroup B.disk x →+ ℝ
  c_actual : HF.ChernPeriod B.disk M c
  a_actual : HF.AreaPeriod B.disk M a
  c_global : ∀ b, c b = firstPair X (globalSphereLift X hs B.disk (incl x) (sphereIso b))
  a_global : ∀ b, a b = areaPair X (globalSphereLift X hs B.disk (incl x) (sphereIso b))
  periods_actual : D.gen.gr = (HF.hfCapGrading B.disk x c a capIso).gr ∧
    D.gen.a = (HF.hfCapGrading B.disk x c a capIso).a
  gen : ∀ z, B.P.gen z ≃ HF.P_H B.disk (B.H z) x
  gen_actual : ∀ z p,
    (gen z p).val.base.loop = (B.periodic z p).val.base.loop ∧
    HEq (gen z p).val.cap (B.periodic z p).val.cap ∧
    HF.conleyZehnder B.disk (B.F z) (gen z p) (B.P.grade z p) ∧
    HF.actionValue B.disk (gen z p) (B.P.action z p)
  recaps : ∀ g z p, HF.Recaps B.disk (capIso g.toAdd) (gen z p).val (gen z (D.gen.act z g p)).val
  triangle_recaps : ∀ z (b : HF.capChangeGroup Y) (p q : HF.P_H B.disk (B.H z) x),
    HF.Recaps B.disk (capIso b) p.val q.val ↔ HF.Recapped b
      (HF.toANOrbit B.disk B.triangle B.comparison p) (HF.toANOrbit B.disk B.triangle B.comparison q)
  mf : HF.HF08MFModel (HF.hfCapGrading B.disk x c a capIso) (HF.hfCapGraded B.disk x c a capIso) D A orient
  ρ : (EQ.mfResolutionSemiBase mf.F).cell 0
  J : MC.CompatibleJ M
  J_actual : ∀ z : AN.FloerSimplex 0, (B.σ (mfBase mf ρ)).almostComplex z = J.val.ac
  ham_actual : ∀ t : ℝ, ∀ p, (B.H (mfBase mf ρ)).value p (t : AN.FloerTime) = -v.H t (incl p)
  flow_actual : ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ p,
    incl ((B.F (mfBase mf ρ)).evolution t p) = v.flow t (incl p)

attribute [local instance] VertexComponent.topY VertexComponent.chartY VertexComponent.connectedY
  VertexComponent.topB VertexComponent.topC VertexComponent.normB VertexComponent.realB
  VertexComponent.topHB VertexComponent.normC VertexComponent.realC VertexComponent.topHC
  VertexComponent.chartB VertexComponent.chartC

namespace VertexComponent
variable {X : WT.ClosedTarget} {v : Vertex X} {hs : SphereComparisonStatement X}
  (L : VertexComponent X v hs)

abbrev vertex := mfBase L.mf L.ρ
abbrev periodicOrbits := HF.Periodic (L.B.H L.vertex) L.x
abbrev sphere := HF.sphereGroup L.B.disk L.x

/-- The genuine chosen cap section of the abelian cover. -/
def capSection (p : L.periodicOrbits) : HF.P_H L.B.disk (L.B.H L.vertex) L.x :=
  HF.hfLift L.B.disk L.x (L.B.H L.vertex) p

def capGenerator (p : L.periodicOrbits) : L.B.P.gen L.vertex :=
  (L.gen L.vertex).symm (L.capSection p)

def translateCap (q : L.periodicOrbits) (b : L.sphere) : L.B.P.gen L.vertex :=
  L.D.gen.act L.vertex (Multiplicative.ofAdd (L.capIso.symm b)) (L.capGenerator q)

def sphereInGlobal : L.sphere →+ periods X :=
  (globalSphereLift X hs L.B.disk (L.incl L.x)).comp L.sphereIso.toAddMonoidHom

theorem sphereInGlobal_injective : Function.Injective L.sphereInGlobal :=
  (globalSphereLift_injective X hs L.B.disk (L.incl L.x)).comp L.sphereIso.injective

theorem translateCap_injective (q : L.periodicOrbits) : Function.Injective (L.translateCap q) := by
  intro b b' h
  let g := Multiplicative.ofAdd (L.capIso.symm b)
  let g' := Multiplicative.ofAdd (L.capIso.symm b')
  have he : L.D.gen.act L.vertex (g'⁻¹ * g) (L.capGenerator q) = L.capGenerator q := by
    rw [L.D.gen.act_mul]
    change L.D.gen.act L.vertex g'⁻¹ (L.translateCap q b) = _
    rw [h]
    change L.D.gen.act L.vertex g'⁻¹ (L.D.gen.act L.vertex g' (L.capGenerator q)) = _
    rw [← L.D.gen.act_mul,inv_mul_cancel,L.D.gen.act_one]
  have he' := L.D.gen.free L.vertex _ _ he
  have hgg : g = g' := by
    have hh := congrArg (fun h => g' * h) he'
    simpa [mul_assoc] using hh
  exact L.capIso.symm.injective (congrArg Multiplicative.toAdd hgg)

theorem translateCap_grade (q : L.periodicOrbits) (b : L.sphere) :
    L.B.P.grade L.vertex (L.translateCap q b) =
      2 * firstPair X (L.sphereInGlobal b) + L.B.P.grade L.vertex (L.capGenerator q) := by
  unfold translateCap
  rw [L.D.gen.grade_act,L.periods_actual.1]
  change 2 * L.c (L.capIso (L.capIso.symm b)) + _ = _
  rw [L.capIso.apply_symm_apply,L.c_global]
  rfl

theorem translateCap_action (q : L.periodicOrbits) (b : L.sphere) :
    L.B.P.action L.vertex (L.translateCap q b) =
      areaPair X (L.sphereInGlobal b) + L.B.P.action L.vertex (L.capGenerator q) := by
  unfold translateCap
  rw [L.D.gen.action_act,L.periods_actual.2]
  change L.a (L.capIso (L.capIso.symm b)) + _ = _
  rw [L.capIso.apply_symm_apply,L.a_global]
  rfl

/-- Actual Novikov row: one coherent MF differential applied to
the actual capped basis generator, restricted to the q-orbit
recappings, then extended by zero to the global coefficient group.
Both finiteness conditions follow from the genuine MF carrier. -/
def componentEntry (p q : L.periodicOrbits) : coeff X :=
  ⟨extendReadout L.sphereInGlobal (L.translateCap q)
    (mfVertexRow L.mf L.ρ (L.capGenerator p)).val,
    extendReadout_finite L.sphereInGlobal (L.translateCap q) (L.translateCap_injective q)
      (fun b => 2 * firstPair X b) (areaPair X)
      (L.B.P.grade L.vertex) (L.B.P.action L.vertex)
      (L.B.P.grade L.vertex (L.capGenerator q)) (L.B.P.action L.vertex (L.capGenerator q))
      (L.translateCap_grade q) (L.translateCap_action q)
      (mfVertexRow L.mf L.ρ (L.capGenerator p))⟩

end VertexComponent

/-- Actual finite component decomposition and exhaustive orbit
comparison, with one genuine MF lift on each component. No
assumed homology calculation or nonempty-lift predicate. -/
structure liftData (X : WT.ClosedTarget) (v : Vertex X) where
  spherical : SphereComparisonStatement X
  I : Type
  [finiteI : Fintype I]
  component : ∀ i : I, VertexComponent X v spherical
  decomposition : X.space ≃ₜ Σ i : I, (component i).Y
  incl_actual : ∀ i p, (component i).incl p = decomposition.symm ⟨i,p⟩
  orbitEquiv : orbits X v ≃ Σ i : I, (component i).periodicOrbits
  orbit_actual : ∀ p z,
    (component (orbitEquiv p).1).incl ((orbitEquiv p).2.val.loop z) = HF.periodLoop v.flow p.val z
  start_actual : ∀ p,
    (component (orbitEquiv p).1).incl ((orbitEquiv p).2.val.loop (HF.turn 0)) = p.val

attribute [local instance] liftData.finiteI

def countEntry (X : WT.ClosedTarget) (v : Vertex X) (l : liftData X v) (p q : orbits X v) : coeff X :=
  let p' := l.orbitEquiv p
  let q' := l.orbitEquiv q
  if h : p'.1 = q'.1 then
    (l.component p'.1).componentEntry p'.2
      (cast (congrArg (fun i => (l.component i).periodicOrbits) h.symm) q'.2)
  else 0

abbrev chains (X : WT.ClosedTarget) (v : Vertex X) := orbits X v → coeff X

/-- The finite matrix acts on the actual finite orbit basis. -/
def differential (X : WT.ClosedTarget) (v : Vertex X) (l : liftData X v)
    [Fintype (orbits X v)] (c : chains X v) : chains X v :=
  fun q => ∑ p, c p * countEntry X v l p q

theorem differential_eval (X : WT.ClosedTarget) (v : Vertex X) (l : liftData X v)
    [Fintype (orbits X v)] (c : chains X v) (q : orbits X v) :
    differential X v l c q = ∑ p, c p * countEntry X v l p q := rfl

end ImplicitAtlas.Full.FC
end
