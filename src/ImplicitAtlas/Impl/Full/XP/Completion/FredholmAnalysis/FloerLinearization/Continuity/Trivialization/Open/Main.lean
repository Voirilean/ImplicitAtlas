import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open.Closeness
import ImplicitAtlas.Specs.Full.EL.FloerTrivializationPieces
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JSmooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart
import ImplicitAtlas.Impl.Full.EL.FloerCompactify

/-!
Pardon, arXiv:1309.2370, C.13.2: the parameters that can be trivialized from a reference datum
form an open set of the operator topology. Stage by stage, the three conditions are stable under
uniform closeness of the maps (compactified at the two ends, where the transport is the identity
on the diagonal and compatibility gives invertibility) and closeness of the almost complex
structures in charts.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open

open Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube (pt pt_zero pt_one cont0 cont1)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (corrected_complex_joint_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening
open scoped ContDiff Topology Manifold

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R0 : ℕ}

theorem diag_tube {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] {K : Set (Y × M)} (hK : IsCompact K) {U : Set (Y × M)} (hU : IsOpen U)
    (h : K ⊆ U) :
    ∃ W : Set (M × M), IsOpen W ∧ (∀ m, (m, m) ∈ W) ∧
      ∀ y m m', (y, m) ∈ K → (m, m') ∈ W → (y, m') ∈ U := by
  set F : Set ((Y × M) × M) := (K ×ˢ univ) ∩ (fun w => (w.1.1, w.2)) ⁻¹' Uᶜ with hF
  have hFc : IsCompact F := (hK.prod isCompact_univ).inter_right
    (hU.isClosed_compl.preimage ((continuous_fst.comp continuous_fst).prod_mk continuous_snd))
  have hG : IsClosed ((fun w : (Y × M) × M => (w.1.2, w.2)) '' F) :=
    (hFc.image ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)).isClosed
  refine ⟨_, hG.isOpen_compl, fun m hm => ?_, fun y m m' hy hm => ?_⟩
  · obtain ⟨⟨⟨y, m1⟩, m2⟩, ⟨⟨hk, _⟩, hu⟩, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    rw [h1] at hk
    rw [mem_preimage] at hu
    simp only [h2] at hu
    exact hu (h hk)
  · by_contra hn
    exact hm ⟨((y, m), m'), ⟨⟨hy, mem_univ _⟩, hn⟩, rfl⟩

theorem isUnit_of_inj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →L[ℝ] E) (hf : Function.Injective f) : IsUnit f := by
  set e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (f : E →ₗ[ℝ] E) hf).toContinuousLinearEquiv
  have h : f = (e : E →L[ℝ] E) := by
    ext v
    rfl
  rw [h]
  exact e.toUnit.isUnit

theorem isUnit_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E ≃L[ℝ] E) (f : E →L[ℝ] E) :
    IsUnit ((A : E →L[ℝ] E).comp (f.comp (B : E →L[ℝ] E))) ↔ IsUnit f := by
  have h : (A : E →L[ℝ] E).comp (f.comp (B : E →L[ℝ] E)) =
      (A.toUnit : E →L[ℝ] E) * (f * (B.toUnit : E →L[ℝ] E)) := rfl
  rw [h, Units.isUnit_units_mul, Units.isUnit_mul_units]

theorem isUnit_diag [FiniteDimensional ℝ T.E] (P : FloerRealTransport T)
    {J0 J1 : AlmostComplexStructure T.I T.M} (h0 : T.σ.IsCompatibleWith J0)
    (h1 : T.σ.IsCompatibleWith J1) (m : T.M) : IsUnit (P.complexMap J0 J1 m m) := by
  set A : T.E →L[ℝ] T.E := J0.endo m with hA
  set B : T.E →L[ℝ] T.E := J1.endo m with hB
  have e : P.complexMap J0 J1 m m = (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ T.E - B.comp A) := by
    unfold FloerRealTransport.complexMap
    rw [P.map_diag]
    ext v
    rfl
  rw [e]
  refine isUnit_of_inj _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have h2 : v - B (A v) = 0 := by
    have h3 : (1 / 2 : ℝ) • (v - B (A v)) = 0 := hv
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  have h4 : B (A v) = v := (sub_eq_zero.1 h2).symm
  have h5 : B (B (A v)) = -(A v) := J1.sq m (A v)
  rw [h4] at h5
  have h6 : A v + B v = 0 := by rw [h5, add_neg_cancel]
  by_contra hv0
  have p0 : 0 < T.σ.omega m v (A v) := h0.1 m v hv0
  have p1 : 0 < T.σ.omega m v (B v) := h1.1 m v hv0
  have h7 : T.σ.omega m v (A v + B v) = 0 := by
    rw [h6]
    exact map_zero (T.σ.omega m v)
  have h8 : T.σ.omega m v (A v + B v) = T.σ.omega m v (A v) + T.σ.omega m v (B v) :=
    map_add (T.σ.omega m v) (A v) (B v)
  linarith

/-- The almost complex structure of a path in the chart at `b`. -/
def cJ (Q : FloerCylinderPath T p q) (b : T.M) (s : ℝ) (w : T.E) : T.E →L[ℝ] T.E :=
  (show T.E →L[ℝ] T.E from T.toCoords b ((extChartAt T.I b).symm w)).comp
    ((show T.E →L[ℝ] T.E from (Q.J s).endo ((extChartAt T.I b).symm w)).comp
      (show T.E →L[ℝ] T.E from mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm w))

theorem cJ_point (Q : FloerCylinderPath T p q) (b : T.M) (s : ℝ) {m : T.M}
    (hm : m ∈ (extChartAt T.I b).source) :
    cJ Q b s (extChartAt T.I b m) =
      (show T.E →L[ℝ] T.E from T.toCoords b m).comp
        ((show T.E →L[ℝ] T.E from (Q.J s).endo m).comp
          (show T.E →L[ℝ] T.E from T.fromCoords b m)) := by
  have key : ∀ x : T.M, x = m →
      (show T.E →L[ℝ] T.E from T.toCoords b x).comp
        ((show T.E →L[ℝ] T.E from (Q.J s).endo x).comp
          (show T.E →L[ℝ] T.E from T.fromCoords b m)) =
      (show T.E →L[ℝ] T.E from T.toCoords b m).comp
        ((show T.E →L[ℝ] T.E from (Q.J s).endo m).comp
          (show T.E →L[ℝ] T.E from T.fromCoords b m)) := by
    intro x hx
    subst hx
    rfl
  exact key _ ((extChartAt T.I b).left_inv hm)

/-- The transport in charts. -/
def cP (P : FloerRealTransport T) (b1 b2 : T.M) (w : T.E × T.E) : T.E →L[ℝ] T.E :=
  (show T.E →L[ℝ] T.E from T.toCoords b2 ((extChartAt T.I b2).symm w.2)).comp
    ((P.map ((extChartAt T.I b1).symm w.1) ((extChartAt T.I b2).symm w.2)).comp
      (show T.E →L[ℝ] T.E from T.fromCoords b1 ((extChartAt T.I b1).symm w.1)))

theorem cP_point (P : FloerRealTransport T) (b1 b2 : T.M) {m0 m : T.M}
    (h0 : m0 ∈ (extChartAt T.I b1).source) (h : m ∈ (extChartAt T.I b2).source) :
    cP P b1 b2 (extChartAt T.I b1 m0, extChartAt T.I b2 m) =
      (show T.E →L[ℝ] T.E from T.toCoords b2 m).comp
        ((P.map m0 m).comp (show T.E →L[ℝ] T.E from T.fromCoords b1 m0)) := by
  have key : ∀ x y : T.M, x = m0 → y = m →
      (show T.E →L[ℝ] T.E from T.toCoords b2 y).comp
        ((P.map x y).comp (show T.E →L[ℝ] T.E from T.fromCoords b1 x)) =
      (show T.E →L[ℝ] T.E from T.toCoords b2 m).comp
        ((P.map m0 m).comp (show T.E →L[ℝ] T.E from T.fromCoords b1 m0)) := by
    intro x y hx hy
    subst hx hy
    rfl
  exact key _ _ ((extChartAt T.I b1).left_inv h0) ((extChartAt T.I b2).left_inv h)

/-- The coordinate differential as an isomorphism. -/
def chartIso (X : FloerCylinderInput) (b x : X.target.M)
    (hx : x ∈ (extChartAt X.target.I b).source) : X.target.E ≃L[ℝ] X.target.E :=
  ContinuousLinearEquiv.equivOfInverse
    (show X.target.E →L[ℝ] X.target.E from X.target.toCoords b x)
    (show X.target.E →L[ℝ] X.target.E from X.target.fromCoords b x)
    (fun w => Bridge.fromCoords_toCoords X b x hx w)
    (fun w => Bridge.toCoords_fromCoords X b x hx w)

/-- Both conditions of the transport, read in charts. -/
theorem chart_iff (X : FloerCylinderInput) (P : FloerRealTransport X.target)
    {p q : FloerEnd X.target} (Q0 Q1 : FloerCylinderPath X.target p q) (b1 b2 : X.target.M)
    (s : ℝ) {m0 m : X.target.M} (h0 : m0 ∈ (extChartAt X.target.I b1).source)
    (h : m ∈ (extChartAt X.target.I b2).source) :
    (IsUnit (cP P b1 b2 (extChartAt X.target.I b1 m0, extChartAt X.target.I b2 m)) ↔
      IsUnit (P.map m0 m)) ∧
    (IsUnit ((1 / 2 : ℝ) • (cP P b1 b2 (extChartAt X.target.I b1 m0, extChartAt X.target.I b2 m) -
        (cJ Q1 b2 s (extChartAt X.target.I b2 m)).comp
          ((cP P b1 b2 (extChartAt X.target.I b1 m0, extChartAt X.target.I b2 m)).comp
            (cJ Q0 b1 s (extChartAt X.target.I b1 m0))))) ↔
      IsUnit (P.complexMap (Q0.J s) (Q1.J s) m0 m)) := by
  set A := chartIso X b2 m h with hA
  set B := chartIso X b1 m0 h0 with hB
  have hP : cP P b1 b2 (extChartAt X.target.I b1 m0, extChartAt X.target.I b2 m) =
      (A : X.target.E →L[ℝ] X.target.E).comp ((P.map m0 m).comp
        (B.symm : X.target.E →L[ℝ] X.target.E)) := cP_point P b1 b2 h0 h
  have h1 : cJ Q1 b2 s (extChartAt X.target.I b2 m) =
      (A : X.target.E →L[ℝ] X.target.E).comp
        ((show X.target.E →L[ℝ] X.target.E from (Q1.J s).endo m).comp
          (A.symm : X.target.E →L[ℝ] X.target.E)) := cJ_point Q1 b2 s h
  have h2 : cJ Q0 b1 s (extChartAt X.target.I b1 m0) =
      (B : X.target.E →L[ℝ] X.target.E).comp
        ((show X.target.E →L[ℝ] X.target.E from (Q0.J s).endo m0).comp
          (B.symm : X.target.E →L[ℝ] X.target.E)) := cJ_point Q0 b1 s h0
  refine ⟨?_, ?_⟩
  · rw [hP]
    exact isUnit_conj A B.symm _
  · have e : (1 / 2 : ℝ) • (cP P b1 b2 (extChartAt X.target.I b1 m0, extChartAt X.target.I b2 m) -
          (cJ Q1 b2 s (extChartAt X.target.I b2 m)).comp
            ((cP P b1 b2 (extChartAt X.target.I b1 m0, extChartAt X.target.I b2 m)).comp
              (cJ Q0 b1 s (extChartAt X.target.I b1 m0)))) =
        (A : X.target.E →L[ℝ] X.target.E).comp ((P.complexMap (Q0.J s) (Q1.J s) m0 m).comp
          (B.symm : X.target.E →L[ℝ] X.target.E)) := by
      rw [hP, h1, h2]
      ext v
      simp only [FloerRealTransport.complexMap, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, map_smul, map_sub]
    rw [e]
    exact isUnit_conj A B.symm _

theorem cJ_contOn (a : FloerStage T p q k δ R) (m : T.M) :
    ContinuousOn (fun r : ℝ × T.E => cJ a.path m r.1 r.2) (univ ×ˢ (extChartAt T.I m).target) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := (a.path.J 0).finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  exact (corrected_complex_joint_smooth ⟨T, p, q, a.path, a.map, k, δ, a.small⟩ m).continuousOn

theorem cP_contOn (P : FloerRealTransport T) (m0 m1 : T.M) (hd : (m0, m1) ∈ P.diagNbhd) :
    ∃ V1 V2 : Set T.E, IsOpen V1 ∧ IsOpen V2 ∧ extChartAt T.I m0 m0 ∈ V1 ∧
      extChartAt T.I m1 m1 ∈ V2 ∧ ContinuousOn (cP P m0 m1) (V1 ×ˢ V2) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  obtain ⟨V1, V2, hV1, hV2, h1V, h2V, hPs⟩ := P.smooth_in_charts m0 m1 hd m0 m1
    (mem_extChartAt_source m0) (mem_extChartAt_source m1)
  exact ⟨V1, V2, hV1, hV2, h1V, h2V, hPs.continuousOn⟩

theorem jCoord_cJ (Q : FloerCylinderPath T p q) (b : T.M) (v : T.E) (s : ℝ) (w : T.E) :
    Q.jCoord b v (s, w) = cJ Q b s w v := rfl

attribute [local irreducible] cJ cP

/-- Stability of the two transport conditions near one point of the closure. -/
theorem local_ok (a0 : FloerStage T p q k δ R0) (a : FloerStage T p q k δ R)
    (P : FloerRealTransport T) (s0 : ℝ) (m0' m1' : T.M) (hd : (m0', m1') ∈ P.diagNbhd)
    (hu : IsUnit (P.map m0' m1'))
    (hc : IsUnit (P.complexMap (a0.path.J s0) (a.path.J s0) m0' m1')) :
    ∃ I : Set ℝ, ∃ N0 N1 : Set T.M, IsOpen I ∧ IsOpen N0 ∧ IsOpen N1 ∧ s0 ∈ I ∧ m0' ∈ N0 ∧
      m1' ∈ N1 ∧ ∀ᶠ z in nb k δ a.view, ∀ s ∈ I, ∀ m0 ∈ N0, ∀ m ∈ N1,
        (m0, m) ∈ P.diagNbhd ∧ IsUnit (P.map m0 m) ∧
          IsUnit (P.complexMap (a0.path.J s) (z.1.J s) m0 m) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := (a.path.J 0).finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  let X1 : FloerCylinderInput := ⟨T, p, q, a.path, a.map, k, δ, a.small⟩
  set c1 := extChartAt T.I m0' with hc1
  set c2 := extChartAt T.I m1' with hc2
  obtain ⟨V1, V2, hV1, hV2, h1V, h2V, hPcc⟩ := cP_contOn P m0' m1' hd
  have hD0 : ContinuousOn (fun r : ℝ × T.E => cJ a0.path m0' r.1 r.2) (univ ×ˢ c1.target) :=
    cJ_contOn a0 m0'
  have hD1 : ContinuousOn (fun r : ℝ × T.E => cJ a.path m1' r.1 r.2) (univ ×ˢ c2.target) :=
    cJ_contOn a m1' 
  set G : ℝ × T.E × T.E × (T.E →L[ℝ] T.E) → (T.E →L[ℝ] T.E) := fun r =>
    (1 / 2 : ℝ) • (cP P m0' m1' (r.2.1, r.2.2.1) -
      r.2.2.2.comp ((cP P m0' m1' (r.2.1, r.2.2.1)).comp (cJ a0.path m0' r.1 r.2.1))) with hG
  set dom : Set (ℝ × T.E × T.E × (T.E →L[ℝ] T.E)) :=
    {r | r.2.1 ∈ V1 ∩ c1.target ∧ r.2.2.1 ∈ V2 ∩ c2.target} with hdom
  have hdo : IsOpen dom := by
    have o1 : IsOpen (V1 ∩ c1.target) := hV1.inter (isOpen_extChartAt_target (I := T.I) m0')
    have o2 : IsOpen (V2 ∩ c2.target) := hV2.inter (isOpen_extChartAt_target (I := T.I) m1')
    exact (o1.preimage (continuous_fst.comp continuous_snd)).inter
      (o2.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hw : Continuous fun r : ℝ × T.E × T.E × (T.E →L[ℝ] T.E) => (r.2.1, r.2.2.1) :=
    (continuous_fst.comp continuous_snd).prod_mk
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hP' : ContinuousOn (fun r : ℝ × T.E × T.E × (T.E →L[ℝ] T.E) =>
      cP P m0' m1' (r.2.1, r.2.2.1)) dom :=
    hPcc.comp hw.continuousOn fun r hr => ⟨hr.1.1, hr.2.1⟩
  have hGc : ContinuousOn G dom := by
    have hj : ContinuousOn (fun r : ℝ × T.E × T.E × (T.E →L[ℝ] T.E) =>
        cJ a0.path m0' r.1 r.2.1) dom :=
      hD0.comp (continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).continuousOn
        fun r hr => ⟨mem_univ _, hr.1.2⟩
    have hD : ContinuousOn (fun r : ℝ × T.E × T.E × (T.E →L[ℝ] T.E) => r.2.2.2) dom :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
    exact (hP'.sub (hD.clm_comp (hP'.clm_comp hj))).const_smul _
  set Good : Set (ℝ × T.E × T.E × (T.E →L[ℝ] T.E)) :=
    {r | r ∈ dom ∧ (c1.symm r.2.1, c2.symm r.2.2.1) ∈ P.diagNbhd ∧
      IsUnit (cP P m0' m1' (r.2.1, r.2.2.1)) ∧ IsUnit (G r)} with hGood
  have hGo : IsOpen Good := by
    have hs : ContinuousOn (fun r : ℝ × T.E × T.E × (T.E →L[ℝ] T.E) =>
        (c1.symm r.2.1, c2.symm r.2.2.1)) dom :=
      ((continuousOn_extChartAt_symm (I := T.I) m0').comp
          (continuous_fst.comp continuous_snd).continuousOn fun r hr => hr.1.2).prod
        ((continuousOn_extChartAt_symm (I := T.I) m1').comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
          fun r hr => hr.2.2)
    have hunit : IsOpen {f : T.E →L[ℝ] T.E | IsUnit f} := Units.isOpen
    have o1 := hs.isOpen_inter_preimage hdo P.isOpen_diagNbhd
    have o2 := hP'.isOpen_inter_preimage hdo hunit
    have o3 := hGc.isOpen_inter_preimage hdo hunit
    have e : Good = (dom ∩ (fun r => (c1.symm r.2.1, c2.symm r.2.2.1)) ⁻¹' P.diagNbhd) ∩
        (dom ∩ (fun r => cP P m0' m1' (r.2.1, r.2.2.1)) ⁻¹' {f | IsUnit f}) ∩
        (dom ∩ G ⁻¹' {f | IsUnit f}) := by
      ext r
      simp only [hGood, mem_setOf_eq, mem_inter_iff, mem_preimage]
      tauto
    rw [e]
    exact (o1.inter o2).inter o3
  have hm0 : m0' ∈ c1.source := mem_extChartAt_source m0'
  have hm1 : m1' ∈ c2.source := mem_extChartAt_source m1'
  set w0' := c1 m0' with hw0'
  set w1' := c2 m1' with hw1'
  set D' := cJ a.path m1' s0 w1' with hD'
  have h0t : w0' ∈ c1.target := c1.map_source hm0
  have h1t : w1' ∈ c2.target := c2.map_source hm1
  have hpt : ((s0, w0', w1', D') : ℝ × T.E × T.E × (T.E →L[ℝ] T.E)) ∈ Good := by
    have hi := chart_iff X1 P a0.path a.path m0' m1' s0 hm0 hm1
    refine ⟨⟨⟨h1V, h0t⟩, ⟨h2V, h1t⟩⟩, ?_, hi.1.2 hu, hi.2.2 hc⟩
    show (c1.symm (c1 m0'), c2.symm (c2 m1')) ∈ P.diagNbhd
    rw [c1.left_inv hm0, c2.left_inv hm1]
    exact hd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hGo _ hpt
  obtain ⟨rt, hrt, htb⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := T.I) m1') w1' h1t
  have hD1at : ContinuousAt (fun r : ℝ × T.E => cJ a.path m1' r.1 r.2) (s0, w1') :=
    hD1.continuousAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := T.I) m1')).mem_nhds
      ⟨mem_univ _, h1t⟩)
  obtain ⟨d, hd0, hdd⟩ := Metric.continuousAt_iff.1 hD1at (r / 2) (half_pos hr)
  set r' : ℝ := min (min (d / 2) (r / 2)) (rt / 2) with hr'
  have hr'0 : 0 < r' := lt_min (lt_min (half_pos hd0) (half_pos hr)) (half_pos hrt)
  have hr'd : r' < d := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hr'r : r' < r := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hr't : r' < rt := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set bE := Module.finBasis ℝ T.E with hbE
  obtain ⟨C, hC, hop⟩ := bE.exists_opNorm_le (F := T.E)
  set ε : ℝ := r / (4 * C) with hε
  have hε0 : 0 < ε := by positivity
  set Kj : Set (ℝ × T.E) := Icc (s0 - r') (s0 + r') ×ˢ closedBall w1' r' with hKj
  have hKjc : IsCompact Kj := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKjt : ∀ z ∈ Kj, z.2 ∈ c2.target := fun z hz =>
    htb (closedBall_subset_ball hr't hz.2)
  have hj : ∀ i, FloerBasic k δ (fun _ => Set.univ) 0
      {z : FloerPair T p q | ∀ y ∈ Kj, ‖iteratedFDeriv ℝ 0 (z.1.jCoord m1' (bE i)) y -
        iteratedFDeriv ℝ 0 (a.path.jCoord m1' (bE i)) y‖ < ε} := fun i =>
    FloerBasic.j a.path m1' (bE i) 0 Kj hKjc hKjt ε hε0
  have hja : ∀ i, a.view ∈ {z : FloerPair T p q | ∀ y ∈ Kj,
      ‖iteratedFDeriv ℝ 0 (z.1.jCoord m1' (bE i)) y -
        iteratedFDeriv ℝ 0 (a.path.jCoord m1' (bE i)) y‖ < ε} := by
    intro i y _
    show ‖iteratedFDeriv ℝ 0 (a.path.jCoord m1' (bE i)) y -
        iteratedFDeriv ℝ 0 (a.path.jCoord m1' (bE i)) y‖ < ε
    rw [sub_self, norm_zero]
    exact hε0
  refine ⟨ball s0 r', c1.source ∩ c1 ⁻¹' ball w0' r', c2.source ∩ c2 ⁻¹' ball w1' r',
    isOpen_ball, (continuousOn_extChartAt (I := T.I) m0').isOpen_inter_preimage
      (isOpen_extChartAt_source (I := T.I) m0') isOpen_ball,
    (continuousOn_extChartAt (I := T.I) m1').isOpen_inter_preimage
      (isOpen_extChartAt_source (I := T.I) m1') isOpen_ball,
    mem_ball_self hr'0, ⟨hm0, mem_ball_self hr'0⟩, ⟨hm1, mem_ball_self hr'0⟩, ?_⟩
  filter_upwards [eventually_all.2 fun i => basic_mem_nb (hj i) (hja i)] with z hz s hs m0 hmm0 m
    hmm
  set w0 := c1 m0 with hw0
  set w := c2 m with hwm
  have hs' : dist s s0 < r' := mem_ball.1 hs
  have hw0d : dist w0 w0' < r' := mem_ball.1 hmm0.2
  have hwd : dist w w1' < r' := mem_ball.1 hmm.2
  have hsK : ((s, w) : ℝ × T.E) ∈ Kj := by
    refine ⟨?_, mem_closedBall.2 hwd.le⟩
    rw [Real.dist_eq, abs_lt] at hs'
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hDz : ‖cJ z.1 m1' s w - cJ a.path m1' s w‖ ≤ C * ε := by
    refine hop hε0.le fun i => ?_
    have h1 := hz i (s, w) hsK
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at h1
    simp only [Function.comp_apply] at h1
    rw [← map_sub, LinearIsometryEquiv.norm_map, jCoord_cJ, jCoord_cJ] at h1
    rw [ContinuousLinearMap.sub_apply]
    exact le_of_lt h1
  have hCε : C * ε = r / 4 := by
    rw [hε]
    field_simp
    ring
  have hD1d : dist (cJ a.path m1' s w) D' < r / 2 := by
    refine hdd (x := (s, w)) ?_
    rw [Prod.dist_eq]
    exact max_lt (hs'.trans hr'd) (hwd.trans hr'd)
  have htot : ((s, w0, w, cJ z.1 m1' s w) : ℝ × T.E × T.E × (T.E →L[ℝ] T.E)) ∈ Good := by
    refine hball (mem_ball.2 ?_)
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_lt (hs'.trans hr'r) (max_lt (hw0d.trans hr'r) (max_lt (hwd.trans hr'r) ?_))
    have h1 := dist_triangle (cJ z.1 m1' s w) (cJ a.path m1' s w) D'
    rw [dist_eq_norm (cJ z.1 m1' s w) (cJ a.path m1' s w)] at h1
    linarith
  have hi := chart_iff X1 P a0.path z.1 m0' m1' s hmm0.1 hmm.1
  obtain ⟨_, hdg, hPu, hGu⟩ := htot
  have hdg' : (c1.symm (c1 m0), c2.symm (c2 m)) ∈ P.diagNbhd := hdg
  rw [c1.left_inv hmm0.1, c2.left_inv hmm.1] at hdg'
  exact ⟨hdg', hi.1.1 hPu, hi.2.1 hGu⟩

/-- The compactified axial coordinate. -/
def rho (s : ℝ) : ℝ := 2 * s / (1 + Real.sqrt (1 + 4 * s ^ 2))

theorem abs_rho_lt (s : ℝ) : |rho s| < 1 := by
  have h1 : (0 : ℝ) < 1 + Real.sqrt (1 + 4 * s ^ 2) := by positivity
  have h2 : |2 * s| ≤ Real.sqrt (1 + 4 * s ^ 2) := Real.abs_le_sqrt (by nlinarith)
  rw [rho, abs_div, abs_of_pos h1, div_lt_one h1]
  linarith

theorem rho_div (s : ℝ) : rho s / (1 - rho s ^ 2) = s := by
  set D := Real.sqrt (1 + 4 * s ^ 2) with hD
  have hD2 : D ^ 2 = 1 + 4 * s ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (0 : ℝ) < 1 + D := by positivity
  have h2 : 1 - rho s ^ 2 = 2 / (1 + D) := by
    unfold rho
    rw [← hD, div_pow]
    field_simp
    linear_combination (1 + D) * hD2
  rw [h2]
  unfold rho
  rw [← hD]
  field_simp

theorem rho_neg (s : ℝ) : rho (-s) = -rho s := by
  unfold rho
  rw [neg_sq]
  ring

theorem rho_mono {s s' : ℝ} (h0 : 0 ≤ s) (h : s ≤ s') : rho s ≤ rho s' := by
  have h0' : 0 ≤ s' := h0.trans h
  set D := Real.sqrt (1 + 4 * s ^ 2) with hD
  set D' := Real.sqrt (1 + 4 * s' ^ 2) with hD'
  have hD2 : D ^ 2 = 1 + 4 * s ^ 2 := Real.sq_sqrt (by positivity)
  have hD2' : D' ^ 2 = 1 + 4 * s' ^ 2 := Real.sq_sqrt (by positivity)
  have hcross : s * D' ≤ s' * D := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, hD2, hD2']
    nlinarith
  unfold rho
  rw [← hD, ← hD', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem rho_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ rho s := by
  unfold rho
  positivity

theorem compactify_in (u : FloerCylinderMap T p q) (t : FloerTime) {x : ℝ} (hx : |x| < 1) :
    u.compactify (t, x) = u.u (t, x / (1 - x ^ 2)) := by
  rw [abs_lt] at hx
  unfold FloerCylinderMap.compactify
  rw [if_neg (not_le.2 hx.1), if_neg (not_le.2 hx.2)]

theorem compactify_rho (u : FloerCylinderMap T p q) (t : FloerTime) (s : ℝ) :
    u.compactify (t, rho s) = u.u (t, s) := by
  rw [compactify_in u t (abs_rho_lt s), rho_div]

theorem outward_pt (u : FloerCylinderMap T p q) (b : Bool) (t s : ℝ) :
    u.outward b (pt t s) = u.u ((t : FloerTime), if b then s else -s) := by
  simp [FloerCylinderMap.outward]

theorem outward_fract (u : FloerCylinderMap T p q) (b : Bool) (y : PlaneCoord) :
    u.outward b y = u.u (((Int.fract (y 0) : ℝ) : FloerTime), if b then y 1 else -(y 1)) := by
  rw [coe_fract_time]
  rfl

theorem tube_cond (a : FloerStage T p q k δ R) (b : Bool)
    (B : FloerTube (floerOrbitAt p q b)) {cut : ℝ} (hcut : 0 ≤ cut) (hin : a.map.inTube b B cut) :
    ∀ᶠ z in nb k δ a.view, z.2.inTube b B cut := by
  set G := a.map.compactify with hG
  have hGc : Continuous G := FloerCylinderMap.continuous_compactify a.map
  set F : ℝ × ℝ → FloerTime × T.M := fun r =>
    ((r.1 : FloerTime), G ((r.1 : FloerTime), if b then r.2 else -r.2)) with hF
  have hFc : Continuous F := by
    have h0 : Continuous fun r : ℝ × ℝ => ((r.1 : ℝ) : FloerTime) :=
      continuous_quotient_mk'.comp continuous_fst
    refine h0.prod_mk (hGc.comp (h0.prod_mk ?_))
    cases b
    · exact continuous_snd.neg
    · exact continuous_snd
  set K := F '' (Icc (0 : ℝ) 1 ×ˢ Icc (rho cut) 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hFc
  set U : Set (FloerTime × T.M) := {w | w.2 ∈ B.image w.1} with hU
  have hUo : IsOpen U := by
    have hm : IsOpenMap (Prod.map (fun t : ℝ => (t : FloerTime)) (id : T.M → T.M)) :=
      QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id
    have e : U = Prod.map (fun t : ℝ => (t : FloerTime)) (id : T.M → T.M) ''
        {z | z.2 ∈ B.image (z.1 : FloerTime)} := by
      ext ⟨t, m⟩
      constructor
      · intro h
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
        exact ⟨(r, m), h, rfl⟩
      · rintro ⟨⟨r, m'⟩, h, he⟩
        cases he
        exact h
    rw [e]
    exact hm _ B.openImage
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩
    show G ((t : FloerTime), if b then x else -x) ∈ B.image (t : FloerTime)
    have hx0 : 0 ≤ x := le_trans (rho_nonneg hcut) hx.1
    rcases lt_or_eq_of_le hx.2 with hx1 | hx1
    · have hax : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
      have hs : cut ≤ x / (1 - x ^ 2) := by
        have h1 : rho cut / (1 - rho cut ^ 2) ≤ x / (1 - x ^ 2) := by
          have ha := rho_nonneg hcut
          have hb := abs_rho_lt cut
          rw [abs_of_nonneg ha] at hb
          rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
          nlinarith [mul_nonneg (sub_nonneg.2 hx.1)
            (add_nonneg zero_le_one (mul_nonneg ha hx0))]
        rwa [rho_div] at h1
      have h := hin (pt t (x / (1 - x ^ 2))) (by rw [pt_one]; exact hs)
      rw [outward_pt, pt_zero] at h
      have e : G ((t : FloerTime), if b then x else -x) =
          a.map.u ((t : FloerTime), if b then x / (1 - x ^ 2) else -(x / (1 - x ^ 2))) := by
        cases b
        · simp only [Bool.false_eq_true, if_false]
          rw [hG, compactify_in _ _ (by rwa [abs_neg]), neg_sq, neg_div]
        · simp only [if_true]
          rw [hG, compactify_in _ _ hax]
      rw [e]
      exact h
    · have h1 := (B.log_exp (t : FloerTime) 0 (B.zero _)).1
      rw [B.center] at h1
      subst hx1
      have e : G ((t : FloerTime), if b then 1 else -1) =
          (floerOrbitAt p q b).loop (t : FloerTime) := by
        cases b
        · simp only [Bool.false_eq_true, if_false]
          exact a.map.negative_value _
        · simp only [if_true]
          exact a.map.positive_value _
      rw [e]
      exact h1
  obtain ⟨W, hWo, hWd, hW⟩ := diag_tube hKc hUo hKU
  filter_upwards [unif a W hWo hWd] with z hz y hy
  have hy0 : 0 ≤ y 1 := hcut.trans hy
  have hmem : (((Int.fract (y 0) : ℝ) : FloerTime), a.map.outward b y) ∈ K := by
    refine ⟨(Int.fract (y 0), rho (y 1)),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rho_mono hcut hy,
        (le_abs_self _).trans (abs_rho_lt _).le⟩, ?_⟩
    rw [outward_fract a.map b y]
    refine Prod.ext rfl ?_
    show G (_, if b then rho (y 1) else -rho (y 1)) = _
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [hG, ← rho_neg, compactify_rho]
    · simp only [if_true]
      rw [hG, compactify_rho]
  have h := hW _ _ _ hmem (hz b y)
  have h' : z.2.outward b y ∈ B.image ((Int.fract (y 0) : ℝ) : FloerTime) := h
  rwa [coe_fract_time] at h'

theorem patch_cond (a : FloerStage T p q k δ R) (x : T.M) (V : Set PlaneCoord)
    (hV : IsCompact (closure V)) (hin : a.map.inPatch x V) :
    ∀ᶠ z in nb k δ a.view, z.2.inPatch x V := by
  set Kc := a.map.outward true '' closure V with hKc
  have hKcc : IsCompact Kc := hV.image (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.outward_cont a.map true)
  set W : Set (T.M × T.M) := (Kc ×ˢ (extChartAt T.I x).sourceᶜ)ᶜ with hW
  have hWo : IsOpen W :=
    (hKcc.isClosed.prod (isOpen_extChartAt_source (I := T.I) x).isClosed_compl).isOpen_compl
  have hWd : ∀ m, (m, m) ∈ W := by
    intro m hm
    obtain ⟨⟨y, hy, rfl⟩, h2⟩ := hm
    exact h2 (hin hy)
  filter_upwards [unif a W hWo hWd] with z hz y hy
  by_contra hn
  exact hz true y ⟨mem_image_of_mem _ hy, hn⟩

theorem transport_cond (a0 : FloerStage T p q k δ R0) (a : FloerStage T p q k δ R)
    (P : FloerRealTransport T)
    (ha : ∀ y : PlaneCoord, (a0.map.outward true y, a.map.outward true y) ∈ P.diagNbhd ∧
      IsUnit (P.map (a0.map.outward true y) (a.map.outward true y)) ∧
      IsUnit (P.complexMap (a0.path.J (y 1)) (a.path.J (y 1))
        (a0.map.outward true y) (a.map.outward true y))) :
    ∀ᶠ z in nb k δ a.view, ∀ c : FloerStage T p q k δ R, c.view = z →
      ∀ y : PlaneCoord, (a0.map.outward true y, c.map.outward true y) ∈ P.diagNbhd ∧
        IsUnit (P.map (a0.map.outward true y) (c.map.outward true y)) ∧
        IsUnit (P.complexMap (a0.path.J (y 1)) (c.path.J (y 1))
          (a0.map.outward true y) (c.map.outward true y)) := by
  haveI : FiniteDimensional ℝ T.E := (a.path.J 0).finite
  set R' : ℝ := max (R : ℝ) (R0 : ℝ) with hR'
  have hR'0 : 0 ≤ R' := le_trans (Nat.cast_nonneg R) (le_max_left _ _)
  set clip : ℝ → ℝ := fun s => max (-R') (min R' s) with hclip
  have hcl1 : ∀ s, -R' ≤ s → s ≤ R' → clip s = s := fun s h1 h2 => by
    simp only [hclip, min_eq_right h2, max_eq_right h1]
  have hcl2 : ∀ s, R' < s → clip s = R' := fun s h => by
    simp only [hclip, min_eq_left h.le]
    exact max_eq_right (by linarith)
  have hcl3 : ∀ s, s < -R' → clip s = -R' := fun s h => by
    simp only [hclip]
    exact max_eq_left (le_trans (min_le_right _ _) h.le)
  have hJ : ∀ {N : ℕ} (c : FloerStage T p q k δ N), (N : ℝ) ≤ R' →
      ∀ s, c.path.J s = c.path.J (clip s) := by
    intro N c hN s
    by_cases h1 : R' < s
    · rw [hcl2 s h1, (c.right s (le_of_lt (lt_of_le_of_lt hN h1))).2, (c.right R' hN).2]
    · by_cases h2 : s < -R'
      · rw [hcl3 s h2, (c.left s (le_trans h2.le (neg_le_neg hN))).2,
          (c.left (-R') (neg_le_neg hN)).2]
      · rw [hcl1 s (not_lt.1 h2) (not_lt.1 h1)]
  have hJ0 := hJ a0 (le_max_right _ _)
  set G0 := a0.map.compactify with hG0
  set G1 := a.map.compactify with hG1
  have hG0c : Continuous G0 := FloerCylinderMap.continuous_compactify a0.map
  have hG1c : Continuous G1 := FloerCylinderMap.continuous_compactify a.map
  have ht : Continuous fun r : ℝ × ℝ => ((r.1 : ℝ) : FloerTime) :=
    continuous_quotient_mk'.comp continuous_fst
  have hrho : Continuous rho := by
    unfold rho
    refine (continuous_const.mul continuous_id).div
      (continuous_const.add (Continuous.sqrt
        (continuous_const.add (continuous_const.mul (continuous_id.pow 2))))) fun s => ?_
    show (1 : ℝ) + Real.sqrt (1 + 4 * s ^ 2) ≠ 0
    positivity
  set F1 : ℝ × ℝ → ℝ × T.M × T.M := fun r =>
    (r.2, G0 ((r.1 : FloerTime), rho r.2), G1 ((r.1 : FloerTime), rho r.2)) with hF1
  set F2 : ℝ × ℝ → ℝ × T.M × T.M := fun r =>
    (R', G0 ((r.1 : FloerTime), r.2), G1 ((r.1 : FloerTime), r.2)) with hF2
  set F3 : ℝ × ℝ → ℝ × T.M × T.M := fun r =>
    (-R', G0 ((r.1 : FloerTime), -r.2), G1 ((r.1 : FloerTime), -r.2)) with hF3
  set K := F1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-R') R') ∪ F2 '' (Icc (0 : ℝ) 1 ×ˢ Icc (rho R') 1) ∪
    F3 '' (Icc (0 : ℝ) 1 ×ˢ Icc (rho R') 1) with hK
  have hKc : IsCompact K := by
    have c1 : Continuous F1 := continuous_snd.prod_mk
      ((hG0c.comp (ht.prod_mk (hrho.comp continuous_snd))).prod_mk
        (hG1c.comp (ht.prod_mk (hrho.comp continuous_snd))))
    have c2 : Continuous F2 := continuous_const.prod_mk
      ((hG0c.comp (ht.prod_mk continuous_snd)).prod_mk (hG1c.comp (ht.prod_mk continuous_snd)))
    have c3 : Continuous F3 := continuous_const.prod_mk
      ((hG0c.comp (ht.prod_mk continuous_snd.neg)).prod_mk
        (hG1c.comp (ht.prod_mk continuous_snd.neg)))
    exact (((isCompact_Icc.prod isCompact_Icc).image c1).union
      ((isCompact_Icc.prod isCompact_Icc).image c2)).union
      ((isCompact_Icc.prod isCompact_Icc).image c3)
  have hpt : ∀ (t s : ℝ), (a0.map.u ((t : FloerTime), s), a.map.u ((t : FloerTime), s)) ∈
        P.diagNbhd ∧ IsUnit (P.map (a0.map.u ((t : FloerTime), s)) (a.map.u ((t : FloerTime), s))) ∧
      IsUnit (P.complexMap (a0.path.J (clip s)) (a.path.J (clip s))
        (a0.map.u ((t : FloerTime), s)) (a.map.u ((t : FloerTime), s))) := by
    intro t s
    have h := ha (pt t s)
    rw [outward_pt, outward_pt, pt_one, if_pos rfl] at h
    rwa [← hJ0 s, ← hJ a (le_max_left _ _) s]
  have hR0 : (R0 : ℝ) ≤ R' := le_max_right _ _
  have hRR : (R : ℝ) ≤ R' := le_max_left _ _
  have hdiag : ∀ (s : ℝ) (m : T.M), (m, m) ∈ P.diagNbhd ∧ IsUnit (P.map m m) ∧
      IsUnit (P.complexMap (a0.path.J s) (a.path.J s) m m) := by
    intro s m
    refine ⟨P.diag_mem m, ?_, isUnit_diag P (a0.path.compatible s) (a.path.compatible s) m⟩
    rw [P.map_diag]
    exact isUnit_one
  have hKok : ∀ w ∈ K, (w.2.1, w.2.2) ∈ P.diagNbhd ∧ IsUnit (P.map w.2.1 w.2.2) ∧
      IsUnit (P.complexMap (a0.path.J w.1) (a.path.J w.1) w.2.1 w.2.2) := by
    have hend : ∀ (t x : ℝ), x ∈ Icc (rho R') 1 → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        (G0 ((t : FloerTime), ε * x), G1 ((t : FloerTime), ε * x)) ∈ P.diagNbhd ∧
        IsUnit (P.map (G0 ((t : FloerTime), ε * x)) (G1 ((t : FloerTime), ε * x))) ∧
        IsUnit (P.complexMap (a0.path.J (ε * R')) (a.path.J (ε * R'))
          (G0 ((t : FloerTime), ε * x)) (G1 ((t : FloerTime), ε * x))) := by
      intro t x hx ε hε
      have hx0 : 0 ≤ x := le_trans (rho_nonneg hR'0) hx.1
      rcases lt_or_eq_of_le hx.2 with hx1 | hx1
      · have hax : |ε * x| < 1 := by
          rcases hε with rfl | rfl <;> simpa [abs_of_nonneg hx0] using hx1
        have hs : R' ≤ x / (1 - x ^ 2) := by
          have h1 : rho R' / (1 - rho R' ^ 2) ≤ x / (1 - x ^ 2) := by
            have h2 := rho_nonneg hR'0
            have h3 := abs_rho_lt R'
            rw [abs_of_nonneg h2] at h3
            rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
            nlinarith [mul_nonneg (sub_nonneg.2 hx.1)
              (add_nonneg zero_le_one (mul_nonneg h2 hx0))]
          rwa [rho_div] at h1
        have hdiv : ε * x / (1 - (ε * x) ^ 2) = ε * (x / (1 - x ^ 2)) := by
          rcases hε with rfl | rfl <;> ring
        have hcl : clip (ε * (x / (1 - x ^ 2))) = ε * R' := by
          rcases hε with rfl | rfl
          · rw [one_mul, one_mul]
            rcases lt_or_eq_of_le hs with h | h
            · exact hcl2 _ h
            · rw [← h]
              exact hcl1 _ (by linarith) le_rfl
          · rw [neg_one_mul, neg_one_mul]
            rcases lt_or_eq_of_le hs with h | h
            · exact hcl3 _ (neg_lt_neg h)
            · rw [← h]
              exact hcl1 _ le_rfl (by linarith)
        rw [hG0, hG1, compactify_in _ _ hax, compactify_in _ _ hax, hdiv]
        have h := hpt t (ε * (x / (1 - x ^ 2)))
        rwa [hcl] at h
      · subst hx1
        rcases hε with rfl | rfl
        · rw [one_mul, one_mul, hG0, hG1, a0.map.positive_value, a.map.positive_value]
          exact hdiag _ _
        · rw [mul_one, neg_one_mul, hG0, hG1, a0.map.negative_value, a.map.negative_value]
          exact hdiag _ _
    rintro w ((⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩ | ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩) | ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩)
    · simp only [hF1]
      rw [hG0, hG1, compactify_rho, compactify_rho]
      have h := hpt t s
      rwa [hcl1 s hs.1 hs.2] at h
    · simp only [hF2]
      have h := hend t x hx 1 (Or.inl rfl)
      simpa only [one_mul] using h
    · simp only [hF3]
      have h := hend t x hx (-1) (Or.inr rfl)
      simpa only [neg_one_mul] using h
  have loc : ∀ w ∈ K, ∃ O : Set (ℝ × T.M × T.M), IsOpen O ∧ w ∈ O ∧ ∃ W : Set (T.M × T.M),
      IsOpen W ∧ (∀ m, (m, m) ∈ W) ∧ ∀ᶠ z in nb k δ a.view, ∀ s m0 m1, (s, m0, m1) ∈ O →
        ∀ m, (m1, m) ∈ W → (m0, m) ∈ P.diagNbhd ∧ IsUnit (P.map m0 m) ∧
          IsUnit (P.complexMap (a0.path.J s) (z.1.J s) m0 m) := by
    intro w hw
    obtain ⟨hd, hu, hc⟩ := hKok w hw
    obtain ⟨I, N0, N1, hI, hN0, hN1, hsI, h0N, h1N, hev⟩ :=
      local_ok a0 a P w.1 w.2.1 w.2.2 hd hu hc
    obtain ⟨t, ht, htc, htN⟩ := exists_mem_nhds_isClosed_subset (hN1.mem_nhds h1N)
    have hcl : closure (interior t) ⊆ N1 := (closure_minimal interior_subset htc).trans htN
    refine ⟨I ×ˢ (N0 ×ˢ interior t), hI.prod (hN0.prod isOpen_interior),
      ⟨hsI, h0N, mem_interior_iff_mem_nhds.2 ht⟩, (closure (interior t) ×ˢ N1ᶜ)ᶜ,
      (isClosed_closure.prod hN1.isClosed_compl).isOpen_compl,
      fun m hm => hm.2 (hcl hm.1), ?_⟩
    filter_upwards [hev] with z hz s m0 m1 hmem m hm
    refine hz s hmem.1 m0 hmem.2.1 m ?_
    by_contra hn
    exact hm ⟨subset_closure hmem.2.2, hn⟩
  choose! O hOo hOm W hWo hWd hev using loc
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover O fun w hw => (hOo w hw).mem_nhds (hOm w hw)
  set W' : Set (T.M × T.M) := ⋂ w ∈ t, W w with hW'
  have hW'o : IsOpen W' := isOpen_biInter_finset fun w hw => hWo w (htK w hw)
  have hW'd : ∀ m, (m, m) ∈ W' := fun m =>
    mem_iInter₂.2 fun w hw => hWd w (htK w hw) m
  filter_upwards [(eventually_all_finset t).2 fun w hw => hev w (htK w hw),
    unif a W' hW'o hW'd] with z h1 h2 c hc y
  set s := clip (y 1) with hs
  have hmem : (s, a0.map.outward true y, a.map.outward true y) ∈ K := by
    have e0 : ∀ u : FloerCylinderMap T p q,
        u.outward true y = u.u (((Int.fract (y 0) : ℝ) : FloerTime), y 1) := fun u => by
      rw [outward_fract u true y, if_pos rfl]
    have hf : Int.fract (y 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [e0, e0]
    by_cases hy1 : R' < y 1
    · refine Or.inl (Or.inr ⟨(Int.fract (y 0), rho (y 1)),
        ⟨hf, rho_mono hR'0 hy1.le, (le_abs_self _).trans (abs_rho_lt _).le⟩, ?_⟩)
      simp only [hF2]
      rw [hG0, hG1, compactify_rho, compactify_rho, hs, hcl2 _ hy1]
    · by_cases hy2 : y 1 < -R'
      · refine Or.inr ⟨(Int.fract (y 0), rho (-(y 1))),
          ⟨hf, rho_mono hR'0 (by linarith), (le_abs_self _).trans (abs_rho_lt _).le⟩, ?_⟩
        simp only [hF3]
        rw [rho_neg, neg_neg, hG0, hG1, compactify_rho, compactify_rho, hs, hcl3 _ hy2]
      · refine Or.inl (Or.inl ⟨(Int.fract (y 0), y 1), ⟨hf, not_lt.1 hy2, not_lt.1 hy1⟩, ?_⟩)
        simp only [hF1]
        rw [hG0, hG1, compactify_rho, compactify_rho, hs,
          hcl1 _ (not_lt.1 hy2) (not_lt.1 hy1)]
  obtain ⟨w, hw, hwm⟩ := mem_iUnion₂.1 (hcov hmem)
  have h := h1 w hw s _ _ hwm (z.2.outward true y) (mem_iInter₂.1 (h2 true y) w hw)
  subst hc
  rw [hJ0 (y 1), hJ c hRR (y 1)]
  exact h

theorem proved : FloerTrivializationDomainOpen := by
  intro T p q k δ x0 P c0
  letI := FloerOperatorTopology T p q k δ
  obtain ⟨R0, a0, rfl⟩ := FloerStage.covers x0
  apply fiber_open
  intro R a ha
  obtain ⟨ht, hp, htu⟩ := ha
  have h1 := transport_cond a0 a P ht
  have h2 : ∀ᶠ z in nb k δ a.view, ∀ j : Fin c0.m,
      z.2.inPatch (c0.patch j).base (c0.patch j).region :=
    eventually_all.2 fun j => patch_cond a _ _ (c0.patch j).isCompact_closure (hp j)
  have h3 : ∀ᶠ z in nb k δ a.view, ∀ b : Bool, z.2.inTube b (c0.tube b) c0.cut :=
    eventually_all.2 fun b => tube_cond a b (c0.tube b) c0.zero_le_cut (htu b)
  have h : ∀ᶠ z in nb k δ a.view, ∀ c : FloerStage T p q k δ R, c.view = z →
      c.includeData ∈ floerTrivializationDomain a0.includeData P c0 := by
    filter_upwards [h1, h2, h3] with z z1 z2 z3 c hc
    subst hc
    exact ⟨z1 c rfl, z2, z3⟩
  letI := tau T p q k δ
  obtain ⟨O, hOs, hO, haO⟩ := mem_nhds_iff.1 h
  exact ⟨O, hO, haO, fun c hc => hOs hc c rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open

end
