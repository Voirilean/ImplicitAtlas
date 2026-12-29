import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformKersSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Basic

/-!
# Geometric trivialization on `floerTrivializationDomain` for fixed-map families

1. `exists_geomTriv_on_domain`: for any `x₀ : FloerParameterFiber T p q k δ` and prescribed
   `c₀ : FloerNormChoice x₀.1.raw`, constructs a `FloerRealTransport T` `P` and a
   `FloerGeometricTrivialization x₀ (floerTrivializationDomain x₀ P c₀)` whose reference choices
   equal `c₀`.
2. Fixed-map transport simplifications (`halfComplexDiff`, `mem_domain_of_same_map`,
   `srcTransport_eq_refl_of_same_map`, `tgtTransport_apply_of_same_map`).
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff Topology

section FixedMapDomain

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The canonical `(J₀, J₁)`-linearized target transport `½ (I - J₁ ∘ J₀)` at a fixed point
`z : T.M`, independent of the choice of `FloerRealTransport`. -/
def halfComplexDiff (J₀ J₁ : AlmostComplexStructure T.I T.M) (z : T.M) : T.E →L[ℝ] T.E :=
  let J0 : T.E →L[ℝ] T.E := J₀.endo z
  let J1 : T.E →L[ℝ] T.E := J₁.endo z
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ T.E - J1.comp J0)

theorem complexMap_diag_eq (P : FloerRealTransport T)
    (J₀ J₁ : AlmostComplexStructure T.I T.M) (z : T.M) :
    P.complexMap J₀ J₁ z z = halfComplexDiff J₀ J₁ z := by
  unfold FloerRealTransport.complexMap halfComplexDiff
  rw [P.map_diag z]
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

theorem mem_domain_of_same_map {x₀ x : FloerParameterFiber T p q k δ}
    (P : FloerRealTransport T) (c₀ : FloerNormChoice x₀.1.raw)
    (hmap : x.castMap = x₀.castMap) :
    x ∈ floerTrivializationDomain x₀ P c₀ ↔
      ∀ y : PlaneCoord,
        IsUnit (halfComplexDiff (x₀.castPath.J (y 1)) (x.castPath.J (y 1))
          (x₀.castMap.outward true y)) := by
  constructor
  · intro hx y
    have h := (hx.1 y).2.2
    rw [hmap, complexMap_diag_eq] at h
    exact h
  · intro hunits
    refine ⟨fun y => ?_, fun j => ?_, fun b => ?_⟩
    · rw [hmap]
      refine ⟨P.diag_mem _, ?_, ?_⟩
      · rw [P.map_diag]; exact isUnit_one
      · rw [complexMap_diag_eq]; exact hunits y
    · rw [hmap]
      rcases x₀ with ⟨⟨⟨T', p', q', P₀, u₀, k', δ', sm₀⟩, w₀⟩, hT, hp, hq, hk, hδ⟩
      dsimp only at hT hp hq hk hδ
      subst hT; cases eq_of_heq hp; cases eq_of_heq hq; subst hk; subst hδ
      exact (c₀.patch j).inPatch
    · rw [hmap]
      rcases x₀ with ⟨⟨⟨T', p', q', P₀, u₀, k', δ', sm₀⟩, w₀⟩, hT, hp, hq, hk, hδ⟩
      dsimp only at hT hp hq hk hδ
      subst hT; cases eq_of_heq hp; cases eq_of_heq hq; subst hk; subst hδ
      exact c₀.inTube b

/-- On a fixed-map fiber over `FloerStage.includeData`, `srcTransport` of any
`FloerGeometricTrivialization` is the identity equivalence. -/
theorem srcTransport_eq_refl_of_same_map {R₀ R : ℕ}
    {s₀ : FloerStage T p q k δ R₀} {s : FloerStage T p q k δ R}
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization s₀.includeData U)
    (hs : s.includeData ∈ U) (hmap : s.map = s₀.map) (y : PlaneCoord) :
    g.toTrivialization.srcTransport ⟨s.includeData, hs⟩ y = ContinuousLinearEquiv.refl ℝ T.E := by
  ext v
  have h := g.srcTransport_eq ⟨s.includeData, hs⟩ y v
  change g.toTrivialization.srcTransport ⟨s.includeData, hs⟩ y v =
    g.transport.map (s₀.map.outward true y) (s.map.outward true y) v at h
  rw [h, hmap, g.transport.map_diag]
  rfl

/-- On a fixed-map fiber over `FloerStage.includeData`, `tgtTransport` of any
`FloerGeometricTrivialization` equals `halfComplexDiff (s₀.path.J (y 1)) (s.path.J (y 1))`. -/
theorem tgtTransport_apply_of_same_map {R₀ R : ℕ}
    {s₀ : FloerStage T p q k δ R₀} {s : FloerStage T p q k δ R}
    {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization s₀.includeData U)
    (hs : s.includeData ∈ U) (hmap : s.map = s₀.map) (y : PlaneCoord) (v : T.E) :
    g.toTrivialization.tgtTransport ⟨s.includeData, hs⟩ y v =
      halfComplexDiff (s₀.path.J (y 1)) (s.path.J (y 1)) (s₀.map.outward true y) v := by
  have h := g.tgtTransport_eq ⟨s.includeData, hs⟩ y v
  change g.toTrivialization.tgtTransport ⟨s.includeData, hs⟩ y v =
    g.transport.complexMap (s₀.path.J (y 1)) (s.path.J (y 1))
      (s₀.map.outward true y) (s.map.outward true y) v at h
  rw [h, hmap, complexMap_diag_eq]

private theorem outward_shift' (u : FloerCylinderMap T p q) (y : PlaneCoord) :
    u.outward true (y + planeDir 0) = u.outward true y :=
  FloerEndMap.Tube.outward_periodic u true y

private theorem shift_one' (y : PlaneCoord) : (y + planeDir 0) 1 = y 1 := by
  show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
  simp [planeDir]

/-- Construct a `FloerGeometricTrivialization` directly on `floerTrivializationDomain x₀ P c₀`
for a prescribed `FloerNormChoice` `c₀`, exposing the domain explicitly. -/
theorem exists_geomTriv_on_domain (x₀ : FloerParameterFiber T p q k δ)
    (c₀ : FloerNormChoice x₀.1.raw) :
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    ∃ (P : FloerRealTransport T),
      IsOpen (floerTrivializationDomain x₀ P c₀) ∧
      x₀ ∈ floerTrivializationDomain x₀ P c₀ ∧
      ∃ g : FloerGeometricTrivialization x₀ (floerTrivializationDomain x₀ P c₀),
        g.transport = P ∧
        g.toTrivialization.srcRef.choice = c₀ ∧
        g.toTrivialization.tgtRef.choice = c₀ := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  obtain ⟨⟨⟨T', p', q', P₀, u₀, k', δ', small₀⟩, w₀⟩, hT, hp, hq, hk, hδ⟩ := x₀
  dsimp only at hT hp hq hk hδ
  subst T
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  subst k
  subst δ
  let F : FloerCylinderInput := ⟨T', p', q', P₀, u₀, k', δ', small₀⟩
  haveI := T'.σ.finite
  obtain ⟨τ⟩ := FloerOperatorFredholm.Approximation.Perturbation.Transport.proved F
  let P : FloerRealTransport T' :=
    { diagNbhd := τ.dom
      isOpen_diagNbhd := τ.isOpen_dom
      diag_mem := τ.diag_mem
      map := fun m₁ m₂ => τ.map 0 m₁ m₂
      map_diag := fun m => τ.map_self 0 m
      smooth_in_charts := transport_smooth F τ }
  let x₀ : FloerParameterFiber T' p' q' k' δ' :=
    ⟨⟨F, w₀⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩
  let U : Set (FloerParameterFiber T' p' q' k' δ') := floerTrivializationDomain x₀ P c₀
  have hUo : IsOpen U := Open.proved T' p' q' k' δ' x₀ P c₀
  have hmem₀ : x₀ ∈ U := by
    refine ⟨fun y => ⟨τ.diag_mem _, ?_, ?_⟩, fun j => (c₀.patch j).inPatch, fun b => c₀.inTube b⟩
    · have e : P.map (u₀.outward true y) (u₀.outward true y) =
          ContinuousLinearMap.id ℝ T'.E := P.map_diag _
      show IsUnit (P.map (u₀.outward true y) (u₀.outward true y))
      rw [e]
      exact isUnit_one
    · exact isUnit_complexMap_diag (P₀.J (y 1)) (P₀.J (y 1)) P (P₀.compatible _)
        (P₀.compatible _) _
  obtain ⟨W, iW₁, iW₂, iW₃, m₀, hm₀⟩ := exists_sourceModel (x := x₀.1) c₀
  obtain ⟨Y, iY₁, iY₂, iY₃, n₀, hn₀⟩ := exists_targetModel (x := x₀.1) c₀
  have hslice : ∀ x : U, Nonempty (Slice P x₀ x.1 m₀ n₀) := by
    rintro ⟨⟨⟨⟨T₁, p₁, q₁, P₁, u₁, k₁, δ₁, small₁⟩, w₁⟩, hT₁, hp₁, hq₁, hk₁, hδ₁⟩, hx⟩
    dsimp only at hT₁ hp₁ hq₁ hk₁ hδ₁
    subst T₁
    have ep : p₁ = p' := eq_of_heq hp₁
    have eq' : q₁ = q' := eq_of_heq hq₁
    subst p₁
    subst q₁
    subst k₁
    subst δ₁
    obtain ⟨hdom, hpatch, htube⟩ := hx
    set F₁ : FloerCylinderInput := ⟨T', p', q', P₁, u₁, k', δ', small₁⟩ with hF₁
    let c₁ : FloerNormChoice F₁ :=
      { cut := c₀.cut
        zero_le_cut := c₀.zero_le_cut
        tube := c₀.tube
        inTube := htube
        m := c₀.m
        patch := fun j =>
          { base := (c₀.patch j).base
            dim := (c₀.patch j).dim
            frame := (c₀.patch j).frame
            region := (c₀.patch j).region
            isOpen_region := (c₀.patch j).isOpen_region
            isCompact_closure := (c₀.patch j).isCompact_closure
            inPatch := hpatch j }
        covers := c₀.covers }
    set d₁ : FloerOperatorDatum := ⟨F₁, w₁⟩ with hd₁
    obtain ⟨V, iV₁, iV₂, -, ms, hms⟩ := exists_sourceModel (x := d₁) c₁
    obtain ⟨Z, iZ₁, iZ₂, -, mt, hmt⟩ := exists_targetModel (x := d₁) c₁
    have hu : ∀ y : PlaneCoord, IsUnit (P.map (u₀.outward true y) (u₁.outward true y)) :=
      fun y => (hdom y).2.1
    have hv : ∀ y : PlaneCoord, IsUnit (P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y)) := fun y => (hdom y).2.2
    set σs : PlaneCoord → (T'.E ≃L[ℝ] T'.E) := fun y => unitEquiv _ (hu y)
    set σt : PlaneCoord → (T'.E ≃L[ℝ] T'.E) := fun y => unitEquiv _ (hv y)
    have σs_apply : ∀ y v, σs y v = P.map (u₀.outward true y) (u₁.outward true y) v :=
      fun y v => unitEquiv_apply _ _ v
    have σs_symm : ∀ y v, (σs y).symm v =
        Ring.inverse (P.map (u₀.outward true y) (u₁.outward true y)) v :=
      fun y v => unitEquiv_symm_apply _ _ v
    have σt_apply : ∀ y v, σt y v = P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y) v := fun y v => unitEquiv_apply _ _ v
    have σt_symm : ∀ y v, (σt y).symm v = Ring.inverse (P.complexMap (P₀.J (y 1)) (P₁.J (y 1))
        (u₀.outward true y) (u₁.outward true y)) v := fun y v => unitEquiv_symm_apply _ _ v
    have σt_per : ∀ y v, σt (y + planeDir 0) v = σt y v := by
      intro y v
      rw [σt_apply, σt_apply, outward_shift', outward_shift', shift_one']
    have hsm := smooth_realCoeff F τ
    have hsmQ : SmoothCoeff F (domSet F τ) (complexCoeff F P P₀ P₁) :=
      smooth_complexCoeff F τ P P₀ P₁ (fun _ _ => rfl) small₀ small₁
    have hdiag : ∀ s z, (s, z, z) ∈ domSet F τ := fun _ z => τ.diag_mem z
    have hdiagR : ∀ s z, (s, z, z) ∈ invDom F (domSet F τ) (realCoeff F τ) := by
      intro s z
      refine ⟨τ.diag_mem z, ?_⟩
      show IsUnit (realCoeff F τ s z z)
      rw [realCoeff_diag]
      exact isUnit_one
    have hdiagQ : ∀ s z, (s, z, z) ∈ invDom F (domSet F τ) (complexCoeff F P P₀ P₁) := by
      intro s z
      exact ⟨τ.diag_mem z, isUnit_complexMap_diag (P₀.J s) (P₁.J s) P (P₀.compatible _)
        (P₁.compatible _) z⟩
    obtain ⟨R₀, -, hR₀⟩ := path_stationary P₀
    obtain ⟨R₁, -, hR₁⟩ := path_stationary P₁
    set R := max R₀ R₁
    have J₀st := hR₀ R (le_max_left _ _)
    have J₁st := hR₁ R (le_max_right _ _)
    have stQ : (∀ s, R ≤ s → complexCoeff F P P₀ P₁ s = complexCoeff F P P₀ P₁ R) ∧
        ∀ s, s ≤ -R → complexCoeff F P P₀ P₁ s = complexCoeff F P P₀ P₁ (-R) := by
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · funext m₁ m₂; simp only [complexCoeff]; rw [J₀st.1 s hs, J₁st.1 s hs]
      · funext m₁ m₂; simp only [complexCoeff]; rw [J₀st.2 s hs, J₁st.2 s hs]
    have h4k : 4 ≤ k' := le_trans (by norm_num) small₀.1
    have h4k' : 4 ≤ k' - 1 := by have h : 6 ≤ k' := small₀.1; omega
    have s01 : ∀ f ∈ (sourceSpace (x := x₀.1) c₀).sub,
        (fun y => σs y (f y)) ∈ (sourceSpace (x := d₁) c₁).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₀ P₁ small₀ small₁ u₀ u₁ w₀ w₁
        (domSet F τ) (isOpen_domSet F τ) hdiag (realCoeff F τ) hsm
        ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun y => (hdom y).1) c₀ c₁ k' h4k le_rfl f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => σs y (f y)) = fun y : PlaneCoord =>
          realCoeff F τ (y 1) (u₀.outward true y) (u₁.outward true y) (f y) :=
        funext fun y => σs_apply y (f y)
      rwa [e]
    have s10 : ∀ f ∈ (sourceSpace (x := d₁) c₁).sub,
        (fun y => (σs y).symm (f y)) ∈ (sourceSpace (x := x₀.1) c₀).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₁ P₀ small₁ small₀ u₁ u₀ w₁ w₀
        (invDom F (domSet F τ) (realCoeff F τ)) (isOpen_invDom F (isOpen_domSet F τ) hsm) hdiagR
        (invCoeff F (realCoeff F τ)) (smooth_invCoeff F (isOpen_domSet F τ) hsm)
        ⟨0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun y => ⟨(hdom y).1, hu y⟩) c₁ c₀ k' h4k le_rfl
        f hf.1 hf.2.1 hf.2.2
      have e : (fun y => (σs y).symm (f y)) = fun y : PlaneCoord =>
          invCoeff F (realCoeff F τ) (y 1) (u₁.outward true y) (u₀.outward true y) (f y) :=
        funext fun y => σs_symm y (f y)
      rwa [e]
    have t01 : ∀ f ∈ (componentSpace (x := x₀.1) c₀).sub,
        (fun y => σt y (f y)) ∈ (componentSpace (x := d₁) c₁).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₀ P₁ small₀ small₁ u₀ u₁ w₀ w₁
        (domSet F τ) (isOpen_domSet F τ) hdiag (complexCoeff F P P₀ P₁) hsmQ
        ⟨R, stQ.1, stQ.2⟩ (fun y => (hdom y).1) c₀ c₁ (k' - 1) h4k' (Nat.sub_le _ _) f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => σt y (f y)) = fun y : PlaneCoord =>
          complexCoeff F P P₀ P₁ (y 1) (u₀.outward true y) (u₁.outward true y) (f y) :=
        funext fun y => σt_apply y (f y)
      rwa [e]
    have t10 : ∀ f ∈ (componentSpace (x := d₁) c₁).sub,
        (fun y => (σt y).symm (f y)) ∈ (componentSpace (x := x₀.1) c₀).sub := by
      intro f hf
      have h := Coefficient.proved T' p' q' k' δ' P₁ P₀ small₁ small₀ u₁ u₀ w₁ w₀
        (invDom F (domSet F τ) (complexCoeff F P P₀ P₁))
        (isOpen_invDom F (isOpen_domSet F τ) hsmQ) hdiagQ
        (invCoeff F (complexCoeff F P P₀ P₁)) (smooth_invCoeff F (isOpen_domSet F τ) hsmQ)
        ⟨R, fun s hs => by unfold invCoeff; rw [stQ.1 s hs],
          fun s hs => by unfold invCoeff; rw [stQ.2 s hs]⟩
        (fun y => ⟨(hdom y).1, hv y⟩) c₁ c₀ (k' - 1) h4k' (Nat.sub_le _ _) f
        hf.1 hf.2.1 hf.2.2
      have e : (fun y => (σt y).symm (f y)) = fun y : PlaneCoord =>
          invCoeff F (complexCoeff F P P₀ P₁) (y 1) (u₁.outward true y) (u₀.outward true y) (f y) :=
        funext fun y => σt_symm y (f y)
      rwa [e]
    have r₀ : IsClassRealization W m₀.rel
        ((sourceSpace (x := x₀.1) c₀).sub : Set (PlaneCoord → T'.E))
        (sourceSpace (x := x₀.1) c₀).nrm := by
      have h := m₀.isRealization; rwa [hm₀] at h
    have r₁ : IsClassRealization V ms.rel
        ((sourceSpace (x := d₁) c₁).sub : Set (PlaneCoord → T'.E))
        (sourceSpace (x := d₁) c₁).nrm := by
      have h := ms.isRealization; rwa [hms] at h
    obtain ⟨es, hes⟩ := exists_iso (source_controlled (x := x₀.1) c₀)
      (source_controlled (x := d₁) c₁) σs s01 s10 r₀ r₁
    have q₀ : IsClassRealization Y n₀.rel
        ((targetSpace (x := x₀.1) c₀).sub : Set (PlaneCoord → (PlaneCoord →L[ℝ] T'.E)))
        (targetSpace (x := x₀.1) c₀).nrm := by
      have h := n₀.isRealization; rwa [hn₀] at h
    have q₁ : IsClassRealization Z mt.rel
        ((targetSpace (x := d₁) c₁).sub : Set (PlaneCoord → (PlaneCoord →L[ℝ] T'.E)))
        (targetSpace (x := d₁) c₁).nrm := by
      have h := mt.isRealization; rwa [hmt] at h
    let A : PlaneCoord → ((PlaneCoord →L[ℝ] T'.E) ≃L[ℝ] (PlaneCoord →L[ℝ] T'.E)) :=
      fun y => (ContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ PlaneCoord) (σt y))
    have A_apply : ∀ y (L : PlaneCoord →L[ℝ] T'.E) v, A y L v = σt y (L v) := fun _ _ _ => rfl
    have A_symm : ∀ y (L : PlaneCoord →L[ℝ] T'.E) v, (A y).symm L v = (σt y).symm (L v) :=
      fun _ _ _ => rfl
    have f01 : ∀ η ∈ (targetSpace (x := x₀.1) c₀).sub,
        (fun y => A y (η y)) ∈ (targetSpace (x := d₁) c₁).sub := by
      intro η hη
      obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := x₀.1)).1 hη
      refine (mem_targetCarrier_iff (x := d₁)).2 ⟨?_, ?_, fun d => t01 _ (hcomp d)⟩
      · filter_upwards [hper] with y hy
        refine ContinuousLinearMap.ext fun v => ?_
        rw [A_apply, A_apply, hy, σt_per]
      · filter_upwards [hanti] with y hy v
        have h := hy v
        show σt y (η y (planeRot v)) =
          -((show T'.E →L[ℝ] T'.E from (P₁.J (y 1)).endo (u₁.outward true y)) (σt y (η y v)))
        have h' : η y (planeRot v) =
            -((show T'.E →L[ℝ] T'.E from (P₀.J (y 1)).endo (u₀.outward true y)) (η y v)) := h
        rw [h', map_neg, σt_apply, σt_apply]
        exact congrArg Neg.neg (complexMap_J (P₀.J (y 1)) (P₁.J (y 1)) P _ _ _)
    have f10 : ∀ η ∈ (targetSpace (x := d₁) c₁).sub,
        (fun y => (A y).symm (η y)) ∈ (targetSpace (x := x₀.1) c₀).sub := by
      intro η hη
      obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := d₁)).1 hη
      refine (mem_targetCarrier_iff (x := x₀.1)).2 ⟨?_, ?_, fun d => t10 _ (hcomp d)⟩
      · filter_upwards [hper] with y hy
        refine ContinuousLinearMap.ext fun v => ?_
        rw [A_symm, A_symm, hy]
        refine (σt y).injective ?_
        rw [(σt y).apply_symm_apply, ← σt_per, (σt (y + planeDir 0)).apply_symm_apply]
      · filter_upwards [hanti] with y hy v
        show (σt y).symm (η y (planeRot v)) =
          -((show T'.E →L[ℝ] T'.E from (P₀.J (y 1)).endo (u₀.outward true y))
            ((σt y).symm (η y v)))
        have h' : η y (planeRot v) =
            -((show T'.E →L[ℝ] T'.E from (P₁.J (y 1)).endo (u₁.outward true y)) (η y v)) := hy v
        refine (σt y).injective ?_
        rw [(σt y).apply_symm_apply, h', map_neg]
        refine congrArg Neg.neg ?_
        have j := complexMap_J (P₀.J (y 1)) (P₁.J (y 1)) P (u₀.outward true y)
          (u₁.outward true y) ((σt y).symm (η y v))
        rw [← σt_apply, ← σt_apply, (σt y).apply_symm_apply] at j
        exact j.symm
    obtain ⟨et, het⟩ := exists_iso (target_controlled (x := x₀.1) c₀)
      (target_controlled (x := d₁) c₁) A f01 f10 q₀ q₁
    have same : SameNormChoiceData x₀
        (⟨d₁, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩ : FloerParameterFiber T' p' q' k' δ') c₀ c₁ :=
      ⟨rfl, fun _ => rfl, rfl, fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
    refine ⟨{
      V := V, Z := Z, ms := ms, mt := mt, σs := σs, σt := σt, es := es, et := et
      src_rep := fun w ξ h => hes w ξ h
      tgt_rep := fun w η h => ?_
      src_eq := fun y v => σs_apply y v
      tgt_eq := fun y v => σt_apply y v
      hs := by rw [hm₀, hms]; exact same
      ht := by rw [hn₀, hmt]; exact same }⟩
    have e : floerTransportForm (x₀ := x₀.1) (x := d₁) σt η = fun y => A y (η y) :=
      funext fun _ => ContinuousLinearMap.ext fun _ => rfl
    exact e ▸ het w η h
  have f : ∀ x : U, Slice P x₀ x.1 m₀ n₀ := fun x => Classical.choice (hslice x)
  refine ⟨P, hUo, hmem₀,
    { W := W, Y := Y
      toTrivialization :=
        { srcRef := m₀, tgtRef := n₀
          Ws := fun x => (f x).V, normedWs := fun x => (f x).nV, spaceWs := fun x => (f x).sV
          Ys := fun x => (f x).Z, normedYs := fun x => (f x).nZ, spaceYs := fun x => (f x).sZ
          srcModel := fun x => (f x).ms, tgtModel := fun x => (f x).mt
          srcTransport := fun x => (f x).σs, tgtTransport := fun x => (f x).σt
          srcIso := fun x => (f x).es, tgtIso := fun x => (f x).et
          src_rep := fun x => (f x).src_rep, tgt_rep := fun x => (f x).tgt_rep }
      transport := P
      inDiagNbhd := fun x y => (x.2.1 y).1
      srcTransport_eq := fun x => (f x).src_eq
      tgtTransport_eq := fun x => (f x).tgt_eq
      same_src_choice := fun x => (f x).hs
      same_tgt_choice := fun x => (f x).ht },
    rfl, hm₀, hn₀⟩

end FixedMapDomain

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
