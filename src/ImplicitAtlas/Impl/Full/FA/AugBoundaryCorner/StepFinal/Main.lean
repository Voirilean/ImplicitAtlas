/-
Proof of `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_FINAL` (`StepFinalStatement`):
for a codimension-one incidence `s0 < s1 ≤ u` and an interior point `x'` of `s0`,
combines the local face-step lemma (`Slice.lean`), the boundary-to-interior reference
value comparison (`FaceRef.lean`), and the enlargement transport theorem (`Transport.proved`)
to show that `extendMap y0` is locally closed at `x'` with interior value
`(σ * r1) ⊗ₜ d sec1 x'`.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal.FaceRef
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open scoped TensorProduct Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal

private def spaceCastHomeo {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) : C.space I ≃ₜ C.space J := by
  subst e
  exact Homeomorph.refl _

private theorem spaceCastHomeo_heq {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e : I = J) (y : C.space I) :
    HEq (spaceCastHomeo C e y) y := by
  subst e
  exact HEq.rfl

private theorem pushBdy_congr_k
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) (R : Type) [CommRing R] {t s : S} (hts : t < s)
    (K0 : KSet ↥(closedStratum SA.baseStrata t)) (K1 : KSet ↥(closedStratum SA.baseStrata s))
    (hK : ∀ z ∈ K1.1, ∀ hz : SA.baseStrata.level z.val ≤ t,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t)) ∈ K0.1)
    {k1 k2 : ℤ} (hk1 : SA.baseStrata.dim s = SA.baseStrata.dim t + k1)
    (hk2 : SA.baseStrata.dim s = SA.baseStrata.dim t + k2) (heq : k1 = k2)
    (h : GA.UnitsAt SA.atlas.lab R) (q q' : ℤ) (hq1 : q' = q + k1) (hq2 : q' = q + k2)
    (x : ((virtualRel (closedAtlas SA hv t) R h).obj K0).X q) :
    pushBdy SA hv R hts K0 K1 hK k1 hk1 h q q' hq1 x =
      pushBdy SA hv R hts K0 K1 hK k2 hk2 h q q' hq2 x := by
  subst heq
  rfl

theorem proved : StepFinalStatement := by
  intro c t s0 s1 u hlt hcodim hs1 hs0 x' hx_eq u1 u0 r1 sec1 σ hσ W1 y0 hDecomp hBdVal
  obtain ⟨ztop, hztop_res, hW1_eq⟩ := hDecomp.exists_ztop
  obtain ⟨mu1, hmu1, hLocalBd⟩ := hBdVal.exists_ref
  -- Codimension-one incidence `s0 < s1`
  have hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t s0 s1 :=
    ⟨hlt.le,
      ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace.elementary_of_codim hlt.le hcodim,
      hcodim⟩
  -- Canonical reference map `mu0` from `closedA hs0` into `(c.Atl.atlas t s0).atlas`
  let m0 : ∀ J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t s0),
      C((closedA c.data t (le_refl s0)).charts.space J,
        (c.Atl.atlas t s0).atlas.charts.space (J.image (Resolution.incIdx c.e t s0))) :=
    fun J => ⟨fun y => c.hc t s0 J y.val, (c.hc t s0 J).continuous.comp continuous_subtype_val⟩
  have eI0 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      (I.image (restrIdx c.subB.index hs0)).image (Resolution.incIdx c.e t s0) =
        I.image (cornerRefIdx c t hs0) := by
    intro I
    ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨restrIdx c.subB.index hs0 a, ⟨a, ha, rfl⟩, rfl⟩
  let mu0 : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u),
      C((closedA c.data t hs0).charts.space I,
        (c.Atl.atlas t s0).atlas.charts.space (I.image (cornerRefIdx c t hs0))) :=
    fun I =>
      ⟨fun y => spaceCastHomeo (c.Atl.atlas t s0).atlas.charts (eI0 I)
        (c.hc t s0 (I.image (restrIdx c.subB.index hs0))
          (c.data.ident.restr t s0 u hs0 I y)),
       (spaceCastHomeo (c.Atl.atlas t s0).atlas.charts (eI0 I)).continuous.comp
         ((c.hc t s0 (I.image (restrIdx c.subB.index hs0))).continuous.comp
           (c.data.ident.restr t s0 u hs0 I).continuous)⟩
  have hmu0_ext : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
      (y : (closedA c.data t hs0).charts.space I),
      HEq (mu0 I y) (m0 (I.image (restrIdx c.subB.index hs0))
        ⟨c.data.ident.restr t s0 u hs0 I ⟨y.val, y.property⟩,
          ((c.subB.atlas t s0).chartLevel _ _).property⟩) :=
    fun I y => spaceCastHomeo_heq (c.Atl.atlas t s0).atlas.charts (eI0 I) _
  have hmu0_ref : IsCornerRefMap c t hs0 mu0 := by
    intro I y hl
    exact (hmu0_ext I y).trans (c.hc_restr t s0 u hs0 I y.val y.property hl)
  -- Covering condition and dimension step on `c.subB.atlas t u`
  have hcov : ∀ v : CornerStrata c.F.toFlowCategoryDiagram t u,
      (⟨s0, hs0⟩ : CornerStrata c.F.toFlowCategoryDiagram t u) ≤ v →
      v < ⟨s1, hs1⟩ → v = ⟨s0, hs0⟩ := by
    intro v hv0 hv1
    apply Subtype.ext
    by_contra hne
    have hlt0 : s0 < v.1 := lt_of_le_of_ne hv0 (Ne.symm hne)
    have hlt1 : v.1 < s1 := hv1
    have hc1 := FModule.Strata.codim_strictAnti hlt0
    have hc2 := FModule.Strata.codim_strictAnti hlt1
    omega
  have hk_eq : ((s0.codim : ℤ) - s1.codim) = 1 := by omega
  have hk1 : (c.subB.atlas t u).baseStrata.dim ⟨s1, hs1⟩ =
      (c.subB.atlas t u).baseStrata.dim ⟨s0, hs0⟩ + 1 := by
    have := codim_dim (A := c.subB) t hlt.le hs1
    omega
  have hW1_eq' : (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
        (c.data.units t u)).app
        (pointK (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le))))).iCycles 0).hom
        W1).1 =
      σ • pushBdy (c.subB.atlas t u) (c.data.valid t u) c.R
            (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt
            (pointK (closedPt c t hs0 x'.val.val x'.val.property))
            (pointK (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le)))
            (pointK_compat _ _ _ rfl) 1 hk1 (c.data.units t u) 0 (0 + 1) (by omega)
            ((((virtualRel (closedA c.data t hs0) c.R (c.data.units t u)).obj
              (pointK (closedPt c t hs0 x'.val.val x'.val.property))).iCycles 0).hom ztop) := by
    rw [hW1_eq]
    exact congrArg (fun z => σ • z)
      (pushBdy_congr_k (c.subB.atlas t u) (c.data.valid t u) c.R hlt _ _ _
        (codim_dim t hlt.le hs1) hk1 hk_eq (c.data.units t u) 0 (0 + 1) (by omega) (by omega) _)
  -- Step 1: local face step on `closedA hs0`
  let u0_hs0 : GA.NormalProductLaws (closedA c.data t hs0) c.R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
      _ _ _ (closedA c.data t hs0) c.R
  have hRel_hs0 : IsRelValueAt (closedA c.data t hs0) c.R (c.data.units t u) u0_hs0
      (closedPt c t hs0 x'.val.val x'.val.property) ztop
      (fun I y _ hy w cc => RefValue (closedA c.data t hs0) c.R (c.Atl.atlas t s0).atlas
        (c.ω.O t s0) (c.ω.isOrientation t s0) (cornerRefIdx c t hs0) mu0 x'.val
        ((σ * r1) ⊗ₜ[ℤ] c.ω.d t s1 sec1 s0 hlt.le x'.val.val x'.val.property) I y hy w cc) := by
    rw [c.ω.boundaryReadout t s1 s0 hfi sec1 x'.val.val x'.val.property]
    exact face_step_local (c.subB.atlas t u) (c.data.valid t u) c.R
      (t := ⟨s0, hs0⟩) (s := ⟨s1, hs1⟩) hlt hcov hk1
      (c.data.units t u) (closedPt c t hs0 x'.val.val x'.val.property)
      (closedPt c t hs1 x'.val.val (x'.val.property.trans hlt.le)) rfl u0_hs0 u1 ztop σ hσ
      W1 hW1_eq' _ hLocalBd _ (fun I y _ hy w cc hRef => by
        obtain ⟨hdeg, cR0, ρ, hcc, hbd⟩ := refValue_to_refBdValue c t hlt hfi hs1 hs0
          mu0 hmu0_ref mu1 hmu1 x'.val.val x'.val.property r1 σ hσ
          (sec1 ⟨x'.val.val, x'.val.property.trans hlt.le⟩) I y hy w cc hRef
        exact ⟨hdeg, cR0, ρ, hcc, fun _ => hbd⟩)
  -- Step 2: enlargement transport from `closedA hs0` to `closedA (le_refl s0)`
  have hlevel_u : (c.subB.atlas t u).baseStrata.level
      (closedPt c t hs0 x'.val.val x'.val.property).val = ⟨s0, hs0⟩ := by
    apply Subtype.ext
    have hu : ((c.subB.atlas t u).baseStrata.level
        (closedPt c t hs0 x'.val.val x'.val.property).val).1 =
        (c.F.toFlowCategoryDiagram.stratification t).level x'.val.val := by
      change ((c.subB.atlas t u).baseStrata.level
        (⟨x'.val.val, x'.val.property.trans hs0⟩ : CornerSpace c.F.toFlowCategoryDiagram t u)).1 = _
      rw [c.subB.baseStrata_eq t u]; rfl
    have hs : ((c.subB.atlas t s0).baseStrata.level x'.val).1 =
        (c.F.toFlowCategoryDiagram.stratification t).level x'.val.val :=
      congrArg (fun B => (B.level x'.val).1) (c.subB.baseStrata_eq t s0)
    rw [hu, ← hs, hx_eq]
  have hTrans := ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved.2.1
    c.data s0 u hs0 (c.Atl.atlas t s0).atlas (c.ω.O t s0) (c.ω.isOrientation t s0)
    (c.ω.orientationCompatible t s0) (c.ω.locallyOrientable t s0)
    (Resolution.incIdx c.e t s0) m0
    (ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved.2.2.2 c t s0)
    (cornerRefIdx c t hs0) mu0 (fun _ => rfl) hmu0_ext
    (closedPt c t hs0 x'.val.val x'.val.property) x' rfl hlevel_u
    ((σ * r1) ⊗ₜ[ℤ] c.ω.d t s1 sec1 s0 hlt.le x'.val.val x'.val.property)
    u0_hs0 u0 y0 ⟨ztop, hztop_res, hRel_hs0⟩
  obtain ⟨z, hz_res, hz_val⟩ := hTrans
  exact ⟨z, hz_res, hz_val⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal
