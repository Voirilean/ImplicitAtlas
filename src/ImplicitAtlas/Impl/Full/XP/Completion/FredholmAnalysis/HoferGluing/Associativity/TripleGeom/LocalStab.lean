import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.StageCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.PatchCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Stabilization
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Periodic

/-!
# Continuous shifted stabilization family `M(τ)` inside a geometric trivialization

1. Proves `smooth_srcTransport_ratio` and `smooth_tgtTransport_ratio`: smooth local chart-coordinate
   expressions for `σs(τ₀, y) ∘ σs(τ, y)⁻¹` and `σt(τ₀, y) ∘ σt(τ, y)⁻¹` (reused by `LocalPreglue`).
2. Proves `shifted_mem_targetCarrier_triple`: shifting a compactly supported `(0,1)`-form from
   `D.mᵢ` by `cᵢ(τ)` belongs to the target carrier of `tripleStage (α τ)`.
3. Constructs `localM : unitInterval → (Aux D.n →L[ℝ] g.Y)`, proves `localM_rep` and
   `continuous_localM`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tail_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (targetModel_rel_ae_eq targetModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (exists_largeCut_choice)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family
  (floerTailNorm_zero_of_eq_zero)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords toCoords_fromCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff unitInterval ENNReal BigOperators

section TransportRatios

private lemma t2Space_of_normed_stab {E : Type*} [NormedAddCommGroup E] : T2Space E :=
  inferInstance

private def chartTangentEquiv (X : FloerCylinderInput) {T : FloerTarget} (hT : X.target = T)
    (b x : T.M) (hx : x ∈ (extChartAt T.I b).source) : T.E ≃L[ℝ] T.E := by
  subst hT
  exact
    { toLinearEquiv :=
        { toFun := X.target.fromCoords b x
          invFun := X.target.toCoords b x
          left_inv := fun v => by
            have h := toCoords_fromCoords X b ((extChartAt X.target.I b).map_source hx) v
            have hleft : (X.localChart b).symm (extChartAt X.target.I b x) = x :=
              (extChartAt X.target.I b).left_inv hx
            rw [hleft] at h
            exact h
          right_inv := fun v => by
            have hchart : x ∈ (chartAt X.target.B b).source := by
              rw [extChartAt_source] at hx; exact hx
            exact fromCoords_toCoords X b hchart v
          map_add' := map_add _
          map_smul' := map_smul _ }
      continuous_toFun := (X.target.fromCoords b x).continuous
      continuous_invFun := (X.target.toCoords b x).continuous }

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Smoothness of the chart-coordinate map `(t, s, u) ↦ J_chart(t, s, u) : T.E →L[ℝ] T.E`
for the triple-glued almost complex structure family in chart `extChartAt T.I b`. -/
private theorem contDiffOn_tripleJ_clm (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (b : T.M) :
    let c := tripleCenter L₁ L₂ L'₂ L'₁
    let hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
    let O : Set (ℝ × (ℝ × T.E)) := {w | w.2.2 ∈ (extChartAt T.I b).target}
    ContDiffOn ℝ ∞ (fun w : ℝ × (ℝ × T.E) =>
      (T.toCoords b ((extChartAt T.I b).symm w.2.2)).comp
        (((triplePath D (c w.1) (hc w.1)).J w.2.1).endo ((extChartAt T.I b).symm w.2.2) |>.comp
          (T.fromCoords b ((extChartAt T.I b).symm w.2.2)))) O := by
  haveI : T2Space T.E := t2Space_of_normed_stab
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let O : Set (ℝ × (ℝ × T.E)) := {w | w.2.2 ∈ (extChartAt T.I b).target}
  have hO : IsOpen O := (isOpen_extChartAt_target b).preimage (continuous_snd.comp continuous_snd)
  let bE : Basis (Fin (Module.finrank ℝ T.E)) ℝ T.E := Module.finBasis ℝ T.E
  let bCoord : Fin (Module.finrank ℝ T.E) → (T.E →L[ℝ] ℝ) := fun i =>
    ⟨bE.coord i, LinearMap.continuous_of_finiteDimensional (bE.coord i)⟩
  let Fclm : ℝ × (ℝ × T.E) → (T.E →L[ℝ] T.E) := fun w =>
    (T.toCoords b ((extChartAt T.I b).symm w.2.2)).comp
      ((((triplePath D (c w.1) (hc w.1)).J w.2.1).endo ((extChartAt T.I b).symm w.2.2)).comp
        (T.fromCoords b ((extChartAt T.I b).symm w.2.2)))
  -- Express `Fclm w` as a finite sum over `bE` of rank-1 maps `v ↦ (bCoord i v) • (jCoord (bE i))`.
  have hF_eq : ∀ w ∈ O, Fclm w =
      ∑ i : Fin (Module.finrank ℝ T.E),
        (bCoord i).smulRight ((triplePath D (c w.1) (hc w.1)).jCoord b (bE i) w.2) := by
    intro w hw
    ext v
    have hv : v = ∑ i, bE.coord i v • bE i := (bE.sum_repr v).symm
    have hfrom_eq : ∀ u : T.E, T.fromCoords b ((extChartAt T.I b).symm w.2.2) u =
        mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm w.2.2 u := fun u => by
      change mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm (extChartAt T.I b ((extChartAt T.I b).symm w.2.2)) u = _
      rw [(extChartAt T.I b).right_inv hw]
    conv_lhs => rw [hv]
    simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change bE.coord i v • (T.toCoords b ((extChartAt T.I b).symm w.2.2))
        ((((triplePath D (c w.1) (hc w.1)).J w.2.1).endo ((extChartAt T.I b).symm w.2.2))
          (T.fromCoords b ((extChartAt T.I b).symm w.2.2) (bE i))) =
      bE.coord i v • ((triplePath D (c w.1) (hc w.1)).jCoord b (bE i) w.2)
    congr 1
    rw [hfrom_eq]
    rfl
  -- Smoothness of `w ↦ (triplePath (c w.1)).jCoord b v w.2` on `O`.
  have hj_cd : ∀ v : T.E, ContDiffOn ℝ ∞
      (fun w : ℝ × (ℝ × T.E) => (triplePath D (c w.1) (hc w.1)).jCoord b v w.2) O := by
    intro v w₀ hw₀
    rw [contDiffWithinAt_iff_contDiffAt (hO.mem_nhds hw₀)]
    -- Prove locally via the three pieces using `tripleJ_eq_one/two/three`.
    have hO_single : IsOpen {z : ℝ × T.E | z.2 ∈ (extChartAt T.I b).target} :=
      (isOpen_extChartAt_target b).preimage continuous_snd
    have hsingle : ∀ {p' q' : FloerEnd T} (P : FloerCylinderPath T p' q'),
        ContDiffOn ℝ ∞ (P.jCoord b v) {z : ℝ × T.E | z.2 ∈ (extChartAt T.I b).target} := by
      intro p' q' P
      have hsymm : ContMDiff (𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E).tangent ∞
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm :=
        contMDiff_tangentBundleModelSpaceHomeomorph_symm
      have hpair : ContMDiff 𝓘(ℝ, ℝ × T.E) 𝓘(ℝ, T.E × T.E) ∞
          (fun w : ℝ × T.E => (w.2, v)) :=
        contDiff_snd.contMDiff.prod_mk_space contMDiff_const
      rw [show 𝓘(ℝ, T.E × T.E) = 𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E) from modelWithCornersSelf_prod] at hpair
      have hinc : ContMDiff 𝓘(ℝ, ℝ × T.E) 𝓘(ℝ, T.E).tangent ∞
          (fun w : ℝ × T.E => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm (w.2, v)) :=
        hsymm.comp hpair
      have hψ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
        (contMDiffOn_extChartAt_symm (n := ∞) b :
          ContMDiffOn 𝓘(ℝ, T.E) T.I ∞ (extChartAt T.I b).symm (extChartAt T.I b).target)
        (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
        (isOpen_extChartAt_target b).uniqueMDiffOn
      have h1 := hψ.comp (hinc.contMDiffOn (s := {z : ℝ × T.E | z.2 ∈ (extChartAt T.I b).target}))
        (fun _ hw => hw)
      have h2 := P.smoothJ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prod_mk h1)
      have hφ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
        (contMDiffOn_extChartAt (n := ∞) :
          ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I b) (chartAt T.B b).source)
        (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
        (chartAt T.B b).open_source.uniqueMDiffOn
      have h3 := hφ.comp h2 (fun _ hw => by
        have h := (extChartAt T.I b).map_target hw; rwa [extChartAt_source] at h)
      have h4 := (contMDiff_snd_tangentBundle_modelSpace T.E 𝓘(ℝ, T.E) (n := (⊤ : ℕ∞))).comp_contMDiffOn h3
      refine (contMDiffOn_iff_contDiffOn.1 h4).congr fun w hw => ?_
      have hsrc : (extChartAt T.I b).symm w.2 ∈ (chartAt T.B b).source := by
        have h := (extChartAt T.I b).map_target hw; rwa [extChartAt_source] at h
      change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) ((extChartAt T.I b).symm w.2)
          ((P.J w.1).endo ((extChartAt T.I b).symm w.2)
            (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm w.2 v)) =
        mfderivWithin T.I 𝓘(ℝ, T.E) (extChartAt T.I b) (chartAt T.B b).source
          ((extChartAt T.I b).symm w.2)
          ((P.J w.1).endo ((extChartAt T.I b).symm w.2)
            (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm (extChartAt T.I b).target w.2 v))
      rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target b) hw,
        mfderivWithin_of_isOpen (chartAt T.B b).open_source hsrc]
    have hcm12 : Continuous (fun w : ℝ × (ℝ × T.E) => ((c w.1).1 + (c w.1).2.1) / 2) :=
      (((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.add
        (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
    have hcm23 : Continuous (fun w : ℝ × (ℝ × T.E) => ((c w.1).2.1 + (c w.1).2.2) / 2) :=
      (((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous.add
        (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous).div_const 2).comp continuous_fst
    have hcs : Continuous (fun w : ℝ × (ℝ × T.E) => w.2.1) := continuous_fst.comp continuous_snd
    have mkS : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ (fun w : ℝ × (ℝ × T.E) => (w.2.1 - f w.1, w.2.2)) :=
      fun f hf => ((contDiff_fst.comp contDiff_snd).sub (hf.comp contDiff_fst)).prod
        (contDiff_snd.comp contDiff_snd)
    by_cases h1 : ((c w₀.1).1 + (c w₀.1).2.1) / 2 - 2 < w₀.2.1
    · have hg1 : ContDiffAt ℝ ∞ (D.m₁.stage.path.jCoord b v) (w₀.2.1 - (c w₀.1).1, w₀.2.2) :=
        (hsingle D.m₁.stage.path).contDiffAt (hO_single.mem_nhds hw₀)
      have hcd1 := ContDiffAt.comp w₀ hg1
        (mkS (fun t => (c t).1) (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁)).contDiffAt
      refine hcd1.congr_of_eventuallyEq ?_
      have hop : IsOpen {w : ℝ × (ℝ × T.E) | ((c w.1).1 + (c w.1).2.1) / 2 - 2 < w.2.1} :=
        isOpen_lt (hcm12.sub continuous_const) hcs
      filter_upwards [hop.mem_nhds h1] with w hw
      dsimp only [FloerCylinderPath.jCoord]
      change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) ((extChartAt T.I b).symm w.2.2)
        ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I b).symm w.2.2)
          (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm w.2.2 v)) = _
      rw [tripleJ_eq_one D (hc w.1) hw]; rfl
    · by_cases h2 : ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 - 2 < w₀.2.1
      · have hz2 : w₀.2.1 < ((c w₀.1).1 + (c w₀.1).2.1) / 2 + 2 := by linarith
        have hg2 : ContDiffAt ℝ ∞ (D.m₂.stage.path.jCoord b v) (w₀.2.1 - (c w₀.1).2.1, w₀.2.2) :=
          (hsingle D.m₂.stage.path).contDiffAt (hO_single.mem_nhds hw₀)
        have hcd2 := ContDiffAt.comp w₀ hg2
          (mkS (fun t => (c t).2.1) (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁)).contDiffAt
        refine hcd2.congr_of_eventuallyEq ?_
        have hop : IsOpen {w : ℝ × (ℝ × T.E) |
            ((c w.1).2.1 + (c w.1).2.2) / 2 - 2 < w.2.1 ∧
            w.2.1 < ((c w.1).1 + (c w.1).2.1) / 2 + 2} :=
          (isOpen_lt (hcm23.sub continuous_const) hcs).inter
            (isOpen_lt hcs (hcm12.add continuous_const))
        filter_upwards [hop.mem_nhds ⟨h2, hz2⟩] with w hw
        dsimp only [FloerCylinderPath.jCoord]
        change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) ((extChartAt T.I b).symm w.2.2)
          ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I b).symm w.2.2)
            (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm w.2.2 v)) = _
        rw [tripleJ_eq_two D (hc w.1) hw.1 hw.2]; rfl
      · have hz3 : w₀.2.1 < ((c w₀.1).2.1 + (c w₀.1).2.2) / 2 + 2 := by linarith
        have hg3 : ContDiffAt ℝ ∞ (D.m₃.stage.path.jCoord b v) (w₀.2.1 - (c w₀.1).2.2, w₀.2.2) :=
          (hsingle D.m₃.stage.path).contDiffAt (hO_single.mem_nhds hw₀)
        have hcd3 := ContDiffAt.comp w₀ hg3
          (mkS (fun t => (c t).2.2) (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁)).contDiffAt
        refine hcd3.congr_of_eventuallyEq ?_
        have hop : IsOpen {w : ℝ × (ℝ × T.E) | w.2.1 < ((c w.1).2.1 + (c w.1).2.2) / 2 + 2} :=
          isOpen_lt hcs (hcm23.add continuous_const)
        filter_upwards [hop.mem_nhds hz3] with w hw
        dsimp only [FloerCylinderPath.jCoord]
        change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) ((extChartAt T.I b).symm w.2.2)
          ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I b).symm w.2.2)
            (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm w.2.2 v)) = _
        rw [tripleJ_eq_three D (hc w.1) hw]; rfl
  have hsum_cd : ContDiffOn ℝ ∞ (fun w : ℝ × (ℝ × T.E) =>
      ∑ i : Fin (Module.finrank ℝ T.E),
        (bCoord i).smulRight ((triplePath D (c w.1) (hc w.1)).jCoord b (bE i) w.2)) O := by
    refine ContDiffOn.sum fun i _ => ?_
    let mkRank1 : T.E →L[ℝ] (T.E →L[ℝ] T.E) :=
      LinearMap.mkContinuous
        { toFun := fun u => (bCoord i).smulRight u
          map_add' := fun u₁ u₂ => by ext v; simp [smul_add]
          map_smul' := fun r u => by ext v; exact (smul_comm r (bCoord i v) u).symm }
        ‖bCoord i‖
        (fun u => by
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, norm_smul]
          calc ‖bCoord i v‖ * ‖u‖
              ≤ (‖bCoord i‖ * ‖v‖) * ‖u‖ :=
                mul_le_mul_of_nonneg_right ((bCoord i).le_opNorm v) (norm_nonneg u)
            _ = ‖bCoord i‖ * ‖u‖ * ‖v‖ := by ring)
    exact mkRank1.contDiff.comp_contDiffOn (hj_cd (bE i))
  exact hsum_cd.congr hF_eq

/-- Local `ContDiffOn ℝ ∞` expression in chart `b` for the source transport ratio
`σs(τ₀, y) ∘ σs(τ, y)⁻¹` around `(t₀, y₀)`. -/
theorem smooth_srcTransport_ratio (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    {t₀ : ℝ}
    (hV₀ : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ t₀)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t₀)).includeData ∈ V)
    (b : T.M) (y₀ : PlaneCoord)
    (hy₀_b : floerPoint (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ t₀)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t₀)) y₀ ∈ (extChartAt T.I b).source) :
    ∃ (O : Set (ℝ × PlaneCoord)) (A : ℝ → PlaneCoord → (T.E →L[ℝ] T.E)),
      IsOpen O ∧ (t₀, y₀) ∈ O ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => A z.1 z.2) O ∧
      (∀ (t : ℝ) (y : PlaneCoord) (htV : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ t)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t)).includeData ∈ V),
        (t, y) ∈ O →
        let βt : V := ⟨_, htV⟩
        let β₀ : V := ⟨_, hV₀⟩
        let u_t := floerPoint (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ t)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t)) y
        let u_0 := floerPoint (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ t₀)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t₀)) y
        let σ₀ : T.E ≃L[ℝ] T.E := g.toTrivialization.srcTransport β₀ y
        let σt : T.E ≃L[ℝ] T.E := g.toTrivialization.srcTransport βt y
        u_t ∈ (extChartAt T.I b).source ∧ u_0 ∈ (extChartAt T.I b).source ∧
        A t y = (T.toCoords b u_0).comp
          ((σ₀.toContinuousLinearMap.comp σt.symm.toContinuousLinearMap).comp
            (T.fromCoords b u_t))) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let u_a : PlaneCoord → T.M := fun y => floerPoint (tripleMap D (c a.1) (hc a.1)) y
  let u_fam : ℝ × PlaneCoord → T.M := fun z => floerPoint (tripleMap D (c z.1) (hc z.1)) z.2
  have hu_a_md : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ u_a := tripleMap_contMDiff D (c a.1) (hc a.1)
  have hu_fam_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞ u_fam :=
    tripleMap_joint_contMDiff D hL₁ hL₂ hL'₂ hL'₁
  let b₀ : T.M := u_a y₀
  have hdiag0 : (u_a y₀, u_fam (t₀, y₀)) ∈ g.transport.diagNbhd := g.inDiagNbhd ⟨_, hV₀⟩ y₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hv1, hv2, htr_cd⟩ :=
    g.transport.smooth_in_charts (u_a y₀) (u_fam (t₀, y₀)) hdiag0 b₀ b
      (mem_extChartAt_source b₀) hy₀_b
  let u1c : ℝ × PlaneCoord → T.E := fun z => extChartAt T.I b₀ (u_a z.2)
  let u2c : ℝ × PlaneCoord → T.E := fun z => extChartAt T.I b (u_fam z)
  let O1 : Set (ℝ × PlaneCoord) :=
    {z | u_a z.2 ∈ (extChartAt T.I b₀).source ∧ u_fam z ∈ (extChartAt T.I b).source ∧
         u_fam (t₀, z.2) ∈ (extChartAt T.I b).source ∧
         u1c z ∈ V₁ ∧ u2c z ∈ V₂ ∧ u2c (t₀, z.2) ∈ V₂}
  have hu1_at : ContDiffOn ℝ ∞ u1c {z | u_a z.2 ∈ (extChartAt T.I b₀).source} := by
    have hmd : ContMDiffOn 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, T.E) ∞ u1c
        {z | u_a z.2 ∈ (extChartAt T.I b₀).source} :=
      contMDiffOn_extChartAt.comp (hu_a_md.comp contDiff_snd.contMDiff).contMDiffOn
        fun _ hz => by simpa [extChartAt_source] using hz
    exact contMDiffOn_iff_contDiffOn.1 hmd
  have hu2_at : ContDiffOn ℝ ∞ u2c {z | u_fam z ∈ (extChartAt T.I b).source} := by
    have hid : ContMDiff 𝓘(ℝ, ℝ × PlaneCoord) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) ∞ id :=
      contDiff_fst.contMDiff.prod_mk contDiff_snd.contMDiff
    have hmd : ContMDiffOn 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, T.E) ∞ u2c
        {z | u_fam z ∈ (extChartAt T.I b).source} :=
      contMDiffOn_extChartAt.comp (hu_fam_md.comp hid).contMDiffOn
        fun _ hz => by simpa [extChartAt_source] using hz
    exact contMDiffOn_iff_contDiffOn.1 hmd
  have hO1_open : IsOpen O1 := by
    have ha : IsOpen {z : ℝ × PlaneCoord | u_a z.2 ∈ (extChartAt T.I b₀).source} :=
      (isOpen_extChartAt_source b₀).preimage (hu_a_md.continuous.comp continuous_snd)
    have hb : IsOpen {z : ℝ × PlaneCoord | u_fam z ∈ (extChartAt T.I b).source} :=
      (isOpen_extChartAt_source b).preimage hu_fam_md.continuous
    have hc0 : IsOpen {z : ℝ × PlaneCoord | u_fam (t₀, z.2) ∈ (extChartAt T.I b).source} :=
      (isOpen_extChartAt_source b).preimage (hu_fam_md.continuous.comp (continuous_const.prod_mk continuous_snd))
    have h1 := hu1_at.continuousOn.isOpen_inter_preimage ha hV₁
    have h2 := hu2_at.continuousOn.isOpen_inter_preimage hb hV₂
    have hconst_t0 : Continuous (fun z : ℝ × PlaneCoord => (t₀, z.2)) :=
      continuous_const.prod_mk continuous_snd
    have h3 : IsOpen ({z : ℝ × PlaneCoord | u_fam (t₀, z.2) ∈ (extChartAt T.I b).source} ∩
        (fun z : ℝ × PlaneCoord => u2c (t₀, z.2)) ⁻¹' V₂) :=
      (hu2_at.continuousOn.comp hconst_t0.continuousOn fun _ hz => hz).isOpen_inter_preimage hc0 hV₂
    have hO1_eq : O1 =
        ({z | u_a z.2 ∈ (extChartAt T.I b₀).source} ∩ u1c ⁻¹' V₁) ∩
        (({z | u_fam z ∈ (extChartAt T.I b).source} ∩ u2c ⁻¹' V₂) ∩
         ({z | u_fam (t₀, z.2) ∈ (extChartAt T.I b).source} ∩
           (fun z : ℝ × PlaneCoord => u2c (t₀, z.2)) ⁻¹' V₂)) := by
      ext z; simp only [O1, mem_inter_iff, mem_setOf_eq, mem_preimage]; tauto
    rw [hO1_eq]
    exact h1.inter (h2.inter h3)
  have hz₀_O1 : (t₀, y₀) ∈ O1 := ⟨mem_extChartAt_source b₀, hy₀_b, hy₀_b, hv1, hv2, hv2⟩
  let B : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
    let w₁ := (extChartAt T.I b₀).symm (u1c z)
    let w₂ := (extChartAt T.I b).symm (u2c z)
    (T.toCoords b w₂).comp ((g.transport.map w₁ w₂).comp (T.fromCoords b₀ w₁))
  have hB_cd : ContDiffOn ℝ ∞ B O1 :=
    htr_cd.comp ((hu1_at.mono fun _ h => h.1).prod (hu2_at.mono fun _ h => h.2.1))
      fun _ hz => ⟨hz.2.2.2.1, hz.2.2.2.2.1⟩
  have hB_eq : ∀ (t : ℝ) (y : PlaneCoord) (htV : (tripleStage D (c t) (hc t)).includeData ∈ V),
      (t, y) ∈ O1 →
      let σt : T.E ≃L[ℝ] T.E := g.toTrivialization.srcTransport ⟨_, htV⟩ y
      B (t, y) = (T.toCoords b (u_fam (t, y))).comp
        (σt.toContinuousLinearMap.comp (T.fromCoords b₀ (u_a y))) := by
    intro t y htV hmem
    have hl1 : (extChartAt T.I b₀).symm (u1c (t, y)) = u_a y :=
      (extChartAt T.I b₀).left_inv hmem.1
    have hl2 : (extChartAt T.I b).symm (u2c (t, y)) = u_fam (t, y) :=
      (extChartAt T.I b).left_inv hmem.2.1
    ext v
    dsimp only [B, ContinuousLinearMap.comp_apply]
    rw [hl1, hl2]
    congr 1
    exact (g.srcTransport_eq ⟨_, htV⟩ y _).symm
  -- At `(t₀, y₀)`, `B (t₀, y₀)` is a unit; `O := {z ∈ O1 | IsUnit (B z)}` is open and `Ring.inverse ∘ B` is `C^∞` on `O`.
  have hB0_unit : IsUnit (B (t₀, y₀)) := by
    let e1 : T.E ≃L[ℝ] T.E := chartTangentEquiv (tripleStage D (c a.1) (hc a.1)).includeData.1.raw
      rfl b₀ (u_a y₀) (mem_extChartAt_source b₀)
    let e2 : T.E ≃L[ℝ] T.E := (chartTangentEquiv (tripleStage D (c t₀) (hc t₀)).includeData.1.raw
      rfl b (u_fam (t₀, y₀)) hy₀_b).symm
    let eTot : T.E ≃L[ℝ] T.E := (e1.trans (g.toTrivialization.srcTransport ⟨_, hV₀⟩ y₀)).trans e2
    refine ⟨⟨eTot.toContinuousLinearMap, eTot.symm.toContinuousLinearMap,
      by ext v; exact eTot.apply_symm_apply v, by ext v; exact eTot.symm_apply_apply v⟩, ?_⟩
    rw [hB_eq t₀ y₀ hV₀ hz₀_O1]
    ext v; rfl
  let O : Set (ℝ × PlaneCoord) := O1 ∩ B ⁻¹' {u : T.E →L[ℝ] T.E | IsUnit u}
  have hOo : IsOpen O := hB_cd.continuousOn.isOpen_inter_preimage hO1_open Units.isOpen
  have hz₀O : (t₀, y₀) ∈ O := ⟨hz₀_O1, hB0_unit⟩
  have hO2_cd : ContDiffOn ℝ ∞ (fun z => Ring.inverse (B z)) O := by
    intro z hz
    obtain ⟨uBz, huBz⟩ := hz.2
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (B z) := by
      rw [← huBz]; exact contDiffAt_ring_inverse ℝ uBz
    exact (h1.comp z (hB_cd.contDiffAt (hO1_open.mem_nhds hz.1))).contDiffWithinAt
  let A : ℝ → PlaneCoord → (T.E →L[ℝ] T.E) := fun t y => (B (t₀, y)).comp (Ring.inverse (B (t, y)))
  have hB0_cd : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => B (t₀, z.2)) O :=
    hB_cd.comp (contDiffOn_const.prod contDiffOn_snd) fun z hz => by
      have hz1 := hz.1
      exact ⟨hz1.1, hz1.2.2.1, hz1.2.2.1, hz1.2.2.2.1, hz1.2.2.2.2.2, hz1.2.2.2.2.2⟩
  have hA_cd : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => A z.1 z.2) O :=
    hB0_cd.clm_comp hO2_cd
  refine ⟨O, A, hOo, hz₀O, hA_cd, fun t y htV htyO => ?_⟩
  have h1 := htyO.1
  refine ⟨h1.2.1, h1.2.2.1, ?_⟩
  have hBt := hB_eq t y htV h1
  have hB0 : B (t₀, y) = (T.toCoords b (u_fam (t₀, y))).comp
      (((g.toTrivialization.srcTransport ⟨_, hV₀⟩ y : T.E ≃L[ℝ] T.E).toContinuousLinearMap).comp
        (T.fromCoords b₀ (u_a y))) :=
    hB_eq t₀ y hV₀ ⟨h1.1, h1.2.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2, h1.2.2.2.2.2⟩
  -- Build the inverse of `B (t, y)` explicitly as a `CLE`.
  let e1y : T.E ≃L[ℝ] T.E := chartTangentEquiv (tripleStage D (c a.1) (hc a.1)).includeData.1.raw
    rfl b₀ (u_a y) h1.1
  let e2y : T.E ≃L[ℝ] T.E := (chartTangentEquiv (tripleStage D (c t) (hc t)).includeData.1.raw
    rfl b (u_fam (t, y)) h1.2.1).symm
  let eTot : T.E ≃L[ℝ] T.E := (e1y.trans (g.toTrivialization.srcTransport ⟨_, htV⟩ y)).trans e2y
  have hBt_eq_e : B (t, y) = eTot.toContinuousLinearMap := by rw [hBt]; ext v; rfl
  have hinv_eq : Ring.inverse (B (t, y)) = eTot.symm.toContinuousLinearMap := by
    rw [hBt_eq_e]
    let u : (T.E →L[ℝ] T.E)ˣ := ⟨eTot.toContinuousLinearMap, eTot.symm.toContinuousLinearMap,
      by ext v; exact eTot.apply_symm_apply v, by ext v; exact eTot.symm_apply_apply v⟩
    exact Ring.inverse_unit u
  dsimp only [A]
  rw [hB0, hinv_eq]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eTot,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply]
  have hcan : e1y (e1y.symm
      ((g.toTrivialization.srcTransport ⟨_, htV⟩ y).symm (e2y.symm v))) =
      (g.toTrivialization.srcTransport ⟨_, htV⟩ y).symm (e2y.symm v) :=
    e1y.apply_symm_apply _
  exact congrArg (T.toCoords b (u_fam (t₀, y))) (congrArg (g.toTrivialization.srcTransport ⟨_, hV₀⟩ y) hcan)

/-- Local `ContDiffOn ℝ ∞` expression in chart `b` for the target transport ratio
`σt(τ₀, y) ∘ σt(τ, y)⁻¹` around `(t₀, y₀)`. -/
theorem smooth_tgtTransport_ratio (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    {t₀ : ℝ}
    (hV₀ : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ t₀)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t₀)).includeData ∈ V)
    (b : T.M) (y₀ : PlaneCoord)
    (hy₀_b : floerPoint (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ t₀)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t₀)) y₀ ∈ (extChartAt T.I b).source) :
    ∃ (O : Set (ℝ × PlaneCoord)) (A : ℝ → PlaneCoord → (T.E →L[ℝ] T.E)),
      IsOpen O ∧ (t₀, y₀) ∈ O ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => A z.1 z.2) O ∧
      (∀ (t : ℝ) (y : PlaneCoord) (htV : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ t)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t)).includeData ∈ V),
        (t, y) ∈ O →
        let βt : V := ⟨_, htV⟩
        let β₀ : V := ⟨_, hV₀⟩
        let u_t := floerPoint (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ t)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t)) y
        let u_0 := floerPoint (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ t₀)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t₀)) y
        let σ₀ : T.E ≃L[ℝ] T.E := g.toTrivialization.tgtTransport β₀ y
        let σt : T.E ≃L[ℝ] T.E := g.toTrivialization.tgtTransport βt y
        u_t ∈ (extChartAt T.I b).source ∧ u_0 ∈ (extChartAt T.I b).source ∧
        A t y = (T.toCoords b u_0).comp
          ((σ₀.toContinuousLinearMap.comp σt.symm.toContinuousLinearMap).comp
            (T.fromCoords b u_t))) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let u_a : PlaneCoord → T.M := fun y => floerPoint (tripleMap D (c a.1) (hc a.1)) y
  let u_fam : ℝ × PlaneCoord → T.M := fun z => floerPoint (tripleMap D (c z.1) (hc z.1)) z.2
  have hu_a_md : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ u_a := tripleMap_contMDiff D (c a.1) (hc a.1)
  have hu_fam_md : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞ u_fam :=
    tripleMap_joint_contMDiff D hL₁ hL₂ hL'₂ hL'₁
  let b₀ : T.M := u_a y₀
  have hdiag0 : (u_a y₀, u_fam (t₀, y₀)) ∈ g.transport.diagNbhd := g.inDiagNbhd ⟨_, hV₀⟩ y₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hv1, hv2, htr_cd⟩ :=
    g.transport.smooth_in_charts (u_a y₀) (u_fam (t₀, y₀)) hdiag0 b₀ b
      (mem_extChartAt_source b₀) hy₀_b
  let u1c : ℝ × PlaneCoord → T.E := fun z => extChartAt T.I b₀ (u_a z.2)
  let u2c : ℝ × PlaneCoord → T.E := fun z => extChartAt T.I b (u_fam z)
  let O1 : Set (ℝ × PlaneCoord) :=
    {z | u_a z.2 ∈ (extChartAt T.I b₀).source ∧ u_fam z ∈ (extChartAt T.I b).source ∧
         u_fam (t₀, z.2) ∈ (extChartAt T.I b).source ∧
         u1c z ∈ V₁ ∧ u2c z ∈ V₂ ∧ u2c (t₀, z.2) ∈ V₂}
  have hu1_at : ContDiffOn ℝ ∞ u1c {z | u_a z.2 ∈ (extChartAt T.I b₀).source} := by
    have hmd : ContMDiffOn 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, T.E) ∞ u1c
        {z | u_a z.2 ∈ (extChartAt T.I b₀).source} :=
      contMDiffOn_extChartAt.comp (hu_a_md.comp contDiff_snd.contMDiff).contMDiffOn
        fun _ hz => by simpa [extChartAt_source] using hz
    exact contMDiffOn_iff_contDiffOn.1 hmd
  have hu2_at : ContDiffOn ℝ ∞ u2c {z | u_fam z ∈ (extChartAt T.I b).source} := by
    have hid : ContMDiff 𝓘(ℝ, ℝ × PlaneCoord) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) ∞ id :=
      contDiff_fst.contMDiff.prod_mk contDiff_snd.contMDiff
    have hmd : ContMDiffOn 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, T.E) ∞ u2c
        {z | u_fam z ∈ (extChartAt T.I b).source} :=
      contMDiffOn_extChartAt.comp (hu_fam_md.comp hid).contMDiffOn
        fun _ hz => by simpa [extChartAt_source] using hz
    exact contMDiffOn_iff_contDiffOn.1 hmd
  have hO1_open : IsOpen O1 := by
    have ha : IsOpen {z : ℝ × PlaneCoord | u_a z.2 ∈ (extChartAt T.I b₀).source} :=
      (isOpen_extChartAt_source b₀).preimage (hu_a_md.continuous.comp continuous_snd)
    have hb : IsOpen {z : ℝ × PlaneCoord | u_fam z ∈ (extChartAt T.I b).source} :=
      (isOpen_extChartAt_source b).preimage hu_fam_md.continuous
    have hc0 : IsOpen {z : ℝ × PlaneCoord | u_fam (t₀, z.2) ∈ (extChartAt T.I b).source} :=
      (isOpen_extChartAt_source b).preimage (hu_fam_md.continuous.comp (continuous_const.prod_mk continuous_snd))
    have h1 := hu1_at.continuousOn.isOpen_inter_preimage ha hV₁
    have h2 := hu2_at.continuousOn.isOpen_inter_preimage hb hV₂
    have hconst_t0 : Continuous (fun z : ℝ × PlaneCoord => (t₀, z.2)) :=
      continuous_const.prod_mk continuous_snd
    have h3 : IsOpen ({z : ℝ × PlaneCoord | u_fam (t₀, z.2) ∈ (extChartAt T.I b).source} ∩
        (fun z : ℝ × PlaneCoord => u2c (t₀, z.2)) ⁻¹' V₂) :=
      (hu2_at.continuousOn.comp hconst_t0.continuousOn fun _ hz => hz).isOpen_inter_preimage hc0 hV₂
    have hO1_eq : O1 =
        ({z | u_a z.2 ∈ (extChartAt T.I b₀).source} ∩ u1c ⁻¹' V₁) ∩
        (({z | u_fam z ∈ (extChartAt T.I b).source} ∩ u2c ⁻¹' V₂) ∩
         ({z | u_fam (t₀, z.2) ∈ (extChartAt T.I b).source} ∩
           (fun z : ℝ × PlaneCoord => u2c (t₀, z.2)) ⁻¹' V₂)) := by
      ext z; simp only [O1, mem_inter_iff, mem_setOf_eq, mem_preimage]; tauto
    rw [hO1_eq]
    exact h1.inter (h2.inter h3)
  have hz₀_O1 : (t₀, y₀) ∈ O1 := ⟨mem_extChartAt_source b₀, hy₀_b, hy₀_b, hv1, hv2, hv2⟩
  let B_src : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
    let w₁ := (extChartAt T.I b₀).symm (u1c z)
    let w₂ := (extChartAt T.I b).symm (u2c z)
    (T.toCoords b w₂).comp ((g.transport.map w₁ w₂).comp (T.fromCoords b₀ w₁))
  let J1 : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
    let w₂ := (extChartAt T.I b).symm (u2c z)
    (T.toCoords b w₂).comp ((((triplePath D (c z.1) (hc z.1)).J (z.2 1)).endo w₂).comp (T.fromCoords b w₂))
  let J0 : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
    let w₁ := (extChartAt T.I b₀).symm (u1c z)
    (T.toCoords b₀ w₁).comp ((((triplePath D (c a.1) (hc a.1)).J (z.2 1)).endo w₁).comp (T.fromCoords b₀ w₁))
  let B_tgt : ℝ × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
    (1 / 2 : ℝ) • (B_src z - (J1 z).comp ((B_src z).comp (J0 z)))
  have hBsrc_cd : ContDiffOn ℝ ∞ B_src O1 :=
    htr_cd.comp ((hu1_at.mono fun _ h => h.1).prod (hu2_at.mono fun _ h => h.2.1))
      fun _ hz => ⟨hz.2.2.2.1, hz.2.2.2.2.1⟩
  have hJ1_cd : ContDiffOn ℝ ∞ J1 O1 :=
    (contDiffOn_tripleJ_clm D hL₁ hL₂ hL'₂ hL'₁ b).comp
      (contDiffOn_fst.prod (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp_contDiffOn
        contDiffOn_snd).prod (hu2_at.mono fun _ h => h.2.1)))
      fun _ hz => (extChartAt T.I b).map_source hz.2.1
  have hJ0_cd : ContDiffOn ℝ ∞ J0 O1 :=
    (contDiffOn_tripleJ_clm D hL₁ hL₂ hL'₂ hL'₁ b₀).comp
      (contDiffOn_const.prod (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp_contDiffOn
        contDiffOn_snd).prod (hu1_at.mono fun _ h => h.1)))
      fun _ hz => (extChartAt T.I b₀).map_source hz.1
  have hBtgt_cd : ContDiffOn ℝ ∞ B_tgt O1 :=
    contDiffOn_const.smul (hBsrc_cd.sub (hJ1_cd.clm_comp (hBsrc_cd.clm_comp hJ0_cd)))
  have hBtgt_eq : ∀ (t : ℝ) (y : PlaneCoord) (htV : (tripleStage D (c t) (hc t)).includeData ∈ V),
      (t, y) ∈ O1 →
      let σt : T.E ≃L[ℝ] T.E := g.toTrivialization.tgtTransport ⟨_, htV⟩ y
      B_tgt (t, y) = (T.toCoords b (u_fam (t, y))).comp
        (σt.toContinuousLinearMap.comp (T.fromCoords b₀ (u_a y))) := by
    intro t y htV hmem
    have hl1 : (extChartAt T.I b₀).symm (u1c (t, y)) = u_a y := (extChartAt T.I b₀).left_inv hmem.1
    have hl2 : (extChartAt T.I b).symm (u2c (t, y)) = u_fam (t, y) := (extChartAt T.I b).left_inv hmem.2.1
    ext v
    dsimp only [B_tgt, B_src, J1, J0, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply]
    rw [hl1, hl2]
    have hcan1 : T.fromCoords b₀ (u_a y) (T.toCoords b₀ (u_a y)
        (((triplePath D (c a.1) (hc a.1)).J (y 1)).endo (u_a y) (T.fromCoords b₀ (u_a y) v))) =
        ((triplePath D (c a.1) (hc a.1)).J (y 1)).endo (u_a y) (T.fromCoords b₀ (u_a y) v) :=
      fromCoords_toCoords (tripleStage D (c a.1) (hc a.1)).includeData.1.raw b₀
        (by simpa [extChartAt_source] using hmem.1) _
    have hcan2 : T.fromCoords b (u_fam (t, y)) (T.toCoords b (u_fam (t, y))
        (g.transport.map (u_a y) (u_fam (t, y))
          (((triplePath D (c a.1) (hc a.1)).J (y 1)).endo (u_a y) (T.fromCoords b₀ (u_a y) v)))) =
        g.transport.map (u_a y) (u_fam (t, y))
          (((triplePath D (c a.1) (hc a.1)).J (y 1)).endo (u_a y) (T.fromCoords b₀ (u_a y) v)) :=
      fromCoords_toCoords (tripleStage D (c t) (hc t)).includeData.1.raw b
        (by simpa [extChartAt_source] using hmem.2.1) _
    change (1 / 2 : ℝ) •
        (T.toCoords b (u_fam (t, y)) (g.transport.map (u_a y) (u_fam (t, y)) (T.fromCoords b₀ (u_a y) v)) -
          T.toCoords b (u_fam (t, y)) (((triplePath D (c t) (hc t)).J (y 1)).endo (u_fam (t, y))
            (T.fromCoords b (u_fam (t, y)) (T.toCoords b (u_fam (t, y))
              (g.transport.map (u_a y) (u_fam (t, y))
                (T.fromCoords b₀ (u_a y) (T.toCoords b₀ (u_a y)
                  (((triplePath D (c a.1) (hc a.1)).J (y 1)).endo (u_a y) (T.fromCoords b₀ (u_a y) v))))))))) =
      T.toCoords b (u_fam (t, y))
        ((g.toTrivialization.tgtTransport ⟨(tripleStage D (c t) (hc t)).includeData, htV⟩ y)
          (T.fromCoords b₀ (u_a y) v))
    rw [hcan1, hcan2, ← map_sub, ← _root_.map_smul]
    congr 1
    exact (g.tgtTransport_eq ⟨_, htV⟩ y _).symm
  -- At `(t₀, y₀)`, `B_tgt (t₀, y₀)` is a unit.
  have hB0_unit : IsUnit (B_tgt (t₀, y₀)) := by
    let e1 : T.E ≃L[ℝ] T.E := chartTangentEquiv (tripleStage D (c a.1) (hc a.1)).includeData.1.raw
      rfl b₀ (u_a y₀) (mem_extChartAt_source b₀)
    let e2 : T.E ≃L[ℝ] T.E := (chartTangentEquiv (tripleStage D (c t₀) (hc t₀)).includeData.1.raw
      rfl b (u_fam (t₀, y₀)) hy₀_b).symm
    let eTot : T.E ≃L[ℝ] T.E := (e1.trans (g.toTrivialization.tgtTransport ⟨_, hV₀⟩ y₀)).trans e2
    refine ⟨⟨eTot.toContinuousLinearMap, eTot.symm.toContinuousLinearMap,
      by ext v; exact eTot.apply_symm_apply v, by ext v; exact eTot.symm_apply_apply v⟩, ?_⟩
    rw [hBtgt_eq t₀ y₀ hV₀ hz₀_O1]
    ext v; rfl
  let O : Set (ℝ × PlaneCoord) := O1 ∩ B_tgt ⁻¹' {u : T.E →L[ℝ] T.E | IsUnit u}
  have hOo : IsOpen O := hBtgt_cd.continuousOn.isOpen_inter_preimage hO1_open Units.isOpen
  have hz₀O : (t₀, y₀) ∈ O := ⟨hz₀_O1, hB0_unit⟩
  have hO2_cd : ContDiffOn ℝ ∞ (fun z => Ring.inverse (B_tgt z)) O := by
    intro z hz
    obtain ⟨uBz, huBz⟩ := hz.2
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (B_tgt z) := by
      rw [← huBz]; exact contDiffAt_ring_inverse ℝ uBz
    exact (h1.comp z (hBtgt_cd.contDiffAt (hO1_open.mem_nhds hz.1))).contDiffWithinAt
  let A : ℝ → PlaneCoord → (T.E →L[ℝ] T.E) := fun t y => (B_tgt (t₀, y)).comp (Ring.inverse (B_tgt (t, y)))
  have hB0_cd : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => B_tgt (t₀, z.2)) O :=
    hBtgt_cd.comp (contDiffOn_const.prod contDiffOn_snd) fun z hz => by
      have hz1 := hz.1
      exact ⟨hz1.1, hz1.2.2.1, hz1.2.2.1, hz1.2.2.2.1, hz1.2.2.2.2.2, hz1.2.2.2.2.2⟩
  have hA_cd : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => A z.1 z.2) O :=
    hB0_cd.clm_comp hO2_cd
  refine ⟨O, A, hOo, hz₀O, hA_cd, fun t y htV htyO => ?_⟩
  have h1 := htyO.1
  refine ⟨h1.2.1, h1.2.2.1, ?_⟩
  have hBt := hBtgt_eq t y htV h1
  have hB0 : B_tgt (t₀, y) = (T.toCoords b (u_fam (t₀, y))).comp
      (((g.toTrivialization.tgtTransport ⟨_, hV₀⟩ y : T.E ≃L[ℝ] T.E).toContinuousLinearMap).comp
        (T.fromCoords b₀ (u_a y))) :=
    hBtgt_eq t₀ y hV₀ ⟨h1.1, h1.2.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2, h1.2.2.2.2.2⟩
  let e1y : T.E ≃L[ℝ] T.E := chartTangentEquiv (tripleStage D (c a.1) (hc a.1)).includeData.1.raw
    rfl b₀ (u_a y) h1.1
  let e2y : T.E ≃L[ℝ] T.E := (chartTangentEquiv (tripleStage D (c t) (hc t)).includeData.1.raw
    rfl b (u_fam (t, y)) h1.2.1).symm
  let eTot : T.E ≃L[ℝ] T.E := (e1y.trans (g.toTrivialization.tgtTransport ⟨_, htV⟩ y)).trans e2y
  have hBt_eq_e : B_tgt (t, y) = eTot.toContinuousLinearMap := by rw [hBt]; ext v; rfl
  have hinv_eq : Ring.inverse (B_tgt (t, y)) = eTot.symm.toContinuousLinearMap := by
    rw [hBt_eq_e]
    let u : (T.E →L[ℝ] T.E)ˣ := ⟨eTot.toContinuousLinearMap, eTot.symm.toContinuousLinearMap,
      by ext v; exact eTot.apply_symm_apply v, by ext v; exact eTot.symm_apply_apply v⟩
    exact Ring.inverse_unit u
  dsimp only [A]
  rw [hB0, hinv_eq]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eTot,
    ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply]
  have hcan : e1y (e1y.symm
      ((g.toTrivialization.tgtTransport ⟨_, htV⟩ y).symm (e2y.symm v))) =
      (g.toTrivialization.tgtTransport ⟨_, htV⟩ y).symm (e2y.symm v) :=
    e1y.apply_symm_apply _
  exact congrArg (T.toCoords b (u_fam (t₀, y))) (congrArg (g.toTrivialization.tgtTransport ⟨_, hV₀⟩ y) hcan)

end TransportRatios

section ShiftedForms

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

private lemma isChartSobolev_zero_scalar (U : Set PlaneCoord) (m : ℕ) :
    IsChartSobolev U m 2 (fun _ : PlaneCoord => (0 : ℝ)) :=
  ⟨fun _ _ => 0, fun ab _ => ⟨chartWeakDerivWord_ae_zero U (chartDirectionWord ab) EventuallyEq.rfl,
    Memℒp.zero⟩⟩

private lemma tubeExpr_periodic_of_periodic {x : FloerOperatorDatum} (b : Bool)
    (B : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) (f : FloerAlong x.raw)
    (hf : Function.Periodic f (planeDir 0)) :
    Function.Periodic (x.raw.tubeExpr b B f) (planeDir 0) := by
  haveI := x.raw.target.σ.manifold
  intro y
  have key : ∀ (t t' : FloerTime) (q q' : x.raw.target.M) (v v' : x.raw.target.E),
      t = t' → q = q' → v = v' →
      (mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) q v : Fin B.n → ℝ) =
        mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t') q' v' := by
    rintro t _ q _ v _ rfl rfl rfl; rfl
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
    rw [e0]; exact AddCircle.coe_add_period 1 (y 0)
  have href : reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
    cases b with
    | true => rfl
    | false =>
      have e1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      simp only [reflectAt, Bool.false_eq_true, if_false, e1]; abel
  exact key _ _ _ _ _ _ ec (outward_periodic x.raw.map b y) (by rw [href]; exact hf _)

private lemma isFloerTail_of_eq_zero_on {n m : ℕ} {δ R : ℝ} {q : PlaneCoord → Fin n → ℝ}
    (hq : ∀ y ∈ endStrip R, q y = 0) : IsFloerTail m δ R q := by
  refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
  · refine chartWeakDerivWord_ae_zero (endStrip R) (chartDirectionWord ab) ?_
    filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' R).measurableSet] with y hy
    simp [hq y hy]
  · simp only [floerTailJetPow, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero,
      lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]

private lemma isLocalSobolev_congr {X : FloerCylinderInput} {m : ℕ} {f g : FloerAlong X}
    (hfg : AEEqOnPlane f g) (hf : X.IsLocalSobolev m f) : X.IsLocalSobolev m g := by
  intro P i
  refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
    m 2 ⟨by norm_num, by norm_num⟩ (fun y => P.expr f y i) (fun y => P.expr g y i) ?_ (hf P i)).1
  filter_upwards [ae_restrict_of_ae hfg] with y hy
  simp only [FloerPatch.expr, hy]

private lemma isFloerTail_of_compact_local {x : FloerOperatorDatum}
    (c : FloerNormChoice x.raw) (f : FloerAlong x.raw)
    (hper : IsPeriodicAE f) (hloc : x.raw.IsLocalSobolev (x.raw.k - 1) f)
    (R : ℝ) (hsupp : ∀ y : PlaneCoord, R ≤ |y 1| → f y = 0) (b : Bool) :
    IsFloerTail (x.raw.k - 1) x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f) := by
  set g : FloerAlong x.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
  have hgf : g =ᵐ[volume] f := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + (n : ℝ) • planeDir 0) = f y :=
      ae_all_iff.2 fun n => ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.ae_shift_int hper n
    filter_upwards [h] with y hy
    simpa only [Int.cast_smul_eq_zsmul ℝ] using hy (-⌊y 0⌋)
  have hgp : Function.Periodic g (planeDir 0) := fun y => by
    have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have hfl : ⌊(y + planeDir 0) 0⌋ = ⌊y 0⌋ + 1 := by rw [h0]; exact Int.floor_add_one (y 0)
    have hpt : y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0 =
        y + (-⌊y 0⌋ : ℤ) • planeDir 0 := by
      rw [hfl]; simp [neg_add, add_zsmul, one_zsmul]; abel
    simp only [g, hpt]
  have hg_supp : ∀ y : PlaneCoord, R ≤ |y 1| → g y = 0 := fun y hy => by
    have h1 : (y + (-⌊y 0⌋ : ℤ) • planeDir 0) 1 = y 1 := by simp [planeDir]
    exact hsupp _ (by rwa [h1])
  have hg_loc : x.raw.IsLocalSobolev (x.raw.k - 1) g := isLocalSobolev_congr hgf.symm hloc
  have hRfar : IsFloerTail (x.raw.k - 1) x.raw.δ (max c.cut (max R 0 + 1))
      (x.raw.tubeExpr b (c.tube b) g) := by
    refine isFloerTail_of_eq_zero_on fun y hy => ?_
    have hy1 : R ≤ |reflectAt b y 1| := by
      have h1 : R < y 1 := by
        have hgt : max c.cut (max R 0 + 1) < y 1 := hy
        linarith [le_max_left R 0, le_max_right c.cut (max R 0 + 1)]
      cases b with
      | true => exact le_trans h1.le (le_abs_self _)
      | false =>
        have e1 : reflectAt false y 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [e1, abs_neg]; exact le_trans h1.le (le_abs_self _)
    simp only [FloerCylinderInput.tubeExpr, hg_supp _ hy1, map_zero]
  obtain ⟨M', hM', hin⟩ := inward c b
  have hk4 : 4 ≤ x.raw.k - 1 := by have hk6 : 6 ≤ x.raw.k := x.raw.small.1; omega
  have hg_tail : IsFloerTail (x.raw.k - 1) x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) g) :=
    tail_glue x.raw.small.2.1.le hM' _ (tubeExpr_periodic_of_periodic b (c.tube b) g hgp)
      (fun z hz => tube_local hk4 (Nat.sub_le _ _) b (c.tube b) M' hin g hg_loc z hz)
      hRfar (le_max_left _ _)
  refine tail_congr ?_ hg_tail
  have hgf_ref : ∀ᵐ y : PlaneCoord, g (reflectAt b y) = f (reflectAt b y) := by
    cases b with
    | true => exact hgf
    | false =>
      have href : ∀ y : PlaneCoord, reflectAt false y = refl1 y := fun y => by
        ext i; fin_cases i
        · simp [reflectAt, planeDir, refl1_zero]
        · simp [reflectAt, planeDir, refl1_one]; ring
      simpa only [href] using refl1.measurePreserving.quasiMeasurePreserving.ae hgf
  filter_upwards [ae_restrict_of_ae hgf_ref] with y hy
  simp only [FloerCylinderInput.tubeExpr, hy]

/-- Shifting a compactly supported `(0,1)`-form from `m_src` into a `FloerStage` `stg_dst`
along `c_shift` where `(J, u)` agree on the support lands in `c_dst.targetCarrier`. -/
theorem shifted_mem_targetCarrier_stage
    {p₁ q₁ p₂ q₂ : FloerEnd T} {R_dst : ℕ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (stg_dst : FloerStage T p₂ q₂ k δ R_dst)
    (c_dst : FloerNormChoice stg_dst.includeData.1.raw)
    (c_shift : PlaneCoord)
    (η : FloerForms m_src.stage.includeData.1.raw)
    (hη : η ∈ m_src.tgt.choice.targetCarrier)
    (R : ℝ) (hR : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0)
    (O O_zero : Set PlaneCoord) (hOo : IsOpen O) (hOz : IsOpen O_zero)
    (hcov : ∀ z : PlaneCoord, z ∈ O_zero ∨ z ∈ O)
    (hzero : ∀ y ∈ O_zero, η (y + c_shift) = 0)
    (hJ : ∀ y ∈ O, stg_dst.path.J (y 1) = m_src.stage.path.J (y 1 + c_shift 1))
    (hu : ∀ y ∈ O, stg_dst.includeData.1.raw.liftMap y =
      m_src.stage.includeData.1.raw.liftMap (y + c_shift)) :
    (fun y : PlaneCoord => η (y + c_shift)) ∈ c_dst.targetCarrier := by
  haveI := T.σ.manifold
  set ηs : FloerForms stg_dst.includeData.1.raw := fun y => η (y + c_shift)
  have hper : IsPeriodicAE ηs := by
    filter_upwards [Seminorm.ae_shift c_shift hη.1] with y hy
    have heq : y + planeDir 0 + c_shift = y + c_shift + planeDir 0 := by abel
    simpa only [ηs, heq] using hy
  have hanti : AntiLinearForm stg_dst.includeData.1.raw ηs := by
    filter_upwards [Seminorm.ae_shift c_shift hη.2.1] with y hy v
    rcases hcov y with hz | hO
    · have h0 := hzero y hz
      have h0v : ηs y v = 0 := by change η (y + c_shift) v = 0; rw [h0]; rfl
      have h0r : ηs y (planeRot v) = 0 := by change η (y + c_shift) (planeRot v) = 0; rw [h0]; rfl
      rw [h0r, h0v, map_zero, neg_zero]
    · have hy' := hy v
      have hc1 : (y + c_shift) 1 = y 1 + c_shift 1 := rfl
      rw [hc1] at hy'
      change η (y + c_shift) (planeRot v) =
        -((stg_dst.path.J (y 1)).endo (stg_dst.includeData.1.raw.liftMap y)
          (η (y + c_shift) v))
      rw [hJ y hO, hu y hO]
      exact hy'
  refine ⟨hper, hanti, fun dir => ?_⟩
  have hloc : stg_dst.includeData.1.raw.IsLocalSobolev (k - 1) (fun y => ηs y (planeDir dir)) := by
    intro P j
    refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z hz => ?_
    rcases hcov z with hz0 | hzO
    · refine ⟨O_zero, hOz, hz0, ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant O_zero hOz (k - 1) 2
        ⟨by norm_num, by norm_num⟩ (fun _ => (0 : ℝ))
        (fun y => P.expr (fun w => ηs w (planeDir dir)) y j) ?_
        (isChartSobolev_zero_scalar O_zero (k - 1))).1
      filter_upwards [ae_restrict_mem hOz.measurableSet] with y hy
      have h0 : ηs y (planeDir dir) = 0 := by change η (y + c_shift) (planeDir dir) = 0; rw [hzero y hy]; rfl
      simp only [FloerPatch.expr, h0, map_zero, Pi.zero_apply]
    · have huc := outward_cont stg_dst.map true
      let b0 : T.M := P.base
      have hS : IsOpen ({y : PlaneCoord | stg_dst.map.outward true y ∈ (extChartAt T.I b0).source} ∩ O) :=
        ((isOpen_extChartAt_source b0).preimage huc).inter hOo
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨P.inPatch hz, hzO⟩
      have hclos : closedBall z (r / 2) ⊆
          {y : PlaneCoord | stg_dst.map.outward true y ∈ (extChartAt T.I b0).source} ∩ O :=
        (closedBall_subset_ball (by linarith)).trans hsub
      let P' : FloerPatch m_src.stage.includeData.1.raw :=
        { base := P.base
          dim := P.dim
          frame := P.frame
          region := ball (z + c_shift) (r / 2)
          isOpen_region := isOpen_ball
          isCompact_closure :=
            (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
              closure_ball_subset_closedBall
          inPatch := fun w hw => by
            have hw1 : w ∈ closedBall (z + c_shift) (r / 2) := closure_ball_subset_closedBall hw
            have hwc : w - c_shift ∈ closedBall z (r / 2) := by
              rw [mem_closedBall, dist_eq_norm] at hw1 ⊢
              have : w - c_shift - z = w - (z + c_shift) := by abel
              rwa [this]
            have h1 := hclos hwc
            have h2 := hu (w - c_shift) h1.2
            rw [sub_add_cancel] at h2
            change m_src.stage.includeData.1.raw.liftMap w ∈ (extChartAt T.I b0).source
            rw [← h2]; exact h1.1 }
      have hsrc : IsChartSobolev (ball (z + c_shift) (r / 2)) (k - 1) 2
          (fun w => P'.expr (fun u => η u (planeDir dir)) w j) := (hη.2.2 dir).1 P' j
      have himg : (· + c_shift) '' ball z (r / 2) = ball (z + c_shift) (r / 2) := by
        ext w; simp only [mem_image, mem_ball, dist_eq_norm]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have heq : y + c_shift - (z + c_shift) = y - z := by abel
          rwa [heq]
        · intro hw
          refine ⟨w - c_shift, ?_, sub_add_cancel w c_shift⟩
          have heq : w - c_shift - z = w - (z + c_shift) := by abel
          rwa [heq]
      rw [← himg] at hsrc
      have htr := HoferGluing.Preglue.isChartSobolev_comp_add_right hsrc
      refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2))
        isOpen_ball (k - 1) 2 ⟨by norm_num, by norm_num⟩
        (fun y => P'.expr (fun u => η u (planeDir dir)) (y + c_shift) j)
        (fun y => P.expr (fun u => ηs u (planeDir dir)) y j) ?_ htr).1
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyO : y ∈ O := (hclos (ball_subset_closedBall hy)).2
      simp only [FloerPatch.expr, P', ηs]; rw [hu y hyO]; rfl
  refine ⟨hloc, fun b => ?_⟩
  have hper_dir : IsPeriodicAE (fun y => ηs y (planeDir dir)) := by
    filter_upwards [hper] with y hy; exact congrArg (fun L => L (planeDir dir)) hy
  have hsupp_dir : ∀ y : PlaneCoord, R + |c_shift 1| ≤ |y 1| → ηs y (planeDir dir) = 0 := by
    intro y hy
    have h1 : R ≤ |(y + c_shift) 1| := by
      have hc1 : (y + c_shift) 1 = y 1 + c_shift 1 := rfl
      rw [hc1]
      have htri := abs_sub_abs_le_abs_sub (y 1) (-c_shift 1)
      simp only [sub_neg_eq_add, abs_neg] at htri
      linarith
    change η (y + c_shift) (planeDir dir) = 0
    rw [hR (y + c_shift) h1]; rfl
  exact isFloerTail_of_compact_local c_dst (fun y => ηs y (planeDir dir))
    hper_dir hloc (R + |c_shift 1|) hsupp_dir b

end ShiftedForms

section LocalStabFamily

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Single compactly supported form shifted continuously along a smooth center curve `c_piece : ℝ → ℝ`
inside a `FloerGeometricTrivialization g` yields a continuous curve `unitInterval → g.Y`. -/
private theorem exists_continuous_shifted_form
    (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    (α : unitInterval → unitInterval) (hα : Continuous α)
    (hγV : ∀ τ : unitInterval,
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData ∈ V)
    {pᵢ qᵢ : FloerEnd T} (mᵢ : FloerModelledDatum T pᵢ qᵢ k δ)
    (c_piece : ℝ → ℝ) (hc_cont : Continuous c_piece)
    (hc_bound : ∀ t : ℝ, |c_piece t| + (D.R₀ : ℝ) + 2 ≤ (tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁ : ℝ))
    (hJ_agree : ∀ (t : ℝ) (x : ℝ), |x - c_piece t| < (D.R₀ : ℝ) + 2 →
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ t)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t)).path.J x = mᵢ.stage.path.J (x - c_piece t))
    (hu_agree : ∀ (t : ℝ) (y : PlaneCoord), |y 1 - c_piece t| < (D.R₀ : ℝ) + 2 →
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ t)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t)).includeData.1.raw.liftMap y =
        mᵢ.stage.includeData.1.raw.liftMap (y - !₂[0, c_piece t]))
    (η₀ : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη₀_mem : η₀ ∈ mᵢ.tgt.choice.targetCarrier)
    (hη₀_supp : ∀ y : PlaneCoord, (D.R₀ : ℝ) ≤ |y 1| → η₀ y = 0) :
    ∃ y_curve : unitInterval → g.Y,
      Continuous y_curve ∧
      ∀ τ : unitInterval,
        let βτ : V := ⟨(tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData, hγV τ⟩
        letI := g.toTrivialization.normedYs βτ
        letI := g.toTrivialization.spaceYs βτ
        (g.toTrivialization.tgtModel βτ).rel (g.toTrivialization.tgtIso βτ (y_curve τ))
          (fun y => η₀ (y - !₂[0, c_piece (α τ).1])) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set R := tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let γ : ℝ → FloerStage T p s k δ R := fun t => tripleStage D (c t) (hc t)
  let β : unitInterval → V := fun τ => ⟨(γ (α τ).1).includeData, hγV τ⟩
  -- For each `τ`, the shifted form lies in `(tgtModel (β τ)).choice.targetCarrier`.
  have hmem_τ : ∀ τ : unitInterval,
      letI := g.toTrivialization.normedYs (β τ)
      letI := g.toTrivialization.spaceYs (β τ)
      (fun y : PlaneCoord => η₀ (y - !₂[0, c_piece (α τ).1])) ∈
        (g.toTrivialization.tgtModel (β τ)).choice.targetCarrier := by
    intro τ
    let t := (α τ).1
    let c_shift : PlaneCoord := -!₂[0, c_piece t]
    have hshift_eq : (fun y : PlaneCoord => η₀ (y - !₂[0, c_piece t])) =
        fun y => η₀ (y + c_shift) := by ext y; simp [c_shift, sub_eq_add_neg]
    rw [hshift_eq]
    refine shifted_mem_targetCarrier_stage mᵢ (γ t) (g.toTrivialization.tgtModel (β τ)).choice
      c_shift η₀ hη₀_mem (D.R₀ : ℝ) hη₀_supp
      {y | |y 1 - c_piece t| < (D.R₀ : ℝ) + 2}
      {y | (D.R₀ : ℝ) < |y 1 - c_piece t|}
      (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
      (isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const).abs)
      (fun z => if h : (D.R₀ : ℝ) < |z 1 - c_piece t| then Or.inl h else
        Or.inr (show |z 1 - c_piece t| < (D.R₀ : ℝ) + 2 by linarith [not_lt.1 h]))
      (fun y hy => hη₀_supp _ (by
        have h1 : (y + c_shift) 1 = y 1 - c_piece t := by simp [c_shift, sub_eq_add_neg]
        rw [h1]; exact hy.le))
      (fun y hy => by
        have hc1 : y 1 + c_shift 1 = y 1 - c_piece t := by simp [c_shift, sub_eq_add_neg]
        rw [hc1]; exact hJ_agree t (y 1) hy)
      (fun y hy => by
        have hsub : y + c_shift = y - !₂[0, c_piece t] := by simp [c_shift, sub_eq_add_neg]
        rw [hsub]; exact hu_agree t y hy)
  have hex : ∀ τ : unitInterval, ∃ w : g.Y,
      letI := g.toTrivialization.normedYs (β τ)
      letI := g.toTrivialization.spaceYs (β τ)
      (g.toTrivialization.tgtModel (β τ)).rel (g.toTrivialization.tgtIso (β τ) w)
        (fun y => η₀ (y - !₂[0, c_piece (α τ).1])) := by
    intro τ
    letI := g.toTrivialization.normedYs (β τ)
    letI := g.toTrivialization.spaceYs (β τ)
    obtain ⟨u, hu⟩ := (g.toTrivialization.tgtModel (β τ)).isRealization.surj _ (hmem_τ τ)
    exact ⟨(g.toTrivialization.tgtIso (β τ)).symm u, by simpa using hu⟩
  choose y_curve hy_rel using hex
  -- Prove continuity of `y_curve` at every `τ₀ : unitInterval`.
  have hcont : Continuous y_curve := by
    rw [continuous_iff_continuousAt]
    intro τ₀
    letI := g.toTrivialization.normedYs (β τ₀)
    letI := g.toTrivialization.spaceYs (β τ₀)
    let t₀ : ℝ := (α τ₀).1
    let X₀ := (γ t₀).includeData.1.raw
    have hk4 : 4 ≤ k - 1 := by have hk6 : 6 ≤ k := D.m₁.stage.small.1; omega
    -- Choose a norm choice `c_tgt` for `γ t₀` with `cut ≥ R`.
    obtain ⟨c_tgt, hc_tgt⟩ := exists_largeCut_choice (g.toTrivialization.tgtModel (β τ₀)).choice (R : ℝ)
    have hR_le_cut : (R : ℝ) ≤ c_tgt.cut := (le_max_right _ _).trans hc_tgt
    obtain ⟨Y_tgt, _, _, _, m_tgt, hm_tgt_choice⟩ := FloerModels.proved.2.1 (γ t₀).includeData.1 c_tgt
    obtain ⟨eY, heY, _⟩ := FloerModels.proved.2.2.2 (γ t₀).includeData.1
      (g.toTrivialization.Ys (β τ₀)) Y_tgt (g.toTrivialization.tgtModel (β τ₀)) m_tgt
    let isoY : g.Y ≃L[ℝ] Y_tgt := (g.toTrivialization.tgtIso (β τ₀)).trans eY
    -- It suffices to show `isoY (y_curve τ - y_curve τ₀) → 0`.
    suffices h_iso : Tendsto (fun τ : unitInterval => ‖isoY (y_curve τ - y_curve τ₀)‖) (𝓝 τ₀) (𝓝 0) by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hC_pos : 0 < ‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ + 1 := by positivity
      have h0 := Metric.tendsto_nhds.1 h_iso (ε / (‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ + 1)) (div_pos hε hC_pos)
      filter_upwards [h0] with τ hτ
      rw [dist_eq_norm]
      have hle : ‖y_curve τ - y_curve τ₀‖ ≤ ‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ * ‖isoY (y_curve τ - y_curve τ₀)‖ := by
        have heq : y_curve τ - y_curve τ₀ = isoY.symm (isoY (y_curve τ - y_curve τ₀)) :=
          (isoY.symm_apply_apply _).symm
        conv_lhs => rw [heq]
        exact isoY.symm.toContinuousLinearMap.le_opNorm _
      have hnorm : ‖isoY (y_curve τ - y_curve τ₀)‖ < ε / (‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ + 1) := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hτ
      calc ‖y_curve τ - y_curve τ₀‖
          ≤ ‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ * ‖isoY (y_curve τ - y_curve τ₀)‖ := hle
        _ ≤ (‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ + 1) * ‖isoY (y_curve τ - y_curve τ₀)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ + 1) * (ε / (‖(isoY.symm : Y_tgt →L[ℝ] g.Y)‖ + 1)) :=
            mul_lt_mul_of_pos_left hnorm hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    -- Representative of `isoY (y_curve τ)` in `m_tgt` (at `τ₀`).
    let σt : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
      fun τ y => g.toTrivialization.tgtTransport (β τ) y
    let θ : unitInterval → FloerForms X₀ := fun τ y =>
      ((σt τ₀ y : T.E →L[ℝ] T.E).comp ((σt τ y).symm : T.E →L[ℝ] T.E)).comp
        (η₀ (y - !₂[0, c_piece (α τ).1]))
    have hθ_rel : ∀ τ : unitInterval, m_tgt.rel (isoY (y_curve τ)) (θ τ) := by
      intro τ
      obtain ⟨η_ref, hη_ref⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep (y_curve τ)
      have hτ_rep := g.toTrivialization.tgt_rep (β τ) (y_curve τ) η_ref hη_ref
      have hτ₀_rep := g.toTrivialization.tgt_rep (β τ₀) (y_curve τ) η_ref hη_ref
      have hae_τ := targetModel_rel_ae_eq (g.toTrivialization.tgtModel (β τ)) hτ_rep (hy_rel τ)
      have hτ₀_θ : (g.toTrivialization.tgtModel (β τ₀)).rel
          (g.toTrivialization.tgtIso (β τ₀) (y_curve τ)) (θ τ) := by
        refine targetModel_rel_of_ae (g.toTrivialization.tgtModel (β τ₀)) hτ₀_rep ?_
        filter_upwards [hae_τ] with y hy
        ext v
        change σt τ₀ y (η_ref y v) = σt τ₀ y ((σt τ y).symm (η₀ (y - !₂[0, c_piece (α τ).1]) v))
        have hyv : σt τ y (η_ref y v) = η₀ (y - !₂[0, c_piece (α τ).1]) v :=
          congrArg (fun L : PlaneCoord →L[ℝ] T.E => L v) hy
        rw [← hyv, (σt τ y).symm_apply_apply]
      exact heY (g.toTrivialization.tgtIso (β τ₀) (y_curve τ)) (θ τ) hτ₀_θ
    -- Express `‖isoY (y_curve τ - y_curve τ₀)‖` as `c_tgt.targetNorm (θ τ - θ τ₀)`.
    have hnorm_eq : ∀ τ : unitInterval,
        ‖isoY (y_curve τ - y_curve τ₀)‖ =
          ∑ dir : Fin 2, ∑ j : Fin c_tgt.m,
            chartSobolevNormVec (c_tgt.patch j).region (k - 1) 2
              ((c_tgt.patch j).expr (fun y => (θ τ y - θ τ₀ y) (planeDir dir))) := by
      intro τ
      have hsub_rel : m_tgt.rel (isoY (y_curve τ - y_curve τ₀)) (θ τ - θ τ₀) := by
        rw [map_sub, sub_eq_add_neg, sub_eq_add_neg]
        simpa only [neg_one_smul] using m_tgt.isRealization.rel_add _ _ _ _ (hθ_rel τ)
          (m_tgt.isRealization.rel_smul (-1) _ _ (hθ_rel τ₀))
      rw [m_tgt.isRealization.norm_rep _ _ hsub_rel, hm_tgt_choice]
      unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
      refine Finset.sum_congr rfl fun dir _ => ?_
      have htail0 : ∀ b : Bool, floerTailNorm ((γ t₀).includeData.1.raw.k - 1)
          (γ t₀).includeData.1.raw.δ c_tgt.cut
          ((γ t₀).includeData.1.raw.tubeExpr b (c_tgt.tube b) (fun y => (θ τ - θ τ₀) y (planeDir dir))) = 0 := by
        intro b
        refine floerTailNorm_zero_of_eq_zero fun y hy => ?_
        have hy_abs : (R : ℝ) < |reflectAt b y 1| := by
          have hgt : c_tgt.cut < y 1 := hy
          have hpos : 0 ≤ y 1 := le_trans c_tgt.zero_le_cut hgt.le
          have habs : |reflectAt b y 1| = y 1 := by
            cases b
            · simp only [reflectAt, Bool.false_eq_true, ↓reduceIte, planeDir,
                EuclideanSpace.single_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
                Fin.isValue, mul_one]
              rw [show y 1 - 2 * y 1 = -(y 1) by ring, abs_neg, abs_of_nonneg hpos]
            · simp [reflectAt, abs_of_nonneg hpos]
          rw [habs]; exact lt_of_le_of_lt hR_le_cut hgt
        have hzero_at : ∀ τ' : unitInterval, θ τ' (reflectAt b y) (planeDir dir) = 0 := by
          intro τ'
          have h1 : (D.R₀ : ℝ) ≤ |(reflectAt b y - !₂[0, c_piece (α τ').1]) 1| := by
            have hcoord : (reflectAt b y - !₂[0, c_piece (α τ').1]) 1 = reflectAt b y 1 - c_piece (α τ').1 := by simp
            rw [hcoord]
            have htri := abs_sub_abs_le_abs_sub (reflectAt b y 1) (c_piece (α τ').1)
            have hbd := hc_bound (α τ').1
            linarith
          change σt τ₀ (reflectAt b y) ((σt τ' (reflectAt b y)).symm
            (η₀ (reflectAt b y - !₂[0, c_piece (α τ').1]) (planeDir dir))) = 0
          rw [hη₀_supp _ h1]; simp
        unfold FloerCylinderInput.tubeExpr
        dsimp only
        rw [Pi.sub_apply, ContinuousLinearMap.sub_apply, hzero_at τ, hzero_at τ₀, sub_self, map_zero]
      rw [Finset.sum_eq_zero fun b _ => htail0 b, add_zero]
      rfl
    -- It suffices to show each patch term tends to `0` as `τ → τ₀`.
    suffices hpatch_tend : ∀ (dir : Fin 2) (j : Fin c_tgt.m),
        Tendsto (fun τ : unitInterval =>
          chartSobolevNormVec (c_tgt.patch j).region (k - 1) 2
            ((c_tgt.patch j).expr (fun y => (θ τ y - θ τ₀ y) (planeDir dir)))) (𝓝 τ₀) (𝓝 0) by
      have htot := tendsto_finset_sum (Finset.univ : Finset (Fin 2)) fun dir _ =>
        tendsto_finset_sum (Finset.univ : Finset (Fin c_tgt.m)) fun j _ => hpatch_tend dir j
      simpa only [Finset.sum_const_zero] using htot.congr fun τ => (hnorm_eq τ).symm
    intro dir j
    let P := c_tgt.patch j
    -- Cover `closure P.region` by small balls on which either `θ τ = 0` or `tendsto_chartSobolevNormVec_mul_translate` applies.
    have hball_ex : ∀ y₀ ∈ closure P.region, ∃ r > 0,
        Tendsto (fun τ : unitInterval =>
          chartSobolevNormVec (P.region ∩ ball y₀ r) (k - 1) 2
            ((P.expr (fun y => (θ τ y - θ τ₀ y) (planeDir dir))))) (𝓝 τ₀) (𝓝 0) := by
      intro y₀ hy₀
      by_cases hfar : (D.R₀ : ℝ) + 1 / 2 < |y₀ 1 - c_piece t₀|
      · -- Case A: strictly outside support, so `θ τ = 0` on `ball y₀ r` for `τ` near `τ₀`.
        let r : ℝ := (|y₀ 1 - c_piece t₀| - (D.R₀ : ℝ)) / 3
        have hr_pos : 0 < r := by dsimp only [r]; linarith
        refine ⟨r, hr_pos, ?_⟩
        have hct_nhds : ∀ᶠ τ in 𝓝 τ₀, |c_piece (α τ).1 - c_piece t₀| < r := by
          have hcα : ContinuousAt (fun τ : unitInterval => c_piece (α τ).1) τ₀ :=
            (hc_cont.comp (continuous_subtype_val.comp hα)).continuousAt
          exact (Metric.tendsto_nhds.1 hcα r hr_pos).mono fun τ hτ => by rwa [Real.dist_eq] at hτ
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hct_nhds] with τ hτ
        have hzero_ball : ∀ y ∈ P.region ∩ ball y₀ r,
            P.expr (fun w => (θ τ w - θ τ₀ w) (planeDir dir)) y = 0 := by
          intro y hy
          have hy_dist : |y 1 - y₀ 1| < r := by
            have hd : ‖y - y₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy.2
            have h1 : |y 1 - y₀ 1| ≤ ‖y - y₀‖ := by
              rw [EuclideanSpace.norm_eq]
              exact Real.le_sqrt_of_sq_le (by
                rw [Fin.sum_univ_two]
                simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                nlinarith [sq_nonneg (y 0 - y₀ 0), sq_abs (y 1 - y₀ 1)])
            exact lt_of_le_of_lt h1 hd
          have hsupp1 : (D.R₀ : ℝ) ≤ |(y - !₂[0, c_piece (α τ).1]) 1| := by
            have h1 : (y - !₂[0, c_piece (α τ).1]) 1 = y 1 - c_piece (α τ).1 := by simp
            rw [h1]
            have htri1 := abs_sub_abs_le_abs_sub (y₀ 1 - c_piece t₀) (y 1 - c_piece (α τ).1)
            have htri2 : |(y₀ 1 - c_piece t₀) - (y 1 - c_piece (α τ).1)| ≤
                |y 1 - y₀ 1| + |c_piece (α τ).1 - c_piece t₀| := by
              rw [show (y₀ 1 - c_piece t₀) - (y 1 - c_piece (α τ).1) =
                -(y 1 - y₀ 1) + (c_piece (α τ).1 - c_piece t₀) by ring]
              exact (abs_add_le _ _).trans (by rw [abs_neg])
            dsimp only [r] at hτ hy_dist; linarith
          have hsupp0 : (D.R₀ : ℝ) ≤ |(y - !₂[0, c_piece t₀]) 1| := by
            have h1 : (y - !₂[0, c_piece t₀]) 1 = y 1 - c_piece t₀ := by simp
            rw [h1]
            have htri1 := abs_sub_abs_le_abs_sub (y₀ 1 - c_piece t₀) (y 1 - c_piece t₀)
            have htri2 : |(y₀ 1 - c_piece t₀) - (y 1 - c_piece t₀)| = |y 1 - y₀ 1| := by
              rw [show (y₀ 1 - c_piece t₀) - (y 1 - c_piece t₀) = -(y 1 - y₀ 1) by ring, abs_neg]
            dsimp only [r] at hy_dist; linarith
          have hz1 : θ τ y (planeDir dir) = 0 := by
            change σt τ₀ y ((σt τ y).symm (η₀ (y - !₂[0, c_piece (α τ).1]) (planeDir dir))) = 0
            rw [hη₀_supp _ hsupp1]; simp
          have hz0 : θ τ₀ y (planeDir dir) = 0 := by
            change σt τ₀ y ((σt τ₀ y).symm (η₀ (y - !₂[0, c_piece t₀]) (planeDir dir))) = 0
            rw [hη₀_supp _ hsupp0]; simp
          simp only [FloerPatch.expr, ContinuousLinearMap.sub_apply, hz1, hz0, sub_self, map_zero]
        symm
        unfold chartSobolevNormVec
        refine Finset.sum_eq_zero fun i _ => ?_
        have hae : (fun _ : PlaneCoord => (0 : ℝ)) =ᵐ[volume.restrict (P.region ∩ ball y₀ r)]
            (fun y => P.expr (fun w => (θ τ w - θ τ₀ w) (planeDir dir)) y i) := by
          filter_upwards [ae_restrict_mem (P.isOpen_region.inter isOpen_ball).measurableSet] with y hy
          exact (congrArg (fun v : Fin P.dim → ℝ => v i) (hzero_ball y hy)).symm
        have h := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant
          (P.region ∩ ball y₀ r) (P.isOpen_region.inter isOpen_ball) (k - 1) 2
          ⟨by norm_num, by norm_num⟩ _ _ hae (isChartSobolev_zero_scalar _ _)).2.2
        rw [← h]
        unfold chartSobolevNorm
        rw [HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.chartSobolevENorm_zero,
          ENNReal.zero_toReal]
      · -- Case B: `|y₀ 1 - c_piece t₀| ≤ D.R₀ + 1/2`, apply `smooth_tgtTransport_ratio` + `tendsto_chartSobolevNormVec_mul_translate`.
        have hy₀_near : |y₀ 1 - c_piece t₀| < (D.R₀ : ℝ) + 1 := by linarith
        let baseP : T.M := P.base
        obtain ⟨O_tr, A_tr, hO_tr, hty₀_O, hAtr_cd, hAtr_eq⟩ :=
          smooth_tgtTransport_ratio D hL₁ hL₂ hL'₂ hL'₁ a g (hγV τ₀) baseP y₀ (P.inPatch hy₀)
        -- Pick a small ball `ball y₀ (3 * r)` inside `{y | (t₀, y) ∈ O_tr ∧ |y 1 - c_piece t₀| < D.R₀ + 3/2 ∧ u_i(y - c_piece t₀) ∈ chart}`.
        have hO_y : IsOpen ({y : PlaneCoord | (t₀, y) ∈ O_tr} ∩
            {y : PlaneCoord | |y 1 - c_piece t₀| < (D.R₀ : ℝ) + 3 / 2} ∩
            {y : PlaneCoord | mᵢ.stage.map.outward true (y - !₂[0, c_piece t₀]) ∈
              (extChartAt T.I baseP).source}) :=
          ((hO_tr.preimage (continuous_const.prod_mk continuous_id)).inter
            (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)).inter
            ((isOpen_extChartAt_source baseP).preimage
              ((outward_cont mᵢ.stage.map true).comp (continuous_id.sub continuous_const)))
        have hy₀_Oy : y₀ ∈ {y : PlaneCoord | (t₀, y) ∈ O_tr} ∩
            {y : PlaneCoord | |y 1 - c_piece t₀| < (D.R₀ : ℝ) + 3 / 2} ∩
            {y : PlaneCoord | mᵢ.stage.map.outward true (y - !₂[0, c_piece t₀]) ∈
              (extChartAt T.I baseP).source} := by
          refine ⟨⟨hty₀_O, show |y₀ 1 - c_piece t₀| < (D.R₀ : ℝ) + 3 / 2 by linarith⟩, ?_⟩
          have hu := hu_agree t₀ y₀ (by linarith)
          change mᵢ.stage.includeData.1.raw.liftMap (y₀ - !₂[0, c_piece t₀]) ∈ (extChartAt T.I baseP).source
          rw [← hu]; exact P.inPatch hy₀
        obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 hO_y y₀ hy₀_Oy
        let r : ℝ := ρ / 4
        have hr_pos : 0 < r := by positivity
        let B : Set PlaneCoord := ball y₀ r
        let B' : Set PlaneCoord := ball y₀ (2 * r)
        let B'' : Set PlaneCoord := ball y₀ (3 * r)
        have hBB' : IsChartRelCompact B B' :=
          ⟨(isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
            closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
        have hB'B'' : IsChartRelCompact B' B'' :=
          ⟨(isCompact_closedBall y₀ (2 * r)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
            closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
        have hO_sub_B' : ({t₀} : Set ℝ) ×ˢ closure B' ⊆ O_tr := by
          rintro ⟨t, y⟩ ⟨ht, hy⟩
          rw [Set.mem_singleton_iff] at ht; subst ht
          have hyρ : y ∈ ball y₀ ρ :=
            (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by dsimp only [r]; linarith))) hy
          exact (hρ_sub hyρ).1.1
        -- Construct a `FloerPatch` on `mᵢ` over `(· - !₂[0, c_piece t₀]) '' B''`.
        let P_src : FloerPatch mᵢ.stage.includeData.1.raw :=
          { base := P.base
            dim := P.dim
            frame := P.frame
            region := (fun y => y - !₂[0, c_piece t₀]) '' B''
            isOpen_region := (Homeomorph.subRight (!₂[0, c_piece t₀])).isOpenMap _ isOpen_ball
            isCompact_closure := by
              have hcl : closure ((fun y => y - !₂[0, c_piece t₀]) '' B'') =
                  (fun y => y - !₂[0, c_piece t₀]) '' closure B'' :=
                (Homeomorph.subRight (!₂[0, c_piece t₀])).image_closure B'' |>.symm
              rw [hcl]
              exact ((isCompact_closedBall y₀ (3 * r)).of_isClosed_subset isClosed_closure
                closure_ball_subset_closedBall).image (continuous_id.sub continuous_const)
            inPatch := fun w hw => by
              have hcl : closure ((fun y => y - !₂[0, c_piece t₀]) '' B'') =
                  (fun y => y - !₂[0, c_piece t₀]) '' closure B'' :=
                (Homeomorph.subRight (!₂[0, c_piece t₀])).image_closure B'' |>.symm
              rw [hcl] at hw
              obtain ⟨y, hy, rfl⟩ := hw
              have hyρ : y ∈ ball y₀ ρ :=
                (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by dsimp only [r]; linarith))) hy
              exact (hρ_sub hyρ).2 }
        let F_src : PlaneCoord → Fin P.dim → ℝ := P_src.expr (fun z => η₀ z (planeDir dir))
        have hF_src : IsChartSobolevVec ((fun y => y - !₂[0, c_piece t₀]) '' B'') (k - 1) 2 F_src :=
          (hη₀_mem.2.2 dir).1 P_src
        -- Framed operator family `A_fr t y := P.frame ∘ A_tr t y ∘ P.frame.symm`.
        let A_fr : ℝ → PlaneCoord → ((Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ)) := fun t y =>
          P.frame.toContinuousLinearMap.comp ((A_tr t y).comp P.frame.symm.toContinuousLinearMap)
        have hAfr_cd : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => A_fr z.1 z.2) O_tr :=
          contDiffOn_const.clm_comp (hAtr_cd.clm_comp contDiffOn_const)
        obtain ⟨hsob_B, htend_B⟩ := tendsto_chartSobolevNormVec_mul_translate hk4 isOpen_ball isOpen_ball
          isOpen_ball hBB' hB'B'' hc_cont.continuousAt hF_src hO_tr hO_sub_B' hAfr_cd
        have hsob_τ := ((continuous_subtype_val.comp hα).tendsto τ₀).eventually hsob_B
        have htend_τ := htend_B.comp ((continuous_subtype_val.comp hα).tendsto τ₀)
        refine ⟨r, hr_pos, ?_⟩
        -- For `τ` near `τ₀`, `P.expr (θ τ - θ τ₀) = A_fr (α τ) (F_src (· - c_piece (α τ))) - A_fr t₀ (F_src (· - c_piece t₀))` on `P.region ∩ B`.
        have hO_tube : ∃ δ₁ > 0, ∀ t : ℝ, |t - t₀| < δ₁ → ∀ y ∈ B,
            (t, y) ∈ O_tr ∧ |y 1 - c_piece t| < (D.R₀ : ℝ) + 2 := by
          obtain ⟨U_t, _, hUt_o, _, ht₀U, hBV, hUV⟩ :=
            generalized_tube_lemma isCompact_singleton hBB'.1 hO_tr
              (fun z hz => hO_sub_B' ⟨hz.1, (closure_mono (subset_closure.trans hBB'.2)) hz.2⟩)
          obtain ⟨δ_o, hδo_pos, hδo⟩ := Metric.isOpen_iff.1 hUt_o t₀ (ht₀U rfl)
          have hct_14 : ∀ᶠ t in 𝓝 t₀, |c_piece t - c_piece t₀| < 1 / 4 :=
            (Metric.tendsto_nhds.1 hc_cont.continuousAt (1 / 4) (by norm_num)).mono
              fun _ ht => by rwa [Real.dist_eq] at ht
          obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.mem_nhds_iff.1 hct_14
          refine ⟨min δ_o δ_c, lt_min hδo_pos hδc_pos, fun t ht y hy => ⟨?_, ?_⟩⟩
          · exact hUV (Set.mk_mem_prod (hδo (by
              simpa [mem_ball, Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)))
              (hBV (subset_closure hy)))
          · have hyρ : y ∈ ball y₀ ρ := (ball_subset_ball (by dsimp only [r]; linarith)) hy
            have hy_mid : |y 1 - c_piece t₀| < (D.R₀ : ℝ) + 3 / 2 := (hρ_sub hyρ).1.2
            have hcdiff : |c_piece t - c_piece t₀| < 1 / 4 :=
              hδc (by simpa [mem_ball, Real.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _))
            have htri : |y 1 - c_piece t| ≤ |y 1 - c_piece t₀| + |c_piece t - c_piece t₀| := by
              rw [show y 1 - c_piece t = (y 1 - c_piece t₀) - (c_piece t - c_piece t₀) by ring]
              exact abs_sub _ _
            linarith
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hO_tube
        have hτ_near : ∀ᶠ τ in 𝓝 τ₀, |(α τ).1 - t₀| < δ₁ :=
          (Metric.tendsto_nhds.1 ((continuous_subtype_val.comp hα).tendsto τ₀) δ₁ hδ₁_pos).mono
            fun _ hτ => by rwa [Real.dist_eq] at hτ
        refine squeeze_zero_norm' ?_ htend_τ
        filter_upwards [hτ_near, hsob_τ] with τ hτ hsob_now
        have hnn : 0 ≤ chartSobolevNormVec (P.region ∩ B) (k - 1) 2
            (P.expr (fun y => (θ τ y - θ τ₀ y) (planeDir dir))) :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        rw [Real.norm_of_nonneg hnn]
        have hpt_eq : ∀ y ∈ P.region ∩ B,
            P.expr (fun w => (θ τ w - θ τ₀ w) (planeDir dir)) y =
              A_fr (α τ).1 y (F_src (y - !₂[0, c_piece (α τ).1])) -
                A_fr t₀ y (F_src (y - !₂[0, c_piece t₀])) := by
          intro y hy
          have h1 := hδ₁ (α τ).1 hτ y hy.2
          have h0 := hδ₁ t₀ (by simp [hδ₁_pos]) y hy.2
          have heval : ∀ (τ' : unitInterval) (hO' : ((α τ').1, y) ∈ O_tr)
              (hnear' : |y 1 - c_piece (α τ').1| < (D.R₀ : ℝ) + 2),
              A_fr (α τ').1 y (F_src (y - !₂[0, c_piece (α τ').1])) =
                P.expr (fun w => θ τ' w (planeDir dir)) y := by
            intro τ' hO' hnear'
            have hA := hAtr_eq (α τ').1 y (hγV τ') hO'
            have hu' := hu_agree (α τ').1 y hnear'
            dsimp only [A_fr, F_src, FloerPatch.expr, P_src, ContinuousLinearMap.comp_apply,
              ContinuousLinearEquiv.coe_coe]
            rw [hA.2.2]
            change P.frame (T.toCoords P.base (floerPoint (tripleMap D (c t₀) (hc t₀)) y)
              (σt τ₀ y ((σt τ' y).symm
                (T.fromCoords P.base (floerPoint (tripleMap D (c (α τ').1) (hc (α τ').1)) y)
                  (P.frame.symm (P.frame
                    (T.toCoords P.base (mᵢ.stage.includeData.1.raw.liftMap (y - !₂[0, c_piece (α τ').1]))
                      (η₀ (y - !₂[0, c_piece (α τ').1]) (planeDir dir))))))))) =
              P.frame (T.toCoords P.base (floerPoint (tripleMap D (c t₀) (hc t₀)) y)
                (σt τ₀ y ((σt τ' y).symm (η₀ (y - !₂[0, c_piece (α τ').1]) (planeDir dir)))))
            rw [P.frame.symm_apply_apply]
            have hcan : T.fromCoords P.base (floerPoint (tripleMap D (c (α τ').1) (hc (α τ').1)) y)
                (T.toCoords P.base (mᵢ.stage.includeData.1.raw.liftMap (y - !₂[0, c_piece (α τ').1]))
                  (η₀ (y - !₂[0, c_piece (α τ').1]) (planeDir dir))) =
                η₀ (y - !₂[0, c_piece (α τ').1]) (planeDir dir) := by
              rw [← hu']
              exact fromCoords_toCoords (γ (α τ').1).includeData.1.raw P.base
                (by simpa [extChartAt_source] using hA.1) _
            rw [hcan]
          rw [heval τ h1.1 h1.2, heval τ₀ h0.1 h0.2]
          simp only [FloerPatch.expr, ContinuousLinearMap.sub_apply, map_sub]
        unfold chartSobolevNormVec
        refine Finset.sum_le_sum fun i _ => ?_
        have hae : (fun y => P.expr (fun w => (θ τ w - θ τ₀ w) (planeDir dir)) y i) =ᵐ[
            volume.restrict (P.region ∩ B)]
            (fun y => (A_fr (α τ).1 y (F_src (y - !₂[0, c_piece (α τ).1])) -
              A_fr t₀ y (F_src (y - !₂[0, c_piece t₀]))) i) := by
          filter_upwards [ae_restrict_mem (P.isOpen_region.inter isOpen_ball).measurableSet] with y hy
          exact congrArg (fun v : Fin P.dim → ℝ => v i) (hpt_eq y hy)
        have hfin_B : chartSobolevENorm B (k - 1) 2
            (fun y => (A_fr (α τ).1 y (F_src (y - !₂[0, c_piece (α τ).1])) -
              A_fr t₀ y (F_src (y - !₂[0, c_piece t₀]))) i) ≠ ⊤ :=
          HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.chartSobolevENorm_ne_top_of_sobolev
            (hsob_now i)
        have hsub_mem : θ τ - θ τ₀ ∈ c_tgt.targetCarrier := by
          have h1 := m_tgt.isRealization.rep_mem _ _ (hθ_rel τ)
          have h0 := m_tgt.isRealization.rep_mem _ _ (hθ_rel τ₀)
          rw [hm_tgt_choice] at h1 h0
          exact (targetSpace c_tgt).sub.sub_mem h1 h0
        have hinv := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant
          (P.region ∩ B) (P.isOpen_region.inter isOpen_ball) (k - 1) 2
          ⟨by norm_num, by norm_num⟩ _ _ hae
          (isChartSobolev_mono Set.inter_subset_left ((hsub_mem.2.2 dir).1 P i))).2.2
        rw [hinv]
        unfold chartSobolevNorm
        refine ENNReal.toReal_mono hfin_B ?_
        unfold chartSobolevENorm chartSobolevNormPow
        refine ENNReal.rpow_le_rpow (le_iInf fun G => le_iInf fun hG => ?_) (by norm_num)
        have hG_sub : HasChartWeakJet (P.region ∩ B) (k - 1) 2 _ G := fun ab hab =>
          ⟨chartWeakDerivWord_mono Set.inter_subset_right (hG ab hab).1,
            (hG ab hab).2.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)⟩
        refine (iInf₂_le G hG_sub).trans ?_
        unfold chartJetNormPow
        exact Finset.sum_le_sum fun ab _ => lintegral_mono_set Set.inter_subset_right
    -- Finite subcover of `closure P.region`.
    choose r_y hr_y htend_y using fun y : closure P.region => hball_ex y.1 y.2
    obtain ⟨S_fin, hS_cov⟩ := P.isCompact_closure.elim_finite_subcover
      (fun y : closure P.region => ball y.1 (r_y y)) (fun _ => isOpen_ball)
      (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr_y ⟨y, hy⟩)⟩)
    have hsum_tend : Tendsto (fun τ : unitInterval =>
        ((chartMultiIndices (k - 1)).card : ℝ) *
          ∑ y ∈ S_fin, chartSobolevNormVec (P.region ∩ ball y.1 (r_y y)) (k - 1) 2
            (P.expr (fun w => (θ τ w - θ τ₀ w) (planeDir dir)))) (𝓝 τ₀) (𝓝 0) := by
      have h1 := tendsto_finset_sum S_fin fun y _ => htend_y y
      have h2 := h1.const_mul ((chartMultiIndices (k - 1)).card : ℝ)
      rw [Finset.sum_const_zero, mul_zero] at h2
      exact h2
    refine squeeze_zero_norm' ?_ hsum_tend
    refine Eventually.of_forall fun τ => ?_
    have hnn : 0 ≤ chartSobolevNormVec P.region (k - 1) 2
        (P.expr (fun w => (θ τ w - θ τ₀ w) (planeDir dir))) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg hnn]
    have hsub_mem : θ τ - θ τ₀ ∈ c_tgt.targetCarrier := by
      have h1 := m_tgt.isRealization.rep_mem _ _ (hθ_rel τ)
      have h0 := m_tgt.isRealization.rep_mem _ _ (hθ_rel τ₀)
      rw [hm_tgt_choice] at h1 h0
      exact (targetSpace c_tgt).sub.sub_mem h1 h0
    refine chartSobolevNormVec_le_sum_cover P.isOpen_region ((hsub_mem.2.2 dir).1 P)
      S_fin (fun y => P.region ∩ ball y.1 (r_y y))
      (fun _ _ => P.isOpen_region.inter isOpen_ball) (fun _ _ => Set.inter_subset_left) ?_
    intro z hz
    obtain ⟨y, hyS, hzy⟩ := Set.mem_iUnion₂.1 (hS_cov (subset_closure hz))
    exact Set.mem_iUnion₂.2 ⟨y, hyS, ⟨hz, hzy⟩⟩
  exact ⟨y_curve, hcont, hy_rel⟩

private lemma targetModel_rel_finset_sum {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {ι : Type*} (s : Finset ι) (y : ι → Y) (η : ι → FloerForms x.raw)
    (h : ∀ i ∈ s, m.rel (y i) (η i)) :
    m.rel (∑ i ∈ s, y i) (∑ i ∈ s, η i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    obtain ⟨η₀, hη₀⟩ := m.isRealization.exists_rep (0 : Y)
    simpa only [zero_smul] using m.isRealization.rel_smul (0 : ℝ) 0 η₀ hη₀
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact m.isRealization.rel_add _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma continuous_smulRight_curve {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Type*} [TopologicalSpace A]
    (φ : X →L[ℝ] ℝ) {f : A → Y} (hf : Continuous f) :
    Continuous (fun a : A => φ.smulRight (f a)) := by
  let L : Y →L[ℝ] (X →L[ℝ] Y) :=
    LinearMap.mkContinuous
      { toFun := fun u => φ.smulRight u
        map_add' := fun u₁ u₂ => by ext v; simp [smul_add]
        map_smul' := fun r u => by ext v; exact (smul_comm r (φ v) u).symm }
      ‖φ‖
      (fun u => by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖φ v‖ * ‖u‖ ≤ (‖φ‖ * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right (φ.le_opNorm v) (norm_nonneg u)
          _ = ‖φ‖ * ‖u‖ * ‖v‖ := by ring)
  exact L.continuous.comp hf

/-- Continuous local stabilization family `M : unitInterval → (Aux D.n →L[ℝ] g.Y)` inside a single
`FloerGeometricTrivialization g`, realizing the shifted sum of `D.C₁.L`, `D.C₂.L`, `D.C₃.L`. -/
theorem exists_localM (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    (α : unitInterval → unitInterval) (hα : Continuous α)
    (hγV : ∀ τ : unitInterval,
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData ∈ V) :
    ∃ M : unitInterval → (Aux D.n →L[ℝ] g.Y),
      Continuous M ∧
      ∀ (τ : unitInterval) (a₁ : Aux D.C₁.n) (a₂ : Aux D.C₂.n) (a₃ : Aux D.C₃.n)
        (η₁ η₂ η₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        D.m₁.tgt.rel (D.C₁.L a₁) η₁ → D.m₂.tgt.rel (D.C₂.L a₂) η₂ → D.m₃.tgt.rel (D.C₃.L a₃) η₃ →
        let βτ : V := ⟨(tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData, hγV τ⟩
        letI := g.toTrivialization.normedYs βτ
        letI := g.toTrivialization.spaceYs βτ
        ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
          (g.toTrivialization.tgtModel βτ).rel
            (g.toTrivialization.tgtIso βτ (M τ (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃))))) η ∧
          AEEqOnPlane η (fun y =>
            η₁ (y - !₂[0, (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1).1]) +
            η₂ (y - !₂[0, (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1).2.1]) +
            η₃ (y - !₂[0, (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1).2.2])) := by
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let β : unitInterval → V := fun τ => ⟨(tripleStage D (c (α τ).1) (hc (α τ).1)).includeData, hγV τ⟩
  -- Piece 1 basis representatives and continuous curves.
  choose η₁_b hη₁_rel hη₁_supp using fun i : Fin D.C₁.n => D.hSupp₁ (Pi.single i (1 : ℝ))
  have hy₁_ex : ∀ i : Fin D.C₁.n, ∃ y : unitInterval → g.Y, Continuous y ∧
      ∀ τ : unitInterval,
        letI := g.toTrivialization.normedYs (β τ)
        letI := g.toTrivialization.spaceYs (β τ)
        (g.toTrivialization.tgtModel (β τ)).rel (g.toTrivialization.tgtIso (β τ) (y τ))
          (fun w => η₁_b i (w - !₂[0, (c (α τ).1).1])) := fun i =>
    exists_continuous_shifted_form D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV D.m₁
      (fun t => (c t).1) (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous
      (fun t => by linarith [(hc t).bound₁])
      (fun t x hx => by
        have hx' : ((c t).1 + (c t).2.1) / 2 - 2 < x := by
          have := (hc t).gap₁₂; have := (abs_lt.1 hx).1; linarith
        exact tripleJ_eq_one D (hc t) hx')
      (fun t w hw => by
        have hw' : ((c t).1 + (c t).2.1) / 2 - 2 < w 1 := by
          have := (hc t).gap₁₂; have := (abs_lt.1 hw).1; linarith
        change tripleU D (c t) ((w 0 : FloerTime), w 1) =
          D.m₁.stage.map.u (((w - !₂[0, (c t).1]) 0 : FloerTime), (w - !₂[0, (c t).1]) 1)
        have h0 : (w - !₂[0, (c t).1]) 0 = w 0 := by simp
        have h1 : (w - !₂[0, (c t).1]) 1 = w 1 - (c t).1 := by simp
        rw [h0, h1]
        exact tripleU_eq_one D (hc t) (w 0 : FloerTime) hw')
      (η₁_b i) (D.m₁.tgt.isRealization.rep_mem _ _ (hη₁_rel i)) (hη₁_supp i)
  choose y₁ hy₁_cont hy₁_rel using hy₁_ex
  -- Piece 2 basis representatives and continuous curves.
  choose η₂_b hη₂_rel hη₂_supp using fun j : Fin D.C₂.n => D.hSupp₂ (Pi.single j (1 : ℝ))
  have hy₂_ex : ∀ j : Fin D.C₂.n, ∃ y : unitInterval → g.Y, Continuous y ∧
      ∀ τ : unitInterval,
        letI := g.toTrivialization.normedYs (β τ)
        letI := g.toTrivialization.spaceYs (β τ)
        (g.toTrivialization.tgtModel (β τ)).rel (g.toTrivialization.tgtIso (β τ) (y τ))
          (fun w => η₂_b j (w - !₂[0, (c (α τ).1).2.1])) := fun j =>
    exists_continuous_shifted_form D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV D.m₂
      (fun t => (c t).2.1) (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous
      (fun t => by linarith [(hc t).bound₂])
      (fun t x hx => by
        have h1 : ((c t).2.1 + (c t).2.2) / 2 - 2 < x := by
          have := (hc t).gap₂₃; have := (abs_lt.1 hx).1; linarith
        have h2 : x < ((c t).1 + (c t).2.1) / 2 + 2 := by
          have := (hc t).gap₁₂; have := (abs_lt.1 hx).2; linarith
        exact tripleJ_eq_two D (hc t) h1 h2)
      (fun t w hw => by
        have h1 : ((c t).2.1 + (c t).2.2) / 2 - 2 < w 1 := by
          have := (hc t).gap₂₃; have := (abs_lt.1 hw).1; linarith
        have h2 : w 1 < ((c t).1 + (c t).2.1) / 2 + 2 := by
          have := (hc t).gap₁₂; have := (abs_lt.1 hw).2; linarith
        change tripleU D (c t) ((w 0 : FloerTime), w 1) =
          D.m₂.stage.map.u (((w - !₂[0, (c t).2.1]) 0 : FloerTime), (w - !₂[0, (c t).2.1]) 1)
        have ha0 : (w - !₂[0, (c t).2.1]) 0 = w 0 := by simp
        have ha1 : (w - !₂[0, (c t).2.1]) 1 = w 1 - (c t).2.1 := by simp
        rw [ha0, ha1]
        exact tripleU_eq_two D (hc t) (w 0 : FloerTime) h1 h2)
      (η₂_b j) (D.m₂.tgt.isRealization.rep_mem _ _ (hη₂_rel j)) (hη₂_supp j)
  choose y₂ hy₂_cont hy₂_rel using hy₂_ex
  -- Piece 3 basis representatives and continuous curves.
  choose η₃_b hη₃_rel hη₃_supp using fun l : Fin D.C₃.n => D.hSupp₃ (Pi.single l (1 : ℝ))
  have hy₃_ex : ∀ l : Fin D.C₃.n, ∃ y : unitInterval → g.Y, Continuous y ∧
      ∀ τ : unitInterval,
        letI := g.toTrivialization.normedYs (β τ)
        letI := g.toTrivialization.spaceYs (β τ)
        (g.toTrivialization.tgtModel (β τ)).rel (g.toTrivialization.tgtIso (β τ) (y τ))
          (fun w => η₃_b l (w - !₂[0, (c (α τ).1).2.2])) := fun l =>
    exists_continuous_shifted_form D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV D.m₃
      (fun t => (c t).2.2) (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous
      (fun t => by linarith [(hc t).bound₃])
      (fun t x hx => by
        have hx' : x < ((c t).2.1 + (c t).2.2) / 2 + 2 := by
          have := (hc t).gap₂₃; have := (abs_lt.1 hx).2; linarith
        exact tripleJ_eq_three D (hc t) hx')
      (fun t w hw => by
        have hw' : w 1 < ((c t).2.1 + (c t).2.2) / 2 + 2 := by
          have := (hc t).gap₂₃; have := (abs_lt.1 hw).2; linarith
        change tripleU D (c t) ((w 0 : FloerTime), w 1) =
          D.m₃.stage.map.u (((w - !₂[0, (c t).2.2]) 0 : FloerTime), (w - !₂[0, (c t).2.2]) 1)
        have h0 : (w - !₂[0, (c t).2.2]) 0 = w 0 := by simp
        have h1 : (w - !₂[0, (c t).2.2]) 1 = w 1 - (c t).2.2 := by simp
        rw [h0, h1]
        exact tripleU_eq_three D (hc t) (w 0 : FloerTime) hw')
      (η₃_b l) (D.m₃.tgt.isRealization.rep_mem _ _ (hη₃_rel l)) (hη₃_supp l)
  choose y₃ hy₃_cont hy₃_rel using hy₃_ex
  -- Coordinate functionals on `Aux D.n` matching `(tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n).symm`.
  let coord₁ : Fin D.C₁.n → (Aux D.n →L[ℝ] ℝ) := fun i =>
    ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd (D.C₂.n + D.C₃.n) i)
  let coord₂ : Fin D.C₂.n → (Aux D.n →L[ℝ] ℝ) := fun j =>
    ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd D.C₁.n (Fin.castAdd D.C₃.n j))
  let coord₃ : Fin D.C₃.n → (Aux D.n →L[ℝ] ℝ) := fun l =>
    ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd D.C₁.n (Fin.natAdd D.C₂.n l))
  let M : unitInterval → (Aux D.n →L[ℝ] g.Y) := fun τ =>
    (∑ i : Fin D.C₁.n, (coord₁ i).smulRight (y₁ i τ)) +
    (∑ j : Fin D.C₂.n, (coord₂ j).smulRight (y₂ j τ)) +
    (∑ l : Fin D.C₃.n, (coord₃ l).smulRight (y₃ l τ))
  have hM_cont : Continuous M :=
    ((continuous_finset_sum _ fun i _ => continuous_smulRight_curve (coord₁ i) (hy₁_cont i)).add
      (continuous_finset_sum _ fun j _ => continuous_smulRight_curve (coord₂ j) (hy₂_cont j))).add
      (continuous_finset_sum _ fun l _ => continuous_smulRight_curve (coord₃ l) (hy₃_cont l))
  refine ⟨M, hM_cont, ?_⟩
  intro τ a₁ a₂ a₃ η₁ η₂ η₃ hrel₁ hrel₂ hrel₃
  letI := g.toTrivialization.normedYs (β τ)
  letI := g.toTrivialization.spaceYs (β τ)
  have hM_eval : M τ (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃))) =
      (∑ i : Fin D.C₁.n, a₁ i • y₁ i τ) +
      (∑ j : Fin D.C₂.n, a₂ j • y₂ j τ) +
      (∑ l : Fin D.C₃.n, a₃ l • y₃ l τ) := by
    dsimp only [M]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, coord₁, coord₂, coord₃, ContinuousLinearMap.proj_apply]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [tripleAuxJoin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.addCases_left]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [tripleAuxJoin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.addCases_right, Fin.addCases_left]
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp only [tripleAuxJoin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.addCases_right]
  let η_sum : PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
    (∑ i : Fin D.C₁.n, a₁ i • fun w => η₁_b i (w - !₂[0, (c (α τ).1).1])) +
    (∑ j : Fin D.C₂.n, a₂ j • fun w => η₂_b j (w - !₂[0, (c (α τ).1).2.1])) +
    (∑ l : Fin D.C₃.n, a₃ l • fun w => η₃_b l (w - !₂[0, (c (α τ).1).2.2]))
  refine ⟨η_sum, ?_, ?_⟩
  · rw [hM_eval, map_add, map_add, map_sum, map_sum, map_sum]
    refine (g.toTrivialization.tgtModel (β τ)).isRealization.rel_add _ _ _ _
      ((g.toTrivialization.tgtModel (β τ)).isRealization.rel_add _ _ _ _
        (targetModel_rel_finset_sum _ _ _ _ fun i _ => by
          rw [_root_.map_smul]
          exact (g.toTrivialization.tgtModel (β τ)).isRealization.rel_smul _ _ _ (hy₁_rel i τ))
        (targetModel_rel_finset_sum _ _ _ _ fun j _ => by
          rw [_root_.map_smul]
          exact (g.toTrivialization.tgtModel (β τ)).isRealization.rel_smul _ _ _ (hy₂_rel j τ)))
      (targetModel_rel_finset_sum _ _ _ _ fun l _ => by
        rw [_root_.map_smul]
        exact (g.toTrivialization.tgtModel (β τ)).isRealization.rel_smul _ _ _ (hy₃_rel l τ))
  · -- Show `η₁ =ᵐ ∑ i, a₁ i • η₁_b i` etc., then translate each `=ᵐ`.
    have hae₁ : (∑ i : Fin D.C₁.n, a₁ i • η₁_b i) =ᵐ[volume] η₁ := by
      have ha₁ : a₁ = ∑ i : Fin D.C₁.n, a₁ i • (Pi.single i (1 : ℝ) : Aux D.C₁.n) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hrel_s : D.m₁.tgt.rel (D.C₁.L a₁) (∑ i : Fin D.C₁.n, a₁ i • η₁_b i) := by
        conv_lhs => rw [ha₁]
        rw [map_sum]
        exact targetModel_rel_finset_sum D.m₁.tgt _ _ _ fun i _ => by
          rw [_root_.map_smul]
          exact D.m₁.tgt.isRealization.rel_smul _ _ _ (hη₁_rel i)
      exact targetModel_rel_ae_eq D.m₁.tgt hrel_s hrel₁
    have hae₂ : (∑ j : Fin D.C₂.n, a₂ j • η₂_b j) =ᵐ[volume] η₂ := by
      have ha₂ : a₂ = ∑ j : Fin D.C₂.n, a₂ j • (Pi.single j (1 : ℝ) : Aux D.C₂.n) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hrel_s : D.m₂.tgt.rel (D.C₂.L a₂) (∑ j : Fin D.C₂.n, a₂ j • η₂_b j) := by
        conv_lhs => rw [ha₂]
        rw [map_sum]
        exact targetModel_rel_finset_sum D.m₂.tgt _ _ _ fun j _ => by
          rw [_root_.map_smul]
          exact D.m₂.tgt.isRealization.rel_smul _ _ _ (hη₂_rel j)
      exact targetModel_rel_ae_eq D.m₂.tgt hrel_s hrel₂
    have hae₃ : (∑ l : Fin D.C₃.n, a₃ l • η₃_b l) =ᵐ[volume] η₃ := by
      have ha₃ : a₃ = ∑ l : Fin D.C₃.n, a₃ l • (Pi.single l (1 : ℝ) : Aux D.C₃.n) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hrel_s : D.m₃.tgt.rel (D.C₃.L a₃) (∑ l : Fin D.C₃.n, a₃ l • η₃_b l) := by
        conv_lhs => rw [ha₃]
        rw [map_sum]
        exact targetModel_rel_finset_sum D.m₃.tgt _ _ _ fun l _ => by
          rw [_root_.map_smul]
          exact D.m₃.tgt.isRealization.rel_smul _ _ _ (hη₃_rel l)
      exact targetModel_rel_ae_eq D.m₃.tgt hrel_s hrel₃
    have htr₁ := (measurePreserving_sub_right volume (!₂[0, (c (α τ).1).1])).quasiMeasurePreserving.ae_eq_comp hae₁
    have htr₂ := (measurePreserving_sub_right volume (!₂[0, (c (α τ).1).2.1])).quasiMeasurePreserving.ae_eq_comp hae₂
    have htr₃ := (measurePreserving_sub_right volume (!₂[0, (c (α τ).1).2.2])).quasiMeasurePreserving.ae_eq_comp hae₃
    filter_upwards [htr₁, htr₂, htr₃] with y h1 h2 h3
    change ((∑ i : Fin D.C₁.n, a₁ i • fun w => η₁_b i (w - !₂[0, (c (α τ).1).1])) y +
      (∑ j : Fin D.C₂.n, a₂ j • fun w => η₂_b j (w - !₂[0, (c (α τ).1).2.1])) y +
      (∑ l : Fin D.C₃.n, a₃ l • fun w => η₃_b l (w - !₂[0, (c (α τ).1).2.2])) y) = _
    dsimp only [Function.comp_apply] at h1 h2 h3
    simp only [Finset.sum_apply, Pi.smul_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]

end LocalStabFamily

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
