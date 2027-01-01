import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.FrameSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet

/-!
# Auxiliary Lemmas for Regular-Point Local `W^{k,2}` Regularity

Provides `toRiem_chart_symm_bijective` (invertibility of the differential of the normalization
chart map) and `patch_field_sobolevLoc` (extracting local `W^{k,2}` and continuity on every
core/neck/end patch `P : Patch g` from `w.SpacesAt p` and `Fibres.Pieces.Basic.proved`).
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

lemma isSobolevExponent_two : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, ENNReal.ofNat_lt_top⟩

/-- The differential of `toRiem g p ∘ (B.bundle.S.chart a).symm` is bijective on the chart target. -/
lemma toRiem_chart_symm_bijective {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target) :
    Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y₀) := by
  let f : PlaneCoord → g.D.Riem p := fun u => toRiem g p ((B.bundle.S.chart a).symm u)
  let h : g.D.Riem p → PlaneCoord := fun z => B.bundle.S.chart a ((g.D.S.P.norm (g.D.base p)).symm z)
  have hf_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y₀ :=
    ((toRiem_chart_symm_contMDiffOn B a).contMDiffAt
      ((B.bundle.S.isOpen_target a).mem_nhds hy₀)).mdifferentiableAt (by simp)
  have hns_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g.D.S.P.norm (g.D.base p)).symm :=
    contMDiffOn_univ.mp (contMDiffOn_real_of_complex
      (g.D.S.P.norm (g.D.base p)).symm.contMDiff.contMDiffOn)
  have hz₀_src : (B.bundle.S.chart a).symm y₀ ∈ (B.bundle.S.chart a).source :=
    (B.bundle.S.chart a).map_target hy₀
  have hfz₀ : (g.D.S.P.norm (g.D.base p)).symm (f y₀) = (B.bundle.S.chart a).symm y₀ :=
    (g.D.S.P.norm (g.D.base p)).symm_apply_apply _
  have hh_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) h (f y₀) := by
    have hch_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart a)
        ((g.D.S.P.norm (g.D.base p)).symm (f y₀)) := by
      rw [hfz₀]
      exact (chart_contMDiffOn B a).contMDiffAt ((B.chart_holo a).1.mem_nhds hz₀_src)
    exact (hch_at.comp (f y₀) (hns_sm.contMDiffAt)).mdifferentiableAt (by simp)
  have hleft_ev : (h ∘ f) =ᶠ[𝓝 y₀] id := by
    filter_upwards [(B.bundle.S.isOpen_target a).mem_nhds hy₀] with u hu
    simp only [Function.comp_apply, id_eq, h, f, toRiem,
      (g.D.S.P.norm (g.D.base p)).symm_apply_apply, (B.bundle.S.chart a).right_inv hu]
  have hright_ev : (f ∘ h) =ᶠ[𝓝 (f y₀)] id := by
    have hopen : IsOpen ((g.D.S.P.norm (g.D.base p)).symm ⁻¹' (B.bundle.S.chart a).source) :=
      (B.chart_holo a).1.preimage hns_sm.continuous
    have hmem : f y₀ ∈ (g.D.S.P.norm (g.D.base p)).symm ⁻¹' (B.bundle.S.chart a).source := by
      simpa [hfz₀] using hz₀_src
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [Function.comp_apply, id_eq, f, h, toRiem,
      (B.bundle.S.chart a).left_inv hz, (g.D.S.P.norm (g.D.base p)).apply_symm_apply]
  have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) h (f y₀)).comp
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y₀) = ContinuousLinearMap.id ℝ PlaneCoord := by
    rw [← mfderiv_comp y₀ hh_md hf_md, hleft_ev.mfderiv_eq, mfderiv_id]; rfl
  have hhf : h (f y₀) = y₀ := by
    simp only [h, f, toRiem, (g.D.S.P.norm (g.D.base p)).symm_apply_apply,
      (B.bundle.S.chart a).right_inv hy₀]
  have h2 : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y₀).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) h (f y₀)) = ContinuousLinearMap.id ℝ ℂ := by
    have hcomp := mfderiv_comp (f y₀) (by rwa [hhf] : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f (h (f y₀))) hh_md
    rw [hhf] at hcomp
    rw [← hcomp, hright_ev.mfderiv_eq, mfderiv_id]; rfl
  exact ⟨Function.LeftInverse.injective (fun v => congrArg (fun L => L v) h1),
    Function.RightInverse.surjective (fun v => congrArg (fun L => L v) h2)⟩

/-- On any patch `P : Patch g`, `w.fld p x` read in `frame g p P` is continuous and `W^{k,2}_loc`
on `inner g p P`. -/
lemma patch_field_sobolevLoc {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (x : (w.f p).X) (P : Patch g) :
    let hP : PlaneCoord → I.R := fun y =>
      frame g p P y (w.fld p x ((g.D.norm p).ν (lift g p P y)))
    ContinuousOn hP (AtlasFamilyFibresPieces.inner g p P) ∧
      IsChartSobolevLocVec (AtlasFamilyFibresPieces.inner g p P) g.D.k 2 hP := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hpieces := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved
    (Fin (Module.finrank ℝ I.V)) g.D.k (by omega)
  obtain ⟨_, a_core, b_neck, hcore, hneck, _⟩ := hsp.2.2.1 x
  cases P with
  | inl i =>
    obtain ⟨hcont2, J, hJ2, hnorm⟩ := hcore i
    have hd12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
    have hinner : InnerSq g.D.k (g.coreField p (w.fld p x) i) 0 (a_core i) :=
      ⟨rfl, hcont2.mono hd12, J,
        ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.hasCovJet_mono
          hd12 Metric.isOpen_ball.measurableSet hJ2, hnorm⟩
    exact ⟨hcont2.mono hd12, hpieces.2.2.1 _ 0 (a_core i) hinner⟩
  | inr jb =>
    rcases jb with ⟨j, side⟩
    have hnj := hneck j
    by_cases ha : p.1 j = 0
    · simp only [CylSq, ha, ↓reduceIte] at hnj
      obtain ⟨x₁, x₂, htrue, hfalse, _⟩ := hnj
      have hinner_eq : AtlasFamilyFibresPieces.inner g p (.inr (j, side)) =
          PieceKind.bubbleEnd.region.strip := by
        ext y; simp [AtlasFamilyFibresPieces.inner, ha, PieceKind.region, CylinderRegion.strip]
      rw [hinner_eq]
      have hop : OpenPiece true g.D.k g.D.δ .bubbleEnd
          (g.neckField p (w.fld p x) j side)
          (g.nodeFrame j (w.fld p x (g.c.pair p j 0))) (if side then x₁ else x₂) := by
        cases side
        · exact ⟨hfalse.1.mono fun y hy => ⟨hy.le, Or.inl rfl⟩,
            hfalse.2.1, hfalse.2.2.1, hfalse.2.2.2⟩
        · exact ⟨htrue.1.mono fun y hy => ⟨hy.le, Or.inl rfl⟩,
            htrue.2.1, htrue.2.2.1, htrue.2.2.2⟩
      exact ⟨hop.1, hpieces.2.2.2.1 true g.D.δ hδ_pos .bubbleEnd (Or.inl rfl) _ _ _ hop⟩
    · by_cases hside : side = true
      · subst hside
        simp only [CylSq, ha, ↓reduceIte] at hnj
        obtain ⟨c, hpc⟩ := hnj
        have hlen : 0 < length (p.1 j) := by
          have := ((hg.2.2.1.2 p hp).2.2 j).1 ha; linarith
        have hinner_eq : AtlasFamilyFibresPieces.inner g p (.inr (j, true)) =
            (PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
          ext y
          simp [AtlasFamilyFibresPieces.inner, ha, PieceKind.region, CylinderRegion.strip]
        rw [hinner_eq]
        have hop : OpenPiece true g.D.k g.D.δ (.bubbleNeck (length (p.1 j)))
            (g.neckField p (w.fld p x) j true) c (b_neck j) :=
          ⟨hpc.1.mono fun y hy => ⟨hy.1.le, Or.inr hy.2.le⟩,
            hpc.2.1, hpc.2.2.1, hpc.2.2.2⟩
        exact ⟨hop.1, hpieces.2.2.2.1 true g.D.δ hδ_pos (.bubbleNeck (length (p.1 j)))
          (Or.inr ⟨length (p.1 j), hlen, rfl⟩) _ _ _ hop⟩
      · have hempty : AtlasFamilyFibresPieces.inner g p (.inr (j, side)) = ∅ := by
          ext y; simp [AtlasFamilyFibresPieces.inner, ha, hside]
        rw [hempty]
        refine ⟨continuousOn_empty _, fun m V _ hrc => ?_⟩
        have hVempty : V = ∅ := Set.subset_empty_iff.mp (subset_closure.trans hrc.2)
        subst hVempty
        refine ⟨fun _ _ => 0, fun ab _ => ⟨?_, by simp [Memℒp]⟩⟩
        have hnil : ∀ (l : List PlaneCoord) (f : PlaneCoord → ℝ),
            chartWeakDerivWord ∅ l f (fun _ => 0) := by
          intro l
          induction l with
          | nil => intro f; simp [chartWeakDerivWord, Filter.EventuallyEq]
          | cons v l ih =>
            intro f
            refine ⟨fun _ => 0, ih f, ⟨by simp [LocallyIntegrableOn], by simp [LocallyIntegrableOn],
              fun _ _ => by simp⟩⟩
        exact hnil _ _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
