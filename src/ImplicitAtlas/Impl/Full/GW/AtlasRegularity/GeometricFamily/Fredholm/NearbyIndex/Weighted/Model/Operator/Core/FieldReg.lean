import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Buffer.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FieldReg

/-!
# `C¹` Regularity of `fld ξ` in the Model Atlas Frames

Proves that for any `ξ : ↥(FrozenSubspace w p)` (in fact any `ξ : (w.f p).X` whenever
`w.SpacesAt p` holds), the local frame representation `((modelWeightedAtlasData hg hp).srcMap w ξ).1 a`
is `ContDiffOn ℝ 1` on the punctured chart target `puncturedTarget a`, for all three chart types
in `ModelChart g p` (core disk charts, node disc charts, and neck annulus charts).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core

set_option maxHeartbeats 2400000

/-- Local smooth right inverse `ψ` of `endToDisc` around any nonzero `z₀ : PlaneCoord`,
mapping `z₀` to `plane (-Real.log ‖z₀‖) (-Complex.arg (planeToC z₀) / (2 * Real.pi))`. -/
lemma exists_local_endToDisc_inv {z₀ : PlaneCoord} (hz₀ : z₀ ≠ 0) :
    let w₀ : ℂ := planeToC z₀
    let y₀ : PlaneCoord := plane (-Real.log ‖w₀‖) (-Complex.arg w₀ / (2 * Real.pi))
    ∃ ψ : PlaneCoord → PlaneCoord,
      ContDiffAt ℝ ∞ ψ z₀ ∧ ψ z₀ = y₀ ∧ ∀ᶠ z in 𝓝 z₀, endToDisc (ψ z) = z := by
  intro w₀ y₀
  have hw₀_ne : w₀ ≠ 0 := fun h => hz₀ (planeToC.injective (by rw [map_zero]; exact h))
  have hdisc_y₀ : disc y₀ = w₀ := disc_plane_log_arg hw₀_ne
  let divz : PlaneCoord → ℂ := fun z => planeToC z / w₀
  let ψ : PlaneCoord → PlaneCoord := fun z => y₀ + discLogInvCLM (Complex.log (divz z))
  have hψ_at : ψ z₀ = y₀ := by simp [ψ, divz, w₀, div_self hw₀_ne]
  have hlog_slit : divz z₀ ∈ Complex.slitPlane := by
    change w₀ / w₀ ∈ Complex.slitPlane
    rw [div_self hw₀_ne]
    exact Complex.one_mem_slitPlane
  have hlog_smooth : ContDiffAt ℝ ∞ (Complex.log ∘ divz) z₀ := by
    have hdiv : ContDiffAt ℝ ∞ divz z₀ := (planeToC.contDiff.contDiffAt).div_const w₀
    have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
      (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
    have hlog : ContDiffAt ℝ ∞ Complex.log (divz z₀) :=
      ((hlog_diff.contDiffOn Complex.isOpen_slitPlane).contDiffAt
        (Complex.isOpen_slitPlane.mem_nhds hlog_slit)).restrict_scalars ℝ
    exact hlog.comp z₀ hdiv
  have hψ_smooth : ContDiffAt ℝ ∞ ψ z₀ :=
    contDiffAt_const.add (discLogInvCLM.contDiff.contDiffAt.comp z₀ hlog_smooth)
  refine ⟨ψ, hψ_smooth, hψ_at, ?_⟩
  have hne : ∀ᶠ z in 𝓝 z₀, planeToC z ≠ 0 :=
    planeToC.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hw₀_ne)
  filter_upwards [hne] with z hzne
  have hdw : disc (ψ z) = planeToC z := by
    rw [disc_eq_exp, map_add, discLogCLM_comp_inv, Complex.exp_add, ← disc_eq_exp,
      hdisc_y₀, Complex.exp_log (div_ne_zero hzne hw₀_ne), mul_div_cancel₀ _ hw₀_ne]
  exact planeToC.injective (by rw [planeToC_endToDisc, hdw])

/-- Core disk chart case: `srcMap` coincides with `g.coreField` on `disk 2`, hence is `C¹`
by `Residual.Diff.Core.Buffer.Basic.proved`. -/
lemma srcMap_contDiffOn_core {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (ξ : ↥(FrozenSubspace w p))
    (i : Fin g.c.m) :
    ContDiffOn ℝ 1 (((modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inl i))
      ((modelWeightedAtlasData hg hp).dummyData.puncturedTarget (.inl i)) := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hsrc : g.SourceSq p (w.fld p ξ.1) (w.coeff p ξ.1) (‖ξ.1‖ ^ 2) := hsp.2.2.1 ξ.1
  rcases hsrc with ⟨_, a_sq, _, hcomp, _, _⟩
  have hcd_disk : ContDiffOn ℝ 1 (g.coreField p (w.fld p ξ.1) i) (disk 2) := by
    have h := Residual.Diff.Core.Buffer.Basic.proved
      (Module.finrank ℝ I.V) g.D.k hk6 (g.coreField p (w.fld p ξ.1) i) (a_sq i) (hcomp i) 1 (by omega)
    simpa using h
  have hsub : (modelWeightedAtlasData hg hp).dummyData.puncturedTarget (.inl i) ⊆ disk 2 :=
    fun y hy => hy.1
  refine (hcd_disk.mono hsub).congr fun y hy => ?_
  have hyd : y ∈ disk 2 := hy.1
  change g.frame i ((coreDiskChart hg hp i) (g.c.patch p i y))
      (w.fld p ξ.1 ((g.D.norm p).ν (g.c.patch p i y))) =
    g.frame i y (w.fld p ξ.1 (g.c.pos p i y))
  have hrinv : (coreDiskChart hg hp i) (g.c.patch p i y) = y :=
    (coreDiskChart hg hp i).right_inv hyd
  rw [hrinv]

/-- Node disc chart case: away from the excised disc around `0`, `srcMap` locally factors through
`g.neckField` via a smooth local right inverse of `endToDisc`, hence is `C¹` by
`neckField_contDiffAt_valid`. -/
lemma srcMap_contDiffOn_node {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (ξ : ↥(FrozenSubspace w p))
    (e : NodeEnd g p) :
    ContDiffOn ℝ 1 (((modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inr (.inl e)))
      ((modelWeightedAtlasData hg hp).dummyData.puncturedTarget (.inr (.inl e))) := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hsrc : g.SourceSq p (w.fld p ξ.1) (w.coeff p ξ.1) (‖ξ.1‖ ^ 2) := hsp.2.2.1 ξ.1
  intro z₀ hz₀
  have hz₀_disk : z₀ ∈ disk 1 := hz₀.1
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    subst h0
    apply hz₀.2
    refine Set.mem_iUnion.mpr ⟨e, ?_⟩
    exact ⟨0, Metric.mem_closedBall_self (Real.exp_pos _).le, rfl⟩
  have hw₀_pos : 0 < ‖planeToC z₀‖ := by
    rw [norm_planeToC]; exact norm_pos_iff.mpr hz₀_ne
  have hw₀_lt1 : ‖planeToC z₀‖ < 1 := by
    rw [norm_planeToC]; simpa [disk, Metric.mem_ball] using hz₀_disk
  let y₀ : PlaneCoord := plane (-Real.log ‖planeToC z₀‖) (-Complex.arg (planeToC z₀) / (2 * Real.pi))
  have hy₀_pos : 0 < y₀ 1 := by
    dsimp only [y₀]; rw [plane_apply_one]; linarith [Real.log_neg hw₀_pos hw₀_lt1]
  have hval : valid (p.1 e.1.1) (y₀ 1) := ⟨le_of_lt hy₀_pos, Or.inl e.2⟩
  have hneck_cd : ContDiffAt ℝ 1 (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) y₀ := by
    have h := Residual.Diff.Neck.Exist.neckField_contDiffAt_valid hg hp hsrc e.1.1 e.1.2
      (Or.inl e.2) hval
    refine h.of_le ?_
    have h1 : (1 : ℕ) ≤ g.D.k - 2 := by omega
    exact_mod_cast h1
  obtain ⟨ψ, hψ_sm, hψ_at, hψ_inv⟩ := exists_local_endToDisc_inv hz₀_ne
  have hopen_pos : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hev_pos : ∀ᶠ z in 𝓝 z₀, 0 < (ψ z) 1 :=
    hψ_sm.continuousAt.eventually (hopen_pos.mem_nhds (by rw [hψ_at]; exact hy₀_pos))
  have hev_eq : (((modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inr (.inl e))) =ᶠ[𝓝 z₀]
      fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 (ψ z) := by
    filter_upwards [hev_pos, hψ_inv] with z hz_pos hz_inv
    have hcyl : nodeDiscMap hg hp e z = g.c.cyl p e.1.1 e.1.2 (ψ z) := by
      conv_lhs => rw [← hz_inv]
      exact nodeDiscMap_endToDisc hg hp e hz_pos
    change g.nodeFrame e.1.1
        (g.tube.pt (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e z))) (g.node e.1.1)
          (w.fld p ξ.1 ((g.D.norm p).ν (nodeDiscMap hg hp e z)))) =
      g.nodeFrame e.1.1
        (g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 (ψ z))) (g.node e.1.1)
          (w.fld p ξ.1 (g.c.endPt p e.1.1 e.1.2 (ψ z))))
    rw [hcyl]
  have hcomp : ContDiffAt ℝ 1 (fun z => g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 (ψ z)) z₀ := by
    have hneck_at : ContDiffAt ℝ 1 (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2) (ψ z₀) := by
      simpa only [hψ_at] using hneck_cd
    exact hneck_at.comp z₀ (hψ_sm.of_le (by simp))
  exact (hcomp.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- Neck annulus chart case: `srcMap` locally factors through `g.neckField` via a smooth local
right inverse of `endToDisc`, hence is `C¹` by `neckField_contDiffAt_valid`. -/
lemma srcMap_contDiffOn_neck {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (ξ : ↥(FrozenSubspace w p))
    (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    ContDiffOn ℝ 1 (((modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inr (.inr j)))
      ((modelWeightedAtlasData hg hp).dummyData.puncturedTarget (.inr (.inr j))) := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hsrc : g.SourceSq p (w.fld p ξ.1) (w.coeff p ξ.1) (‖ξ.1‖ ^ 2) := hsp.2.2.1 ξ.1
  intro z₀ hz₀
  have hz₀_t : z₀ ∈ neckTarget g p j := hz₀.1
  have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
  have hz₀_pos : 0 < ‖z₀‖ := lt_trans ha_pos hz₀_t.1
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  have hw₀_pos : 0 < ‖planeToC z₀‖ := by rw [norm_planeToC]; exact hz₀_pos
  have hw₀_lt1 : ‖planeToC z₀‖ < 1 := by rw [norm_planeToC]; exact hz₀_t.2
  have hw₀_gt : ‖p.1 j.1‖ < ‖planeToC z₀‖ := by rw [norm_planeToC]; exact hz₀_t.1
  let y₀ : PlaneCoord := plane (-Real.log ‖planeToC z₀‖) (-Complex.arg (planeToC z₀) / (2 * Real.pi))
  have hy₀_pos : 0 < y₀ 1 := by
    dsimp only [y₀]; rw [plane_apply_one]; linarith [Real.log_neg hw₀_pos hw₀_lt1]
  have hy₀_lt : y₀ 1 < 6 * length (p.1 j.1) := by
    dsimp only [y₀]; rw [plane_apply_one, length]; linarith [Real.log_lt_log ha_pos hw₀_gt]
  have hval : valid (p.1 j.1) (y₀ 1) := ⟨le_of_lt hy₀_pos, Or.inr (le_of_lt hy₀_lt)⟩
  have hneck_cd : ContDiffAt ℝ 1 (g.neckField p (w.fld p ξ.1) j.1 true) y₀ := by
    have h := Residual.Diff.Neck.Exist.neckField_contDiffAt_valid hg hp hsrc j.1 true
      (Or.inr rfl) hval
    refine h.of_le ?_
    have h1 : (1 : ℕ) ≤ g.D.k - 2 := by omega
    exact_mod_cast h1
  obtain ⟨ψ, hψ_sm, hψ_at, hψ_inv⟩ := exists_local_endToDisc_inv hz₀_ne
  have hopen_band : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1 ∧ y 1 < 6 * length (p.1 j.1)} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hev_band : ∀ᶠ z in 𝓝 z₀, 0 < (ψ z) 1 ∧ (ψ z) 1 < 6 * length (p.1 j.1) :=
    hψ_sm.continuousAt.eventually (hopen_band.mem_nhds (by rw [hψ_at]; exact ⟨hy₀_pos, hy₀_lt⟩))
  have hev_eq : (((modelWeightedAtlasData hg hp).srcMap w ξ).1 (.inr (.inr j))) =ᶠ[𝓝 z₀]
      fun z => g.neckField p (w.fld p ξ.1) j.1 true (ψ z) := by
    filter_upwards [hev_band, hψ_inv] with z ⟨hz_pos, hz_lt⟩ hz_inv
    have hcyl : neckAnnulusMap g p j z = g.c.cyl p j.1 true (ψ z) := by
      conv_lhs => rw [← hz_inv]
      exact neckAnnulusMap_endToDisc hg hp j hz_pos hz_lt
    change g.nodeFrame j.1
        (g.tube.pt (g.u p ((g.D.norm p).ν (neckAnnulusMap g p j z))) (g.node j.1)
          (w.fld p ξ.1 ((g.D.norm p).ν (neckAnnulusMap g p j z)))) =
      g.nodeFrame j.1
        (g.tube.pt (g.u p (g.c.endPt p j.1 true (ψ z))) (g.node j.1)
          (w.fld p ξ.1 (g.c.endPt p j.1 true (ψ z))))
    rw [hcyl]
  have hcomp : ContDiffAt ℝ 1 (fun z => g.neckField p (w.fld p ξ.1) j.1 true (ψ z)) z₀ := by
    have hneck_at : ContDiffAt ℝ 1 (g.neckField p (w.fld p ξ.1) j.1 true) (ψ z₀) := by
      simpa only [hψ_at] using hneck_cd
    exact hneck_at.comp z₀ (hψ_sm.of_le (by simp))
  exact (hcomp.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- Combined `C¹` regularity of `fld ξ` in every model chart frame on `puncturedTarget a`. -/
theorem srcMap_contDiffOn_puncturedTarget {I : Context} {g : G I} {w : W g} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (ξ : ↥(FrozenSubspace w p))
    (a : ModelChart g p) :
    ContDiffOn ℝ 1 (((modelWeightedAtlasData hg hp).srcMap w ξ).1 a)
      ((modelWeightedAtlasData hg hp).dummyData.puncturedTarget a) := by
  rcases a with i | e | j
  · exact srcMap_contDiffOn_core hg hp hsp ξ i
  · exact srcMap_contDiffOn_node hg hp hsp ξ e
  · exact srcMap_contDiffOn_neck hg hp hsp ξ j

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core
