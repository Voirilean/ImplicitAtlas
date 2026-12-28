import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.EllipticBootstrap

/-!
# Independence of `FloerTransport` orientation from the choice of fibre transports and Banach models

Proves `FloerSameStageTransportEq` (`XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_SAME`):
two constant-weight `FloerTransport`s between the same endpoints `m₁, m₂` witnessed by
`FloerDataFamily`s `F₁, F₂` having identical `(path, map)` at every `s ∈ [0, 1]` induce the same
orientation isomorphism `m₁.orientation ≃ₗ[ℤ] m₂.orientation`.

Reference: Floer–Hofer [FH93, Theorem 2]; Pardon, *An algebraic approach to virtual fundamental
cycles on moduli spaces of pseudo-holomorphic curves* (arXiv:1309.2370v6), §C.13.2 (pp. 192–193).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

open Filter Topology Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult
  (entries)
open scoped Manifold

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

section Helpers

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ m₂ : FloerModelledDatum T p q k δ}
  {t₁ t₂ : FloerTransport m₁ m₂}
  {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
    (fun s => (t₁.path s).1)}
  {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
    (fun s => (t₂.path s).1)}

private lemma sameStage_b_patch_cont
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : Interval) (P : FloerPatch (F₁.stage s₀).includeData.1.raw) (s : Interval) :
    ContinuousOn (fun y => entries P.dim P.dim
      (patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y)) P.region := by
  let baseT : T.M := P.base
  have hcb := C.continuousOn_bAt hmap s₀ baseT
  have hmap_s : MapsTo (fun y : PlaneCoord => (s, y)) P.region
      {z : unitInterval × PlaneCoord |
        floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I baseT).source} := fun y hy =>
    P.inPatch (subset_closure hy)
  have hcomp1 : ContinuousOn (fun y : PlaneCoord =>
      floerFibreCoord baseT baseT (floerPoint (F₁.stage s₀).map y)
        (floerPoint (F₁.stage s₀).map y) (C.bAt s₀ s y : T.E →L[ℝ] T.E)) P.region :=
    hcb.comp (continuous_const.prod_mk continuous_id).continuousOn hmap_s
  have hlin : Continuous (fun M : T.E →L[ℝ] T.E =>
      P.frame.toContinuousLinearMap.comp (M.comp P.frame.symm.toContinuousLinearMap)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖P.frame.toContinuousLinearMap‖₊ * ‖P.frame.symm.toContinuousLinearMap‖₊) fun M₁ M₂ => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
        NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
      calc ‖P.frame.toContinuousLinearMap.comp ((M₁ - M₂).comp P.frame.symm.toContinuousLinearMap)‖
          ≤ ‖P.frame.toContinuousLinearMap‖ * ‖(M₁ - M₂).comp P.frame.symm.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖P.frame.toContinuousLinearMap‖ * (‖M₁ - M₂‖ * ‖P.frame.symm.toContinuousLinearMap‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = (‖P.frame.toContinuousLinearMap‖ * ‖P.frame.symm.toContinuousLinearMap‖) * ‖M₁ - M₂‖ := by ring).continuous
  have hmat : ContinuousOn (fun y => patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y) P.region :=
    hlin.comp_continuousOn hcomp1
  refine continuousOn_pi.mpr fun p => ?_
  have hent : Continuous (fun M : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) => entries P.dim P.dim M p) := by
    have h1 : Continuous (fun M : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) =>
        M (Pi.single (finProdFinEquiv.symm p).1 (1 : ℝ))) :=
      (ContinuousLinearMap.apply ℝ (Fin P.dim → ℝ)
        (Pi.single (finProdFinEquiv.symm p).1 (1 : ℝ) : Fin P.dim → ℝ)).continuous
    exact (continuous_apply (finProdFinEquiv.symm p).2).comp h1
  exact hent.comp_continuousOn hmat

private lemma sameStage_B_stabilization
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : Interval) :
    ∃ (n : ℕ) (L : Aux n →ₗ[ℝ] t₁.Y),
      Function.Surjective (stabilizedValue (t₁.path s₀).val L) ∧
      ∀ i : Fin n, Tendsto (fun s => C.B s (L (Pi.single i 1))) (𝓝 s₀)
        (𝓝 (C.B s₀ (L (Pi.single i 1)))) := by
  haveI : CompleteSpace t₁.W := t₁.completeW
  haveI : CompleteSpace t₁.Y := t₁.completeY
  haveI : CompleteSpace (F₁.Ws s₀) :=
    (UniformEquiv.mk (F₁.Φ s₀).toEquiv (F₁.Φ s₀).toContinuousLinearMap.uniformContinuous
      (F₁.Φ s₀).symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp inferInstance
  haveI : CompleteSpace (F₁.Ys s₀) :=
    (UniformEquiv.mk (F₁.Ψ s₀).toEquiv (F₁.Ψ s₀).toContinuousLinearMap.uniformContinuous
      (F₁.Ψ s₀).symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp inferInstance
  have hfred_s₀ : fredholmCondition (F₁.op s₀) := by
    have hconj0 : F₁.op s₀ = conjugated (t₁.path s₀).val (F₁.Φ s₀) (F₁.Ψ s₀) := by
      ext w; rw [F₁.path_eq s₀]; simp [conjugated_apply]
    rw [hconj0]
    exact (conjOfEquiv (t₁.path s₀).val (F₁.Φ s₀) (F₁.Ψ s₀) (t₁.path s₀).property).fredholm
  obtain ⟨n, L₀, hL₀surj, hL₀cs⟩ :=
    exists_compactSupport_stabilization (F₁.tgt s₀) (F₁.op s₀) hfred_s₀
  let L : Aux n →ₗ[ℝ] t₁.Y := (F₁.Ψ s₀).symm.toLinearEquiv.toLinearMap.comp L₀
  have hLsurj : Function.Surjective (stabilizedValue (t₁.path s₀).val L) := by
    intro y
    obtain ⟨⟨a, w⟩, haw⟩ := hL₀surj (F₁.Ψ s₀ y)
    refine ⟨(a, (F₁.Φ s₀).symm w), ?_⟩
    change (F₁.Ψ s₀).symm (L₀ a) + (t₁.path s₀).val ((F₁.Φ s₀).symm w) = y
    rw [F₁.path_eq s₀, conjugated_apply, ContinuousLinearEquiv.symm_symm,
      (F₁.Φ s₀).apply_symm_apply, ← map_add]
    have : L₀ a + F₁.op s₀ w = F₁.Ψ s₀ y := haw
    rw [this, (F₁.Ψ s₀).symm_apply_apply]
  refine ⟨n, L, hLsurj, fun i => ?_⟩
  have hBat_tend : Tendsto (fun s => C.B_at s₀ s (L₀ (Pi.single i 1))) (𝓝 s₀)
      (𝓝 (L₀ (Pi.single i 1))) :=
    tendsto_target_of_local_matrix_tendsto (F₁.tgt s₀) (C.B_at s₀) (C.bAt s₀)
      (C.B_at_rep s₀) (sameStage_b_patch_cont C hmap s₀) (bAt_patch_tendsto C hmap s₀) (hL₀cs i)
  have hcont_outer : Continuous (fun v : F₁.Ys s₀ => (F₂.Ψ s₀).symm (C.f s₀ v)) :=
    (F₂.Ψ s₀).symm.continuous.comp (C.f s₀).continuous
  have hcomp : Tendsto (fun s : Interval => (F₂.Ψ s₀).symm (C.f s₀ (C.B_at s₀ s (L₀ (Pi.single i 1)))))
      (𝓝 s₀) (𝓝 ((F₂.Ψ s₀).symm (C.f s₀ (L₀ (Pi.single i 1))))) :=
    hcont_outer.continuousAt.tendsto.comp hBat_tend
  have hrew : ∀ s : Interval, (F₂.Ψ s₀).symm (C.f s₀ (C.B_at s₀ s (L₀ (Pi.single i 1)))) =
      C.B s (L (Pi.single i 1)) := by
    intro s
    simp only [L, SameStageComparison.B_at, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
      (C.f s₀).apply_symm_apply, (F₂.Ψ s₀).symm_apply_apply]
  have hlim : (F₂.Ψ s₀).symm (C.f s₀ (L₀ (Pi.single i 1))) = C.B s₀ (L (Pi.single i 1)) := by
    simp only [L, SameStageComparison.B, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply,
      (F₁.Ψ s₀).apply_symm_apply]
  exact hlim ▸ (hcomp.congr hrew)

private lemma sameStage_a_s_cont
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : Interval) (y : PlaneCoord) :
    Tendsto (fun s : Interval => (C.aAt s₀ s y : T.E →L[ℝ] T.E))
      (𝓝 s₀) (𝓝 (C.aAt s₀ s₀ y : T.E →L[ℝ] T.E)) := by
  let xj : T.M := floerPoint (F₁.stage s₀).map y
  have hxj : xj ∈ (extChartAt T.I xj).source := mem_extChartAt_source xj
  have hfc : Tendsto (fun s : Interval =>
      floerFibreCoord xj xj xj xj (C.aAt s₀ s y : T.E →L[ℝ] T.E))
      (𝓝 s₀) (𝓝 (floerFibreCoord xj xj xj xj (C.aAt s₀ s₀ y : T.E →L[ℝ] T.E))) := by
    have hcont1 : ContinuousOn (fun s : unitInterval =>
        floerFibreCoord xj xj xj xj (C.aAt s₀ s y : T.E →L[ℝ] T.E)) Set.univ :=
      (C.continuousOn_aAt hmap s₀ xj).comp
        (continuous_id.prod_mk continuous_const).continuousOn (fun _ _ => hxj)
    exact (hcont1.continuousAt Filter.univ_mem).tendsto
  let L_to : T.E →L[ℝ] T.E := mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I xj) xj
  let L_from : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I xj).symm (extChartAt T.I xj xj)
  have hrec : ∀ (σ : T.E →L[ℝ] T.E), L_from.comp ((floerFibreCoord xj xj xj xj σ).comp L_to) = σ := by
    intro σ
    ext v
    have h1' : L_from (L_to v) = v := by
      simpa only [L_from, L_to, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' xj xj hxj) v
    have h2' : L_from (L_to (σ v)) = σ v := by
      simpa only [L_from, L_to, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun (mfderiv_extChartAt_symm_comp' xj xj hxj) (σ v)
    change L_from (L_to (σ (L_from (L_to v)))) = σ v
    rw [h1', h2']
  have hcont_rec : Continuous (fun M : T.E →L[ℝ] T.E => L_from.comp (M.comp L_to)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖L_from‖₊ * ‖L_to‖₊) fun M₁ M₂ => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
        NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
      calc ‖L_from.comp ((M₁ - M₂).comp L_to)‖
          ≤ ‖L_from‖ * ‖(M₁ - M₂).comp L_to‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖L_from‖ * (‖M₁ - M₂‖ * ‖L_to‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = (‖L_from‖ * ‖L_to‖) * ‖M₁ - M₂‖ := by ring).continuous
  simpa only [Function.comp_def, hrec] using hcont_rec.continuousAt.tendsto.comp hfc

private lemma sameStage_ev_probe
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : Interval) {n : ℕ} (L : Aux n →ₗ[ℝ] t₁.Y) :
    ∃ (N : ℕ) (ev : t₂.W →L[ℝ] Aux N),
      (∀ z : stabilizedKernel (t₂.path s₀).val ((C.B s₀).toLinearEquiv.toLinearMap.comp L),
        z.val.1 = 0 → ev z.val.2 = 0 → z = 0) ∧
      (∀ (w : Interval → t₁.W) (w₀ : t₁.W),
        Tendsto w (𝓝 s₀) (𝓝 w₀) →
        Tendsto (fun s => ev (C.A s (w s))) (𝓝 s₀) (𝓝 (ev (C.A s₀ w₀)))) := by
  let L₂ : Aux n →ₗ[ℝ] t₂.Y := (C.B s₀).toLinearEquiv.toLinearMap.comp L
  haveI : FiniteDimensional ℝ (stabilizedKernel (t₂.path s₀).val L₂) :=
    stabilized_finite (t₂.path s₀).val L₂ (t₂.path s₀).property
  let ψ : t₂.W ≃L[ℝ] F₁.Ws s₀ := (F₂.Φ s₀).trans (C.e s₀).symm
  let Φprod : (Aux n × t₂.W) →ₗ[ℝ] (Aux n × F₁.Ws s₀) :=
    LinearMap.prodMap LinearMap.id ψ.toLinearEquiv.toLinearMap
  let K : Submodule ℝ (Aux n × F₁.Ws s₀) :=
    Submodule.map Φprod (LinearMap.ker (stabilizedValue (t₂.path s₀).val L₂))
  haveI : FiniteDimensional ℝ K := Module.Finite.map _ Φprod
  obtain ⟨N, pts, coords, hsep⟩ := exists_separating_pointEval (F₁.src s₀) K
  let ev : t₂.W →L[ℝ] Aux N :=
    ContinuousLinearMap.pi fun j => (coords j).comp ((pointEval (F₁.src s₀) (pts j)).comp ψ.toContinuousLinearMap)
  refine ⟨N, ev, ?_, ?_⟩
  · intro z hz1 hev0
    have hzK : Φprod z.val ∈ K := ⟨z.val, z.property, rfl⟩
    have h1 : (Φprod z.val).1 = 0 := hz1
    have h2 : ∀ j : Fin N, coords j (pointEval (F₁.src s₀) (pts j) (Φprod z.val).2) = 0 := fun j =>
      congrFun hev0 j
    have h0 := hsep (Φprod z.val) hzK h1 h2
    apply Subtype.ext
    refine Prod.ext hz1 ?_
    exact ψ.injective (by simpa [Φprod] using congrArg Prod.snd h0)
  · intro w w₀ hw
    rw [tendsto_pi_nhds]
    intro j
    have hψA : ∀ s : Interval, ψ (C.A s (w s)) = C.A_at s₀ s (F₁.Φ s₀ (w s)) := by
      intro s
      simp only [ψ, SameStageComparison.A_at, ContinuousLinearEquiv.trans_apply,
        (F₁.Φ s₀).symm_apply_apply]
    have hev_eq : ∀ s : Interval, ev (C.A s (w s)) j =
        coords j (C.aAt s₀ s (pts j) (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ (w s)))) := by
      intro s
      change coords j (pointEval (F₁.src s₀) (pts j) (ψ (C.A s (w s)))) = _
      rw [hψA s]
      congr 1
      exact pointEval_intertwine (F₁.src s₀) (pts j) (C.A_at s₀ s) (fun y => (C.aAt s₀ s y : T.E →L[ℝ] T.E))
        (C.A_at_rep s₀ s)
        (fun (x₀ : T.M) => (C.continuousOn_aAt hmap s₀ x₀).comp
          (continuous_const.prod_mk continuous_id).continuousOn fun y hy => hy)
        (F₁.Φ s₀ (w s))
    have hev_s₀ : ev (C.A s₀ w₀) j =
        coords j (C.aAt s₀ s₀ (pts j) (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ w₀))) := by
      change coords j (pointEval (F₁.src s₀) (pts j) (ψ (C.A s₀ w₀))) = _
      have hψ0 : ψ (C.A s₀ w₀) = F₁.Φ s₀ w₀ := by
        simp only [ψ, SameStageComparison.A, ContinuousLinearEquiv.trans_apply,
          (F₂.Φ s₀).apply_symm_apply, (C.e s₀).symm_apply_apply]
      have ha0 : C.aAt s₀ s₀ (pts j) (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ w₀)) =
          pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ w₀) :=
        congrArg (fun (e : T.E ≃L[ℝ] T.E) =>
          e (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ w₀))) (C.aAt_self s₀ (pts j))
      rw [hψ0, ha0]
    have ha_s_cont := sameStage_a_s_cont C hmap s₀ (pts j)
    have hpt_tend : Tendsto (fun s => pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ (w s)))
        (𝓝 s₀) (𝓝 (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ w₀))) :=
      ((pointEval (F₁.src s₀) (pts j)).continuous.comp (F₁.Φ s₀).continuous).continuousAt.tendsto.comp hw
    have happ_tend : Tendsto (fun s => (C.aAt s₀ s (pts j) : T.E →L[ℝ] T.E)
        (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ (w s))))
        (𝓝 s₀) (𝓝 ((C.aAt s₀ s₀ (pts j) : T.E →L[ℝ] T.E)
          (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ w₀)))) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := T.E) (F := T.E)).continuous.continuousAt.tendsto.comp
        (ha_s_cont.prod_mk_nhds hpt_tend)
    have hfin : Tendsto (fun s : Interval =>
        coords j (C.aAt s₀ s (pts j) (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ (w s)))))
        (𝓝 s₀) (𝓝 (coords j (C.aAt s₀ s₀ (pts j) (pointEval (F₁.src s₀) (pts j) (F₁.Φ s₀ w₀))))) :=
      (coords j).continuous.continuousAt.tendsto.comp happ_tend
    exact hev_s₀.symm ▸ (hfin.congr fun s => (hev_eq s).symm)

end Helpers

/-- Main theorem for `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_SAME`:
two constant-weight `FloerTransport`s realizing the same path of Floer stages carry the same
orientation isomorphism. -/
theorem proved : ∀ h : FamilyDet.PathLifting, FloerSameStageTransportEq h := by
  intro h T p q k δ m₁ m₂ t₁ t₂ F₁ F₂ hw₁ hw₂ hstage
  have hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map := fun s => (hstage s).2
  suffices ∀ C : SameStageComparison t₁ t₂ F₁ F₂, t₁.orientation h = t₂.orientation h from
    this (buildSameStageComparison t₁ t₂ F₁ F₂ hw₁ hw₂ hstage)
  intro C
  haveI : CompleteSpace t₁.W := t₁.completeW
  haveI : CompleteSpace t₁.Y := t₁.completeY
  haveI : CompleteSpace t₂.W := t₂.completeW
  haveI : CompleteSpace t₂.Y := t₂.completeY
  apply C.orientation_eq_of_pathTransport h
  refine pathTransport_eq_of_pointwise_conj h t₁.path t₂.path C.A C.B C.path_conj ?_
  intro s₀
  obtain ⟨n, L, hLsurj, hBcont⟩ := sameStage_B_stabilization C hmap s₀
  obtain ⟨N, ev, hev_inj, hev_cont⟩ := sameStage_ev_probe C hmap s₀ L
  exact ⟨n, L, hLsurj, hBcont, N, ev, hev_inj, hev_cont⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
end
