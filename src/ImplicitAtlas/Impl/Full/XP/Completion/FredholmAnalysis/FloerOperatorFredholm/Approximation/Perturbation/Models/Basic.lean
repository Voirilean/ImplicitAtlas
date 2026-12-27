import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Tail
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic

/-!
# Model-space isomorphisms induced by complex-linear transport

Pardon, arXiv:1309.2370v6, C.1.6, C.4 and B.5: a smooth complex-linear transport `τ` between
`u^*TM` and `U^*TM` (where `U` is eventually constant along the asymptotic orbits) induces
continuous linear isomorphisms `W ≃L[ℝ] W₀` and `Y ≃L[ℝ] Y₀` between any Sobolev source/target
models for `u` and `U`, commuting with `τ.along U` and `τ.forms U` on representatives.
-/

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models

open MeasureTheory Set Filter Finset ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Topology Manifold ContDiff

/-! ### Algebraic and carrier preservation for sections and forms -/


private theorem along_add {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (ξ₁ ξ₂ : FloerAlong x.raw) :
    τ.along U (ξ₁ + ξ₂) = τ.along U ξ₁ + τ.along U ξ₂ := by
  funext y
  exact (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)).map_add (ξ₁ y) (ξ₂ y)

private theorem along_smul {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (r : ℝ) (ξ : FloerAlong x.raw) :
    τ.along U (r • ξ) = r • τ.along U ξ := by
  funext y
  exact (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)).map_smul r (ξ y)

private theorem invAlong_add {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (ζ₁ ζ₂ : FloerAlong { x.raw with map := U }) :
    invAlong τ U (ζ₁ + ζ₂) = invAlong τ U ζ₁ + invAlong τ U ζ₂ := by
  funext y
  exact (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)).map_add (ζ₁ y) (ζ₂ y)

private theorem invAlong_smul {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (r : ℝ) (ζ : FloerAlong { x.raw with map := U }) :
    invAlong τ U (r • ζ) = r • invAlong τ U ζ := by
  funext y
  exact (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)).map_smul r (ζ y)

private theorem invAlong_along {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (ξ : FloerAlong x.raw) :
    invAlong τ U (τ.along U ξ) = ξ := by
  funext y
  exact τ.inv_map (y 1) (x.raw.liftMap y) (U.outward true y) (hdom y) (ξ y)

private theorem along_invAlong {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (ζ : FloerAlong { x.raw with map := U }) :
    τ.along U (invAlong τ U ζ) = ζ := by
  funext y
  exact τ.map_inv (y 1) (x.raw.liftMap y) (U.outward true y) (hdom y) (ζ y)

private theorem forms_add {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (η₁ η₂ : FloerForms x.raw) :
    τ.forms U (η₁ + η₂) = τ.forms U η₁ + τ.forms U η₂ := by
  funext y; ext v
  exact (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)).map_add (η₁ y v) (η₂ y v)

private theorem forms_smul {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (r : ℝ) (η : FloerForms x.raw) :
    τ.forms U (r • η) = r • τ.forms U η := by
  funext y; ext v
  exact (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)).map_smul r (η y v)

private theorem invForms_add {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (θ₁ θ₂ : FloerForms { x.raw with map := U }) :
    invForms τ U (θ₁ + θ₂) = invForms τ U θ₁ + invForms τ U θ₂ := by
  funext y; ext v
  exact (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)).map_add (θ₁ y v) (θ₂ y v)

private theorem invForms_smul {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (r : ℝ) (θ : FloerForms { x.raw with map := U }) :
    invForms τ U (r • θ) = r • invForms τ U θ := by
  funext y; ext v
  exact (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)).map_smul r (θ y v)

private theorem invForms_forms {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (η : FloerForms x.raw) :
    invForms τ U (τ.forms U η) = η := by
  funext y; ext v
  exact τ.inv_map (y 1) (x.raw.liftMap y) (U.outward true y) (hdom y) (η y v)

private theorem forms_invForms {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (θ : FloerForms { x.raw with map := U }) :
    τ.forms U (invForms τ U θ) = θ := by
  funext y; ext v
  exact τ.map_inv (y 1) (x.raw.liftMap y) (U.outward true y) (hdom y) (θ y v)

private theorem forms_targetCarrier {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (c : FloerNormChoice x.raw) (c₀ : FloerNormChoice { x.raw with map := U })
    {η : FloerForms x.raw} (hη : η ∈ c.targetCarrier) :
    τ.forms U η ∈ c₀.targetCarrier := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  rw [mem_targetCarrier_iff (x := x)] at hη
  rw [mem_targetCarrier_iff (x := x₀)]
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1] with y hy
    have e1 : (y + planeDir 0) 1 = y 1 := by
      show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1; simp [planeDir]
    have hu : x.raw.liftMap (y + planeDir 0) = x.raw.liftMap y :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.outward_periodic
        x.raw.map true y
    have hUp : U.outward true (y + planeDir 0) = U.outward true y :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.outward_periodic
        U true y
    have key : ∀ (s s' : ℝ) (m₁ m₁' m₂ m₂' : x.raw.target.M)
        (L L' : PlaneCoord →L[ℝ] x.raw.target.E),
        s = s' → m₁ = m₁' → m₂ = m₂' → L = L' →
        ((τ.map s m₁ m₂).comp L : PlaneCoord →L[ℝ] x.raw.target.E) =
          (τ.map s' m₁' m₂').comp L' := by
      rintro s _ m₁ _ m₂ _ L _ rfl rfl rfl rfl; rfl
    exact key _ _ _ _ _ _ _ _ e1 hu hUp hy
  · filter_upwards [hη.2.1] with y hy v
    show τ.map (y 1) (x.raw.liftMap y) (U.outward true y) (η y (planeRot v)) =
      -((x.raw.path.J (y 1)).endo (U.outward true y)
        (τ.map (y 1) (x.raw.liftMap y) (U.outward true y) (η y v)))
    rw [hy v, map_neg, τ.complex (y 1) (x.raw.liftMap y) (U.outward true y) (hdom y)]
  · exact alongSet_along τ U hU hconst hdom c c₀
      (four_le_pred_order x) (Nat.sub_le _ _) (hη.2.2 d)

private theorem invForms_targetCarrier {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (c : FloerNormChoice x.raw) (c₀ : FloerNormChoice { x.raw with map := U })
    {θ : FloerForms { x.raw with map := U }} (hθ : θ ∈ c₀.targetCarrier) :
    invForms τ U θ ∈ c.targetCarrier := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  rw [mem_targetCarrier_iff (x := x₀)] at hθ
  rw [mem_targetCarrier_iff (x := x)]
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hθ.1] with y hy
    have e1 : (y + planeDir 0) 1 = y 1 := by
      show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1; simp [planeDir]
    have hu : x.raw.liftMap (y + planeDir 0) = x.raw.liftMap y :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.outward_periodic
        x.raw.map true y
    have hUp : U.outward true (y + planeDir 0) = U.outward true y :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.outward_periodic
        U true y
    have key : ∀ (s s' : ℝ) (m₁ m₁' m₂ m₂' : x.raw.target.M)
        (L L' : PlaneCoord →L[ℝ] x.raw.target.E),
        s = s' → m₁ = m₁' → m₂ = m₂' → L = L' →
        ((τ.inv s m₁ m₂).comp L : PlaneCoord →L[ℝ] x.raw.target.E) =
          (τ.inv s' m₁' m₂').comp L' := by
      rintro s _ m₁ _ m₂ _ L _ rfl rfl rfl rfl; rfl
    exact key _ _ _ _ _ _ _ _ e1 hu hUp hy
  · filter_upwards [hθ.2.1] with y hy v
    show τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) (θ y (planeRot v)) =
      -((x.raw.path.J (y 1)).endo (x.raw.liftMap y)
        (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) (θ y v)))
    rw [hy v, map_neg]
    congr 1
    have hinv_cplx : ∀ w : TangentSpace x.raw.target.I (U.outward true y),
        τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)
          ((x.raw.path.J (y 1)).endo (U.outward true y) w) =
        (x.raw.path.J (y 1)).endo (x.raw.liftMap y)
          (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) w) := by
      intro w
      calc τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)
            ((x.raw.path.J (y 1)).endo (U.outward true y) w)
          = τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)
              ((x.raw.path.J (y 1)).endo (U.outward true y)
                (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)
                  (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) w))) := by
            rw [τ.map_inv (y 1) _ _ (hdom y)]
        _ = τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)
              (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)
                ((x.raw.path.J (y 1)).endo (x.raw.liftMap y)
                  (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) w))) := by
            rw [τ.complex (y 1) _ _ (hdom y)]
        _ = (x.raw.path.J (y 1)).endo (x.raw.liftMap y)
              (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) w) := by
            rw [τ.inv_map (y 1) _ _ (hdom y)]
    exact hinv_cplx (θ y v)
  · exact alongSet_invAlong τ U hU hconst hdom c c₀
      (four_le_pred_order x) (Nat.sub_le _ _) (hθ.2.2 d)

/-! ### Continuous linear transport on source and target models -/

private theorem exists_source_fwd {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    {W W₀ : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [CompleteSpace W₀]
    (ms : FloerSourceModel x W)
    (ms₀ : FloerSourceModel ⟨{ x.raw with map := U }, hU⟩ W₀) :
    ∃ φ : W →L[ℝ] W₀, ∀ (w : W) (ξ : FloerAlong x.raw), ms.rel w ξ →
      ms₀.rel (φ w) (τ.along U ξ) := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  have hmem : ∀ ξ ∈ ms.choice.sourceCarrier, τ.along U ξ ∈ ms₀.choice.sourceCarrier := fun ξ hξ =>
    alongSet_along τ U hU hconst hdom ms.choice ms₀.choice (four_le_order x) le_rfl hξ
  have key : ∀ w : W, ∃ w₀ : W₀, ∀ ξ : FloerAlong x.raw, ms.rel w ξ →
      ms₀.rel w₀ (τ.along U ξ) := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
    obtain ⟨w₀, hw₀⟩ := ms₀.isRealization.surj _ (hmem _ (ms.isRealization.rep_mem _ _ hξ))
    refine ⟨w₀, fun ξ' hξ' => ?_⟩
    refine ms₀.ae_rep w₀ (τ.along U ξ) (τ.along U ξ') hw₀ ?_
      (hmem _ (ms.isRealization.rep_mem _ _ hξ'))
    filter_upwards [source_rep_ae ms hξ hξ'] with y hy
    show τ.map (y 1) (x.raw.liftMap y) (U.outward true y) (ξ y) =
      τ.map (y 1) (x.raw.liftMap y) (U.outward true y) (ξ' y)
    rw [hy]
  choose φ hφ using key
  let L : W →ₗ[ℝ] W₀ :=
    { toFun := φ
      map_add' := fun u v => by
        obtain ⟨s, hu⟩ := ms.isRealization.exists_rep u
        obtain ⟨t, hv⟩ := ms.isRealization.exists_rep v
        have h1 := hφ (u + v) (s + t) (ms.isRealization.rel_add _ _ _ _ hu hv)
        rw [along_add] at h1
        exact ms₀.isRealization.unique _ _ _ h1
          (ms₀.isRealization.rel_add _ _ _ _ (hφ u s hu) (hφ v t hv))
      map_smul' := fun r u => by
        obtain ⟨s, hu⟩ := ms.isRealization.exists_rep u
        have h1 := hφ (r • u) (r • s) (ms.isRealization.rel_smul r _ _ hu)
        rw [along_smul] at h1
        exact ms₀.isRealization.unique _ _ _ h1
          (ms₀.isRealization.rel_smul r _ _ (hφ u s hu)) }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
      simpa using hu.sub_const w
    set z : W₀ := y - L w with hz
    have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]
      exact hy.sub_const (L w)
    have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
        ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      exact h1.and h2
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => ms.isRealization.exists_rep (u (ψ n) - w)
    obtain ⟨c, hc⟩ := ms₀.isRealization.exists_rep z
    have ha0 : ∀ᵐ y' : PlaneCoord, Tendsto (fun n => a n y') atTop (𝓝 0) :=
      (Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2 a
        (fun n => ms.isRealization.rep_mem _ _ (ha n))
        (fun n => by
          change ms.choice.sourceNorm (a n) ≤ _
          rw [← ms.isRealization.norm_rep _ _ (ha n)]
          exact (hψ n).1)
    have hc0 : ∀ᵐ y' : PlaneCoord, Tendsto (fun n => (τ.along U (a n) - c) y') atTop (𝓝 0) :=
      (Seminorm.alongSeminorm x₀ ms₀.choice x₀.raw.k).2.2.2
        (fun n => τ.along U (a n) - c)
        (fun n => ms₀.isRealization.rep_mem _ _ (source_sub ms₀ (hφ _ _ (ha n)) hc))
        (fun n => by
          change ms₀.choice.sourceNorm (τ.along U (a n) - c) ≤ _
          rw [← ms₀.isRealization.norm_rep _ _ (source_sub ms₀ (hφ _ _ (ha n)) hc)]
          exact (hψ n).2)
    have hcae : ∀ᵐ y' : PlaneCoord, c y' = 0 := by
      filter_upwards [ha0, hc0] with y' hy1 hy2
      have h1 : Tendsto (fun n => τ.along U (a n) y') atTop (𝓝 0) := by
        have hcontL := (τ.map (y' 1) (x.raw.liftMap y') (U.outward true y')).continuous
        simpa [FloerPullbackTransport.along] using (hcontL.tendsto 0).comp hy1
      have h2 : Tendsto (fun n => τ.along U (a n) y' - c y') atTop (𝓝 (0 - c y')) :=
        h1.sub_const (c y')
      have h3 : 0 - c y' = 0 := tendsto_nhds_unique h2 hy2
      simpa using h3
    have h0 : ms₀.choice.sourceNorm c = 0 := alongNorm_eq_zero (x := x₀) hcae
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, ms₀.isRealization.norm_rep _ _ hc, h0]
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L, hcont⟩, hφ⟩

private theorem exists_source_inv {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    {W W₀ : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [CompleteSpace W₀]
    (ms : FloerSourceModel x W)
    (ms₀ : FloerSourceModel ⟨{ x.raw with map := U }, hU⟩ W₀) :
    ∃ ψ : W₀ →L[ℝ] W, ∀ (w₀ : W₀) (ζ : FloerAlong { x.raw with map := U }), ms₀.rel w₀ ζ →
      ms.rel (ψ w₀) (invAlong τ U ζ) := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  have hmem : ∀ ζ ∈ ms₀.choice.sourceCarrier, invAlong τ U ζ ∈ ms.choice.sourceCarrier :=
    fun ζ hζ =>
      alongSet_invAlong τ U hU hconst hdom ms.choice ms₀.choice (four_le_order x) le_rfl hζ
  have key : ∀ w₀ : W₀, ∃ w : W, ∀ ζ : FloerAlong x₀.raw, ms₀.rel w₀ ζ →
      ms.rel w (invAlong τ U ζ) := by
    intro w₀
    obtain ⟨ζ, hζ⟩ := ms₀.isRealization.exists_rep w₀
    obtain ⟨w, hw⟩ := ms.isRealization.surj _ (hmem _ (ms₀.isRealization.rep_mem _ _ hζ))
    refine ⟨w, fun ζ' hζ' => ?_⟩
    refine ms.ae_rep w (invAlong τ U ζ) (invAlong τ U ζ') hw ?_
      (hmem _ (ms₀.isRealization.rep_mem _ _ hζ'))
    filter_upwards [source_rep_ae ms₀ hζ hζ'] with y hy
    show τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) (ζ y) =
      τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) (ζ' y)
    rw [hy]
  choose ψ hψ using key
  let L : W₀ →ₗ[ℝ] W :=
    { toFun := ψ
      map_add' := fun u v => by
        obtain ⟨s, hu⟩ := ms₀.isRealization.exists_rep u
        obtain ⟨t, hv⟩ := ms₀.isRealization.exists_rep v
        have h1 := hψ (u + v) (s + t) (ms₀.isRealization.rel_add _ _ _ _ hu hv)
        rw [invAlong_add] at h1
        exact ms.isRealization.unique _ _ _ h1
          (ms.isRealization.rel_add _ _ _ _ (hψ u s hu) (hψ v t hv))
      map_smul' := fun r u => by
        obtain ⟨s, hu⟩ := ms₀.isRealization.exists_rep u
        have h1 := hψ (r • u) (r • s) (ms₀.isRealization.rel_smul r _ _ hu)
        rw [invAlong_smul] at h1
        exact ms.isRealization.unique _ _ _ h1
          (ms.isRealization.rel_smul r _ _ (hψ u s hu)) }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
      simpa using hu.sub_const w
    set z : W := y - L w with hz
    have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]
      exact hy.sub_const (L w)
    have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
        ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      exact h1.and h2
    obtain ⟨φ, -, hφ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => ms₀.isRealization.exists_rep (u (φ n) - w)
    obtain ⟨c, hc⟩ := ms.isRealization.exists_rep z
    have ha0 : ∀ᵐ y' : PlaneCoord, Tendsto (fun n => a n y') atTop (𝓝 0) :=
      (Seminorm.alongSeminorm x₀ ms₀.choice x₀.raw.k).2.2.2 a
        (fun n => ms₀.isRealization.rep_mem _ _ (ha n))
        (fun n => by
          change ms₀.choice.sourceNorm (a n) ≤ _
          rw [← ms₀.isRealization.norm_rep _ _ (ha n)]
          exact (hφ n).1)
    have hc0 : ∀ᵐ y' : PlaneCoord, Tendsto (fun n => (invAlong τ U (a n) - c) y') atTop (𝓝 0) :=
      (Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2
        (fun n => invAlong τ U (a n) - c)
        (fun n => ms.isRealization.rep_mem _ _ (source_sub ms (hψ _ _ (ha n)) hc))
        (fun n => by
          change ms.choice.sourceNorm (invAlong τ U (a n) - c) ≤ _
          rw [← ms.isRealization.norm_rep _ _ (source_sub ms (hψ _ _ (ha n)) hc)]
          exact (hφ n).2)
    have hcae : ∀ᵐ y' : PlaneCoord, c y' = 0 := by
      filter_upwards [ha0, hc0] with y' hy1 hy2
      have h1 : Tendsto (fun n => invAlong τ U (a n) y') atTop (𝓝 0) := by
        have hcontL := (τ.inv (y' 1) (x.raw.liftMap y') (U.outward true y')).continuous
        simpa [invAlong] using (hcontL.tendsto 0).comp hy1
      have h2 : Tendsto (fun n => invAlong τ U (a n) y' - c y') atTop (𝓝 (0 - c y')) :=
        h1.sub_const (c y')
      have h3 : 0 - c y' = 0 := tendsto_nhds_unique h2 hy2
      simpa using h3
    have h0 : ms.choice.sourceNorm c = 0 := alongNorm_eq_zero (x := x) hcae
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, ms.isRealization.norm_rep _ _ hc, h0]
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L, hcont⟩, hψ⟩

private theorem exists_target_fwd {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    {Y Y₀ : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    (mt : FloerTargetModel x Y)
    (mt₀ : FloerTargetModel ⟨{ x.raw with map := U }, hU⟩ Y₀) :
    ∃ φ : Y →L[ℝ] Y₀, ∀ (w : Y) (η : FloerForms x.raw), mt.rel w η →
      mt₀.rel (φ w) (τ.forms U η) := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  have hmem : ∀ η ∈ mt.choice.targetCarrier, τ.forms U η ∈ mt₀.choice.targetCarrier := fun η hη =>
    forms_targetCarrier τ U hU hconst hdom mt.choice mt₀.choice hη
  have key : ∀ w : Y, ∃ w₀ : Y₀, ∀ η : FloerForms x.raw, mt.rel w η →
      mt₀.rel w₀ (τ.forms U η) := by
    intro w
    obtain ⟨η, hη⟩ := mt.isRealization.exists_rep w
    obtain ⟨w₀, hw₀⟩ := mt₀.isRealization.surj _ (hmem _ (mt.isRealization.rep_mem _ _ hη))
    refine ⟨w₀, fun η' hη' => ?_⟩
    refine mt₀.ae_rep w₀ (τ.forms U η) (τ.forms U η') hw₀ ?_
      (hmem _ (mt.isRealization.rep_mem _ _ hη'))
    filter_upwards [target_rep_ae mt hη hη'] with y hy
    show (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)).comp (η y) =
      (τ.map (y 1) (x.raw.liftMap y) (U.outward true y)).comp (η' y)
    rw [hy]
  choose φ hφ using key
  let L : Y →ₗ[ℝ] Y₀ :=
    { toFun := φ
      map_add' := fun u v => by
        obtain ⟨s, hu⟩ := mt.isRealization.exists_rep u
        obtain ⟨t, hv⟩ := mt.isRealization.exists_rep v
        have h1 := hφ (u + v) (s + t) (mt.isRealization.rel_add _ _ _ _ hu hv)
        rw [forms_add] at h1
        exact mt₀.isRealization.unique _ _ _ h1
          (mt₀.isRealization.rel_add _ _ _ _ (hφ u s hu) (hφ v t hv))
      map_smul' := fun r u => by
        obtain ⟨s, hu⟩ := mt.isRealization.exists_rep u
        have h1 := hφ (r • u) (r • s) (mt.isRealization.rel_smul r _ _ hu)
        rw [forms_smul] at h1
        exact mt₀.isRealization.unique _ _ _ h1
          (mt₀.isRealization.rel_smul r _ _ (hφ u s hu)) }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
      simpa using hu.sub_const w
    set z : Y₀ := y - L w with hz
    have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]
      exact hy.sub_const (L w)
    have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
        ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      exact h1.and h2
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => mt.isRealization.exists_rep (u (ψ n) - w)
    obtain ⟨c, hc⟩ := mt₀.isRealization.exists_rep z
    have hcomp0 : ∀ d : Fin 2, ∀ᵐ y' : PlaneCoord, component x₀ d c y' = 0 := by
      intro d
      have ha0 : ∀ᵐ y' : PlaneCoord, Tendsto (fun n => component x d (a n) y') atTop (𝓝 0) :=
        (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
          (fun n => component x d (a n))
          (fun n => (mem_targetCarrier_iff.1 (mt.isRealization.rep_mem _ _ (ha n))).2.2 d)
          (fun n => (targetNorm_component mt.choice (a n) d).trans
            (by rw [← mt.isRealization.norm_rep _ _ (ha n)]; exact (hψ n).1))
      have hc0 : ∀ᵐ y' : PlaneCoord,
          Tendsto (fun n => component x₀ d (τ.forms U (a n) - c) y') atTop (𝓝 0) :=
        (Seminorm.alongSeminorm x₀ mt₀.choice (x₀.raw.k - 1)).2.2.2
          (fun n => component x₀ d (τ.forms U (a n) - c))
          (fun n => (mem_targetCarrier_iff (x := x₀).1
            (mt₀.isRealization.rep_mem _ _ (target_sub mt₀ (hφ _ _ (ha n)) hc))).2.2 d)
          (fun n => (targetNorm_component (x := x₀) mt₀.choice _ d).trans
            (by
              rw [← mt₀.isRealization.norm_rep _ _ (target_sub mt₀ (hφ _ _ (ha n)) hc)]
              exact (hψ n).2))
      filter_upwards [ha0, hc0] with y' hy1 hy2
      have h1 : Tendsto (fun n => component x₀ d (τ.forms U (a n)) y') atTop (𝓝 0) := by
        have hcontL := (τ.map (y' 1) (x.raw.liftMap y') (U.outward true y')).continuous
        simpa [component, FloerPullbackTransport.forms] using (hcontL.tendsto 0).comp hy1
      have h2 : Tendsto (fun n => component x₀ d (τ.forms U (a n)) y' - component x₀ d c y')
          atTop (𝓝 (0 - component x₀ d c y')) :=
        h1.sub_const (component x₀ d c y')
      have h3 : 0 - component x₀ d c y' = 0 := tendsto_nhds_unique h2 hy2
      simpa using h3
    have h0 : mt₀.choice.targetNorm c = 0 := by
      show ∑ d : Fin 2, mt₀.choice.alongNorm (x₀.raw.k - 1) x₀.raw.δ (component x₀ d c) = 0
      exact Finset.sum_eq_zero fun d _ => alongNorm_eq_zero (x := x₀) (hcomp0 d)
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, mt₀.isRealization.norm_rep _ _ hc, h0]
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L, hcont⟩, hφ⟩

private theorem exists_target_inv {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hconst : ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : FloerTime)
        else x.raw.q.loop (y 0 : FloerTime))
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    {Y Y₀ : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    (mt : FloerTargetModel x Y)
    (mt₀ : FloerTargetModel ⟨{ x.raw with map := U }, hU⟩ Y₀) :
    ∃ ψ : Y₀ →L[ℝ] Y, ∀ (w₀ : Y₀) (θ : FloerForms { x.raw with map := U }), mt₀.rel w₀ θ →
      mt.rel (ψ w₀) (invForms τ U θ) := by
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  have hmem : ∀ θ ∈ mt₀.choice.targetCarrier, invForms τ U θ ∈ mt.choice.targetCarrier :=
    fun θ hθ => invForms_targetCarrier τ U hU hconst hdom mt.choice mt₀.choice hθ
  have key : ∀ w₀ : Y₀, ∃ w : Y, ∀ θ : FloerForms x₀.raw, mt₀.rel w₀ θ →
      mt.rel w (invForms τ U θ) := by
    intro w₀
    obtain ⟨θ, hθ⟩ := mt₀.isRealization.exists_rep w₀
    obtain ⟨w, hw⟩ := mt.isRealization.surj _ (hmem _ (mt₀.isRealization.rep_mem _ _ hθ))
    refine ⟨w, fun θ' hθ' => ?_⟩
    refine mt.ae_rep w (invForms τ U θ) (invForms τ U θ') hw ?_
      (hmem _ (mt₀.isRealization.rep_mem _ _ hθ'))
    filter_upwards [target_rep_ae mt₀ hθ hθ'] with y hy
    show (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)).comp (θ y) =
      (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)).comp (θ' y)
    rw [hy]
  choose ψ hψ using key
  let L : Y₀ →ₗ[ℝ] Y :=
    { toFun := ψ
      map_add' := fun u v => by
        obtain ⟨s, hu⟩ := mt₀.isRealization.exists_rep u
        obtain ⟨t, hv⟩ := mt₀.isRealization.exists_rep v
        have h1 := hψ (u + v) (s + t) (mt₀.isRealization.rel_add _ _ _ _ hu hv)
        rw [invForms_add] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_add _ _ _ _ (hψ u s hu) (hψ v t hv))
      map_smul' := fun r u => by
        obtain ⟨s, hu⟩ := mt₀.isRealization.exists_rep u
        have h1 := hψ (r • u) (r • s) (mt₀.isRealization.rel_smul r _ _ hu)
        rw [invForms_smul] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_smul r _ _ (hψ u s hu)) }
  have hcont : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by
      simpa using hu.sub_const w
    set z : Y := y - L w with hz
    have hLv : Tendsto (fun n => L (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]
      exact hy.sub_const (L w)
    have hev : ∀ n : ℕ, ∀ᶠ k in atTop,
        ‖u k - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L (u k - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const
        (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      exact h1.and h2
    obtain ⟨φ, -, hφ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => mt₀.isRealization.exists_rep (u (φ n) - w)
    obtain ⟨c, hc⟩ := mt.isRealization.exists_rep z
    have hcomp0 : ∀ d : Fin 2, ∀ᵐ y' : PlaneCoord, component x d c y' = 0 := by
      intro d
      have ha0 : ∀ᵐ y' : PlaneCoord, Tendsto (fun n => component x₀ d (a n) y') atTop (𝓝 0) :=
        (Seminorm.alongSeminorm x₀ mt₀.choice (x₀.raw.k - 1)).2.2.2
          (fun n => component x₀ d (a n))
          (fun n => (mem_targetCarrier_iff (x := x₀).1
            (mt₀.isRealization.rep_mem _ _ (ha n))).2.2 d)
          (fun n => (targetNorm_component (x := x₀) mt₀.choice (a n) d).trans
            (by rw [← mt₀.isRealization.norm_rep _ _ (ha n)]; exact (hφ n).1))
      have hc0 : ∀ᵐ y' : PlaneCoord,
          Tendsto (fun n => component x d (invForms τ U (a n) - c) y') atTop (𝓝 0) :=
        (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
          (fun n => component x d (invForms τ U (a n) - c))
          (fun n => (mem_targetCarrier_iff (x := x).1
            (mt.isRealization.rep_mem _ _ (target_sub mt (hψ _ _ (ha n)) hc))).2.2 d)
          (fun n => (targetNorm_component (x := x) mt.choice _ d).trans
            (by
              rw [← mt.isRealization.norm_rep _ _ (target_sub mt (hψ _ _ (ha n)) hc)]
              exact (hφ n).2))
      filter_upwards [ha0, hc0] with y' hy1 hy2
      have h1 : Tendsto (fun n => component x d (invForms τ U (a n)) y') atTop (𝓝 0) := by
        have hcontL := (τ.inv (y' 1) (x.raw.liftMap y') (U.outward true y')).continuous
        simpa [component, invForms] using (hcontL.tendsto 0).comp hy1
      have h2 : Tendsto (fun n => component x d (invForms τ U (a n)) y' - component x d c y')
          atTop (𝓝 (0 - component x d c y')) :=
        h1.sub_const (component x d c y')
      have h3 : 0 - component x d c y' = 0 := tendsto_nhds_unique h2 hy2
      simpa using h3
    have h0 : mt.choice.targetNorm c = 0 := by
      show ∑ d : Fin 2, mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (component x d c) = 0
      exact Finset.sum_eq_zero fun d _ => alongNorm_eq_zero (x := x) (hcomp0 d)
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, mt.isRealization.norm_rep _ _ hc, h0]
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L, hcont⟩, hψ⟩

/-! ### Main theorem -/

/-- Complex-linear transport `τ` between `u^*TM` and `U^*TM` induces continuous linear
isomorphisms on any pair of Sobolev source and target models. -/
theorem proved :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      ∀ (τ : FloerPullbackTransport x.raw)
        (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
        (hU : U.weighted x.raw.k x.raw.δ),
        ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) →
        (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
          U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
            else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
        (∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom) →
        ∀ (W Y : Type)
          [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
          [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
          (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y)
          (W₀ Y₀ : Type)
          [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [CompleteSpace W₀]
          [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
          (ms₀ : FloerSourceModel ⟨{ x.raw with map := U }, hU⟩ W₀)
          (mt₀ : FloerTargetModel ⟨{ x.raw with map := U }, hU⟩ Y₀),
          ∃ (e : W ≃L[ℝ] W₀) (f : Y ≃L[ℝ] Y₀),
            (∀ (w : W) (ξ : FloerAlong x.raw), ms.rel w ξ → ms₀.rel (e w) (τ.along U ξ)) ∧
            (∀ (w : Y) (η : FloerForms x.raw), mt.rel w η → mt₀.rel (f w) (τ.forms U η)) := by
  intro x _ τ U hU _ hconst hdom W Y _ _ _ _ _ _ ms mt W₀ Y₀ _ _ _ _ _ _ ms₀ mt₀
  obtain ⟨φs, hφs⟩ := exists_source_fwd τ U hU hconst hdom ms ms₀
  obtain ⟨ψs, hψs⟩ := exists_source_inv τ U hU hconst hdom ms ms₀
  have hsL : Function.LeftInverse ψs φs := fun w => by
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
    have h := hψs _ _ (hφs w ξ hξ)
    rw [invAlong_along τ U hdom] at h
    exact ms.isRealization.unique _ _ ξ h hξ
  have hsR : Function.RightInverse ψs φs := fun w₀ => by
    obtain ⟨ζ, hζ⟩ := ms₀.isRealization.exists_rep w₀
    have h := hφs _ _ (hψs w₀ ζ hζ)
    rw [along_invAlong τ U hdom] at h
    exact ms₀.isRealization.unique _ _ ζ h hζ
  obtain ⟨φt, hφt⟩ := exists_target_fwd τ U hU hconst hdom mt mt₀
  obtain ⟨ψt, hψt⟩ := exists_target_inv τ U hU hconst hdom mt mt₀
  have htL : Function.LeftInverse ψt φt := fun w => by
    obtain ⟨η, hη⟩ := mt.isRealization.exists_rep w
    have h := hψt _ _ (hφt w η hη)
    rw [invForms_forms τ U hdom] at h
    exact mt.isRealization.unique _ _ η h hη
  have htR : Function.RightInverse ψt φt := fun w₀ => by
    obtain ⟨θ, hθ⟩ := mt₀.isRealization.exists_rep w₀
    have h := hφt _ _ (hψt w₀ θ hθ)
    rw [forms_invForms τ U hdom] at h
    exact mt₀.isRealization.unique _ _ θ h hθ
  exact ⟨ContinuousLinearEquiv.equivOfInverse φs ψs hsL hsR,
    ContinuousLinearEquiv.equivOfInverse φt ψt htL htR, hφs, hφt⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models

end
