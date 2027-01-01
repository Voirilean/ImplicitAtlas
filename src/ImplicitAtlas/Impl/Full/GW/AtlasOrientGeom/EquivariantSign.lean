import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.Contract
import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.RebaseAlgebra
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Constancy.Main

/-!
# Step 3: `Γ_I`-Equivariant Witness-Chart Sign Function `σ(e, z)`

From `EquivariantLocalModelsAnchored`, `TransitionPoint`, `GeometryAlign.Main.proved`,
`Naturality.Main.proved`, `Constancy.Main.proved`, and `RebaseFormula`, constructs the
witness-chart sign function `σ : ChartOf J β α m → ↥(Vertical.locus J β α) → ℤˣ` satisfying:
1. Positive transition compatibility (`0 < σ e z * σ e' z * det L`);
2. Local constancy near every `SmoothAt e x`;
3. `Γ_I`-equivariance `σ (T.symm.toPartialHomeomorph.trans e) (T z) = detSign (det (actCoeff γ)) * σ e z`.
-/

noncomputable section

open scoped Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

/-- Build a linear equivalence `Par m ≃ₗ[ℝ] Par m` from a continuous linear map with nonzero det. -/
private def clmToLinearEquiv {m : ℕ} (L : Par m →L[ℝ] Par m)
    (hdet : LinearMap.det L.toLinearMap ≠ 0) : Par m ≃ₗ[ℝ] Par m :=
  LinearMap.equivOfDetNeZero L.toLinearMap hdet

private lemma clmToLinearEquiv_toCLM {m : ℕ} (L : Par m →L[ℝ] Par m)
    (hdet : LinearMap.det L.toLinearMap ≠ 0) :
    (clmToLinearEquiv L hdet).toContinuousLinearMap = L :=
  ContinuousLinearMap.ext fun _ => rfl

private lemma between_unique {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(Vertical.locus J β α)]
    {e f : ChartOf J β α m} {z : ↥(Vertical.locus J β α)} {L₁ L₂ : Par m ≃ₗ[ℝ] Par m}
    (h₁ : Between e f z L₁) (h₂ : Between e f z L₂) : L₁ = L₂ := by
  have heq := h₁.unique h₂
  exact LinearEquiv.ext fun v => DFunLike.congr_fun heq v

/-- Chain rule for chart transitions `e → e' → r` at `z`. -/
private lemma transition_chain {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(Vertical.locus J β α)]
    {e e' r : ChartOf J β α m} {z : ↥(Vertical.locus J β α)}
    (he : z ∈ e.source) (he' : z ∈ e'.source)
    {L : Par m →L[ℝ] Par m} {M : Par m →L[ℝ] Par m}
    (hL : HasFDerivAt (fun v => e' (e.symm v)) L (e z))
    (hM : HasFDerivAt (fun w => r (e'.symm w)) M (e' z)) :
    HasFDerivAt (fun v => r (e.symm v)) (M.comp L) (e z) := by
  have hcomp : HasFDerivAt (fun v => r (e'.symm (e' (e.symm v)))) (M.comp L) (e z) := by
    have hpt : e' (e.symm (e z)) = e' z := by rw [e.left_inv he]
    rw [← hpt] at hM
    exact hM.comp (e z) hL
  refine hcomp.congr_of_eventuallyEq ?_
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source
  have hmem : e z ∈ e.target ∩ e.symm ⁻¹' e'.source :=
    ⟨e.map_source he, by show e.symm (e z) ∈ e'.source; rw [e.left_inv he]; exact he'⟩
  filter_upwards [hopen.mem_nhds hmem] with v hv
  show r (e.symm v) = r (e'.symm (e' (e.symm v)))
  rw [e'.left_inv hv.2]

/-- Existence of a transition-compatible, locally constant, `Γ_I`-equivariant witness-chart sign
function `σ` from `EquivariantLocalModelsAnchored` and `RebaseFormula`. -/
theorem exists_equivariant_chart_sign (hRebase : RebaseFormula)
    {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(Vertical.locus J β α)]
    (hCO : ChartObligations J β α)
    (hTrans : ∀ (e f : ChartOf J β α m) z,
      SmoothOrient.SmoothAt e z → SmoothOrient.SmoothAt f z → TransitionPoint e f z)
    (hLoc : EquivariantLocalModelsAnchored J β α m) :
    ∃ σ : ChartOf J β α m → ↥(Vertical.locus J β α) → ℤˣ,
      (∀ e e' z (L : Par m →L[ℝ] Par m),
        SmoothOrient.SmoothAt e z → SmoothOrient.SmoothAt e' z →
        HasFDerivAt (fun v => e' (e.symm v)) L (e z) →
        0 < ((σ e z : ℤ) : ℝ) * ((σ e' z : ℤ) : ℝ) * LinearMap.det L.toLinearMap) ∧
      (∀ e x, SmoothOrient.SmoothAt e x →
        ∀ᶠ z in 𝓝 x, SmoothOrient.SmoothAt e z → σ e z = σ e x) ∧
      (∀ (γ : ThickenedMap.Gamma α)
        (T : ↥(Vertical.locus J β α) ≃ₜ ↥(Vertical.locus J β α))
        (_ : ∀ y, (T y).val = γ • y.val)
        (e : ChartOf J β α m) (z : ↥(Vertical.locus J β α)),
        SmoothOrient.SmoothAt e z →
        σ (T.symm.toPartialHomeomorph.trans e) (T z) =
          detSign (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap) * σ e z) := by
  classical
  obtain ⟨k, coeffBasis, r, a, href, hloc⟩ := hLoc
  let σ : ChartOf J β α m → ↥(Vertical.locus J β α) → ℤˣ := fun e z =>
    if hz : SmoothOrient.SmoothAt e z then
      let hT := hTrans e (r z ⟨e, hz⟩) z hz (href z ⟨e, hz⟩).1
      detSign (LinearMap.det hT.choose.toLinearMap) * (a z ⟨e, hz⟩).sign
    else 1
  have hσ_eq : ∀ {e : ChartOf J β α m} {z : ↥(Vertical.locus J β α)}
      (hz : SmoothOrient.SmoothAt e z) {L : Par m ≃ₗ[ℝ] Par m},
      Between e (r z ⟨e, hz⟩) z L →
      σ e z = ((a z ⟨e, hz⟩).change L).sign := by
    intro e z hz L hL
    have hT := hTrans e (r z ⟨e, hz⟩) z hz (href z ⟨e, hz⟩).1
    let L0 := clmToLinearEquiv hT.choose hT.choose_spec.2
    have hL0 : Between e (r z ⟨e, hz⟩) z L0 := by
      unfold Between
      rw [clmToLinearEquiv_toCLM]
      exact hT.choose_spec.1
    have heq : L0 = L := between_unique hL0 hL
    simp only [σ, dif_pos hz]
    rw [modelAt_change_sign hRebase (a z ⟨e, hz⟩) L, ← heq]
    rfl
  refine ⟨σ, ?_, ?_, ?_⟩
  · -- (1) Transition sign compatibility
    intro e e' z L hz hz' hL
    have hTe := hTrans e (r z ⟨e, hz⟩) z hz (href z ⟨e, hz⟩).1
    have hTe' := hTrans e' (r z ⟨e', hz'⟩) z hz' (href z ⟨e', hz'⟩).1
    have hchain : HasFDerivAt (fun v => r z ⟨e, hz⟩ (e.symm v)) (hTe'.choose.comp L) (e z) :=
      transition_chain hz.1 hz'.1 hL hTe'.choose_spec.1
    have huniq : hTe.choose = hTe'.choose.comp L := hTe.choose_spec.1.unique hchain
    have hdet_eq : LinearMap.det hTe.choose.toLinearMap =
        LinearMap.det hTe'.choose.toLinearMap * LinearMap.det L.toLinearMap := by
      rw [huniq]; exact LinearMap.det_comp _ _
    have hdetL_ne : LinearMap.det L.toLinearMap ≠ 0 := fun h0 => by
      have h1 := hTe.choose_spec.2; rw [hdet_eq, h0, mul_zero] at h1; exact h1 rfl
    have hsig_e : σ e z = detSign (LinearMap.det hTe.choose.toLinearMap) * (a z ⟨e, hz⟩).sign :=
      dif_pos hz
    have hsig_e' : σ e' z = detSign (LinearMap.det hTe'.choose.toLinearMap) * (a z ⟨e', hz'⟩).sign :=
      dif_pos hz'
    have hprod_unit : σ e z * σ e' z = detSign (LinearMap.det L.toLinearMap) := by
      rw [hsig_e, hsig_e', hdet_eq, detSign_mul hTe'.choose_spec.2 hdetL_ne]
      have ha_sq : (a z ⟨e, hz⟩).sign * (a z ⟨e', hz'⟩).sign = 1 := by
        rcases Int.units_eq_one_or (a z ⟨e, hz⟩).sign with h | h <;> simp [h]
      have hte'_sq : detSign (LinearMap.det hTe'.choose.toLinearMap) *
          detSign (LinearMap.det hTe'.choose.toLinearMap) = 1 := by
        rcases Int.units_eq_one_or (detSign (LinearMap.det hTe'.choose.toLinearMap)) with h | h <;>
          simp [h]
      calc (detSign (LinearMap.det hTe'.choose.toLinearMap) *
              detSign (LinearMap.det L.toLinearMap) * (a z ⟨e, hz⟩).sign) *
            (detSign (LinearMap.det hTe'.choose.toLinearMap) * (a z ⟨e', hz'⟩).sign)
          = (detSign (LinearMap.det hTe'.choose.toLinearMap) *
              detSign (LinearMap.det hTe'.choose.toLinearMap)) *
            ((a z ⟨e, hz⟩).sign * (a z ⟨e', hz'⟩).sign) *
            detSign (LinearMap.det L.toLinearMap) := by ac_rfl
        _ = detSign (LinearMap.det L.toLinearMap) := by rw [hte'_sq, ha_sq, one_mul, one_mul]
    have hmul := detSign_mul_pos hdetL_ne
    rw [← hprod_unit, Units.val_mul, Int.cast_mul] at hmul
    exact hmul
  · -- (2) Local constancy of `σ e` near `x`
    intro e x hx
    obtain ⟨U, hU, hUp, E', H', iE1, iE2, iE3, iH1, iH2, iH3, I', K', f,
      hDcont, hCcont, hfcont, hzall⟩ := hloc e x hx
    have hval_on_U : ∀ z ∈ U, ∀ hz : SmoothOrient.SmoothAt e z,
        σ e z = (ModelAt.mk E' H' I' K' (f z)).sign := by
      intro z hzU hz
      obtain ⟨H0, H1, iH0a, iH0m, iH1a, iH1m, D₁, hcompat, _⟩ := hzall z hzU
      have hT := hTrans e (r z ⟨e, hz⟩) z hz (href z ⟨e, hz⟩).1
      let L := clmToLinearEquiv hT.choose hT.choose_spec.2
      have hL : Between e (r z ⟨e, hz⟩) z L := by
        unfold Between; rw [clmToLinearEquiv_toCLM]; exact hT.choose_spec.1
      obtain ⟨D₂, hcomp⟩ := hcompat hz L hL
      have halign := AtlasRegularity.SmoothOrientSign.GeometryAlign.Main.proved hCO k coeffBasis
        z _ _ D₂ D₁ L hcomp
      rw [hσ_eq hz hL]
      unfold ModelAt.sign
      rw [aligned_value_eq hRebase halign]
    filter_upwards [hU] with z hzU hz
    rw [hval_on_U z hzU hz, hval_on_U x (mem_of_mem_nhds hU) hx]
    obtain ⟨γp, hγp⟩ := hUp.joinedIn x (mem_of_mem_nhds hU) z hzU
    have hconst := AtlasRegularity.SmoothOrientSign.Constancy.Main.proved I' K' (fun t => f (γp t))
      (hDcont.comp_continuous γp.continuous hγp)
      (hCcont.comp_continuous γp.continuous hγp)
      (fun q => (hfcont q).comp_continuous γp.continuous hγp)
    simp only [Path.source, Path.target] at hconst
    unfold ModelAt.sign
    rw [hconst]
  · -- (3) `Γ_I`-equivariance of `σ`
    intro γ T hT e z hz
    obtain ⟨U, hU, _, E', H', iE1, iE2, iE3, iH1, iH2, iH3, I', K', f,
      _, _, _, hzall⟩ := hloc e z hz
    obtain ⟨H0, H1, iH0a, iH0m, iH1a, iH1m, D₁, hcompat, hγcompat⟩ :=
      hzall z (mem_of_mem_nhds hU)
    have hTe := hTrans e (r z ⟨e, hz⟩) z hz (href z ⟨e, hz⟩).1
    let L := clmToLinearEquiv hTe.choose hTe.choose_spec.2
    have hL : Between e (r z ⟨e, hz⟩) z L := by
      unfold Between; rw [clmToLinearEquiv_toCLM]; exact hTe.choose_spec.1
    obtain ⟨D₂, hcomp⟩ := hcompat hz L hL
    have halign₁ := AtlasRegularity.SmoothOrientSign.GeometryAlign.Main.proved hCO k coeffBasis
      z _ _ D₂ D₁ L hcomp
    have hσz : σ e z = (ModelAt.mk E' H' I' K' (f z)).sign := by
      rw [hσ_eq hz hL]; unfold ModelAt.sign; rw [aligned_value_eq hRebase halign₁]
    have hz' : SmoothOrient.SmoothAt (T.symm.toPartialHomeomorph.trans e) (T z) :=
      smoothAt_act γ T hT hz
    let eγ := T.symm.toPartialHomeomorph.trans e
    have hTeγ := hTrans eγ (r (T z) ⟨eγ, hz'⟩) (T z) hz' (href (T z) ⟨eγ, hz'⟩).1
    let L' := clmToLinearEquiv hTeγ.choose hTeγ.choose_spec.2
    have hL' : Between eγ (r (T z) ⟨eγ, hz'⟩) (T z) L' := by
      unfold Between; rw [clmToLinearEquiv_toCLM]; exact hTeγ.choose_spec.1
    obtain ⟨D₂', hcomp'⟩ := hγcompat γ T hT hz hz' L' hL'
    have halign₂ := AtlasRegularity.SmoothOrientSign.GeometryAlign.Main.proved hCO k coeffBasis
      ⟨γ • z.val, act_mem_locus γ z.2⟩ _ _ D₂' (actAnchor D₁ γ) L' hcomp'
    rw [hσ_eq hz' hL', hσz]
    have hsign_eq : ((a (T z) ⟨eγ, hz'⟩).change L').sign =
        (actModelAt (ModelAt.mk E' H' I' K' (f z)) coeffBasis γ).sign := by
      unfold ModelAt.sign
      rw [aligned_value_eq hRebase halign₂]
    rw [hsign_eq, actModelAt_sign hRebase]

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
