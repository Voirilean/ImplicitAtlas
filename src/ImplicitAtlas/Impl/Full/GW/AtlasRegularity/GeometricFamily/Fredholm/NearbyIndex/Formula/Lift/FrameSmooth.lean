import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.Defs
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Frames

/-!
# Smooth Frame Transitions from `FrameSmooth B`

Given `FrameSmooth B`, proves that the transition matrix from any smooth local target-bundle frame
`F` into `B.e a` is `C^∞` on any open set mapping into a single chart of `I.X`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

/-- On an open set `U` where `y ↦ M y` is `C^∞` and pointwise invertible, `y ↦ (M y)⁻¹` is `C^∞`. -/
lemma contDiffOn_matrix_inv {d : ℕ}
    {U : Set PlaneCoord} {M : PlaneCoord → Matrix (Fin d) (Fin d) ℝ}
    (hM : ContDiffOn ℝ ∞ (fun y i j => M y i j) U)
    (hdet : ∀ y ∈ U, (M y).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun y i j => (M y)⁻¹ i j) U := by
  have hMij : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) U := fun i j =>
    contDiffOn_pi.mp (contDiffOn_pi.mp hM i) j
  rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
  exact matrix_inv_contDiffOn hMij hdet i j

/-- Smooth frame matrix from a smooth target-bundle frame `F` to `B.e a` on an open set `U`
mapping into a single chart `(chartAt I.V x₀).source` of `I.X`. -/
lemma smooth_frame_transition {g : G I} {p : g.D.P} (B : BundleData I g p) (hsm : FrameSmooth B)
    (a : B.A) {U : Set PlaneCoord} (hU : IsOpen U) (hUt : U ⊆ (B.bundle.S.chart a).target)
    (x₀ : I.X)
    (hx₀ : letI := I.J.ac.manifold
      ∀ y ∈ U, fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)) ∈ (chartAt I.V x₀).source)
    (F : PlaneCoord → (Fin (Module.finrank ℝ I.V) → ℝ) → I.V)
    (hF_lin : ∀ y ∈ U, IsLinearMap ℝ (F y))
    (hF_sm : letI := I.J.ac.manifold
      ∀ v : Fin (Module.finrank ℝ I.V) → ℝ,
        ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
          (fun y => (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)), F y v⟩ :
            TangentBundle 𝓘(ℝ, I.V) I.X)) U) :
    let M : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
      fun y i j => (B.e a ((B.bundle.S.chart a).symm y)).symm
        (F y (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)) i
    ContDiffOn ℝ ∞ (fun y i j => M y i j) U ∧
      ∀ y ∈ U, ∀ v : Fin (Module.finrank ℝ I.V) → ℝ,
        (M y).mulVec v = (B.e a ((B.bundle.S.chart a).symm y)).symm (F y v) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  intro M
  have hmul : ∀ y ∈ U, ∀ v : Fin (Module.finrank ℝ I.V) → ℝ,
      (M y).mulVec v = (B.e a ((B.bundle.S.chart a).symm y)).symm (F y v) := by
    intro y hy v
    have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hFl : F y v = ∑ j, v j • F y (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ) := by
      conv_lhs => rw [hv]
      have hlin := hF_lin y hy
      let fl : (Fin (Module.finrank ℝ I.V) → ℝ) →ₗ[ℝ] I.V :=
        { toFun := F y, map_add' := hlin.map_add, map_smul' := hlin.map_smul }
      change fl (∑ j, v j • (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)) =
        ∑ j, v j • fl (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    rw [hFl, map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, _root_.map_smul, Pi.smul_apply,
      smul_eq_mul, M, mul_comm]
  refine ⟨?_, hmul⟩
  let triv := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  let e0 : I.V ≃ₗ[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ) := (Module.finBasis ℝ I.V).equivFun
  let MB : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    fun y i j => e0 (triv (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)),
      B.e a ((B.bundle.S.chart a).symm y) (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)⟩ : I.TX)).2 i
  let MF : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    fun y i j => e0 (triv (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)),
      F y (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)⟩ : I.TX)).2 i
  have htriv_cd : ∀ (sec : PlaneCoord → I.V),
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)), sec y⟩ : I.TX)) U →
      ContDiffOn ℝ ∞ (fun y => e0 (triv (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)),
        sec y⟩ : I.TX)).2) U := by
    intro sec hsec
    let gsec : PlaneCoord → I.TX :=
      fun y => ⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)), sec y⟩
    have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (fun y => (triv (gsec y)).2) U := by
      intro y hy
      have hsrc : gsec y ∈ triv.source := triv.mem_source.2 (hx₀ y hy)
      exact ((triv.contMDiffAt_iff (f := gsec) hsrc).1
        (hsec.contMDiffAt (hU.mem_nhds hy))).2.contMDiffWithinAt
    exact (e0.toLinearMap.toContinuousLinearMap.contDiff).comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.mp h2)
  have hMB_cd : ContDiffOn ℝ ∞ (fun y i j => MB y i j) U := by
    rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)),
          B.e a ((B.bundle.S.chart a).symm y) (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)⟩ : I.TX)) U :=
      (hsm a (Pi.single j (1 : ℝ))).comp ((chart_symm_contMDiffOn B a).mono hUt)
        (fun y hy => (B.bundle.S.chart a).map_target (hUt hy))
    exact contDiffOn_pi.mp (htriv_cd _ hcomp) i
  have hMF_cd : ContDiffOn ℝ ∞ (fun y i j => MF y i j) U := by
    rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    exact contDiffOn_pi.mp (htriv_cd _ (hF_sm (Pi.single j (1 : ℝ)))) i
  have hMB_mul : ∀ y ∈ U, ∀ v : Fin (Module.finrank ℝ I.V) → ℝ,
      (MB y).mulVec v =
        e0 (triv (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)),
          B.e a ((B.bundle.S.chart a).symm y) v⟩ : I.TX)).2 := by
    intro y hy v
    let tl : I.V ≃ₗ[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ) :=
      (triv.linearEquivAt ℝ _ (hx₀ y hy)).trans e0
    let fB : (Fin (Module.finrank ℝ I.V) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ) :=
      tl.toLinearMap.comp (B.e a ((B.bundle.S.chart a).symm y)).toLinearMap
    have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    change (MB y).mulVec v = fB v
    conv_rhs => rw [hv, map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hMB_det : ∀ y ∈ U, (MB y).det ≠ 0 := by
    intro y hy
    have hinj : Function.Injective (MB y).mulVec := by
      intro v₁ v₂ h12
      rw [hMB_mul y hy v₁, hMB_mul y hy v₂] at h12
      have h12' : triv.linearEquivAt ℝ _ (hx₀ y hy) (B.e a ((B.bundle.S.chart a).symm y) v₁) =
          triv.linearEquivAt ℝ _ (hx₀ y hy) (B.e a ((B.bundle.S.chart a).symm y) v₂) :=
        e0.injective h12
      exact (B.e a ((B.bundle.S.chart a).symm y)).injective
        ((triv.linearEquivAt ℝ _ (hx₀ y hy)).injective h12')
    by_contra h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hinj (by simpa [Matrix.mulVec_zero] using hv0))
  have hM_eq : EqOn (fun y i j => M y i j) (fun y i j => ((MB y)⁻¹ * MF y) i j) U := by
    intro y hy
    have hmul_eq : MB y * M y = MF y := by
      ext i j
      have hcol : (MB y).mulVec (fun k => M y k j) = fun k => MF y k j := by
        rw [hMB_mul y hy]
        have hbe : B.e a ((B.bundle.S.chart a).symm y) (fun k => M y k j) =
            F y (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ) :=
          (B.e a ((B.bundle.S.chart a).symm y)).apply_symm_apply _
        rw [hbe]
      exact congrFun hcol i
    have hleft : (MB y)⁻¹ * MF y = M y := by
      rw [← hmul_eq, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hMB_det y hy)), Matrix.one_mul]
    ext i j
    exact (congrArg (fun N => N i j) hleft).symm
  have hinv_cd := contDiffOn_matrix_inv hMB_cd hMB_det
  have hprod_cd : ContDiffOn ℝ ∞ (fun y i j => ((MB y)⁻¹ * MF y) i j) U := by
    rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    simp_rw [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp hinv_cd i) k).mul
        (contDiffOn_pi.mp (contDiffOn_pi.mp hMF_cd k) j)
  exact hprod_cd.congr hM_eq

/-- Continuity at `y₀` of the matrix inverse `(M y)⁻¹` when `M` is continuous at `y₀` with
nonvanishing determinant at `y₀`. -/
lemma continuousAt_matrix_inv {d : ℕ}
    {M : PlaneCoord → Matrix (Fin d) (Fin d) ℝ} {y₀ : PlaneCoord}
    (hM : ∀ i j, ContinuousAt (fun y => M y i j) y₀)
    (hdet : (M y₀).det ≠ 0) :
    ∀ i j, ContinuousAt (fun y => (M y)⁻¹ i j) y₀ := by
  have hdet_c : ContinuousAt (fun y => (M y).det) y₀ := by
    have hsum : ContinuousAt (fun y => ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, M y (σ i) i) y₀ :=
      tendsto_finset_sum _ fun σ _ =>
        continuousAt_const.mul (tendsto_finset_prod _ fun i _ => hM (σ i) i)
    exact hsum.congr (Filter.Eventually.of_forall fun y => by
      simp [Matrix.det_apply', Units.smul_def, zsmul_eq_mul])
  have hadj_c : ∀ i j, ContinuousAt (fun y => (M y).adjugate i j) y₀ := fun i j => by
    let B : PlaneCoord → Matrix (Fin d) (Fin d) ℝ :=
      fun y => (M y).updateRow j (Pi.single i (1 : ℝ))
    have hB : ∀ r c, ContinuousAt (fun y => B y r c) y₀ := fun r c => by
      by_cases hr : r = j
      · subst hr; simpa [B, Matrix.updateRow_self] using continuousAt_const
      · simpa [B, Matrix.updateRow_ne hr] using hM r c
    have hsum : ContinuousAt (fun y => ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin d, B y (σ k) k) y₀ :=
      tendsto_finset_sum _ fun σ _ =>
        continuousAt_const.mul (tendsto_finset_prod _ fun k _ => hB (σ k) k)
    exact hsum.congr (Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [Matrix.adjugate_apply, Matrix.det_apply'])
  intro i j
  have heq : (fun y => (M y)⁻¹ i j) = fun y => ((M y).det)⁻¹ * (M y).adjugate i j := by
    funext y; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv', smul_eq_mul]
  rw [heq]
  exact (hdet_c.inv₀ hdet).mul (hadj_c i j)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
