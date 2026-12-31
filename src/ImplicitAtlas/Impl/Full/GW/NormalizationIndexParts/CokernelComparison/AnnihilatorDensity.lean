import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.AnnihilatorDist

/-!
# Local holomorphic density representing an annihilator `Λ` on each `SplitPatch`

Proves `annihilatorDist_dbar_eq_zero`, defines `localHolDensity` via `weyl_dbar`, and proves
`annihilator_pushY_eq_integral` for smooth compactly supported local sections.
-/

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology Manifold ContDiff BigOperators Classical ENNReal Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

lemma planeCoord_t2 : T2Space PlaneCoord :=
  ⟨fun {x y} hxy => by
    refine ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
      mem_ball_self (half_pos (dist_pos.2 hxy)), mem_ball_self (half_pos (dist_pos.2 hxy)),
      disjoint_left.2 fun z hzx hzy => ?_⟩
    have := dist_triangle x z y
    rw [mem_ball] at hzx hzy
    rw [dist_comm] at hzx
    linarith⟩

local instance (priority := high) instT2PlaneCoord : T2Space PlaneCoord := planeCoord_t2

lemma isClosed_of_isCompact_plane {K : Set PlaneCoord} (hK : IsCompact K) : IsClosed K :=
  hK.isClosed

private lemma hasCompactSupport_of_subset_plane {f : PlaneCoord → ℂ} {K : Set PlaneCoord}
    (hK : IsCompact K) (hf : tsupport f ⊆ K) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans hf)

private lemma mulVec_finset_sum {ι α : Type} [Fintype ι] (M : Matrix ι ι ℝ) (s : Finset α)
    (v : α → ι → ℝ) :
    M *ᵥ (∑ j ∈ s, v j) = ∑ j ∈ s, M *ᵥ v j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

section AnnihilatorDensity

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}
  {k : ℕ} {W Y : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma annihilatorDist_dbar_eq_zero (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0)
    (P : SplitPatch B d τ) (j : Fin n)
    (φ : PlaneCoord → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ P.coordOpen) :
    (annihilatorDist hHol RY Λ P j).toFun (dbarScalar φ) = 0 := by
  have hreal : ∀ ψ : PlaneCoord → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ P.coordOpen → annihilatorReal hHol RY Λ P j (dbarScalar ψ) = 0 := by
    intro ψ hψ hψs hψΩ
    let u : PlaneCoord → ι → ℝ := frameVec P j ψ
    have hu_cd : ContDiff ℝ k u :=
      (frameVec_contDiff hHol P j hψ hψΩ).of_le (WithTop.coe_le_coe.mpr le_top)
    have hu_supp : ∀ z ∉ tsupport ψ, u z = 0 := frameVec_supp P j subset_rfl
    let w : W := pushW B RW P.chartIdx hψs (P.isOpen_coordOpen hHol) hψΩ P.coordOpen_sub_core
      hu_cd hu_supp
    have hDw := D_pushW B RW RY D hD hk P.chartIdx hψs (P.isOpen_coordOpen hHol) hψΩ
      P.coordOpen_sub_core hu_cd hu_supp
    have happ_eq : (B.localOperator P.chartIdx).applySmooth u = frameVec P j (dbarScalar ψ) := by
      funext y
      by_cases hy : y ∈ P.coordOpen
      · have hev : u =ᶠ[𝓝 y] fun x => P.coordFrame x (Pi.single j (ψ x)) := by
          filter_upwards [(P.isOpen_coordOpen hHol).mem_nhds hy] with x hx
          simp [u, frameVec, if_pos hx]
        have hloc : (B.localOperator P.chartIdx).applySmooth u y =
            (B.localOperator P.chartIdx).applySmooth
              (fun x => P.coordFrame x (Pi.single j (ψ x))) y := by
          unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
          rw [hev.fderiv_eq, hev.self_of_nhds]
        rw [hloc]
        have hE_diff : ∀ v : Fin n → ℂ, DifferentiableAt ℝ (fun x => P.coordFrame x v) y := fun v =>
          ((P.coordFrame_contDiffOn hHol v).contDiffAt
            ((P.isOpen_coordOpen hHol).mem_nhds hy)).differentiableAt (by simp)
        have hψ_diff : DifferentiableAt ℝ (fun x => (Pi.single j (ψ x) : Fin n → ℂ)) y := by
          refine differentiableAt_pi.2 fun l => ?_
          by_cases hl : l = j
          · subst hl; simpa using hψ.contDiffAt.differentiableAt (by simp)
          · simp [Pi.single_eq_of_ne hl, differentiableAt_const]
        have hfr := localOperator_in_frame (B.J.J P.chartIdx) (B.localOperator P.chartIdx).B
          P.coordFrame (P.coordFrame_complex hy) hE_diff (hKill P y hy) hψ_diff
        have hD_eq : B.localOperator P.chartIdx =
            { A := fun x d => (1 / 2 : ℝ) • (if d = 0 then 1 else B.J.J P.chartIdx x)
              B := (B.localOperator P.chartIdx).B } := rfl
        rw [hD_eq, hfr]
        have hdbar_pi : dbarVec (fun x => (Pi.single j (ψ x) : Fin n → ℂ)) y =
            Pi.single j (dbarScalar ψ y) := by
          ext l
          by_cases hl : l = j
          · subst hl; simp [dbarVec]
          · simp [dbarVec, dbarScalar, Pi.single_eq_of_ne hl]
        simp [frameVec, if_pos hy, hdbar_pi]
      · have hy0 : y ∉ tsupport ψ := fun hm => hy (hψΩ hm)
        have h0 : u =ᶠ[𝓝 y] (fun _ => (0 : ι → ℝ)) := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy0] with x hx
          exact hu_supp x hx
        unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
        rw [h0.fderiv_eq, fderiv_const_apply, h0.self_of_nhds]
        simp [frameVec, if_neg hy]
    have hdbar_cd : ContDiff ℝ ∞ (dbarScalar ψ) := by
      unfold dbarScalar
      exact contDiff_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (planeDir 0)).contDiff.comp (hψ.fderiv_right (by simp))).add
          (contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ (planeDir 1)).contDiff.comp
            (hψ.fderiv_right (by simp)))))
    have hdbar_supp : tsupport (dbarScalar ψ) ⊆ tsupport ψ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
      by_contra hnot
      have h0 : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := not_mem_tsupport_iff_eventuallyEq.1 hnot
      apply hx; unfold dbarScalar; rw [h0.fderiv_eq, fderiv_const_apply]; simp
    have hdbar_cs : HasCompactSupport (dbarScalar ψ) :=
      hasCompactSupport_of_subset_plane hψs hdbar_supp
    rw [annihilatorReal_eq hHol RY Λ P j hdbar_cd hdbar_cs (hdbar_supp.trans hψΩ) hψs hψΩ hdbar_supp]
    have heqY : pushY B RY P.chartIdx hψs (P.isOpen_coordOpen hHol) hψΩ P.coordOpen_sub_core
        ((frameVec_contDiff hHol P j hdbar_cd (hdbar_supp.trans hψΩ)).of_le
          (WithTop.coe_le_coe.mpr le_top))
        (frameVec_supp P j hdbar_supp) = D w := by
      rw [hDw]
      exact pushY_congr RY P.chartIdx _ _ _ _ _ _ _ _ _ _ _ _ happ_eq.symm
    rw [heqY, hΛ w]
  have hI_dbar : (fun x => Complex.I * dbarScalar φ x) = dbarScalar (fun x => Complex.I * φ x) := by
    let mulI : ℂ →L[ℝ] ℂ :=
      { toFun := fun z => Complex.I * z
        map_add' := fun z w => mul_add _ _ _
        map_smul' := fun r z => by simp [Complex.real_smul]; ring
        cont := continuous_const.mul continuous_id }
    funext x
    have hfd : fderiv ℝ (fun y => Complex.I * φ y) x = mulI.comp (fderiv ℝ φ x) :=
      (mulI.hasFDerivAt.comp x (hφ.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
    unfold dbarScalar
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, mulI, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  change (annihilatorReal hHol RY Λ P j (dbarScalar φ) : ℂ) -
      Complex.I * (annihilatorReal hHol RY Λ P j (fun x => Complex.I * dbarScalar φ x) : ℂ) = 0
  rw [hI_dbar, hreal φ hφ hφs hφΩ,
    hreal (fun x => Complex.I * φ x) (contDiff_const.mul hφ) hφs.mul_left
      (tsupport_mul_subset_right.trans hφΩ)]
  simp

/-- Local holomorphic density on `P.coordOpen` representing an annihilator `Λ` of `range D`. -/
def localHolDensity (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0)
    (P : SplitPatch B d τ) (x : PlaneCoord) (j : Fin n) : ℂ :=
  (weyl_dbar (P.isOpen_coordOpen hHol) (annihilatorDist hHol RY Λ P j)
    (annihilatorDist_dbar_eq_zero hHol hKill hk RW RY D hD Λ hΛ P j)).choose x

lemma localHolDensity_differentiableAt (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0) (P : SplitPatch B d τ) (j : Fin n)
    {x : PlaneCoord} (hx : x ∈ P.coordOpen) :
    DifferentiableAt ℂ (fun z => localHolDensity hHol hKill hk RW RY D hD Λ hΛ P (planeToC.symm z) j)
      (planeToC x) :=
  (weyl_dbar (P.isOpen_coordOpen hHol) (annihilatorDist hHol RY Λ P j)
    (annihilatorDist_dbar_eq_zero hHol hKill hk RW RY D hD Λ hΛ P j)).choose_spec.1 x hx

lemma localHolDensity_continuousOn (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0) (P : SplitPatch B d τ) (j : Fin n) :
    ContinuousOn (fun x => localHolDensity hHol hKill hk RW RY D hD Λ hΛ P x j) P.coordOpen :=
  (weyl_dbar (P.isOpen_coordOpen hHol) (annihilatorDist hHol RY Λ P j)
    (annihilatorDist_dbar_eq_zero hHol hKill hk RW RY D hD Λ hΛ P j)).choose_spec.2.1

set_option maxHeartbeats 400000 in
/-- On any `SplitPatch` `P`, `Λ (pushY v)` equals the chart integral against `dualFrame (localHolDensity)`. -/
lemma annihilator_pushY_eq_integral (hHol : HolomorphicCharts Γ B)
    (hKill : ∀ (P : SplitPatch B d τ), ∀ y ∈ P.coordOpen, ∀ v : Fin n → ℂ,
      (B.localOperator P.chartIdx).applySmooth (fun x => P.coordFrame x v) y = 0)
    (hk : 1 ≤ k)
    (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ w, Λ (D w) = 0) (P : SplitPatch B d τ)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVΩ : V ⊆ P.coordOpen)
    {v : PlaneCoord → ι → ℝ} (hv : ContDiff ℝ ∞ v) (hsupp : ∀ z ∉ K, v z = 0) :
    Λ (pushY B RY P.chartIdx hK hV hKV (hVΩ.trans P.coordOpen_sub_core)
        (hv.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp) =
      ∫ x in P.coordOpen,
        ∑ i : ι, v x i * dualFrame (P.coordFrame x)
          (localHolDensity hHol hKill hk RW RY D hD Λ hΛ P x) i := by
  let H := localHolDensity hHol hKill hk RW RY D hD Λ hΛ P
  let u : PlaneCoord → (Fin n → ℂ) := fun x =>
    if x ∈ P.coordOpen then (P.coordFrame x).symm (v x) else 0
  have hKΩ : K ⊆ P.coordOpen := hKV.trans hVΩ
  have hu_supp : ∀ z ∉ K, u z = 0 := fun z hz => by simp [u, hsupp z hz]
  have hu_cd : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ P.coordOpen
    · have hnhds := (P.isOpen_coordOpen hHol).mem_nhds hx
      have hsym : ∀ i : ι, ContDiffAt ℝ ∞ (fun y => (P.coordFrame y).symm (Pi.single i 1)) x :=
        fun i => (frame_symm_contDiffOn (P.isOpen_coordOpen hHol) P.coordFrame
          (P.coordFrame_contDiffOn hHol) (Pi.single i 1)).contDiffAt hnhds
      have hsum_cd : ContDiffAt ℝ ∞ (fun y =>
          ∑ i : ι, v y i • (P.coordFrame y).symm (Pi.single i 1)) x :=
        ContDiffAt.sum fun i _ =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.contDiffAt.comp x
            hv.contDiffAt).smul (hsym i)
      refine hsum_cd.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y hy
      simp only [u, if_pos hy]
      have hv_eq : v y = ∑ i : ι, v y i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    · have hxK : x ∉ K := fun hm => hx (hKΩ hm)
      refine (contDiffAt_const (c := (0 : Fin n → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_of_isCompact_plane hK).isOpen_compl.mem_nhds hxK] with y hy
      exact hu_supp y hy
  have huj_cd : ∀ j : Fin n, ContDiff ℝ ∞ (fun x => u x j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff.comp hu_cd
  have huj_K : ∀ j : Fin n, tsupport (fun x => u x j) ⊆ K := fun j =>
    closure_minimal (fun x hx => by
      by_contra hnot; exact hx (by simp [hu_supp x hnot])) (isClosed_of_isCompact_plane hK)
  have huj_cs : ∀ j : Fin n, HasCompactSupport (fun x => u x j) := fun j =>
    hasCompactSupport_of_subset_plane hK (huj_K j)
  have hv_sum : v = fun x => ∑ j : Fin n, frameVec P j (fun y => u y j) x := by
    funext x
    by_cases hx : x ∈ P.coordOpen
    · simp only [frameVec, if_pos hx, ← map_sum]
      have hu_eq : ∑ j : Fin n, (Pi.single j (u x j) : Fin n → ℂ) = u x := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu_eq]
      simp only [u, if_pos hx, LinearEquiv.apply_symm_apply]
    · have hxK : x ∉ K := fun hm => hx (hKΩ hm)
      simp [frameVec, if_neg hx, hsupp x hxK]
  have hpush_sum :
      pushY B RY P.chartIdx hK hV hKV (hVΩ.trans P.coordOpen_sub_core)
        (hv.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp =
      ∑ j : Fin n, pushY B RY P.chartIdx hK (P.isOpen_coordOpen hHol) hKΩ P.coordOpen_sub_core
        ((frameVec_contDiff hHol P j (huj_cd j) ((huj_K j).trans hKΩ)).of_le
          (WithTop.coe_le_coe.mpr le_top))
        (frameVec_supp P j (huj_K j)) := by
    refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
    have hsec_sum : RY.sec (∑ j : Fin n,
        pushY B RY P.chartIdx hK (P.isOpen_coordOpen hHol) hKΩ P.coordOpen_sub_core
          ((frameVec_contDiff hHol P j (huj_cd j) ((huj_K j).trans hKΩ)).of_le
            (WithTop.coe_le_coe.mpr le_top))
          (frameVec_supp P j (huj_K j))) b =ᵐ[volume.restrict (B.S.core b)]
        fun x => ∑ j : Fin n, glue B B.F P.chartIdx (frameVec P j (fun y => u y j)) b x := by
      rw [map_sum]
      have hall : ∀ᵐ x ∂volume.restrict (B.S.core b), ∀ j : Fin n,
          RY.sec (pushY B RY P.chartIdx hK (P.isOpen_coordOpen hHol) hKΩ P.coordOpen_sub_core
            ((frameVec_contDiff hHol P j (huj_cd j) ((huj_K j).trans hKΩ)).of_le
              (WithTop.coe_le_coe.mpr le_top))
            (frameVec_supp P j (huj_K j))) b x =
          glue B B.F P.chartIdx (frameVec P j (fun y => u y j)) b x :=
        ae_all_iff.2 fun j => pushY_sec B RY P.chartIdx hK (P.isOpen_coordOpen hHol) hKΩ
          P.coordOpen_sub_core _ _ b
      filter_upwards [hall] with x hx
      simp only [Finset.sum_apply, hx]
    filter_upwards [pushY_sec B RY P.chartIdx hK hV hKV (hVΩ.trans P.coordOpen_sub_core)
      (hv.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp b, hsec_sum] with x h1 h2
    rw [map_sub]
    show RY.sec _ b x - RY.sec _ b x = 0
    rw [h1, h2]
    have hglue_eq : glue B B.F P.chartIdx v b x =
        ∑ j : Fin n, glue B B.F P.chartIdx (frameVec P j (fun y => u y j)) b x := by
      simp only [glue]; split_ifs with ho
      · conv_lhs => rw [hv_sum]
        exact mulVec_finset_sum _ Finset.univ (fun j => frameVec P j (fun y => u y j) (B.S.change b P.chartIdx x))
      · simp
    rw [hglue_eq, sub_self]
  have hint_j : ∀ j : Fin n, Integrable (fun x => H x j * u x j) volume := by
    intro j
    have hcont : ContinuousOn (fun x => H x j * u x j) K :=
      ((localHolDensity_continuousOn hHol hKill hk RW RY D hD Λ hΛ P j).mono hKΩ).mul
        (huj_cd j).continuous.continuousOn
    have h1 : IntegrableOn (fun x => H x j * u x j) K volume := hcont.integrableOn_compact hK
    have h2 : IntegrableOn (fun x => H x j * u x j) Kᶜ volume :=
      (integrableOn_zero (s := Kᶜ) (μ := volume)).congr_fun
        (fun x hx => by simp [hu_supp x hx]) (isClosed_of_isCompact_plane hK).isOpen_compl.measurableSet
    rw [← integrableOn_univ, ← union_compl_self K]
    exact h1.union h2
  have hre_term : ∀ j : Fin n,
      annihilatorReal hHol RY Λ P j (fun x => u x j) =
        ∫ x : PlaneCoord, (u x j * H x j).re := by
    intro j
    have hw := (weyl_dbar (P.isOpen_coordOpen hHol) (annihilatorDist hHol RY Λ P j)
      (annihilatorDist_dbar_eq_zero hHol hKill hk RW RY D hD Λ hΛ P j)).choose_spec.2.2
      (fun x => u x j) (huj_cd j) (huj_cs j) ((huj_K j).trans hKΩ)
    have hre := congrArg Complex.re hw
    have hlhs : ((annihilatorDist hHol RY Λ P j).toFun (fun x => u x j)).re =
        annihilatorReal hHol RY Λ P j (fun x => u x j) := by
      simp [annihilatorDist]
    rw [hlhs] at hre
    rw [hre]
    change Complex.reCLM (∫ x : PlaneCoord, H x j * u x j) = _
    rw [← Complex.reCLM.integral_comp_comm (hint_j j)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
  rw [hpush_sum, map_sum]
  trans ∑ j : Fin n, ∫ x : PlaneCoord, (u x j * H x j).re
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← annihilatorReal_eq hHol RY Λ P j (huj_cd j) (huj_cs j) ((huj_K j).trans hKΩ)
      hK hKΩ (huj_K j), hre_term j]
  have hint_re : ∀ j : Fin n, Integrable (fun x => (u x j * H x j).re) volume := fun j =>
    Complex.reCLM.integrable_comp
      ((hint_j j).congr (Eventually.of_forall fun x => mul_comm (H x j) (u x j)))
  rw [← integral_finset_sum _ fun j _ => hint_re j]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.coordOpen) fun x hx => by
    have hxK : x ∉ K := fun hm => hx (hKΩ hm)
    simp [hu_supp x hxK]]
  refine setIntegral_congr_fun (P.isOpen_coordOpen hHol).measurableSet fun x hx => ?_
  have hvx : v x = P.coordFrame x (u x) := by
    simp only [u, if_pos hx, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [hvx, sum_mul_dualFrame]
  simp only [Complex.re_sum]; rfl

end AnnihilatorDensity

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
