import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Proof
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.SmoothBound

/-!
# Pushing compactly supported smooth local sections to global Sobolev spaces

Given a `CompactNormalizedBundle` and realizations `RW`, `RY`, we push compactly supported
smooth local sections in a chart core to `W` and `Y`, prove operator commutation
`D (pushW u) = pushY ((B.localOperator a).applySmooth u)`, and prove uniform `C^{k-1}`
Sobolev bounds on `pushY`.
-/

noncomputable section

open MeasureTheory Filter Metric Set Matrix
open scoped Topology ContDiff BigOperators ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)
  {k : ℕ} {W Y : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma glue_mem_sobolevSections (T : BundleCocycle B.S ι) (hT : T.IsSmooth) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a) (m : ℕ)
    {u : PlaneCoord → ι → ℝ} (hu : ContDiff ℝ m u) (hsupp : ∀ z ∉ K, u z = 0) :
    glue B T a u ∈ sobolevSections B.S T m 2 := by
  have huS : IsChartSobolevVec V m 2 u := fun i =>
    (isChartSobolev_and_norm_le_of_contDiff hK hV hKV m (contDiff_pi.mp hu i)
      (fun z hz => by rw [hsupp z hz]; rfl)).1
  refine ⟨glue_compatible B T a u, fun b => ?_⟩
  obtain ⟨_, _, hb⟩ := glue_bound B T hT a b hK hV hKV hVc m
  exact (hb u hsupp huS).1

/-- Push a compactly supported smooth local section in chart `a` to the global space `W`. -/
def pushW (RW : SobolevRealization B.S B.T k 2 W) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a)
    {u : PlaneCoord → ι → ℝ} (hu : ContDiff ℝ k u) (hsupp : ∀ z ∉ K, u z = 0) : W :=
  (RW.surj _ (glue_mem_sobolevSections B B.T B.smoothT a hK hV hKV hVc k hu hsupp)).choose

lemma pushW_sec (RW : SobolevRealization B.S B.T k 2 W) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a)
    {u : PlaneCoord → ι → ℝ} (hu : ContDiff ℝ k u) (hsupp : ∀ z ∉ K, u z = 0) (b : A) :
    RW.sec (pushW B RW a hK hV hKV hVc hu hsupp) b =ᵐ[volume.restrict (B.S.core b)]
      glue B B.T a u b :=
  (RW.surj _ (glue_mem_sobolevSections B B.T B.smoothT a hK hV hKV hVc k hu hsupp)).choose_spec b

/-- Push a compactly supported smooth local `(0,1)`-section in chart `a` to `Y`. -/
def pushY (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a)
    {v : PlaneCoord → ι → ℝ} (hv : ContDiff ℝ (k - 1) v) (hsupp : ∀ z ∉ K, v z = 0) : Y :=
  (RY.surj _ (glue_mem_sobolevSections B B.F (smooth_target B) a hK hV hKV hVc (k - 1)
    hv hsupp)).choose

lemma pushY_sec (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a)
    {v : PlaneCoord → ι → ℝ} (hv : ContDiff ℝ (k - 1) v) (hsupp : ∀ z ∉ K, v z = 0) (b : A) :
    RY.sec (pushY B RY a hK hV hKV hVc hv hsupp) b =ᵐ[volume.restrict (B.S.core b)]
      glue B B.F a v b :=
  (RY.surj _ (glue_mem_sobolevSections B B.F (smooth_target B) a hK hV hKV hVc (k - 1)
    hv hsupp)).choose_spec b

lemma pushY_add (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a)
    {v₁ v₂ : PlaneCoord → ι → ℝ} (hv₁ : ContDiff ℝ (k - 1) v₁) (hs₁ : ∀ z ∉ K, v₁ z = 0)
    (hv₂ : ContDiff ℝ (k - 1) v₂) (hs₂ : ∀ z ∉ K, v₂ z = 0) :
    pushY B RY a hK hV hKV hVc (hv₁.add hv₂)
      (fun z hz => by simp [hs₁ z hz, hs₂ z hz]) =
      pushY B RY a hK hV hKV hVc hv₁ hs₁ + pushY B RY a hK hV hKV hVc hv₂ hs₂ := by
  refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
  filter_upwards [pushY_sec B RY a hK hV hKV hVc (hv₁.add hv₂) _ b,
    pushY_sec B RY a hK hV hKV hVc hv₁ hs₁ b,
    pushY_sec B RY a hK hV hKV hVc hv₂ hs₂ b] with x h12 h1 h2
  rw [map_sub, map_add]
  show RY.sec _ b x - (RY.sec _ b x + RY.sec _ b x) = 0
  rw [h12, h1, h2, glue_add]
  simp

lemma pushY_smul (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a) (c : ℝ)
    {v : PlaneCoord → ι → ℝ} (hv : ContDiff ℝ (k - 1) v) (hs : ∀ z ∉ K, v z = 0) :
    pushY B RY a hK hV hKV hVc (v := fun x => c • v x)
      ((contDiff_const (c := c)).smul hv)
      (fun z hz => by simp [hs z hz]) =
      c • pushY B RY a hK hV hKV hVc hv hs := by
  refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
  filter_upwards [pushY_sec B RY a hK hV hKV hVc (v := fun x => c • v x)
      ((contDiff_const (c := c)).smul hv) _ b,
    pushY_sec B RY a hK hV hKV hVc hv hs b] with x h1 h2
  rw [map_sub, _root_.map_smul]
  show RY.sec _ b x - c • RY.sec _ b x = 0
  rw [h1, h2, glue_smul]
  simp

lemma applySmooth_contDiff_and_supp (a : A) {K V : Set PlaneCoord} (hK : IsCompact K)
    (hKV : K ⊆ V) (hVc : V ⊆ B.S.core a) (hk : 1 ≤ k)
    {u : PlaneCoord → ι → ℝ} (hu : ContDiff ℝ (k : ℕ) u) (hsupp : ∀ z ∉ K, u z = 0) :
    ContDiff ℝ ((k - 1 : ℕ)) ((B.localOperator a).applySmooth u) ∧
      ∀ z ∉ K, (B.localOperator a).applySmooth u z = 0 := by
  have hKt : K ⊆ (B.S.chart a).target := hKV.trans (hVc.trans (extCore_sub B a))
  have hsupp_op : ∀ z ∉ K, (B.localOperator a).applySmooth u z = 0 := by
    intro z hz
    have h0 : u =ᶠ[𝓝 z] (fun _ => (0 : ι → ℝ)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact hsupp y hy
    unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
    rw [h0.fderiv_eq, fderiv_const_apply, h0.self_of_nhds]
    simp
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hsupp_op⟩
  by_cases hz : z ∈ K
  · have hzt : z ∈ (B.S.chart a).target := hKt hz
    have hopen := B.S.isOpen_target a
    have hJ : ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => fun i j => B.J.J a y i j) z :=
      (B.J.smooth (k - 1) a).contDiffAt (hopen.mem_nhds hzt)
    have hΓ : ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => fun (d : Fin 2) (i j : ι) => B.Γ.gamma a y d i j) z :=
      (B.smoothΓ (k - 1) a).contDiffAt (hopen.mem_nhds hzt)
    have hu1 : ContDiff ℝ (((k - 1 : ℕ) : WithTop ℕ∞) + 1) u := by
      have hle : (((k - 1 : ℕ) : WithTop ℕ∞) + 1) ≤ (k : WithTop ℕ∞) := by
        norm_cast; omega
      exact hu.of_le hle
    have hdu : ∀ d : Fin 2, ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => fderiv ℝ u y (planeDir d)) z := fun d =>
      ((hu1.fderiv_right le_rfl).clm_apply contDiff_const).contDiffAt
    have hu_at : ContDiffAt ℝ ((k - 1 : ℕ)) u z :=
      (hu.of_le (by norm_cast; omega)).contDiffAt
    have hcov : ∀ d : Fin 2, ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => B.Γ.covariantDeriv a u y (planeDir d)) z := by
      intro d
      have hmul : ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => (B.Γ.gamma a y d).mulVec (u y)) z := by
        refine contDiffAt_pi.2 fun i => ?_
        show ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => ∑ j, B.Γ.gamma a y d i j * u y j) z
        exact ContDiffAt.sum fun j _ =>
          ((contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 hΓ d) i) j).mul
            (contDiffAt_pi.1 hu_at j))
      have heq : (fun y => B.Γ.covariantDeriv a u y (planeDir d)) =
          fun y => fderiv ℝ u y (planeDir d) + (B.Γ.gamma a y d).mulVec (u y) := by
        funext y
        fin_cases d <;> simp [BundleConnection.covariantDeriv, planeDir, Fin.sum_univ_two]
      rw [heq]
      exact (hdu d).add hmul
    have hres : ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => zeroOneProjection (B.J.J a y)
        (fun d => B.Γ.covariantDeriv a u y (planeDir d))) z := by
      unfold zeroOneProjection
      refine contDiffAt_const.smul ((hcov 0).add (contDiffAt_pi.2 fun i => ?_))
      show ContDiffAt ℝ ((k - 1 : ℕ)) (fun y => ∑ j, B.J.J a y i j * B.Γ.covariantDeriv a u y (planeDir 1) j) z
      exact ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.1 (contDiffAt_pi.1 hJ i) j).mul (contDiffAt_pi.1 (hcov 1) j)
    refine hres.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact B.localOperator_applySmooth a u y
  · refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact hsupp_op y hy

lemma D_pushW (RW : SobolevRealization B.S B.T k 2 W)
    (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
    (D : W →L[ℝ] Y) (hD : ActsAsOperator B k RW RY D) (hk : 1 ≤ k)
    (a : A) {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a)
    {u : PlaneCoord → ι → ℝ} (hu : ContDiff ℝ k u) (hsupp : ∀ z ∉ K, u z = 0) :
    D (pushW B RW a hK hV hKV hVc hu hsupp) =
      pushY B RY a hK hV hKV hVc
        (applySmooth_contDiff_and_supp B a hK hKV hVc hk hu hsupp).1
        (applySmooth_contDiff_and_supp B a hK hKV hVc hk hu hsupp).2 := by
  have hKt : K ⊆ (B.S.chart a).target := hKV.trans (hVc.trans (extCore_sub B a))
  set ρ : SectionFamily A ι := glue B B.T a u with hρ
  have hu1 : ContDiffOn ℝ 1 u (B.S.chart a).target :=
    (hu.of_le (by exact_mod_cast hk)).contDiffOn
  have hρC : ∀ b, ContDiffOn ℝ 1 (ρ b) (B.S.chart b).target := fun b =>
    glue_smooth B B.T B.smoothT a b hK hKt hsupp 1 hu1
  set e : PlaneCoord → ι → ℝ := (B.localOperator a).applySmooth u with he
  have he0 : ∀ z ∉ K, e z = 0 := (applySmooth_contDiff_and_supp B a hK hKV hVc hk hu hsupp).2
  have happ : ∀ b, ∀ y ∈ (B.S.chart b).target,
      (B.localOperator b).applySmooth (ρ b) y = glue B B.F a e b y := by
    intro b y hy
    by_cases hr' : y ∈ reach B a b K
    · have ho := (reach_overlap B hKt hy hr').1
      obtain ⟨h1, h2, h3⟩ := extChange_back B b a ho
      set z := B.S.change b a y
      have hT := localOperator_transform_of_compatible B ρ (glue_compatible B B.T a u) hρC a b h2
      rw [h1] at hT
      have heq : ρ a =ᶠ[𝓝 z] u := by
        filter_upwards [(B.S.isOpen_target a).mem_nhds h2.1] with x hx
        exact glue_self B B.T a u hx
      have hez : (B.localOperator a).applySmooth (ρ a) z = e z := by
        rw [he]; unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
        rw [heq.fderiv_eq, heq.self_of_nhds]
      rw [hT, hez, h3]
      exact (if_pos ho).symm
    · have h0 : ρ b =ᶠ[𝓝 y] (fun _ => (0 : ι → ℝ)) := by
        filter_upwards [(isOpen_compl_reach B a b hK hKt).mem_nhds ⟨hy, hr'⟩] with x hx
        exact glue_eq_zero B B.T hsupp hx.2
      unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
      rw [h0.fderiv_eq, fderiv_const_apply, h0.self_of_nhds]
      simp [glue_eq_zero B B.F he0 hr']
  refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
  have hbt := extCore_sub B b
  have hweak := extWeak B b (hρC b) (pushW_sec B RW a hK hV hKV hVc hu hsupp b)
    (EventuallyEq.refl _ fun x => (B.localOperator b).applySmooth (ρ b) x)
  have h1 := extWeak_unique B b (hD (pushW B RW a hK hV hKV hVc hu hsupp) b) hweak
  have h2 : (fun x => (B.localOperator b).applySmooth (ρ b) x)
      =ᵐ[volume.restrict (B.S.core b)] glue B B.F a e b := by
    filter_upwards [ae_restrict_mem (B.S.isOpen_core b).measurableSet] with x hx
    exact happ b x (hbt hx)
  filter_upwards [h1, h2, pushY_sec B RY a hK hV hKV hVc
    (applySmooth_contDiff_and_supp B a hK hKV hVc hk hu hsupp).1
    (applySmooth_contDiff_and_supp B a hK hKV hVc hk hu hsupp).2 b] with x e1 e2 e3
  rw [map_sub]
  show RY.sec _ b x - RY.sec _ b x = 0
  rw [e1, e2, e3, sub_self]

lemma norm_pushY_le (RY : SobolevRealization B.S B.F (k - 1) 2 Y) (a : A)
    {K V : Set PlaneCoord} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ B.S.core a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : PlaneCoord → ι → ℝ) (hv : ContDiff ℝ (k - 1) v)
      (hsupp : ∀ z ∉ K, v z = 0),
      ‖pushY B RY a hK hV hKV hVc hv hsupp‖ ≤
        C * ∑ i : ι, ∑ j ∈ Finset.range (k - 1 + 1),
          sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j (fun y => v y i) x‖) := by
  obtain ⟨c1, _, hc1, _, hYn⟩ := RY.norm_equiv
  choose Cb hCb_pos hCb using fun b : A =>
    glue_bound B B.F (smooth_target B) a b hK hV hKV hVc (k - 1)
  let CK : ℝ := (((chartMultiIndices (k - 1)).card : ℝ) * (volume K).toReal) ^ (1 / 2 : ℝ)
  have hCK : 0 ≤ CK := Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) _
  refine ⟨(∑ b : A, Cb b) * CK / c1, by
    exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun b _ => (hCb_pos b).le) hCK) hc1.le, ?_⟩
  intro v hv hsupp
  have hcomp : ∀ i : ι, IsChartSobolev V (k - 1) 2 (fun y => v y i) ∧
      chartSobolevNorm V (k - 1) 2 (fun y => v y i) ≤
        CK * ∑ j ∈ Finset.range (k - 1 + 1),
          sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j (fun y => v y i) x‖) := fun i =>
    isChartSobolev_and_norm_le_of_contDiff hK hV hKV (k - 1) (contDiff_pi.mp hv i)
      (fun z hz => by rw [hsupp z hz]; rfl)
  have hvS : IsChartSobolevVec V (k - 1) 2 v := fun i => (hcomp i).1
  have hvNorm : chartSobolevNormVec V (k - 1) 2 v ≤
      CK * ∑ i : ι, ∑ j ∈ Finset.range (k - 1 + 1),
        sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j (fun y => v y i) x‖) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hcomp i).2
  have h1 : c1 * ‖pushY B RY a hK hV hKV hVc hv hsupp‖ ≤
      ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2
        (RY.sec (pushY B RY a hK hV hKV hVc hv hsupp) b) := (hYn _).1
  have h2 : ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2
        (RY.sec (pushY B RY a hK hV hKV hVc hv hsupp) b) =
      ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2 (glue B B.F a v b) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    exact chartSobolevNorm_congr_ae (by
      filter_upwards [pushY_sec B RY a hK hV hKV hVc hv hsupp b] with x hx
      exact congrFun hx i)
  have h3 : ∑ b : A, chartSobolevNormVec (B.S.core b) (k - 1) 2 (glue B B.F a v b) ≤
      (∑ b : A, Cb b) * chartSobolevNormVec V (k - 1) 2 v := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => (hCb b v hsupp hvS).2
  have h4 : c1 * ‖pushY B RY a hK hV hKV hVc hv hsupp‖ ≤
      (∑ b : A, Cb b) * CK * ∑ i : ι, ∑ j ∈ Finset.range (k - 1 + 1),
        sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j (fun y => v y i) x‖) := by
    rw [mul_assoc]
    exact h1.trans (h2.le.trans (h3.trans (mul_le_mul_of_nonneg_left hvNorm
      (Finset.sum_nonneg fun b _ => (hCb_pos b).le))))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc1]
  linarith

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
