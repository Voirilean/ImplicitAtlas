import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Translate

/-!
# Local `ContDiffAt` Sum, Product, and Chain-Rule Bounds

Provides local `ContDiffAt` bounds for sums, products, and compositions on `PlaneCoord`.
-/

set_option maxHeartbeats 600000

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

lemma planeCoord_eq_sum_dir (w : PlaneCoord) :
    w = ∑ d : Fin 2, (w d) • planeDir d := by
  ext j; fin_cases j <;> simp [planeDir, Fin.sum_univ_two, EuclideanSpace.single_apply]

lemma norm_planeDir (d : Fin 2) : ‖planeDir d‖ = 1 := by
  simp [planeDir, EuclideanSpace.norm_single]

lemma norm_planeCoord_apply_le (v : PlaneCoord) (d : Fin 2) : ‖v d‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun i : Fin 2 => ‖v i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ d)
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma iteratedFDeriv_add_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (n : ℕ) {f g : PlaneCoord → F} {x : PlaneCoord},
      ContDiffAt ℝ (n : WithTop ℕ∞) f x →
      ContDiffAt ℝ (n : WithTop ℕ∞) g x →
      iteratedFDeriv ℝ n (fun z => f z + g z) x =
        iteratedFDeriv ℝ n f x + iteratedFDeriv ℝ n g x
  | 0, f, g, x, _, _ => by ext v; simp [iteratedFDeriv_zero_apply]
  | n + 1, f, g, x, hf, hg => by
    have hfd_ev : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 x]
        fun z => fderiv ℝ f z + fderiv ℝ g z := by
      have hf_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
        (hf.eventually (by simp)).mono fun z hz =>
          hz.differentiableAt (by exact_mod_cast Nat.succ_pos n)
      have hg_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z :=
        (hg.eventually (by simp)).mono fun z hz =>
          hz.differentiableAt (by exact_mod_cast Nat.succ_pos n)
      filter_upwards [hf_ev, hg_ev] with z hzf hzg
      exact fderiv_add hzf hzg
    have h1 := (eventuallyEq_iteratedFDeriv hfd_ev n).self_of_nhds
    have h2 := iteratedFDeriv_add_at n (hf.fderiv_right (by norm_cast)) (hg.fderiv_right (by norm_cast))
    ext v
    simp only [iteratedFDeriv_succ_apply_right, ContinuousMultilinearMap.add_apply, h1, h2]
    rfl

lemma iteratedFDeriv_sum_at {α : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Finset α} {f : α → PlaneCoord → F} {x : PlaneCoord} {n : ℕ}
    (hf : ∀ a ∈ s, ContDiffAt ℝ (n : WithTop ℕ∞) (f a) x) :
    iteratedFDeriv ℝ n (fun z => ∑ a ∈ s, f a z) x =
      ∑ a ∈ s, iteratedFDeriv ℝ n (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change iteratedFDeriv ℝ n (fun _ : PlaneCoord => (0 : F)) x = 0
    rw [iteratedFDeriv_zero_fun]
    rfl
  | @insert a t ha ih =>
    have hfun : (fun z => ∑ b ∈ insert a t, f b z) =
        fun z => f a z + ∑ b ∈ t, f b z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have hfa : ContDiffAt ℝ (n : WithTop ℕ∞) (f a) x := hf a (Finset.mem_insert_self a t)
    have hft : ContDiffAt ℝ (n : WithTop ℕ∞) (fun z => ∑ b ∈ t, f b z) x :=
      ContDiffAt.sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [iteratedFDeriv_add_at n hfa hft, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

lemma norm_iteratedFDeriv_dir_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PlaneCoord → F} {y : PlaneCoord} {r : ℕ}
    (hg : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) g y) (d : Fin 2) :
    ‖iteratedFDeriv ℝ r (fun z => fderiv ℝ g z (planeDir d)) y‖ ≤ ‖iteratedFDeriv ℝ (r + 1) g y‖ := by
  have hfd : ContDiffAt ℝ (r : WithTop ℕ∞) (fderiv ℝ g) y := hg.fderiv_right (by norm_cast)
  have happ := (ContinuousLinearMap.apply ℝ F (planeDir d)).iteratedFDeriv_comp_left hfd le_rfl
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have h1 : iteratedFDeriv ℝ r (fun z => fderiv ℝ g z (planeDir d)) y v =
      iteratedFDeriv ℝ (r + 1) g y (Fin.snoc v (planeDir d)) := by
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    exact congrArg (fun M => M v) happ
  rw [h1]
  have hle := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ (r + 1) g y) (Fin.snoc v (planeDir d))
  have hprod : ∏ i : Fin (r + 1), ‖(Fin.snoc v (planeDir d) : Fin (r + 1) → PlaneCoord) i‖ =
      ∏ i : Fin r, ‖v i‖ := by
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last, norm_planeDir]
  exact hle.trans_eq (by rw [hprod])

lemma norm_iteratedFDeriv_succ_le_sum_dir {u : PlaneCoord → ℝ} {x : PlaneCoord} {n : ℕ}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u x) :
    ‖iteratedFDeriv ℝ (n + 1) u x‖ ≤
      ∑ d : Fin 2, ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ u z (planeDir d)) x‖ := by
  have hfd : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ u) x := hu.fderiv_right (by norm_cast)
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [iteratedFDeriv_succ_apply_right, planeCoord_eq_sum_dir (v (Fin.last n)), map_sum]
  calc ‖∑ d : Fin 2, iteratedFDeriv ℝ n (fderiv ℝ u) x (Fin.init v) ((v (Fin.last n) d) • planeDir d)‖
      ≤ ∑ d : Fin 2, ‖iteratedFDeriv ℝ n (fderiv ℝ u) x (Fin.init v) ((v (Fin.last n) d) • planeDir d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d : Fin 2, ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ u z (planeDir d)) x‖ *
          (∏ i : Fin (n + 1), ‖v i‖) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have happ := (ContinuousLinearMap.apply ℝ ℝ (planeDir d)).iteratedFDeriv_comp_left hfd le_rfl
        have hval : iteratedFDeriv ℝ n (fderiv ℝ u) x (Fin.init v) ((v (Fin.last n) d) • planeDir d) =
            (v (Fin.last n) d) * iteratedFDeriv ℝ n (fun z => fderiv ℝ u z (planeDir d)) x (Fin.init v) := by
          rw [_root_.map_smul, smul_eq_mul]
          congr 1
          exact (congrArg (fun M => M (Fin.init v)) happ).symm
        rw [hval, norm_mul, Fin.prod_univ_castSucc]
        have hvd : ‖v (Fin.last n) d‖ ≤ ‖v (Fin.last n)‖ := norm_planeCoord_apply_le (v (Fin.last n)) d
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ n (fun z => fderiv ℝ u z (planeDir d)) x) (Fin.init v)
        have h1 : ‖v (Fin.last n) d‖ *
            ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ u z (planeDir d)) x (Fin.init v)‖ ≤
            ‖v (Fin.last n)‖ * (‖iteratedFDeriv ℝ n (fun z => fderiv ℝ u z (planeDir d)) x‖ *
              ∏ i : Fin n, ‖Fin.init v i‖) :=
          mul_le_mul hvd hle (norm_nonneg _) (norm_nonneg _)
        have hinit : ∏ i : Fin n, ‖Fin.init v i‖ = ∏ i : Fin n, ‖v i.castSucc‖ := rfl
        linarith [hinit ▸ h1]
    _ = (∑ d : Fin 2, ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ u z (planeDir d)) x‖) *
          ∏ i : Fin (n + 1), ‖v i‖ := by rw [Finset.sum_mul]

lemma norm_iteratedFDeriv_mul_at_le :
    ∀ (n : ℕ) {f g : PlaneCoord → ℝ} {x : PlaneCoord} {A B : ℝ},
      0 ≤ A → 0 ≤ B →
      ContDiffAt ℝ (n : WithTop ℕ∞) f x →
      ContDiffAt ℝ (n : WithTop ℕ∞) g x →
      (∀ r ≤ n, ‖iteratedFDeriv ℝ r f x‖ ≤ A) →
      (∀ r ≤ n, ‖iteratedFDeriv ℝ r g x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun z => f z * g z) x‖ ≤ (4 ^ n : ℝ) * A * B
  | 0, f, g, x, A, B, hA, _, _, _, hfb, hgb => by
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, norm_mul]
    exact mul_le_mul (by simpa [norm_iteratedFDeriv_zero] using hfb 0 le_rfl)
      (by simpa [norm_iteratedFDeriv_zero] using hgb 0 le_rfl) (norm_nonneg _) hA
  | n + 1, f, g, x, A, B, hA, hB, hf, hg, hfb, hgb => by
    refine (norm_iteratedFDeriv_succ_le_sum_dir (hf.mul hg)).trans ?_
    have hterm : ∀ d : Fin 2,
        ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ (fun w => f w * g w) z (planeDir d)) x‖ ≤
          2 * (4 ^ n : ℝ) * A * B := by
      intro d
      have hev : (fun z => fderiv ℝ (fun w => f w * g w) z (planeDir d)) =ᶠ[𝓝 x]
          fun z => f z * fderiv ℝ g z (planeDir d) + g z * fderiv ℝ f z (planeDir d) := by
        have hf_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
          (hf.eventually (by simp)).mono fun z hz =>
            hz.differentiableAt (by exact_mod_cast Nat.succ_pos n)
        have hg_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z :=
          (hg.eventually (by simp)).mono fun z hz =>
            hz.differentiableAt (by exact_mod_cast Nat.succ_pos n)
        filter_upwards [hf_ev, hg_ev] with z hzf hzg
        simp [fderiv_mul hzf hzg, mul_comm]
      rw [(eventuallyEq_iteratedFDeriv hev n).self_of_nhds]
      have hfm : ContDiffAt ℝ (n : WithTop ℕ∞) f x := hf.of_le (by exact_mod_cast Nat.le_succ n)
      have hgm : ContDiffAt ℝ (n : WithTop ℕ∞) g x := hg.of_le (by exact_mod_cast Nat.le_succ n)
      have hdf : ContDiffAt ℝ (n : WithTop ℕ∞) (fun z => fderiv ℝ f z (planeDir d)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (planeDir d)).contDiff.contDiffAt.comp x
          (hf.fderiv_right (by norm_cast))
      have hdg : ContDiffAt ℝ (n : WithTop ℕ∞) (fun z => fderiv ℝ g z (planeDir d)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (planeDir d)).contDiff.contDiffAt.comp x
          (hg.fderiv_right (by norm_cast))
      rw [iteratedFDeriv_add_at n (hfm.mul hdg) (hgm.mul hdf)]
      have h1 := norm_iteratedFDeriv_mul_at_le n hA hB hfm hdg
        (fun r hr => hfb r (hr.trans (Nat.le_succ n)))
        (fun r hr => (norm_iteratedFDeriv_dir_le
          (hg.of_le (by exact_mod_cast Nat.succ_le_succ hr)) d).trans
          (hgb (r + 1) (Nat.succ_le_succ hr)))
      have h2 := norm_iteratedFDeriv_mul_at_le n hB hA hgm hdf
        (fun r hr => hgb r (hr.trans (Nat.le_succ n)))
        (fun r hr => (norm_iteratedFDeriv_dir_le
          (hf.of_le (by exact_mod_cast Nat.succ_le_succ hr)) d).trans
          (hfb (r + 1) (Nat.succ_le_succ hr)))
      calc ‖iteratedFDeriv ℝ n (fun z => f z * fderiv ℝ g z (planeDir d)) x +
              iteratedFDeriv ℝ n (fun z => g z * fderiv ℝ f z (planeDir d)) x‖
          ≤ ‖iteratedFDeriv ℝ n (fun z => f z * fderiv ℝ g z (planeDir d)) x‖ +
              ‖iteratedFDeriv ℝ n (fun z => g z * fderiv ℝ f z (planeDir d)) x‖ := norm_add_le _ _
        _ ≤ (4 ^ n : ℝ) * A * B + (4 ^ n : ℝ) * B * A := add_le_add h1 h2
        _ = 2 * (4 ^ n : ℝ) * A * B := by ring
    calc ∑ d : Fin 2, ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ (fun w => f w * g w) z (planeDir d)) x‖
        ≤ ∑ _d : Fin 2, 2 * (4 ^ n : ℝ) * A * B := Finset.sum_le_sum fun d _ => hterm d
      _ = (4 ^ (n + 1) : ℝ) * A * B := by simp [Fin.sum_univ_two, pow_succ]; ring

def compConst : ℕ → ℝ
  | 0 => 1
  | n + 1 => 4 * (4 ^ n : ℝ) * compConst n

lemma compConst_pos : ∀ n, 0 < compConst n
  | 0 => zero_lt_one
  | n + 1 => by dsimp [compConst]; have := compConst_pos n; positivity

lemma compConst_mono : Monotone compConst :=
  monotone_nat_of_le_succ fun n => by
    dsimp [compConst]
    have h1 : (1 : ℝ) ≤ 4 * (4 ^ n : ℝ) := by
      have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      linarith
    nlinarith [compConst_pos n]

lemma norm_iteratedFDeriv_comp_scalar_le :
    ∀ (n : ℕ) {h : PlaneCoord → ℝ} {Φ : PlaneCoord → PlaneCoord} {x : PlaneCoord}
      {B A : ℝ}, 0 ≤ B → 1 ≤ A →
      ContDiffAt ℝ (n : WithTop ℕ∞) h (Φ x) →
      ContDiffAt ℝ (n : WithTop ℕ∞) Φ x →
      (∀ r ≤ n, ‖iteratedFDeriv ℝ r h (Φ x)‖ ≤ B) →
      (∀ r ≤ n, ‖iteratedFDeriv ℝ r Φ x‖ ≤ A) →
      ‖iteratedFDeriv ℝ n (h ∘ Φ) x‖ ≤ compConst n * B * A ^ n
  | 0, h, Φ, x, B, A, _, _, _, _, hhb, _ => by
    simp only [compConst, pow_zero, one_mul, mul_one, norm_iteratedFDeriv_zero]
    simpa [norm_iteratedFDeriv_zero] using hhb 0 le_rfl
  | m + 1, h, Φ, x, B, A, hB, hA, hh, hΦ, hhb, hΦb => by
    have hcomp_cd : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (h ∘ Φ) x := hh.comp x hΦ
    refine (norm_iteratedFDeriv_succ_le_sum_dir hcomp_cd).trans ?_
    have hterm : ∀ d : Fin 2,
        ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ (h ∘ Φ) z (planeDir d)) x‖ ≤
          2 * (4 ^ m : ℝ) * compConst m * B * A ^ (m + 1) := by
      intro d
      have hev : (fun z => fderiv ℝ (h ∘ Φ) z (planeDir d)) =ᶠ[𝓝 x]
          fun z => ∑ e : Fin 2, (fderiv ℝ Φ z (planeDir d) e) *
            (fderiv ℝ h (Φ z) (planeDir e)) := by
        have hΦ_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ Φ z :=
          (hΦ.eventually (by simp)).mono fun z hz =>
            hz.differentiableAt (by exact_mod_cast Nat.succ_pos m)
        have hh_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h (Φ z) :=
          hΦ.continuousAt.eventually ((hh.eventually (by simp)).mono fun y hy =>
            hy.differentiableAt (by exact_mod_cast Nat.succ_pos m))
        filter_upwards [hΦ_ev, hh_ev] with z hzΦ hzh
        rw [fderiv_comp z hzh hzΦ, ContinuousLinearMap.comp_apply,
          planeCoord_eq_sum_dir (fderiv ℝ Φ z (planeDir d)), map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [_root_.map_smul, smul_eq_mul]
          congr 1
          rw [← planeCoord_eq_sum_dir (fderiv ℝ Φ z (planeDir d))]
      rw [(eventuallyEq_iteratedFDeriv hev m).self_of_nhds]
      have hcdΦd : ∀ e : Fin 2, ContDiffAt ℝ (m : WithTop ℕ∞)
          (fun z => fderiv ℝ Φ z (planeDir d) e) x := fun e =>
        ((EuclideanSpace.proj e).comp
          (ContinuousLinearMap.apply ℝ PlaneCoord (planeDir d))).contDiff.contDiffAt.comp x
          (hΦ.fderiv_right (by norm_cast))
      have hcdhe : ∀ e : Fin 2, ContDiffAt ℝ (m : WithTop ℕ∞)
          (fun y => fderiv ℝ h y (planeDir e)) (Φ x) := fun e =>
        (ContinuousLinearMap.apply ℝ ℝ (planeDir e)).contDiff.contDiffAt.comp (Φ x)
          (hh.fderiv_right (by norm_cast))
      have hcd_comp : ∀ e : Fin 2, ContDiffAt ℝ (m : WithTop ℕ∞)
          (fun z => fderiv ℝ h (Φ z) (planeDir e)) x := fun e =>
        (hcdhe e).comp x (hΦ.of_le (by exact_mod_cast Nat.le_succ m))
      rw [iteratedFDeriv_sum_at (s := Finset.univ)
        (f := fun e z => fderiv ℝ Φ z (planeDir d) e * fderiv ℝ h (Φ z) (planeDir e))
        fun e _ => (hcdΦd e).mul (hcd_comp e)]
      calc ‖∑ e : Fin 2, iteratedFDeriv ℝ m
              (fun z => fderiv ℝ Φ z (planeDir d) e * fderiv ℝ h (Φ z) (planeDir e)) x‖
          ≤ ∑ e : Fin 2, ‖iteratedFDeriv ℝ m
              (fun z => fderiv ℝ Φ z (planeDir d) e * fderiv ℝ h (Φ z) (planeDir e)) x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _e : Fin 2, (4 ^ m : ℝ) * A * (compConst m * B * A ^ m) := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hA0 : 0 ≤ A := by linarith
            have hCB0 : 0 ≤ compConst m * B * A ^ m := by
              have := compConst_pos m; positivity
            refine norm_iteratedFDeriv_mul_at_le m hA0 hCB0 (hcdΦd e) (hcd_comp e) ?_ ?_
            · intro r hr
              have hca : ContDiffAt ℝ (r : WithTop ℕ∞) (fun z => fderiv ℝ Φ z (planeDir d)) x :=
                ((ContinuousLinearMap.apply ℝ PlaneCoord (planeDir d)).contDiff.contDiffAt.comp
                  x (hΦ.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast))).of_le
                  (by exact_mod_cast hr)
              have hproj := (EuclideanSpace.proj e).iteratedFDeriv_comp_left hca le_rfl
              have hpn : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) e‖ ≤ 1 :=
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  simpa using norm_planeCoord_apply_le v e
              calc ‖iteratedFDeriv ℝ r (fun z => fderiv ℝ Φ z (planeDir d) e) x‖
                  = ‖(EuclideanSpace.proj e).compContinuousMultilinearMap
                      (iteratedFDeriv ℝ r (fun z => fderiv ℝ Φ z (planeDir d)) x)‖ := by
                    rw [← hproj]; rfl
                _ ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) e‖ *
                      ‖iteratedFDeriv ℝ r (fun z => fderiv ℝ Φ z (planeDir d)) x‖ :=
                    ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
                _ ≤ 1 * ‖iteratedFDeriv ℝ r (fun z => fderiv ℝ Φ z (planeDir d)) x‖ :=
                    mul_le_mul_of_nonneg_right hpn (norm_nonneg _)
                _ = ‖iteratedFDeriv ℝ r (fun z => fderiv ℝ Φ z (planeDir d)) x‖ := one_mul _
                _ ≤ ‖iteratedFDeriv ℝ (r + 1) Φ x‖ :=
                    norm_iteratedFDeriv_dir_le (hΦ.of_le (by exact_mod_cast Nat.succ_le_succ hr)) d
                _ ≤ A := hΦb (r + 1) (Nat.succ_le_succ hr)
            · intro r hr
              have hih := norm_iteratedFDeriv_comp_scalar_le r hB hA
                ((hcdhe e).of_le (by exact_mod_cast hr))
                (hΦ.of_le (by exact_mod_cast hr.trans (Nat.le_succ m)))
                (fun q hq => (norm_iteratedFDeriv_dir_le
                  (hh.of_le (by exact_mod_cast Nat.succ_le_succ (hq.trans hr))) e).trans
                  (hhb (q + 1) (Nat.succ_le_succ (hq.trans hr))))
                (fun q hq => hΦb q ((hq.trans hr).trans (Nat.le_succ m)))
              have hc_le : compConst r ≤ compConst m := compConst_mono hr
              have hp_le : A ^ r ≤ A ^ m := pow_le_pow_right₀ hA hr
              have hcmB : 0 ≤ compConst m * B := mul_nonneg (compConst_pos m).le hB
              calc ‖iteratedFDeriv ℝ r ((fun y => fderiv ℝ h y (planeDir e)) ∘ Φ) x‖
                  ≤ compConst r * B * A ^ r := hih
                _ ≤ compConst m * B * A ^ m := by gcongr
        _ = 2 * (4 ^ m : ℝ) * compConst m * B * A ^ (m + 1) := by
            simp [Fin.sum_univ_two, pow_succ]; ring
    calc ∑ d : Fin 2, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ (h ∘ Φ) z (planeDir d)) x‖
        ≤ ∑ _d : Fin 2, 2 * (4 ^ m : ℝ) * compConst m * B * A ^ (m + 1) :=
          Finset.sum_le_sum fun d _ => hterm d
      _ = compConst (m + 1) * B * A ^ (m + 1) := by
          simp [compConst, Fin.sum_univ_two]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
