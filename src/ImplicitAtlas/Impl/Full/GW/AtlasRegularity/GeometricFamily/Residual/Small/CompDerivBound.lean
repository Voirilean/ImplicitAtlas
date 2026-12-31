import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.OldDecay

/-!
# Derivative Bounds for Compositions (`CompDerivBound`)

Proves `partialWord_comp_bound`: a clean induction on `w.length` bounding
`|partialWord w (F ∘ φ) y|` for `ContDiffOn ℝ ∞` functions `F : E → ℝ` and `φ : PlaneCoord → E`.
Also provides `partialWord_contDiffOn_open`, `partialWord_add_open`, `partialWord_sum_open`,
and `partialWord_append`.
-/

noncomputable section

open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

lemma partialWord_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w₁ w₂ : List (Fin 2)) (f : PlaneCoord → E) :
    partialWord (w₁ ++ w₂) f = partialWord w₁ (partialWord w₂ f) := by
  induction w₁ with
  | nil => rfl
  | cons d w₁ ih => funext y; simp [partialWord, ih]

lemma partialWord_contDiffOn_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E} (hf : ContDiffOn ℝ ∞ f U)
    (w : List (Fin 2)) : ContDiffOn ℝ ∞ (partialWord w f) U := by
  induction w with
  | nil => exact hf
  | cons d w ih =>
    intro y hy
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (partialWord w f)) y :=
      (ih.contDiffAt (hU.mem_nhds hy)).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    exact (hfd.clm_apply contDiffAt_const).contDiffWithinAt

lemma partialWord_add_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {g₁ g₂ : PlaneCoord → E}
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U) (w : List (Fin 2)) :
    ∀ y ∈ U, partialWord w (fun z => g₁ z + g₂ z) y = partialWord w g₁ y + partialWord w g₂ y := by
  induction w with
  | nil => intro y _; rfl
  | cons d w ih =>
    intro y hy
    have hev : partialWord w (fun z => g₁ z + g₂ z) =ᶠ[𝓝 y]
        fun z => partialWord w g₁ z + partialWord w g₂ z := by
      filter_upwards [hU.mem_nhds hy] with z hz; exact ih z hz
    have h1 := ((partialWord_contDiffOn_open hU hg₁ w).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have h2 := ((partialWord_contDiffOn_open hU hg₂ w).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    simp only [partialWord, hev.fderiv_eq, fderiv_add h1 h2, ContinuousLinearMap.add_apply]

lemma partialWord_zero_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List (Fin 2)) (y : PlaneCoord) : partialWord w (fun _ => (0 : E)) y = 0 := by
  induction w generalizing y with
  | nil => rfl
  | cons d w ih =>
    have h0 : partialWord w (fun _ => (0 : E)) = fun _ => 0 := funext ih
    simp [partialWord, h0, fderiv_const]

lemma partialWord_sum_open {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) (s : Finset ι) {g : ι → PlaneCoord → E}
    (hg : ∀ i ∈ s, ContDiffOn ℝ ∞ (g i) U) (w : List (Fin 2)) :
    ∀ y ∈ U, partialWord w (fun z => ∑ i ∈ s, g i z) y = ∑ i ∈ s, partialWord w (g i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro y _; simpa using partialWord_zero_open (E := E) w y
  | @insert a s ha ih =>
    intro y hy
    have hgs : ContDiffOn ℝ ∞ (fun z => ∑ i ∈ s, g i z) U :=
      ContDiffOn.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hga : ContDiffOn ℝ ∞ (g a) U := hg a (Finset.mem_insert_self a s)
    have hsum : (fun z => ∑ i ∈ insert a s, g i z) = fun z => g a z + ∑ i ∈ s, g i z := by
      funext z; exact Finset.sum_insert ha
    rw [hsum, partialWord_add_open hU hga hgs w y hy,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) y hy, Finset.sum_insert ha]

lemma contDiffOn_multilinear_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set F} {n : ℕ∞} (m : ℕ)
    {M : F → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ}
    {v : Fin m → F → E} (hM : ContDiffOn ℝ n M U) (hv : ∀ r, ContDiffOn ℝ n (v r) U) :
    ContDiffOn ℝ n (fun z => M z (fun r => v r z)) U := by
  induction m with
  | zero =>
    have h0 := (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn hM
    exact h0.congr fun z _ => by
      change M z (fun r => v r z) = M z 0; congr 1; ext r; exact Fin.elim0 r
  | succ m ih =>
    let G := ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ
    let e0 := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ
    let e : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℝ → (E →L[ℝ] G) := fun x => e0 x
    have he : IsBoundedLinearMap ℝ e :=
      ⟨e0.toLinearMap.isLinear, 1, zero_lt_one, fun x => by simp [e, e0.norm_map]⟩
    have hM0 : ContDiffOn ℝ n (fun z => e (M z)) U := he.contDiff.comp_contDiffOn hM
    have hbil : IsBoundedBilinearMap ℝ (fun p : (E →L[ℝ] G) × E => p.1 p.2) :=
      isBoundedBilinearMap_apply
    have hbil_cd : ContDiff ℝ n (fun p : (E →L[ℝ] G) × E => p.1 p.2) := hbil.contDiff
    have hM1 : ContDiffOn ℝ n (fun z => e (M z) (v 0 z)) U :=
      hbil_cd.comp_contDiffOn (hM0.prod (hv 0))
    exact (ih hM1 fun r => hv r.succ).congr fun z _ => by
      have hcons : (fun r : Fin (m + 1) => v r z) = Fin.cons (v 0 z) (fun r : Fin m => v r.succ z) := by
        ext r; refine Fin.cases rfl (fun _ => rfl) r
      rw [hcons]; rfl

lemma hasDerivAt_multilinear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {M : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ}
    {M' : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ}
    {v : Fin m → ℝ → E} {v' : Fin m → E}
    (hM : HasDerivAt M M' 0) (hv : ∀ r, HasDerivAt (v r) (v' r) 0) :
    HasDerivAt (fun t => M t (fun r => v r t))
      (M' (fun r => v r 0) + ∑ r : Fin m, M 0 (Function.update (fun j => v j 0) r (v' r))) 0 := by
  let v0 : Fin m → E := fun r => v r 0
  have hv_pi : HasDerivAt (fun t r => v r t) v' 0 := hasDerivAt_pi.mpr hv
  have h1 : HasDerivAt (fun t => M 0 (fun r => v r t))
      (∑ r : Fin m, M 0 (Function.update v0 r (v' r))) 0 := by
    have h0 := ((M 0).hasFDerivAt (x := v0)).comp_hasDerivAt 0 hv_pi
    exact h0.congr_deriv (by simp [ContinuousMultilinearMap.linearDeriv_apply, v0])
  have h2 : HasDerivAt (fun t => (M t - M 0) (fun r => v r t)) (M' v0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hA : Tendsto (fun t : ℝ => t⁻¹ • (M t - M 0)) (𝓝[≠] 0) (𝓝 M') := by
      simpa [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hM
    have hvt : Tendsto (fun t => fun r : Fin m => v r t) (𝓝[≠] 0) (𝓝 v0) :=
      (tendsto_pi_nhds.mpr fun r => (hv r).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun t : ℝ => (t⁻¹ • (M t - M 0) - M') (fun r => v r t)) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℝ => ‖t⁻¹ • (M t - M 0) - M'‖ * ∏ r : Fin m, ‖v r t‖)
        (fun t => (t⁻¹ • (M t - M 0) - M').le_opNorm (fun r => v r t)) ?_
      have hAnorm : Tendsto (fun t : ℝ => ‖t⁻¹ • (M t - M 0) - M'‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hA.sub_const M').norm
      have hprod : Tendsto (fun t : ℝ => ∏ r : Fin m, ‖v r t‖) (𝓝[≠] 0) (𝓝 (∏ r : Fin m, ‖v r 0‖)) :=
        tendsto_finset_prod _ fun r _ => ((hv r).continuousAt.tendsto.norm).mono_left nhdsWithin_le_nhds
      simpa using hAnorm.mul hprod
    have hterm2 : Tendsto (fun t : ℝ => M' (fun r => v r t)) (𝓝[≠] 0) (𝓝 (M' v0)) :=
      (M'.cont.tendsto v0).comp hvt
    have hsum : Tendsto (fun t : ℝ => (t⁻¹ • (M t - M 0) - M') (fun r => v r t) + M' (fun r => v r t))
        (𝓝[≠] 0) (𝓝 (M' v0)) := by
      simpa using hterm1.add hterm2
    refine hsum.congr fun t => ?_
    simp only [zero_add, sub_self, ContinuousMultilinearMap.zero_apply, sub_zero,
      ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.smul_apply, sub_add_cancel]
  exact (h2.add h1).congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp [ContinuousMultilinearMap.sub_apply])

lemma partialWord_singleton_iteratedFDeriv_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {φ : PlaneCoord → E} {U : Set PlaneCoord} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U) (hmaps : MapsTo φ U V)
    {m : ℕ} {v : Fin m → PlaneCoord → E} (hv : ∀ r, ContDiffOn ℝ ∞ (v r) U)
    {y : PlaneCoord} (hy : y ∈ U) (d : Fin 2) :
    partialWord [d] (fun z => iteratedFDeriv ℝ m F (φ z) (fun r => v r z)) y =
      iteratedFDeriv ℝ (m + 1) F (φ y) (Fin.cons (partialWord [d] φ y) (fun r => v r y)) +
      ∑ r : Fin m, iteratedFDeriv ℝ m F (φ y)
        (Function.update (fun j => v j y) r (partialWord [d] (v r) y)) := by
  have hline : HasDerivAt (fun t : ℝ => y + t • planeDir d) (planeDir d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeDir d)).const_add y
  have hFm : ContDiffAt ℝ 1 (iteratedFDeriv ℝ m F) (φ y) :=
    (hF.contDiffAt (hV.mem_nhds (hmaps hy))).iteratedFDeriv_right
      (WithTop.coe_le_coe.mpr (le_top : ((1 + m : ℕ) : ℕ∞) ≤ ⊤))
  have hφ_d : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hcomp_d : HasFDerivAt (fun z => iteratedFDeriv ℝ m F (φ z))
      ((fderiv ℝ (iteratedFDeriv ℝ m F) (φ y)).comp (fderiv ℝ φ y)) (y + (0 : ℝ) • planeDir d) := by
    simpa using (hFm.differentiableAt le_rfl).hasFDerivAt.comp y hφ_d.hasFDerivAt
  have hM_line : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ m F (φ (y + t • planeDir d)))
      (fderiv ℝ (iteratedFDeriv ℝ m F) (φ y) (partialWord [d] φ y)) 0 := by
    simpa [partialWord, Function.comp_def] using hcomp_d.comp_hasDerivAt 0 hline
  have hv_line : ∀ r : Fin m, HasDerivAt (fun t : ℝ => v r (y + t • planeDir d))
      (partialWord [d] (v r) y) 0 := fun r => by
    have hvd : HasFDerivAt (v r) (fderiv ℝ (v r) y) (y + (0 : ℝ) • planeDir d) := by
      simpa using ((hv r).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
    simpa [partialWord, Function.comp_def] using hvd.comp_hasDerivAt 0 hline
  have hprod := hasDerivAt_multilinear_apply m hM_line hv_line
  have hM_cd : ContDiffOn ℝ ∞ (fun z => iteratedFDeriv ℝ m F (φ z)) U := fun z hz =>
    (((hF.contDiffAt (hV.mem_nhds (hmaps hz))).iteratedFDeriv_right
      (WithTop.coe_le_coe.mpr le_top)).comp z (hφ.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hdiff_at : HasFDerivAt (fun z => iteratedFDeriv ℝ m F (φ z) (fun r => v r z))
      (fderiv ℝ (fun z => iteratedFDeriv ℝ m F (φ z) (fun r => v r z)) y) (y + (0 : ℝ) • planeDir d) := by
    simpa using ((contDiffOn_multilinear_apply m hM_cd hv).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hderiv_lhs : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ m F (φ (y + t • planeDir d))
      (fun r => v r (y + t • planeDir d)))
      (partialWord [d] (fun z => iteratedFDeriv ℝ m F (φ z) (fun r => v r z)) y) 0 := by
    simpa [partialWord, Function.comp_def] using hdiff_at.comp_hasDerivAt 0 hline
  rw [hderiv_lhs.unique hprod]
  simp only [zero_smul, add_zero]
  congr 1

/-- Uniform bound on `partialWord w (fun z => iteratedFDeriv ℝ m F (φ z) (fun r => v r z)) y`. -/
lemma partialWord_iteratedFDeriv_comp_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {φ : PlaneCoord → E} {U : Set PlaneCoord} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U) (hmaps : MapsTo φ U V)
    {k : ℕ} {CF Cφ D : ℝ} (hCF : 0 ≤ CF) (hCφ : 0 ≤ Cφ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    {y : PlaneCoord} (hy : y ∈ U)
    (hF_bdd : ∀ n ≤ k, ‖iteratedFDeriv ℝ n F (φ y)‖ ≤ CF)
    (hφ_bdd : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k →
      ‖partialWord u φ y‖ ≤ Cφ * D) :
    ∀ (w : List (Fin 2)) (m : ℕ) (v : Fin m → PlaneCoord → E),
      w.length + m ≤ k →
      (∀ r, ContDiffOn ℝ ∞ (v r) U) →
      (∀ r (u : List (Fin 2)), u.length ≤ w.length → ‖partialWord u (v r) y‖ ≤ Cφ * D) →
      |partialWord w (fun z => iteratedFDeriv ℝ m F (φ z) (fun r => v r z)) y| ≤
        ((k + 1 : ℝ) ^ w.length) * CF * (max Cφ 1) ^ (m + w.length) *
          (if m = 0 ∧ w = [] then 1 else D) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro m v hm _ hv_bdd
    simp only [partialWord, List.length_nil, add_zero, Nat.zero_add, pow_zero, one_mul] at hm ⊢
    have hnorm := (iteratedFDeriv ℝ m F (φ y)).le_opNorm (fun r => v r y)
    rw [Real.norm_eq_abs] at hnorm
    have hprod : ∏ r : Fin m, ‖v r y‖ ≤ (max Cφ 1) ^ m * (if m = 0 then 1 else D) := by
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        calc ∏ r : Fin (m' + 1), ‖v r y‖
            ≤ ∏ _r : Fin (m' + 1), (Cφ * D) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun r _ => hv_bdd r [] (Nat.zero_le _))
          _ = Cφ ^ (m' + 1) * (D ^ m' * D) := by simp only [Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, mul_pow, pow_succ]; ring
          _ ≤ (max Cφ 1) ^ (m' + 1) * (1 * D) :=
              mul_le_mul (pow_le_pow_left₀ hCφ (le_max_left _ _) _)
                (mul_le_mul_of_nonneg_right (pow_le_one₀ hD0 hD1) hD0) (by positivity) (by positivity)
          _ = (max Cφ 1) ^ (m' + 1) * D := by ring
    calc |iteratedFDeriv ℝ m F (φ y) (fun r => v r y)|
        ≤ ‖iteratedFDeriv ℝ m F (φ y)‖ * ∏ r : Fin m, ‖v r y‖ := hnorm
      _ ≤ CF * ((max Cφ 1) ^ m * (if m = 0 then 1 else D)) :=
          mul_le_mul (hF_bdd m hm) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hCF
      _ = _ := by simp only [and_true]; ring
  | append_singleton w' d ih =>
    intro m v hm hv hv_bdd
    have hlen : (w' ++ [d]).length = w'.length + 1 := by simp
    have hne : ¬(m = 0 ∧ w' ++ [d] = []) := by simp
    simp only [hne, ↓reduceIte, hlen]
    rw [partialWord_append]
    let gOut : PlaneCoord → ℝ := fun z =>
      iteratedFDeriv ℝ (m + 1) F (φ z) (Fin.cons (partialWord [d] φ z) (fun r => v r z))
    let gIn : Fin m → PlaneCoord → ℝ := fun r z =>
      iteratedFDeriv ℝ m F (φ z) (Function.update (fun j => v j z) r (partialWord [d] (v r) z))
    have hev : partialWord [d] (fun z => iteratedFDeriv ℝ m F (φ z) (fun r => v r z)) =ᶠ[𝓝 y]
        fun z => gOut z + ∑ r : Fin m, gIn r z := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact partialWord_singleton_iteratedFDeriv_comp hU hV hF hφ hmaps hv hz d
    rw [(partialWord_eventuallyEq hev w').eq_of_nhds]
    have hcdM : ∀ n, ContDiffOn ℝ ∞ (fun z => iteratedFDeriv ℝ n F (φ z)) U := fun n z hz =>
      (((hF.contDiffAt (hV.mem_nhds (hmaps hz))).iteratedFDeriv_right
        (WithTop.coe_le_coe.mpr le_top)).comp z (hφ.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
    have hcdOut : ContDiffOn ℝ ∞ gOut U :=
      contDiffOn_multilinear_apply (m + 1) (hcdM (m + 1)) fun r =>
        Fin.cases (partialWord_contDiffOn_open hU hφ [d]) (fun i => hv i) r
    have hcdIn : ∀ r : Fin m, ContDiffOn ℝ ∞ (gIn r) U := fun r =>
      contDiffOn_multilinear_apply m (hcdM m) fun j => by
        by_cases h : j = r
        · subst h; simpa using partialWord_contDiffOn_open hU (hv j) [d]
        · simpa [Function.update_of_ne h] using hv j
    rw [partialWord_add_open hU hcdOut (ContDiffOn.sum fun r _ => hcdIn r) w' y hy,
      partialWord_sum_open hU Finset.univ (fun r _ => hcdIn r) w' y hy]
    have hOut_le := ih (m + 1) (Fin.cons (partialWord [d] φ) v) (by omega)
      (fun r => Fin.cases (partialWord_contDiffOn_open hU hφ [d]) (fun i => hv i) r)
      (fun r u hu => Fin.cases (by
        simp only [Fin.cons_zero]
        rw [← partialWord_append]; exact hφ_bdd (u ++ [d]) (by simp) (by simp; omega))
        (fun i => hv_bdd i u (by omega)) r)
    have hOut_le' : |partialWord w' gOut y| ≤
        (k + 1 : ℝ) ^ w'.length * CF * (max Cφ 1) ^ (m + (w'.length + 1)) * D := by
      have : m + 1 + w'.length = m + (w'.length + 1) := by omega
      have hfun : (fun z => iteratedFDeriv ℝ (m + 1) F (φ z) fun r =>
          Fin.cons (α := fun _ => PlaneCoord → E) (partialWord [d] φ) v r z) = gOut := by
        funext z; congr 1; ext r; refine Fin.cases rfl (fun _ => rfl) r
      rw [hfun] at hOut_le
      simpa [this] using hOut_le
    have hIn_le : ∀ r : Fin m, |partialWord w' (gIn r) y| ≤
        (k + 1 : ℝ) ^ w'.length * CF * (max Cφ 1) ^ (m + (w'.length + 1)) * D := by
      intro r
      have hm_pos : m ≠ 0 := (Fin.pos r).ne'
      have h1 := ih m (Function.update v r (partialWord [d] (v r))) (by omega)
        (fun j => by
          by_cases h : j = r
          · subst h; simpa using partialWord_contDiffOn_open hU (hv j) [d]
          · simpa [Function.update_of_ne h] using hv j)
        (fun j u hu => by
          by_cases h : j = r
          · subst h; simp only [Function.update_self]
            rw [← partialWord_append]; exact hv_bdd j (u ++ [d]) (by simp; omega)
          · simpa [Function.update_of_ne h] using hv_bdd j u (by omega))
      simp only [hm_pos, false_and, ↓reduceIte] at h1
      have hfun : (fun z => iteratedFDeriv ℝ m F (φ z) fun j => Function.update v r (partialWord [d] (v r)) j z) = gIn r := by
        funext z; congr 1; ext j; by_cases h : j = r
        · subst h; simp
        · simp [Function.update_of_ne h]
      rw [hfun] at h1
      have hpow : (max Cφ 1) ^ (m + w'.length) ≤ (max Cφ 1) ^ (m + (w'.length + 1)) :=
        pow_le_pow_right₀ (le_max_right _ _) (by omega)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hD0)
    have htri : |partialWord w' gOut y + ∑ r : Fin m, partialWord w' (gIn r) y| ≤
        |partialWord w' gOut y| + ∑ r : Fin m, |partialWord w' (gIn r) y| :=
      (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
    have hsum_le : ∑ r : Fin m, |partialWord w' (gIn r) y| ≤
        (m : ℝ) * ((k + 1 : ℝ) ^ w'.length * CF * (max Cφ 1) ^ (m + (w'.length + 1)) * D) := by
      calc ∑ r : Fin m, |partialWord w' (gIn r) y|
          ≤ ∑ _r : Fin m, ((k + 1 : ℝ) ^ w'.length * CF * (max Cφ 1) ^ (m + (w'.length + 1)) * D) :=
            Finset.sum_le_sum fun r _ => hIn_le r
        _ = (m : ℝ) * _ := by simp
    have hm_le : (1 + (m : ℝ)) ≤ (k + 1 : ℝ) := by
      have : m ≤ k := by omega
      exact_mod_cast (by omega : 1 + m ≤ k + 1)
    calc |partialWord w' gOut y + ∑ r : Fin m, partialWord w' (gIn r) y|
        ≤ (1 + (m : ℝ)) * ((k + 1 : ℝ) ^ w'.length * CF * (max Cφ 1) ^ (m + (w'.length + 1)) * D) := by
          linarith [htri, hOut_le', hsum_le]
      _ ≤ (k + 1 : ℝ) * ((k + 1 : ℝ) ^ w'.length * CF * (max Cφ 1) ^ (m + (w'.length + 1)) * D) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = (k + 1 : ℝ) ^ (w'.length + 1) * CF * (max Cφ 1) ^ (m + (w'.length + 1)) * D := by
          rw [pow_succ]; ring

/-- Specialization to `m = 0`: `|partialWord w (F ∘ φ) y|`. -/
lemma partialWord_comp_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {φ : PlaneCoord → E} {U : Set PlaneCoord} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hφ : ContDiffOn ℝ ∞ φ U) (hmaps : MapsTo φ U V)
    {k : ℕ} {CF Cφ D : ℝ} (hCF : 0 ≤ CF) (hCφ : 0 ≤ Cφ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    {y : PlaneCoord} (hy : y ∈ U)
    (hF_bdd : ∀ n ≤ k, ‖iteratedFDeriv ℝ n F (φ y)‖ ≤ CF)
    (hφ_bdd : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k →
      ‖partialWord u φ y‖ ≤ Cφ * D)
    {w : List (Fin 2)} (hw : w.length ≤ k) :
    |partialWord w (fun z => F (φ z)) y| ≤
      ((k + 1 : ℝ) ^ w.length) * CF * (max Cφ 1) ^ w.length * (if w = [] then 1 else D) := by
  have h := partialWord_iteratedFDeriv_comp_bound hU hV hF hφ hmaps hCF hCφ hD0 hD1 hy
    hF_bdd hφ_bdd w 0 Fin.elim0 (by omega) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
  simpa [iteratedFDeriv_zero_apply] using h

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
