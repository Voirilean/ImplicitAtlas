import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.OperatorBounds

/-!
# Cylinder Partial Derivatives, Smooth Cutoffs, Elliptic `H¹` Coercivity, and 2D Sobolev/Ladyzhenskaya

For any real inner product space `V` (without finite-dimensionality or completeness), we develop:
1. Recursive partial derivatives `dt`, `ds`, `pderiv a b` on `ℝ × ℝ → E`, Schwarz symmetry
   `ds (dt u) = dt (ds u)`, and the norm comparison `‖iteratedFDeriv ℝ k u p‖ ≤ 2^k ∑ ‖pderiv a (k-a) u p‖`.
2. Smooth `s`-cutoffs `cylCutoff r₁ r₂` built from `Real.smoothTransition` with derivative bound
   `C_cut / (r₂ - r₁)`.
3. Elementary `ℝ`-valued 2D Cauchy–Schwarz and Fubini on `S¹ × [-1, 1]`.
4. `elliptic_H1_coercivity`: integration-by-parts `H¹` estimate for `∂_s + J(t) ∂_t` using only
   skew-symmetry of `J(t)` and uniform coercivity `m ‖v‖ ≤ ‖J(t) v‖`.
5. `sobolev_H2_Linf`: universal 2D Sobolev embedding `H²(S¹ × (-1, 1); V) ↪ L∞`.
6. `ladyzhenskaya_H1_L4` and `sobolev_H1_L6`: universal 2D `H¹ → L⁴` and `H¹ → L⁶` bounds using
   purely polynomial `ℝ`-valued integrals (`‖u‖²` and `‖u‖⁴`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open scoped RealInnerProductSpace

/-! ### Partial derivatives on `ℝ × ℝ → E` -/

section PartialDerivs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dt (u : ℝ × ℝ → E) : ℝ × ℝ → E := fun p => fderiv ℝ u p (1, 0)
def ds (u : ℝ × ℝ → E) : ℝ × ℝ → E := fun p => fderiv ℝ u p (0, 1)

private def pderivT : ℕ → (ℝ × ℝ → E) → (ℝ × ℝ → E)
  | 0, u => u
  | a + 1, u => dt (pderivT a u)

def pderiv (a : ℕ) : ℕ → (ℝ × ℝ → E) → (ℝ × ℝ → E)
  | 0, u => pderivT a u
  | b + 1, u => ds (pderiv a b u)

abbrev SmoothInfty (f : E₁ → E₂) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

lemma contDiff_top_to_infty {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₁ → E₂} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
  hf.of_le le_top

lemma contDiff_dt {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dt u) := by
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ u) := by
    rw [contDiff_infty] at hu ⊢
    intro n
    exact (hu (n + 1)).fderiv_right (by norm_cast)
  exact hfd.clm_apply contDiff_const

lemma contDiff_ds {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ds u) := by
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ u) := by
    rw [contDiff_infty] at hu ⊢
    intro n
    exact (hu (n + 1)).fderiv_right (by norm_cast)
  exact hfd.clm_apply contDiff_const

lemma contDiff_pderiv {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) :
    ∀ a b : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pderiv a b u)
  | 0, 0 => hu
  | a + 1, 0 => contDiff_dt (contDiff_pderiv hu a 0)
  | a, b + 1 => contDiff_ds (contDiff_pderiv hu a b)

lemma hasDerivAt_t {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (t s : ℝ) :
    HasDerivAt (fun τ => u (τ, s)) (dt u (t, s)) t := by
  have h1 : HasFDerivAt u (fderiv ℝ u (t, s)) (t, s) :=
    (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (t, s)).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => (τ, s)) (1, 0) t :=
    (hasDerivAt_id t).prod (hasDerivAt_const t s)
  exact h1.comp_hasDerivAt t h2

lemma hasDerivAt_s {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (t s : ℝ) :
    HasDerivAt (fun σ => u (t, σ)) (ds u (t, s)) s := by
  have h1 : HasFDerivAt u (fderiv ℝ u (t, s)) (t, s) :=
    (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (t, s)).hasFDerivAt
  have h2 : HasDerivAt (fun σ : ℝ => (t, σ)) (0, 1) s :=
    (hasDerivAt_const s t).prod (hasDerivAt_id s)
  exact h1.comp_hasDerivAt s h2

lemma periodic_fderiv_t {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s)) (t s : ℝ) :
    fderiv ℝ u (t + 1, s) = fderiv ℝ u (t, s) := by
  have h1 : HasFDerivAt u (fderiv ℝ u (t + 1, s)) (t + 1, s) :=
    (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (t + 1, s)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p + ((1 : ℝ), (0 : ℝ))) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (t, s) :=
    (hasFDerivAt_id (t, s)).add_const ((1 : ℝ), (0 : ℝ))
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ => u (p + ((1 : ℝ), (0 : ℝ))))
      ((fderiv ℝ u (t + 1, s)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (t, s) := by
    have h1' : HasFDerivAt u (fderiv ℝ u (t + 1, s)) ((t, s) + ((1 : ℝ), (0 : ℝ))) := by
      simpa [Prod.mk_add_mk] using h1
    exact h1'.comp (t, s) h2
  have hfun : (fun p : ℝ × ℝ => u (p + ((1 : ℝ), (0 : ℝ)))) = u := by
    ext ⟨t', s'⟩; simp only [Prod.mk_add_mk, add_zero]; exact hper t' s'
  rw [hfun, ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.fderiv.symm

lemma periodic_dt {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s)) (t s : ℝ) :
    dt u (t + 1, s) = dt u (t, s) := by
  simp only [dt, periodic_fderiv_t hu hper]

lemma periodic_ds {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s)) (t s : ℝ) :
    ds u (t + 1, s) = ds u (t, s) := by
  simp only [ds, periodic_fderiv_t hu hper]

lemma periodic_pderiv {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s)) :
    ∀ (a b : ℕ) (t s : ℝ), pderiv a b u (t + 1, s) = pderiv a b u (t, s)
  | 0, 0, t, s => hper t s
  | a + 1, 0, t, s => periodic_dt (contDiff_pderiv hu a 0) (periodic_pderiv hu hper a 0) t s
  | a, b + 1, t, s => periodic_ds (contDiff_pderiv hu a b) (periodic_pderiv hu hper a b) t s

lemma ds_dt_eq_dt_ds {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (p : ℝ × ℝ) :
    ds (dt u) p = dt (ds u) p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) p := by
    have h2 : ContDiff ℝ 2 u := hu.of_le (by decide : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    exact (h2.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable le_rfl p
  have hdt_fd : HasFDerivAt (dt u) ((ContinuousLinearMap.apply ℝ E (1, 0)).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
    change HasFDerivAt (fun x => (ContinuousLinearMap.apply ℝ E (1, 0)) (fderiv ℝ u x)) _ p
    exact (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp p hfd.hasFDerivAt
  have hds_fd : HasFDerivAt (ds u) ((ContinuousLinearMap.apply ℝ E (0, 1)).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
    change HasFDerivAt (fun x => (ContinuousLinearMap.apply ℝ E (0, 1)) (fderiv ℝ u x)) _ p
    exact (ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp p hfd.hasFDerivAt
  have hsym := (hu.contDiffAt (x := p)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)
  simp only [ds, dt, hdt_fd.fderiv, hds_fd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact hsym.eq (0, 1) (1, 0)

lemma pderiv_succ_left {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (a : ℕ) :
    ∀ b : ℕ, pderiv (a + 1) b u = dt (pderiv a b u)
  | 0 => rfl
  | b + 1 => by
    ext p
    change ds (pderiv (a + 1) b u) p = dt (ds (pderiv a b u)) p
    rw [pderiv_succ_left hu a b]
    exact ds_dt_eq_dt_ds (contDiff_pderiv hu a b) p

lemma pderiv_dt {u : ℝ × ℝ → E} (_hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (a b : ℕ) :
    pderiv a b (dt u) = pderiv (a + 1) b u := by
  induction b with
  | zero =>
    induction a with
    | zero => rfl
    | succ a ih =>
      change dt (pderiv a 0 (dt u)) = dt (pderiv (a + 1) 0 u)
      rw [ih]
  | succ b ih =>
    change ds (pderiv a b (dt u)) = ds (pderiv (a + 1) b u)
    rw [ih]

lemma pderiv_ds {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (a b : ℕ) :
    pderiv a b (ds u) = pderiv a (b + 1) u := by
  induction b with
  | zero =>
    induction a with
    | zero => rfl
    | succ a ih =>
      change dt (pderiv a 0 (ds u)) = pderiv (a + 1) 1 u
      rw [ih, pderiv_succ_left hu a 1]
  | succ b ih =>
    change ds (pderiv a b (ds u)) = ds (pderiv a (b + 1) u)
    rw [ih]

lemma norm_iteratedFDeriv_le_sum_pderiv :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u : ℝ × ℝ → E}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k u p‖ ≤
        (2 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) u p‖
  | 0, E, _, _, u, _, p => by
    simp [pderiv, pderivT, norm_iteratedFDeriv_zero]
  | k + 1, E, _, _, u, hu, p => by
    have hstep : ‖iteratedFDeriv ℝ (k + 1) u p‖ ≤
        ‖iteratedFDeriv ℝ k (dt u) p‖ + ‖iteratedFDeriv ℝ k (ds u) p‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
      have hdecomp : v (Fin.last k) =
          (v (Fin.last k)).1 • ((1 : ℝ), (0 : ℝ)) + (v (Fin.last k)).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hfun_eq : (fun q => fderiv ℝ u q (v (Fin.last k))) =
          fun q => (v (Fin.last k)).1 • dt u q + (v (Fin.last k)).2 • ds u q := by
        ext q
        conv_lhs => rw [hdecomp]
        simp only [map_add, _root_.map_smul, dt, ds]
      have hsucc : iteratedFDeriv ℝ (k + 1) u p v =
          (iteratedFDeriv ℝ k (fun q => fderiv ℝ u q (v (Fin.last k))) p) (Fin.init v) := by
        have h1 : iteratedFDeriv ℝ (k + 1) u p v =
            (iteratedFDeriv ℝ k (fderiv ℝ u) p (Fin.init v)) (v (Fin.last k)) :=
          iteratedFDeriv_succ_apply_right (f := u) (x := p) (m := v)
        have hcd_fd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ u) := by
          rw [contDiff_infty] at hu ⊢
          intro n; exact (hu (n + 1)).fderiv_right (by norm_cast)
        have h2 := ContinuousLinearMap.iteratedFDeriv_comp_left
          (ContinuousLinearMap.apply ℝ E (v (Fin.last k)))
          (hcd_fd.contDiffAt (x := p))
          (i := k) (by exact_mod_cast le_top)
        have h2' := congrArg (fun L => L (Fin.init v)) h2
        rw [h1]
        simpa using h2'.symm
      rw [hsucc, hfun_eq]
      have hlin : iteratedFDeriv ℝ k (fun q => (v (Fin.last k)).1 • dt u q + (v (Fin.last k)).2 • ds u q) p =
          (v (Fin.last k)).1 • iteratedFDeriv ℝ k (dt u) p +
          (v (Fin.last k)).2 • iteratedFDeriv ℝ k (ds u) p := by
        have hcd_dt : ContDiff ℝ k (dt u) := (contDiff_dt hu).of_le (by exact_mod_cast le_top)
        have hcd_ds : ContDiff ℝ k (ds u) := (contDiff_ds hu).of_le (by exact_mod_cast le_top)
        change iteratedFDeriv ℝ k ((fun q => (v (Fin.last k)).1 • dt u q) +
          (fun q => (v (Fin.last k)).2 • ds u q)) p = _
        rw [iteratedFDeriv_add_apply (hcd_dt.const_smul _) (hcd_ds.const_smul _)]
        change iteratedFDeriv ℝ k ((v (Fin.last k)).1 • dt u) p +
          iteratedFDeriv ℝ k ((v (Fin.last k)).2 • ds u) p = _
        rw [iteratedFDeriv_const_smul_apply hcd_dt.contDiffAt,
          iteratedFDeriv_const_smul_apply hcd_ds.contDiffAt]
      rw [hlin, ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply,
        ContinuousMultilinearMap.smul_apply]
      have hv1 : |(v (Fin.last k)).1| ≤ ‖v (Fin.last k)‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have hv2 : |(v (Fin.last k)).2| ≤ ‖v (Fin.last k)‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
      have hprod : ‖v (Fin.last k)‖ * ∏ i : Fin k, ‖Fin.init v i‖ = ∏ i : Fin (k + 1), ‖v i‖ := by
        rw [Fin.prod_univ_castSucc, mul_comm]; rfl
      calc ‖(v (Fin.last k)).1 • iteratedFDeriv ℝ k (dt u) p (Fin.init v) +
            (v (Fin.last k)).2 • iteratedFDeriv ℝ k (ds u) p (Fin.init v)‖
          ≤ |(v (Fin.last k)).1| * ‖iteratedFDeriv ℝ k (dt u) p (Fin.init v)‖ +
            |(v (Fin.last k)).2| * ‖iteratedFDeriv ℝ k (ds u) p (Fin.init v)‖ := by
              simpa [norm_smul, Real.norm_eq_abs] using norm_add_le
                ((v (Fin.last k)).1 • iteratedFDeriv ℝ k (dt u) p (Fin.init v))
                ((v (Fin.last k)).2 • iteratedFDeriv ℝ k (ds u) p (Fin.init v))
        _ ≤ ‖v (Fin.last k)‖ * (‖iteratedFDeriv ℝ k (dt u) p‖ * ∏ i : Fin k, ‖Fin.init v i‖) +
            ‖v (Fin.last k)‖ * (‖iteratedFDeriv ℝ k (ds u) p‖ * ∏ i : Fin k, ‖Fin.init v i‖) := by
              gcongr
              · exact ContinuousMultilinearMap.le_opNorm _ _
              · exact ContinuousMultilinearMap.le_opNorm _ _
        _ = (‖iteratedFDeriv ℝ k (dt u) p‖ + ‖iteratedFDeriv ℝ k (ds u) p‖) *
              (‖v (Fin.last k)‖ * ∏ i : Fin k, ‖Fin.init v i‖) := by ring
        _ = (‖iteratedFDeriv ℝ k (dt u) p‖ + ‖iteratedFDeriv ℝ k (ds u) p‖) *
              ∏ i : Fin (k + 1), ‖v i‖ := by rw [hprod]
    have ih1 := norm_iteratedFDeriv_le_sum_pderiv k (contDiff_dt hu) p
    have ih2 := norm_iteratedFDeriv_le_sum_pderiv k (contDiff_ds hu) p
    have hsum1 : ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) (dt u) p‖ ≤
        ∑ a ∈ Finset.range (k + 2), ‖pderiv a (k + 1 - a) u p‖ := by
      have heq : ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) (dt u) p‖ =
          ∑ a ∈ Finset.range (k + 1), ‖pderiv (a + 1) (k + 1 - (a + 1)) u p‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pderiv_dt hu, Nat.add_sub_add_right]
      rw [heq]
      conv_rhs => rw [Finset.sum_range_succ']
      linarith only [norm_nonneg (pderiv 0 (k + 1 - 0) u p)]
    have hsum2 : ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) (ds u) p‖ ≤
        ∑ a ∈ Finset.range (k + 2), ‖pderiv a (k + 1 - a) u p‖ := by
      have heq : ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) (ds u) p‖ =
          ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k + 1 - a) u p‖ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [pderiv_ds hu, show k - a + 1 = k + 1 - a by omega]
      rw [heq]
      conv_rhs => rw [Finset.sum_range_succ]
      linarith only [norm_nonneg (pderiv (k + 1) (k + 1 - (k + 1)) u p)]
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by rw [pow_succ]; ring
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    calc ‖iteratedFDeriv ℝ (k + 1) u p‖
        ≤ ‖iteratedFDeriv ℝ k (dt u) p‖ + ‖iteratedFDeriv ℝ k (ds u) p‖ := hstep
      _ ≤ (2 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) (dt u) p‖ +
          (2 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) (ds u) p‖ :=
            add_le_add ih1 ih2
      _ ≤ (2 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 2), ‖pderiv a (k + 1 - a) u p‖ +
          (2 : ℝ) ^ k * ∑ a ∈ Finset.range (k + 2), ‖pderiv a (k + 1 - a) u p‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hsum1 h2nn) (mul_le_mul_of_nonneg_left hsum2 h2nn)
      _ = (2 : ℝ) ^ (k + 1) * ∑ a ∈ Finset.range (k + 2), ‖pderiv a (k + 1 - a) u p‖ := by
            rw [hpow]; ring

end PartialDerivs

/-! ### Smooth `s`-cutoffs with universal derivative constant -/

def cylCutoff (r₁ r₂ s : ℝ) : ℝ :=
  Real.smoothTransition ((r₂ - s) / (r₂ - r₁)) * Real.smoothTransition ((r₂ + s) / (r₂ - r₁))

lemma cylCutoff_contDiff (r₁ r₂ : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cylCutoff r₁ r₂) := by
  unfold cylCutoff
  have hst : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => (r₂ - s) / (r₂ - r₁)) :=
    (contDiff_const.sub contDiff_id).div_const _
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => (r₂ + s) / (r₂ - r₁)) :=
    (contDiff_const.add contDiff_id).div_const _
  exact (hst.comp h1).mul (hst.comp h2)

lemma cylCutoff_nonneg (r₁ r₂ s : ℝ) : 0 ≤ cylCutoff r₁ r₂ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cylCutoff_le_one (r₁ r₂ s : ℝ) : cylCutoff r₁ r₂ s ≤ 1 := by
  unfold cylCutoff
  calc Real.smoothTransition ((r₂ - s) / (r₂ - r₁)) * Real.smoothTransition ((r₂ + s) / (r₂ - r₁))
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma cylCutoff_eq_one {r₁ r₂ s : ℝ} (hr : r₁ < r₂) (hs : |s| ≤ r₁) :
    cylCutoff r₁ r₂ s = 1 := by
  have hden : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hs' := abs_le.mp hs
  have h1 : 1 ≤ (r₂ - s) / (r₂ - r₁) := (one_le_div hden).mpr (by linarith only [hs'.2])
  have h2 : 1 ≤ (r₂ + s) / (r₂ - r₁) := (one_le_div hden).mpr (by linarith only [hs'.1])
  simp only [cylCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, mul_one]

lemma cylCutoff_eq_zero {r₁ r₂ s : ℝ} (hr : r₁ < r₂) (hs : r₂ ≤ |s|) :
    cylCutoff r₁ r₂ s = 0 := by
  have hden : 0 < r₂ - r₁ := sub_pos.mpr hr
  rcases le_or_gt 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0] at hs
    have h1 : (r₂ - s) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) hden.le
    simp only [cylCutoff, Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · rw [abs_of_neg hs0] at hs
    have h2 : (r₂ + s) / (r₂ - r₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) hden.le
    simp only [cylCutoff, Real.smoothTransition.zero_of_nonpos h2, mul_zero]

lemma exists_cylCutoff_deriv_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {r₁ r₂ : ℝ}, r₁ < r₂ → ∀ s : ℝ,
      |deriv (cylCutoff r₁ r₂) s| ≤ C / (r₂ - r₁) := by
  have hst_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hd_cont : Continuous (deriv Real.smoothTransition) :=
    (hst_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl
  obtain ⟨x₀, _, hx₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hd_cont.abs.continuousOn
  set M : ℝ := max |deriv Real.smoothTransition x₀| 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv_st : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
    intro x
    by_cases hx0 : x < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_pos.le
    · by_cases hx1 : 1 < x
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun y hy =>
            Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_pos.le
      · have hmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp hx0, not_lt.mp hx1⟩
        exact (hx₀ hmem).trans (le_max_left _ _)
  refine ⟨2 * M, by positivity, fun {r₁ r₂} hr s => ?_⟩
  have hden : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hd1 : HasDerivAt (fun x => Real.smoothTransition ((r₂ - x) / (r₂ - r₁)))
      (deriv Real.smoothTransition ((r₂ - s) / (r₂ - r₁)) * (-1 / (r₂ - r₁))) s := by
    have ha : HasDerivAt (fun x => (r₂ - x) / (r₂ - r₁)) (-1 / (r₂ - r₁)) s := by
      simpa using ((hasDerivAt_const s r₂).sub (hasDerivAt_id s)).div_const (r₂ - r₁)
    exact ((hst_cd.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) _).hasDerivAt).comp s ha
  have hd2 : HasDerivAt (fun x => Real.smoothTransition ((r₂ + x) / (r₂ - r₁)))
      (deriv Real.smoothTransition ((r₂ + s) / (r₂ - r₁)) * (1 / (r₂ - r₁))) s := by
    have ha : HasDerivAt (fun x => (r₂ + x) / (r₂ - r₁)) (1 / (r₂ - r₁)) s := by
      simpa using ((hasDerivAt_const s r₂).add (hasDerivAt_id s)).div_const (r₂ - r₁)
    exact ((hst_cd.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) _).hasDerivAt).comp s ha
  unfold cylCutoff
  rw [(hd1.mul hd2).deriv]
  calc |deriv Real.smoothTransition ((r₂ - s) / (r₂ - r₁)) * (-1 / (r₂ - r₁)) *
          Real.smoothTransition ((r₂ + s) / (r₂ - r₁)) +
        Real.smoothTransition ((r₂ - s) / (r₂ - r₁)) *
          (deriv Real.smoothTransition ((r₂ + s) / (r₂ - r₁)) * (1 / (r₂ - r₁)))|
      ≤ |deriv Real.smoothTransition ((r₂ - s) / (r₂ - r₁)) * (-1 / (r₂ - r₁)) *
          Real.smoothTransition ((r₂ + s) / (r₂ - r₁))| +
        |Real.smoothTransition ((r₂ - s) / (r₂ - r₁)) *
          (deriv Real.smoothTransition ((r₂ + s) / (r₂ - r₁)) * (1 / (r₂ - r₁)))| := abs_add_le _ _
    _ ≤ M * (1 / (r₂ - r₁)) * 1 + 1 * (M * (1 / (r₂ - r₁))) := by
        simp only [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hden,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_right (hderiv_st _) (by positivity))
            (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by positivity))
          (mul_le_mul (Real.smoothTransition.le_one _)
            (mul_le_mul_of_nonneg_right (hderiv_st _) (by positivity)) (by positivity) zero_le_one)
    _ = 2 * M / (r₂ - r₁) := by ring

/-! ### 2D Cylinder integrals, Fubini, and Cauchy–Schwarz -/

section CylinderIntegrals
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cylIntSq (r : ℝ) (u : ℝ × ℝ → V) : ℝ :=
  ∫ s in Set.Icc (-r) r, ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 2

abbrev cylL2Sq (u : ℝ × ℝ → V) : ℝ := cylIntSq 1 u

def cylL4Pow4 (u : ℝ × ℝ → V) : ℝ :=
  ∫ s in Set.Icc (-1 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 4

def cylL6Pow6 (u : ℝ × ℝ → V) : ℝ :=
  ∫ s in Set.Icc (-1 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 6

omit [InnerProductSpace ℝ V] in
lemma cylIntSq_nonneg (r : ℝ) (u : ℝ × ℝ → V) : 0 ≤ cylIntSq r u :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

omit [InnerProductSpace ℝ V] in
lemma cylIntSq_eq_interval {r : ℝ} (hr : 0 ≤ r) (u : ℝ × ℝ → V) :
    cylIntSq r u = ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 2 := by
  unfold cylIntSq
  rw [integral_Icc_eq_interval (by linarith only [hr])]
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact integral_Icc_eq_interval zero_le_one _

lemma continuous_param_integral {a b : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ t in a..b, f (t, s)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun s t => f (t, s)) (hf.comp (continuous_snd.prod_mk continuous_fst)) a b

lemma cylInt_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ s in a..b, ∫ t in c..d, f (t, s) = ∫ t in c..d, ∫ s in a..b, f (t, s) := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry fun s t => f (t, s))
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact ((hf.comp (continuous_snd.prod_mk continuous_fst)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

lemma cyl_double_cauchy_schwarz {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ s in a..b, ∫ t in c..d, f (t, s) * g (t, s)) ^ 2 ≤
      (∫ s in a..b, ∫ t in c..d, f (t, s) ^ 2) * (∫ s in a..b, ∫ t in c..d, g (t, s) ^ 2) := by
  set Iff := ∫ s in a..b, ∫ t in c..d, f (t, s) ^ 2
  set Igg := ∫ s in a..b, ∫ t in c..d, g (t, s) ^ 2
  set Ifg := ∫ s in a..b, ∫ t in c..d, f (t, s) * g (t, s)
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * Iff + 2 * lam * Ifg + Igg := by
    intro lam
    have hnn : 0 ≤ ∫ s in a..b, ∫ t in c..d, (lam * f (t, s) + g (t, s)) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ =>
        intervalIntegral.integral_nonneg hcd fun t _ => sq_nonneg _
    have hexp : (∫ s in a..b, ∫ t in c..d, (lam * f (t, s) + g (t, s)) ^ 2) =
        lam ^ 2 * Iff + 2 * lam * Ifg + Igg := by
      have hinner : ∀ s, (∫ t in c..d, (lam * f (t, s) + g (t, s)) ^ 2) =
          lam ^ 2 * (∫ t in c..d, f (t, s) ^ 2) +
          2 * lam * (∫ t in c..d, f (t, s) * g (t, s)) +
          (∫ t in c..d, g (t, s) ^ 2) := fun s => by
        have h1 : IntervalIntegrable (fun t => lam ^ 2 * f (t, s) ^ 2) volume c d :=
          (continuous_const.mul ((hf.comp (continuous_id.prod_mk continuous_const)).pow 2)).intervalIntegrable c d
        have h2 : IntervalIntegrable (fun t => 2 * lam * (f (t, s) * g (t, s))) volume c d :=
          (continuous_const.mul ((hf.comp (continuous_id.prod_mk continuous_const)).mul
            (hg.comp (continuous_id.prod_mk continuous_const)))).intervalIntegrable c d
        have h3 : IntervalIntegrable (fun t => g (t, s) ^ 2) volume c d :=
          ((hg.comp (continuous_id.prod_mk continuous_const)).pow 2).intervalIntegrable c d
        have hpt : (fun t => (lam * f (t, s) + g (t, s)) ^ 2) =
            fun t => lam ^ 2 * f (t, s) ^ 2 + 2 * lam * (f (t, s) * g (t, s)) + g (t, s) ^ 2 := by
          ext t; ring
        rw [hpt, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp_rw [hinner]
      have ho1 : IntervalIntegrable (fun s => lam ^ 2 * ∫ t in c..d, f (t, s) ^ 2) volume a b :=
        (continuous_const.mul (continuous_param_integral (hf.pow 2))).intervalIntegrable a b
      have ho2 : IntervalIntegrable (fun s => 2 * lam * ∫ t in c..d, f (t, s) * g (t, s)) volume a b :=
        (continuous_const.mul (continuous_param_integral (hf.mul hg))).intervalIntegrable a b
      have ho3 : IntervalIntegrable (fun s => ∫ t in c..d, g (t, s) ^ 2) volume a b :=
        (continuous_param_integral (hg.pow 2)).intervalIntegrable a b
      rw [intervalIntegral.integral_add (ho1.add ho2) ho3, intervalIntegral.integral_add ho1 ho2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith only [hnn, hexp]
  by_cases hIff : Iff = 0
  · by_contra hgt
    push_neg at hgt
    rw [hIff, zero_mul] at hgt
    have hIfg_ne : Ifg ≠ 0 := by intro hz; rw [hz, zero_pow two_ne_zero] at hgt; linarith only [hgt]
    have hbad := hquad (-(Igg + 1) / (2 * Ifg))
    rw [hIff, mul_zero, zero_add] at hbad
    have hsimp : 2 * (-(Igg + 1) / (2 * Ifg)) * Ifg + Igg = -1 := by
      field_simp [hIfg_ne]; ring
    linarith only [hbad, hsimp]
  · have hIff_pos : 0 < Iff := lt_of_le_of_ne
      (intervalIntegral.integral_nonneg hab fun _ _ =>
        intervalIntegral.integral_nonneg hcd fun _ _ => sq_nonneg _) (Ne.symm hIff)
    have hmin := hquad (-Ifg / Iff)
    have hmul := mul_nonneg hmin hIff_pos.le
    have hsimp : ((-Ifg / Iff) ^ 2 * Iff + 2 * (-Ifg / Iff) * Ifg + Igg) * Iff = Iff * Igg - Ifg ^ 2 := by
      field_simp [hIff_pos.ne']; ring
    linarith only [hmul, hsimp]

lemma cyl_double_mul_le_sqrt {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ s in a..b, ∫ t in c..d, f (t, s) * g (t, s) ≤
      Real.sqrt (∫ s in a..b, ∫ t in c..d, f (t, s) ^ 2) *
        Real.sqrt (∫ s in a..b, ∫ t in c..d, g (t, s) ^ 2) := by
  have h1 := cyl_double_cauchy_schwarz hab hcd hf hg
  have hnn1 : 0 ≤ ∫ s in a..b, ∫ t in c..d, f (t, s) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => intervalIntegral.integral_nonneg hcd fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∫ s in a..b, ∫ t in c..d, g (t, s) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => intervalIntegral.integral_nonneg hcd fun _ _ => sq_nonneg _
  calc ∫ s in a..b, ∫ t in c..d, f (t, s) * g (t, s)
      ≤ |∫ s in a..b, ∫ t in c..d, f (t, s) * g (t, s)| := le_abs_self _
    _ = Real.sqrt ((∫ s in a..b, ∫ t in c..d, f (t, s) * g (t, s)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ s in a..b, ∫ t in c..d, f (t, s) ^ 2) * (∫ s in a..b, ∫ t in c..d, g (t, s) ^ 2)) :=
        Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_mul hnn1 _

omit [InnerProductSpace ℝ V] in
lemma cylIntSq_mono {r₁ r₂ : ℝ} (_hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) {u : ℝ × ℝ → V}
    (hu : Continuous u) : cylIntSq r₁ u ≤ cylIntSq r₂ u := by
  unfold cylIntSq
  refine MeasureTheory.setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ =>
    integral_nonneg fun _ => sq_nonneg _) (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith only [h12]) h12))
  have hcont : Continuous (fun s => ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 2) := by
    have heq : (fun s => ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 2) =
        fun s => ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 2 := funext fun s => integral_Icc_eq_interval zero_le_one _
    rw [heq]
    exact continuous_param_integral (hu.norm.pow 2)
  exact hcont.integrableOn_Icc

/-! ### Integration-by-parts `H¹` elliptic coercivity for `∂_s + J(t) ∂_t` -/

/-- For smooth `u : ℝ × ℝ → V` that is `1`-periodic in `t` and vanishes at `s = ±1`,
`2 ∬ ⟨∂_s u, J(t) ∂_t u⟩ = ∬ ⟨u, J'(t) ∂_s u⟩`. -/
lemma elliptic_cross_term_identity {J : ℝ → (V →L[ℝ] V)}
    (hJper : ∀ t, J (t + 1) = J t) (hJcd : ContDiff ℝ ⊤ J)
    (hJskew : ∀ t x y, @inner ℝ _ _ (J t x) y = -@inner ℝ _ _ x (J t y))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s))
    (hbdry : ∀ t, u (t, -1) = 0 ∧ u (t, 1) = 0) :
    2 * (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) =
      ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s))) := by
  have hdt_cd := contDiff_dt hu
  have hds_cd := contDiff_ds hu
  have hdst_cd := contDiff_ds hdt_cd
  have hJdiff : ∀ t, HasDerivAt J (deriv J t) t := fun t => (hJcd.differentiable le_top t).hasDerivAt
  have hdJ_cont : Continuous (deriv J) :=
    (hJcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl
  -- Step 1: IBP in `s` for each fixed `t`
  have hibp_s : ∀ t : ℝ,
      ∫ s in (-1 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s))) =
      -(∫ s in (-1 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (J t (ds (dt u) (t, s)))) := by
    intro t
    let F : ℝ → ℝ := fun s => @inner ℝ _ _ (u (t, s)) (J t (dt u (t, s)))
    have hF_deriv : ∀ s, HasDerivAt F
        (@inner ℝ _ _ (u (t, s)) (J t (ds (dt u) (t, s))) +
          @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) s := fun s => by
      have h1 := hasDerivAt_s hu t s
      have h2 : HasDerivAt (fun σ => J t (dt u (t, σ))) (J t (ds (dt u) (t, s))) s :=
        (J t).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_s hdt_cd t s)
      exact h1.inner ℝ h2
    have hF0 : F 1 - F (-1) = 0 := by simp [F, (hbdry t).1, (hbdry t).2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (fun s _ => hF_deriv s)
      ((((hu.continuous.comp (continuous_const.prod_mk continuous_id)).inner
          ((J t).continuous.comp (hdst_cd.continuous.comp (continuous_const.prod_mk continuous_id)))).add
        ((hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)).inner
          ((J t).continuous.comp (hdt_cd.continuous.comp (continuous_const.prod_mk continuous_id))))).intervalIntegrable (-1) 1)
    rw [hF0, intervalIntegral.integral_add
      (((hu.continuous.comp (continuous_const.prod_mk continuous_id)).inner
          ((J t).continuous.comp (hdst_cd.continuous.comp (continuous_const.prod_mk continuous_id)))).intervalIntegrable (-1) 1)
      (((hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)).inner
          ((J t).continuous.comp (hdt_cd.continuous.comp (continuous_const.prod_mk continuous_id)))).intervalIntegrable (-1) 1)] at hftc
    linarith only [hftc]
  -- Step 2: IBP in `t` for each fixed `s` (using Schwarz symmetry `ds (dt u) = dt (ds u)`)
  have hibp_t : ∀ s : ℝ,
      -(∫ t in (0 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (J t (ds (dt u) (t, s)))) =
      (∫ t in (0 : ℝ)..1, @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s)))) +
      (∫ t in (0 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s)))) := by
    intro s
    let G : ℝ → ℝ := fun t => @inner ℝ _ _ (u (t, s)) (J t (ds u (t, s)))
    have hG_deriv : ∀ t, HasDerivAt G
        (@inner ℝ _ _ (u (t, s)) (J t (dt (ds u) (t, s)) + deriv J t (ds u (t, s))) +
          @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s)))) t := fun t => by
      have h1 := hasDerivAt_t hu t s
      have h2 : HasDerivAt (fun τ => J τ (ds u (τ, s)))
          (J t (dt (ds u) (t, s)) + deriv J t (ds u (t, s))) t := by
        simpa [add_comm] using (hJdiff t).clm_apply (hasDerivAt_t hds_cd t s)
      exact h1.inner ℝ h2
    have hG0 : G 1 - G 0 = 0 := by
      have h1 : u (1, s) = u (0, s) := by simpa using hper 0 s
      have h2 : J 1 = J 0 := by simpa using hJper 0
      have h3 : ds u (1, s) = ds u (0, s) := by simpa using periodic_ds hu hper 0 s
      simp only [G, h1, h2, h3, sub_self]
    have hcontA : Continuous (fun t => @inner ℝ _ _ (u (t, s)) (J t (ds (dt u) (t, s)))) :=
      (hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
        (hJcd.continuous.clm_apply (hdst_cd.continuous.comp (continuous_id.prod_mk continuous_const)))
    have hcontB : Continuous (fun t => @inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s)))) :=
      (hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
        (hdJ_cont.clm_apply (hds_cd.continuous.comp (continuous_id.prod_mk continuous_const)))
    have hcontC : Continuous (fun t => @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s)))) :=
      (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const)).inner
        (hJcd.continuous.clm_apply (hds_cd.continuous.comp (continuous_id.prod_mk continuous_const)))
    have hpt_eq : (fun t => @inner ℝ _ _ (u (t, s)) (J t (dt (ds u) (t, s)) + deriv J t (ds u (t, s))) +
          @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s)))) =
        fun t => @inner ℝ _ _ (u (t, s)) (J t (ds (dt u) (t, s))) +
          @inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s))) +
          @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s))) := by
      ext t; rw [← ds_dt_eq_dt_ds hu (t, s), inner_add_right]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun t _ => hG_deriv t)
      (by rw [hpt_eq]; exact ((hcontA.add hcontB).add hcontC).intervalIntegrable 0 1)
    rw [hG0, hpt_eq,
      intervalIntegral.integral_add ((hcontA.add hcontB).intervalIntegrable 0 1) (hcontC.intervalIntegrable 0 1),
      intervalIntegral.integral_add (hcontA.intervalIntegrable 0 1) (hcontB.intervalIntegrable 0 1)] at hftc
    linarith only [hftc]
  -- Combine via Fubini and skew-symmetry of `J(t)`
  have hcont1 : Continuous (fun p : ℝ × ℝ => @inner ℝ _ _ (ds u p) (J p.1 (dt u p))) :=
    hds_cd.continuous.inner ((hJcd.continuous.comp continuous_fst).clm_apply hdt_cd.continuous)
  have hcont2 : Continuous (fun p : ℝ × ℝ => @inner ℝ _ _ (u p) (J p.1 (ds (dt u) p))) :=
    hu.continuous.inner ((hJcd.continuous.comp continuous_fst).clm_apply hdst_cd.continuous)
  have hcont3 : Continuous (fun p : ℝ × ℝ => @inner ℝ _ _ (dt u p) (J p.1 (ds u p))) :=
    hdt_cd.continuous.inner ((hJcd.continuous.comp continuous_fst).clm_apply hds_cd.continuous)
  have hcont4 : Continuous (fun p : ℝ × ℝ => @inner ℝ _ _ (u p) (deriv J p.1 (ds u p))) :=
    hu.continuous.inner ((hdJ_cont.comp continuous_fst).clm_apply hds_cd.continuous)
  have hstep1 : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s))) =
      ∫ s in (-1 : ℝ)..1, -(∫ t in (0 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (J t (ds (dt u) (t, s)))) := by
    rw [cylInt_swap (by norm_num) zero_le_one hcont1]
    simp_rw [hibp_s]
    rw [intervalIntegral.integral_neg, ← cylInt_swap (by norm_num) zero_le_one hcont2,
      ← intervalIntegral.integral_neg]
  have hstep2 : ∫ s in (-1 : ℝ)..1, -(∫ t in (0 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (J t (ds (dt u) (t, s)))) =
      (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s)))) +
      (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s)))) := by
    simp_rw [hibp_t]
    rw [intervalIntegral.integral_add
      ((continuous_param_integral hcont3).intervalIntegrable _ _)
      ((continuous_param_integral hcont4).intervalIntegrable _ _)]
  have hskew_int : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s))) =
      -(∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) := by
    have heq : (fun s => ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (dt u (t, s)) (J t (ds u (t, s)))) =
        fun s => -(∫ t in (0 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) := by
      ext s
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h := hJskew t (dt u (t, s)) (ds u (t, s))
      rw [real_inner_comm (ds u (t, s)) (J t (dt u (t, s)))] at h
      linarith only [h]
    rw [heq, intervalIntegral.integral_neg]
  linarith only [hstep1, hstep2, hskew_int]

/-- `H¹` elliptic coercivity for `∂_s + J(t) ∂_t` on `S¹ × [-1, 1]` for functions vanishing at `s = ±1`. -/
theorem elliptic_H1_coercivity {J : ℝ → (V →L[ℝ] V)} {m MJ1 : ℝ}
    (hm : 0 < m) (_hMJ1nn : 0 ≤ MJ1)
    (hJper : ∀ t, J (t + 1) = J t) (hJcd : ContDiff ℝ ⊤ J)
    (hJskew : ∀ t x y, @inner ℝ _ _ (J t x) y = -@inner ℝ _ _ x (J t y))
    (hJcoerc : ∀ t v, m * ‖v‖ ≤ ‖J t v‖)
    (hMJ1 : ∀ t, ‖deriv J t‖ ≤ MJ1)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s))
    (hbdry : ∀ t, u (t, -1) = 0 ∧ u (t, 1) = 0) :
    (1 / 2) * cylL2Sq (ds u) + m ^ 2 * cylL2Sq (dt u) ≤
      cylL2Sq (fun p => ds u p + J p.1 (dt u p)) + (1 / 2) * MJ1 ^ 2 * cylL2Sq u := by
  have hdt_cd := contDiff_dt hu
  have hds_cd := contDiff_ds hu
  have hdJ_cont : Continuous (deriv J) :=
    (hJcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl
  unfold cylL2Sq
  rw [cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval zero_le_one,
    cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval zero_le_one]
  -- Expand `‖ds u + J (dt u)‖^2 = ‖ds u‖^2 + ‖J (dt u)‖^2 + 2 ⟨ds u, J (dt u)⟩`
  have hcont_ds : Continuous (fun p : ℝ × ℝ => ‖ds u p‖ ^ 2) := hds_cd.continuous.norm.pow 2
  have hcont_Jdt : Continuous (fun p : ℝ × ℝ => ‖J p.1 (dt u p)‖ ^ 2) :=
    ((hJcd.continuous.comp continuous_fst).clm_apply hdt_cd.continuous).norm.pow 2
  have hcont_cr : Continuous (fun p : ℝ × ℝ => @inner ℝ _ _ (ds u p) (J p.1 (dt u p))) :=
    hds_cd.continuous.inner ((hJcd.continuous.comp continuous_fst).clm_apply hdt_cd.continuous)
  have hexp : (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖ds u (t, s) + J t (dt u (t, s))‖ ^ 2) =
      (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖ds u (t, s)‖ ^ 2) +
      (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖J t (dt u (t, s))‖ ^ 2) +
      2 * (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) := by
    have hinner : ∀ s, (∫ t in (0 : ℝ)..1, ‖ds u (t, s) + J t (dt u (t, s))‖ ^ 2) =
        (∫ t in (0 : ℝ)..1, ‖ds u (t, s)‖ ^ 2) +
        (∫ t in (0 : ℝ)..1, ‖J t (dt u (t, s))‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) := fun s => by
      have hpt : (fun t => ‖ds u (t, s) + J t (dt u (t, s))‖ ^ 2) =
          fun t => ‖ds u (t, s)‖ ^ 2 + ‖J t (dt u (t, s))‖ ^ 2 +
            2 * @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s))) := by
        ext t; rw [norm_add_sq_real]; ring
      have h1 : IntervalIntegrable (fun t => ‖ds u (t, s)‖ ^ 2) volume 0 1 :=
        (hcont_ds.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun t => ‖J t (dt u (t, s))‖ ^ 2) volume 0 1 :=
        (hcont_Jdt.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
      have h3 : IntervalIntegrable (fun t => 2 * @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) volume 0 1 :=
        (continuous_const.mul (hcont_cr.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
      rw [hpt, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have ho1 : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..1, ‖ds u (t, s)‖ ^ 2) volume (-1) 1 :=
      (continuous_param_integral hcont_ds).intervalIntegrable (-1) 1
    have ho2 : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..1, ‖J t (dt u (t, s))‖ ^ 2) volume (-1) 1 :=
      (continuous_param_integral hcont_Jdt).intervalIntegrable (-1) 1
    have ho3 : IntervalIntegrable (fun s => 2 * ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (ds u (t, s)) (J t (dt u (t, s)))) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral hcont_cr)).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_add (ho1.add ho2) ho3, intervalIntegral.integral_add ho1 ho2,
      intervalIntegral.integral_const_mul]
  -- Lower bound `‖J (dt u)‖^2 ≥ m^2 ‖dt u‖^2`
  have hJ_lb : m ^ 2 * (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖dt u (t, s)‖ ^ 2) ≤
      ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖J t (dt u (t, s))‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul (continuous_param_integral (hdt_cd.continuous.norm.pow 2))).intervalIntegrable _ _)
      ((continuous_param_integral hcont_Jdt).intervalIntegrable _ _) fun s _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul ((hdt_cd.continuous.norm.pow 2).comp (continuous_id.prod_mk continuous_const))).intervalIntegrable _ _)
      ((hcont_Jdt.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _) fun t _ => ?_
    have h1 := pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _)) (hJcoerc t (dt u (t, s))) 2
    rwa [mul_pow] at h1
  -- Bound `-⟨u, J' ds u⟩ ≤ (1/2) ‖ds u‖^2 + (1/2) MJ1^2 ‖u‖^2`
  have hcross := elliptic_cross_term_identity hJper hJcd hJskew hu hper hbdry
  have hcross_bd : -(∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, @inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s)))) ≤
      (1 / 2) * (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖ds u (t, s)‖ ^ 2) +
      (1 / 2) * MJ1 ^ 2 * (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 2) := by
    have hcont_uJds : Continuous (fun p : ℝ × ℝ => @inner ℝ _ _ (u p) (deriv J p.1 (ds u p))) :=
      hu.continuous.inner ((hdJ_cont.comp continuous_fst).clm_apply hds_cd.continuous)
    have hcont_u : Continuous (fun p : ℝ × ℝ => ‖u p‖ ^ 2) := hu.continuous.norm.pow 2
    have hrhs_eq : (1 / 2) * (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖ds u (t, s)‖ ^ 2) +
        (1 / 2) * MJ1 ^ 2 * (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 2) =
        ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ((1 / 2) * ‖ds u (t, s)‖ ^ 2 + (1 / 2) * MJ1 ^ 2 * ‖u (t, s)‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((continuous_const.mul (continuous_param_integral hcont_ds)).intervalIntegrable _ _)
          ((continuous_const.mul (continuous_param_integral hcont_u)).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have k1 : IntervalIntegrable (fun t => (1 / 2) * ‖ds u (t, s)‖ ^ 2) volume 0 1 :=
        (continuous_const.mul (hcont_ds.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
      have k2 : IntervalIntegrable (fun t => (1 / 2) * MJ1 ^ 2 * ‖u (t, s)‖ ^ 2) volume 0 1 :=
        (continuous_const.mul (hcont_u.comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
      exact (intervalIntegral.integral_add k1 k2).symm
    rw [hrhs_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_param_integral hcont_uJds).neg.intervalIntegrable _ _)
      ((continuous_param_integral ((continuous_const.mul hcont_ds).add
        (continuous_const.mul hcont_u))).intervalIntegrable _ _) fun s _ => ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont_uJds.comp (continuous_id.prod_mk continuous_const)).neg.intervalIntegrable _ _)
      ((((continuous_const.mul hcont_ds).add (continuous_const.mul hcont_u)).comp
        (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _) fun t _ => ?_
    have habs : -@inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s))) ≤
        ‖u (t, s)‖ * (MJ1 * ‖ds u (t, s)‖) := by
      calc -@inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s)))
          ≤ |@inner ℝ _ _ (u (t, s)) (deriv J t (ds u (t, s)))| := neg_le_abs _
        _ ≤ ‖u (t, s)‖ * ‖deriv J t (ds u (t, s))‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u (t, s)‖ * (‖deriv J t‖ * ‖ds u (t, s)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖u (t, s)‖ * (MJ1 * ‖ds u (t, s)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMJ1 t) (norm_nonneg _)) (norm_nonneg _)
    nlinarith [sq_nonneg (‖ds u (t, s)‖ - MJ1 * ‖u (t, s)‖), habs]
  linarith only [hexp, hJ_lb, hcross, hcross_bd]

/-! ### 1D FTC slice bounds and 2D Sobolev (`H² → L∞`), Ladyzhenskaya (`H¹ → L⁴`), `H¹ → L⁶` -/

private lemma norm_sq_le_s_int {u : ℝ × ℝ → V} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hbdry : ∀ t, u (t, -1) = 0) (t : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ‖u (t, s)‖ ^ 2 ≤ 2 * ∫ σ in (-1 : ℝ)..1, ‖u (t, σ)‖ * ‖ds u (t, σ)‖ := by
  have hds_cd := contDiff_ds hu
  have hderiv : ∀ σ, HasDerivAt (fun x => ‖u (t, x)‖ ^ 2) (2 * @inner ℝ _ _ (u (t, σ)) (ds u (t, σ))) σ := by
    intro σ
    have h1 := (hasDerivAt_s hu t σ).inner ℝ (hasDerivAt_s hu t σ)
    have heq : (fun x => @inner ℝ _ _ (u (t, x)) (u (t, x))) = fun x => ‖u (t, x)‖ ^ 2 :=
      funext fun x => real_inner_self_eq_norm_sq _
    rw [heq] at h1
    convert h1 using 1
    rw [real_inner_comm (ds u (t, σ)) (u (t, σ))]; ring
  have hcont_inn : Continuous (fun σ => 2 * @inner ℝ _ _ (u (t, σ)) (ds u (t, σ))) :=
    continuous_const.mul ((hu.continuous.comp (continuous_const.prod_mk continuous_id)).inner
      (hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)))
  have hcont_abs : Continuous (fun σ => 2 * (‖u (t, σ)‖ * ‖ds u (t, σ)‖)) :=
    continuous_const.mul ((hu.continuous.comp (continuous_const.prod_mk continuous_id)).norm.mul
      (hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
    (hcont_inn.intervalIntegrable (-1) s)
  rw [hbdry t, norm_zero, zero_pow two_ne_zero, sub_zero] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  have hle1 : ∫ σ in (-1 : ℝ)..s, 2 * @inner ℝ _ _ (u (t, σ)) (ds u (t, σ)) ≤
      ∫ σ in (-1 : ℝ)..s, 2 * (‖u (t, σ)‖ * ‖ds u (t, σ)‖) := by
    refine intervalIntegral.integral_mono_on hs.1 (hcont_inn.intervalIntegrable _ _)
      (hcont_abs.intervalIntegrable _ _) fun σ _ => ?_
    have := (le_abs_self _).trans (abs_real_inner_le_norm (u (t, σ)) (ds u (t, σ)))
    linarith only [this]
  have hle2 : ∫ σ in (-1 : ℝ)..s, 2 * (‖u (t, σ)‖ * ‖ds u (t, σ)‖) ≤
      ∫ σ in (-1 : ℝ)..1, 2 * (‖u (t, σ)‖ * ‖ds u (t, σ)‖) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_abs.intervalIntegrable (-1) s) (hcont_abs.intervalIntegrable s 1)
    have hnn : 0 ≤ ∫ σ in s..1, 2 * (‖u (t, σ)‖ * ‖ds u (t, σ)‖) :=
      intervalIntegral.integral_nonneg hs.2 fun σ _ => by positivity
    linarith only [hsplit, hnn]
  exact hle1.trans hle2

private lemma periodic_val_le_int_add_deriv_int {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'_cont : Continuous f')
    (hper : ∀ t, f (t + 1) = f t) (t₀ : ℝ) :
    f t₀ ≤ (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, |f' t| := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hpt : ∀ t₁ ∈ Set.Icc t₀ (t₀ + 1), f t₀ ≤ f t₁ + ∫ τ in t₀..(t₀ + 1), |f' τ| := by
    intro t₁ ht₁
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hf τ)
      (hf'_cont.intervalIntegrable t₀ t₁)
    have hle1 : f t₀ - f t₁ ≤ ∫ τ in t₀..t₁, |f' τ| := by
      rw [← neg_sub (f t₁), ← hftc, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on ht₁.1 (hf'_cont.neg.intervalIntegrable _ _)
        (hf'_cont.abs.intervalIntegrable _ _) fun τ _ => neg_le_abs _
    have hle2 : ∫ τ in t₀..t₁, |f' τ| ≤ ∫ τ in t₀..(t₀ + 1), |f' τ| := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf'_cont.abs.intervalIntegrable t₀ t₁) (hf'_cont.abs.intervalIntegrable t₁ (t₀ + 1))
      have hnn : 0 ≤ ∫ τ in t₁..(t₀ + 1), |f' τ| :=
        intervalIntegral.integral_nonneg ht₁.2 fun _ _ => abs_nonneg _
      linarith only [hsplit, hnn]
    linarith only [hle1, hle2]
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t₀ ≤ t₀ + 1)
    (continuous_const.intervalIntegrable t₀ (t₀ + 1))
    ((hf_cont.add continuous_const).intervalIntegrable t₀ (t₀ + 1)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hint
  have h1 : t₀ + 1 - t₀ = 1 := by ring
  rw [h1, one_mul, one_mul] at hint
  have hf'_per : ∀ t, |f' (t + 1)| = |f' t| := fun t => by
    have hdp := periodic_deriv (fun τ => (hf τ).differentiableAt) hper t
    rw [← (hf (t + 1)).deriv, ← (hf t).deriv, hdp]
  rw [periodic_intervalIntegral_eq hper t₀, periodic_intervalIntegral_eq hf'_per t₀] at hint
  exact hint

/-- Universal 2D Sobolev embedding `H²(S¹ × (-1, 1); V) ↪ L∞`, valid for every real inner product
space `V` with universal constant `2`. -/
theorem sobolev_H2_Linf {u : ℝ × ℝ → V} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s))
    (hbdry : ∀ t, u (t, -1) = 0)
    (t₀ : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (-1 : ℝ) 1) :
    ‖u (t₀, s₀)‖ ^ 2 ≤
      2 * cylL2Sq u + 2 * cylL2Sq (ds u) + cylL2Sq (dt u) + cylL2Sq (ds (dt u)) := by
  have hdt_cd := contDiff_dt hu
  have hds_cd := contDiff_ds hu
  have hdst_cd := contDiff_ds hdt_cd
  -- Step 1: 1D periodic slice bound in `t` at `s = s₀`
  have hFt : ∀ t, HasDerivAt (fun τ => ‖u (τ, s₀)‖ ^ 2) (2 * @inner ℝ _ _ (u (t, s₀)) (dt u (t, s₀))) t := by
    intro t
    have h1 := (hasDerivAt_t hu t s₀).inner ℝ (hasDerivAt_t hu t s₀)
    have heq : (fun τ => @inner ℝ _ _ (u (τ, s₀)) (u (τ, s₀))) = fun τ => ‖u (τ, s₀)‖ ^ 2 :=
      funext fun τ => real_inner_self_eq_norm_sq _
    rw [heq] at h1
    convert h1 using 1
    rw [real_inner_comm (dt u (t, s₀)) (u (t, s₀))]; ring
  have hslice := periodic_val_le_int_add_deriv_int hFt
    (continuous_const.mul ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
      (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const))))
    (fun t => by rw [hper t s₀]) t₀
  -- Step 2: bound `|2 ⟨u(τ, s₀), dt u(τ, s₀)⟩|` by FTC in `s` from `-1` to `s₀`
  have hcross_ftc : ∀ τ : ℝ,
      |2 * @inner ℝ _ _ (u (τ, s₀)) (dt u (τ, s₀))| ≤
        ∫ σ in (-1 : ℝ)..1,
          (2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ + 2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖) := by
    intro τ
    have hder : ∀ σ, HasDerivAt (fun x => 2 * @inner ℝ _ _ (u (τ, x)) (dt u (τ, x)))
        (2 * (@inner ℝ _ _ (u (τ, σ)) (ds (dt u) (τ, σ)) + @inner ℝ _ _ (ds u (τ, σ)) (dt u (τ, σ)))) σ :=
      fun σ => ((hasDerivAt_s hu τ σ).inner ℝ (hasDerivAt_s hdt_cd τ σ)).const_mul 2
    have hcont_d : Continuous (fun σ => 2 * (@inner ℝ _ _ (u (τ, σ)) (ds (dt u) (τ, σ)) +
        @inner ℝ _ _ (ds u (τ, σ)) (dt u (τ, σ)))) :=
      continuous_const.mul
        (((hu.continuous.comp (continuous_const.prod_mk continuous_id)).inner
          (hdst_cd.continuous.comp (continuous_const.prod_mk continuous_id))).add
        ((hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)).inner
          (hdt_cd.continuous.comp (continuous_const.prod_mk continuous_id))))
    have hcont_b : Continuous (fun σ => 2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ +
        2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖) :=
      ((continuous_const.mul (hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm).mul
        (hdt_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm).add
      ((continuous_const.mul (hu.continuous.comp (continuous_const.prod_mk continuous_id)).norm).mul
        (hdst_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hder σ)
      (hcont_d.intervalIntegrable (-1) s₀)
    rw [hbdry τ, inner_zero_left, mul_zero, sub_zero] at hftc
    rw [← hftc]
    have h1 : |∫ σ in (-1 : ℝ)..s₀, 2 * (@inner ℝ _ _ (u (τ, σ)) (ds (dt u) (τ, σ)) +
          @inner ℝ _ _ (ds u (τ, σ)) (dt u (τ, σ)))| ≤
        ∫ σ in (-1 : ℝ)..s₀, |2 * (@inner ℝ _ _ (u (τ, σ)) (ds (dt u) (τ, σ)) +
          @inner ℝ _ _ (ds u (τ, σ)) (dt u (τ, σ)))| :=
      intervalIntegral.abs_integral_le_integral_abs hs₀.1
    have h2 : ∫ σ in (-1 : ℝ)..s₀, |2 * (@inner ℝ _ _ (u (τ, σ)) (ds (dt u) (τ, σ)) +
          @inner ℝ _ _ (ds u (τ, σ)) (dt u (τ, σ)))| ≤
        ∫ σ in (-1 : ℝ)..s₀, (2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ + 2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖) := by
      refine intervalIntegral.integral_mono_on hs₀.1 (hcont_d.abs.intervalIntegrable _ _)
        (hcont_b.intervalIntegrable _ _) fun σ _ => ?_
      have ha1 := abs_real_inner_le_norm (u (τ, σ)) (ds (dt u) (τ, σ))
      have ha2 := abs_real_inner_le_norm (ds u (τ, σ)) (dt u (τ, σ))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le (@inner ℝ _ _ (u (τ, σ)) (ds (dt u) (τ, σ)))
        (@inner ℝ _ _ (ds u (τ, σ)) (dt u (τ, σ)))
      linarith only [htri, ha1, ha2]
    have h3 : ∫ σ in (-1 : ℝ)..s₀, (2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ + 2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖) ≤
        ∫ σ in (-1 : ℝ)..1, (2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ + 2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_b.intervalIntegrable (-1) s₀) (hcont_b.intervalIntegrable s₀ 1)
      have hnn : 0 ≤ ∫ σ in s₀..1, (2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ + 2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖) :=
        intervalIntegral.integral_nonneg hs₀.2 fun _ _ => by positivity
      linarith only [hsplit, hnn]
    exact (h1.trans h2).trans h3
  -- Step 3: integrate both bounds over `τ ∈ [0, 1]`, apply AM-GM, and swap integrals
  let B : ℝ × ℝ → ℝ := fun p =>
    2 * ‖u p‖ * ‖ds u p‖ + (2 * ‖ds u p‖ * ‖dt u p‖ + 2 * ‖u p‖ * ‖ds (dt u) p‖)
  have hB_cont : Continuous B :=
    ((continuous_const.mul hu.continuous.norm).mul hds_cd.continuous.norm).add
    (((continuous_const.mul hds_cd.continuous.norm).mul hdt_cd.continuous.norm).add
      ((continuous_const.mul hu.continuous.norm).mul hdst_cd.continuous.norm))
  have htot1 : (∫ τ in (0 : ℝ)..1, ‖u (τ, s₀)‖ ^ 2) +
      (∫ τ in (0 : ℝ)..1, |2 * @inner ℝ _ _ (u (τ, s₀)) (dt u (τ, s₀))|) ≤
      ∫ τ in (0 : ℝ)..1, ∫ σ in (-1 : ℝ)..1, B (τ, σ) := by
    have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖u (τ, s₀)‖ ^ 2 + |2 * @inner ℝ _ _ (u (τ, s₀)) (dt u (τ, s₀))| ≤
          ∫ σ in (-1 : ℝ)..1, B (τ, σ) := by
      intro τ _
      have ha := norm_sq_le_s_int hu hbdry τ hs₀
      have hb := hcross_ftc τ
      have hsum : 2 * (∫ σ in (-1 : ℝ)..1, ‖u (τ, σ)‖ * ‖ds u (τ, σ)‖) +
          (∫ σ in (-1 : ℝ)..1, (2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ + 2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖)) =
          ∫ σ in (-1 : ℝ)..1, B (τ, σ) := by
        have h1 : IntervalIntegrable (fun σ => 2 * (‖u (τ, σ)‖ * ‖ds u (τ, σ)‖)) volume (-1) 1 :=
          (continuous_const.mul ((hu.continuous.comp (continuous_const.prod_mk continuous_id)).norm.mul
            (hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm)).intervalIntegrable (-1) 1
        have h2 : IntervalIntegrable
            (fun σ => 2 * ‖ds u (τ, σ)‖ * ‖dt u (τ, σ)‖ + 2 * ‖u (τ, σ)‖ * ‖ds (dt u) (τ, σ)‖) volume (-1) 1 :=
          (((continuous_const.mul (hds_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm).mul
            (hdt_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm).add
            ((continuous_const.mul (hu.continuous.comp (continuous_const.prod_mk continuous_id)).norm).mul
            (hdst_cd.continuous.comp (continuous_const.prod_mk continuous_id)).norm)).intervalIntegrable (-1) 1
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun σ _ => by simp only [B]; ring
      linarith only [ha, hb, hsum]
    have hl1 : IntervalIntegrable (fun τ => ‖u (τ, s₀)‖ ^ 2) volume 0 1 :=
      ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).norm.pow 2).intervalIntegrable 0 1
    have hl2 : IntervalIntegrable (fun τ => |2 * @inner ℝ _ _ (u (τ, s₀)) (dt u (τ, s₀))|) volume 0 1 :=
      ((continuous_const.mul ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
        (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const)))).abs).intervalIntegrable 0 1
    have hr : IntervalIntegrable (fun τ => ∫ σ in (-1 : ℝ)..1, B (τ, σ)) volume 0 1 :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun τ σ => B (τ, σ)) hB_cont (-1) 1).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hl1 hl2]
    exact intervalIntegral.integral_mono_on zero_le_one (hl1.add hl2) hr hpt
  have hB_le : ∀ p : ℝ × ℝ, B p ≤ 2 * ‖u p‖ ^ 2 + 2 * ‖ds u p‖ ^ 2 + ‖dt u p‖ ^ 2 + ‖ds (dt u) p‖ ^ 2 := by
    intro p
    simp only [B]
    nlinarith [sq_nonneg (‖u p‖ - ‖ds u p‖), sq_nonneg (‖ds u p‖ - ‖dt u p‖),
      sq_nonneg (‖u p‖ - ‖ds (dt u) p‖)]
  let Q : ℝ × ℝ → ℝ := fun p => 2 * ‖u p‖ ^ 2 + 2 * ‖ds u p‖ ^ 2 + ‖dt u p‖ ^ 2 + ‖ds (dt u) p‖ ^ 2
  have hQ_cont : Continuous Q :=
    (((continuous_const.mul (hu.continuous.norm.pow 2)).add
      (continuous_const.mul (hds_cd.continuous.norm.pow 2))).add
      (hdt_cd.continuous.norm.pow 2)).add (hdst_cd.continuous.norm.pow 2)
  have htot2 : (∫ τ in (0 : ℝ)..1, ∫ σ in (-1 : ℝ)..1, B (τ, σ)) ≤
      ∫ σ in (-1 : ℝ)..1, ∫ τ in (0 : ℝ)..1, Q (τ, σ) := by
    rw [cylInt_swap (a := (-1 : ℝ)) (b := 1) (c := 0) (d := 1) (by norm_num) zero_le_one hQ_cont]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun τ σ => B (τ, σ)) hB_cont (-1) 1).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun τ σ => Q (τ, σ)) hQ_cont (-1) 1).intervalIntegrable 0 1) fun τ _ =>
      intervalIntegral.integral_mono_on (by norm_num)
        ((hB_cont.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _)
        ((hQ_cont.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _) fun σ _ => hB_le (τ, σ)
  have hQ_eq : (∫ σ in (-1 : ℝ)..1, ∫ τ in (0 : ℝ)..1, Q (τ, σ)) =
      2 * cylL2Sq u + 2 * cylL2Sq (ds u) + cylL2Sq (dt u) + cylL2Sq (ds (dt u)) := by
    unfold cylL2Sq
    rw [cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval zero_le_one,
      cylIntSq_eq_interval zero_le_one, cylIntSq_eq_interval zero_le_one]
    have h1 : IntervalIntegrable (fun σ => 2 * ∫ τ in (0 : ℝ)..1, ‖u (τ, σ)‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral (hu.continuous.norm.pow 2))).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable (fun σ => 2 * ∫ τ in (0 : ℝ)..1, ‖ds u (τ, σ)‖ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_param_integral (hds_cd.continuous.norm.pow 2))).intervalIntegrable (-1) 1
    have h3 : IntervalIntegrable (fun σ => ∫ τ in (0 : ℝ)..1, ‖dt u (τ, σ)‖ ^ 2) volume (-1) 1 :=
      (continuous_param_integral (hdt_cd.continuous.norm.pow 2)).intervalIntegrable (-1) 1
    have h4 : IntervalIntegrable (fun σ => ∫ τ in (0 : ℝ)..1, ‖ds (dt u) (τ, σ)‖ ^ 2) volume (-1) 1 :=
      (continuous_param_integral (hdst_cd.continuous.norm.pow 2)).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3,
      ← intervalIntegral.integral_add ((h1.add h2).add h3) h4]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    have k1 : IntervalIntegrable (fun τ => 2 * ‖u (τ, σ)‖ ^ 2) volume 0 1 :=
      (continuous_const.mul ((hu.continuous.norm.pow 2).comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
    have k2 : IntervalIntegrable (fun τ => 2 * ‖ds u (τ, σ)‖ ^ 2) volume 0 1 :=
      (continuous_const.mul ((hds_cd.continuous.norm.pow 2).comp (continuous_id.prod_mk continuous_const))).intervalIntegrable 0 1
    have k3 : IntervalIntegrable (fun τ => ‖dt u (τ, σ)‖ ^ 2) volume 0 1 :=
      ((hdt_cd.continuous.norm.pow 2).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
    have k4 : IntervalIntegrable (fun τ => ‖ds (dt u) (τ, σ)‖ ^ 2) volume 0 1 :=
      ((hdst_cd.continuous.norm.pow 2).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add k1 k2, ← intervalIntegral.integral_add (k1.add k2) k3,
      ← intervalIntegral.integral_add ((k1.add k2).add k3) k4]
  exact (hslice.trans htot1).trans (htot2.trans_eq hQ_eq)

/-- Universal 2D Ladyzhenskaya (`H¹ → L⁴`) inequality on `S¹ × [-1, 1]` for functions vanishing at `s = -1`. -/
theorem ladyzhenskaya_H1_L4 {u : ℝ × ℝ → V} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s))
    (hbdry : ∀ t, u (t, -1) = 0) :
    cylL4Pow4 u ≤ 4 * cylL2Sq u * (cylL2Sq u + cylL2Sq (dt u) + cylL2Sq (ds u)) := by
  have hdt_cd := contDiff_dt hu
  have hds_cd := contDiff_ds hu
  let G : ℝ → ℝ := fun t => 2 * ∫ σ in (-1 : ℝ)..1, ‖u (t, σ)‖ * ‖ds u (t, σ)‖
  let H : ℝ → ℝ := fun s => (∫ τ in (0 : ℝ)..1, ‖u (τ, s)‖ ^ 2) +
    2 * ∫ τ in (0 : ℝ)..1, ‖u (τ, s)‖ * ‖dt u (τ, s)‖
  have hG_cont : Continuous G :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t σ => ‖u (t, σ)‖ * ‖ds u (t, σ)‖) (hu.continuous.norm.mul hds_cd.continuous.norm) (-1) 1)
  have hH_cont : Continuous H :=
    (continuous_param_integral (hu.continuous.norm.pow 2)).add
    (continuous_const.mul (continuous_param_integral (hu.continuous.norm.mul hdt_cd.continuous.norm)))
  have hG_nn : ∀ t, 0 ≤ G t := fun t =>
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity)
  have hH_nn : ∀ s, 0 ≤ H s := fun s =>
    add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity))
  have hpt_H : ∀ t s, ‖u (t, s)‖ ^ 2 ≤ H s := by
    intro t s
    have hFt : ∀ τ, HasDerivAt (fun x => ‖u (x, s)‖ ^ 2) (2 * @inner ℝ _ _ (u (τ, s)) (dt u (τ, s))) τ := by
      intro τ
      have h1 := (hasDerivAt_t hu τ s).inner ℝ (hasDerivAt_t hu τ s)
      have heq : (fun x => @inner ℝ _ _ (u (x, s)) (u (x, s))) = fun x => ‖u (x, s)‖ ^ 2 :=
        funext fun x => real_inner_self_eq_norm_sq _
      rw [heq] at h1
      convert h1 using 1
      rw [real_inner_comm (dt u (τ, s)) (u (τ, s))]; ring
    have h1 := periodic_val_le_int_add_deriv_int hFt
      (continuous_const.mul ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
        (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const))))
      (fun τ => by rw [hper τ s]) t
    refine h1.trans ?_
    simp only [H]
    rw [← intervalIntegral.integral_const_mul]
    gcongr
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
        (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const)))).abs.intervalIntegrable 0 1)
      ((continuous_const.mul ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).norm.mul
        (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const)).norm)).intervalIntegrable 0 1)
      fun τ _ => ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
  have hpt_L4 : ∀ t, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖u (t, s)‖ ^ 4 ≤ G t * H s := by
    intro t s hs
    have h1 : ‖u (t, s)‖ ^ 2 ≤ G t := norm_sq_le_s_int hu hbdry t hs
    have h2 : ‖u (t, s)‖ ^ 2 ≤ H s := hpt_H t s
    have h4 : ‖u (t, s)‖ ^ 4 = ‖u (t, s)‖ ^ 2 * ‖u (t, s)‖ ^ 2 := by ring
    rw [h4]
    exact mul_le_mul h1 h2 (sq_nonneg _) (hG_nn t)
  have hL4_le : cylL4Pow4 u ≤ (∫ t in (0 : ℝ)..1, G t) * (∫ s in (-1 : ℝ)..1, H s) := by
    unfold cylL4Pow4
    rw [integral_Icc_eq_interval (by norm_num)]
    have heq : (∫ s in (-1 : ℝ)..1, ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 4) =
        ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 4 :=
      intervalIntegral.integral_congr fun s _ => integral_Icc_eq_interval zero_le_one _
    rw [heq]
    have hprod_eq : (∫ t in (0 : ℝ)..1, G t) * (∫ s in (-1 : ℝ)..1, H s) =
        ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, G t * H s := by
      have hinner : ∀ s, (∫ t in (0 : ℝ)..1, G t * H s) = (∫ t in (0 : ℝ)..1, G t) * H s :=
        fun s => intervalIntegral.integral_mul_const (H s) G
      simp_rw [hinner]
      exact (intervalIntegral.integral_const_mul _ _).symm
    rw [hprod_eq]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_param_integral (hu.continuous.norm.pow 4)).intervalIntegrable _ _)
      ((continuous_param_integral ((hG_cont.comp continuous_fst).mul (hH_cont.comp continuous_snd))).intervalIntegrable _ _)
      fun s hs => intervalIntegral.integral_mono_on zero_le_one
        (((hu.continuous.norm.pow 4).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1)
        ((hG_cont.mul continuous_const).intervalIntegrable 0 1) fun t _ => hpt_L4 t s hs
  -- Bound `∫ G` and `∫ H` via Cauchy–Schwarz
  set A := cylL2Sq u
  set T := cylL2Sq (dt u)
  set S := cylL2Sq (ds u)
  have hAnn : 0 ≤ A := cylIntSq_nonneg 1 u
  have hTnn : 0 ≤ T := cylIntSq_nonneg 1 (dt u)
  have hSnn : 0 ≤ S := cylIntSq_nonneg 1 (ds u)
  have hIG : ∫ t in (0 : ℝ)..1, G t ≤ 2 * (Real.sqrt A * Real.sqrt S) := by
    simp only [G]
    rw [intervalIntegral.integral_const_mul,
      ← cylInt_swap (by norm_num) zero_le_one (hu.continuous.norm.mul hds_cd.continuous.norm)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hcs := cyl_double_mul_le_sqrt (by norm_num : (-1 : ℝ) ≤ 1) zero_le_one
      hu.continuous.norm hds_cd.continuous.norm
    simpa [A, S, cylIntSq_eq_interval zero_le_one] using hcs
  have hIH : ∫ s in (-1 : ℝ)..1, H s ≤ A + 2 * (Real.sqrt A * Real.sqrt T) := by
    simp only [H]
    rw [intervalIntegral.integral_add
      ((continuous_param_integral (hu.continuous.norm.pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_param_integral (hu.continuous.norm.mul hdt_cd.continuous.norm))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have hAeq : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 2 = A :=
      (cylIntSq_eq_interval zero_le_one u).symm
    rw [hAeq]
    gcongr
    have hcs := cyl_double_mul_le_sqrt (by norm_num : (-1 : ℝ) ≤ 1) zero_le_one
      hu.continuous.norm hdt_cd.continuous.norm
    simpa [A, T, cylIntSq_eq_interval zero_le_one] using hcs
  have hIG_nn : 0 ≤ ∫ t in (0 : ℝ)..1, G t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => hG_nn t
  have hIH_nn : 0 ≤ ∫ s in (-1 : ℝ)..1, H s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => hH_nn s
  have hmul : (∫ t in (0 : ℝ)..1, G t) * (∫ s in (-1 : ℝ)..1, H s) ≤
      (2 * (Real.sqrt A * Real.sqrt S)) * (A + 2 * (Real.sqrt A * Real.sqrt T)) :=
    mul_le_mul hIG hIH hIH_nn (by positivity)
  have halg : (2 * (Real.sqrt A * Real.sqrt S)) * (A + 2 * (Real.sqrt A * Real.sqrt T)) ≤
      4 * A * (A + T + S) := by
    have h1 : 2 * Real.sqrt A * Real.sqrt S ≤ A + S := by
      have := sq_nonneg (Real.sqrt A - Real.sqrt S)
      rw [sub_sq, Real.sq_sqrt hAnn, Real.sq_sqrt hSnn] at this
      linarith only [this]
    have h2 : 2 * Real.sqrt S * Real.sqrt T ≤ S + T := by
      have := sq_nonneg (Real.sqrt S - Real.sqrt T)
      rw [sub_sq, Real.sq_sqrt hSnn, Real.sq_sqrt hTnn] at this
      linarith only [this]
    have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hAnn
    have h3 : (2 * (Real.sqrt A * Real.sqrt S)) * (A + 2 * (Real.sqrt A * Real.sqrt T)) =
        A * (2 * Real.sqrt A * Real.sqrt S) + 2 * A * (2 * Real.sqrt S * Real.sqrt T) := by
      calc _ = 2 * Real.sqrt A * Real.sqrt S * A + 4 * (Real.sqrt A * Real.sqrt A) * Real.sqrt S * Real.sqrt T := by ring
        _ = _ := by rw [hsqA]; ring
    rw [h3]
    nlinarith only [h1, h2, hAnn, hTnn, hSnn]
  exact (hL4_le.trans hmul).trans halg

/-- Universal 2D `H¹ → L⁶` embedding on `S¹ × [-1, 1]` using purely polynomial integrals (`‖u‖²` and `‖u‖⁴`). -/
theorem sobolev_H1_L6 {u : ℝ × ℝ → V} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hper : ∀ t s, u (t + 1, s) = u (t, s))
    (hbdry : ∀ t, u (t, -1) = 0) :
    cylL6Pow6 u ≤ 80 * (cylL2Sq u + cylL2Sq (dt u) + cylL2Sq (ds u)) ^ 3 := by
  have hdt_cd := contDiff_dt hu
  have hds_cd := contDiff_ds hu
  let G : ℝ → ℝ := fun t => 2 * ∫ σ in (-1 : ℝ)..1, ‖u (t, σ)‖ * ‖ds u (t, σ)‖
  let H4 : ℝ → ℝ := fun s => (∫ τ in (0 : ℝ)..1, ‖u (τ, s)‖ ^ 4) +
    4 * ∫ τ in (0 : ℝ)..1, ‖u (τ, s)‖ ^ 3 * ‖dt u (τ, s)‖
  have hG_cont : Continuous G :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t σ => ‖u (t, σ)‖ * ‖ds u (t, σ)‖) (hu.continuous.norm.mul hds_cd.continuous.norm) (-1) 1)
  have hH4_cont : Continuous H4 :=
    (continuous_param_integral (hu.continuous.norm.pow 4)).add
    (continuous_const.mul (continuous_param_integral ((hu.continuous.norm.pow 3).mul hdt_cd.continuous.norm)))
  have hG_nn : ∀ t, 0 ≤ G t := fun t =>
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity)
  have hH4_nn : ∀ s, 0 ≤ H4 s := fun s =>
    add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity)
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity))
  have hpt_H4 : ∀ t s, ‖u (t, s)‖ ^ 4 ≤ H4 s := by
    intro t s
    have hFt2 : ∀ τ, HasDerivAt (fun x => ‖u (x, s)‖ ^ 2) (2 * @inner ℝ _ _ (u (τ, s)) (dt u (τ, s))) τ := by
      intro τ
      have h1 := (hasDerivAt_t hu τ s).inner ℝ (hasDerivAt_t hu τ s)
      have heq : (fun x => @inner ℝ _ _ (u (x, s)) (u (x, s))) = fun x => ‖u (x, s)‖ ^ 2 :=
        funext fun x => real_inner_self_eq_norm_sq _
      rw [heq] at h1
      convert h1 using 1
      rw [real_inner_comm (dt u (τ, s)) (u (τ, s))]; ring
    have hFt4 : ∀ τ, HasDerivAt (fun x => ‖u (x, s)‖ ^ 4)
        (4 * ‖u (τ, s)‖ ^ 2 * @inner ℝ _ _ (u (τ, s)) (dt u (τ, s))) τ := fun τ => by
      have h1 := (hFt2 τ).pow 2
      have heq : (fun x => (‖u (x, s)‖ ^ 2) ^ 2) = fun x => ‖u (x, s)‖ ^ 4 := by ext x; ring
      rw [heq] at h1
      convert h1 using 1
      ring
    have h1 := periodic_val_le_int_add_deriv_int hFt4
      ((continuous_const.mul ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).norm.pow 2)).mul
        ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
          (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const))))
      (fun τ => by rw [hper τ s]) t
    refine h1.trans ?_
    simp only [H4]
    rw [← intervalIntegral.integral_const_mul]
    gcongr
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.mul ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).norm.pow 2)).mul
        ((hu.continuous.comp (continuous_id.prod_mk continuous_const)).inner
          (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const)))).abs.intervalIntegrable 0 1)
      ((continuous_const.mul (((hu.continuous.comp (continuous_id.prod_mk continuous_const)).norm.pow 3).mul
        (hdt_cd.continuous.comp (continuous_id.prod_mk continuous_const)).norm)).intervalIntegrable 0 1)
      fun τ _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg _)]
    have ha := abs_real_inner_le_norm (u (τ, s)) (dt u (τ, s))
    calc 4 * ‖u (τ, s)‖ ^ 2 * |@inner ℝ _ _ (u (τ, s)) (dt u (τ, s))|
        ≤ 4 * ‖u (τ, s)‖ ^ 2 * (‖u (τ, s)‖ * ‖dt u (τ, s)‖) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 4 * (‖u (τ, s)‖ ^ 3 * ‖dt u (τ, s)‖) := by ring
  have hL6_le : cylL6Pow6 u ≤ (∫ t in (0 : ℝ)..1, G t) * (∫ s in (-1 : ℝ)..1, H4 s) := by
    unfold cylL6Pow6
    rw [integral_Icc_eq_interval (by norm_num)]
    have heq : (∫ s in (-1 : ℝ)..1, ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 6) =
        ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 6 :=
      intervalIntegral.integral_congr fun s _ => integral_Icc_eq_interval zero_le_one _
    rw [heq]
    have hprod_eq : (∫ t in (0 : ℝ)..1, G t) * (∫ s in (-1 : ℝ)..1, H4 s) =
        ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, G t * H4 s := by
      have hinner : ∀ s, (∫ t in (0 : ℝ)..1, G t * H4 s) = (∫ t in (0 : ℝ)..1, G t) * H4 s :=
        fun s => intervalIntegral.integral_mul_const (H4 s) G
      simp_rw [hinner]
      exact (intervalIntegral.integral_const_mul _ _).symm
    rw [hprod_eq]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_param_integral (hu.continuous.norm.pow 6)).intervalIntegrable _ _)
      ((continuous_param_integral ((hG_cont.comp continuous_fst).mul (hH4_cont.comp continuous_snd))).intervalIntegrable _ _)
      fun s hs => intervalIntegral.integral_mono_on zero_le_one
        (((hu.continuous.norm.pow 6).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1)
        ((hG_cont.mul continuous_const).intervalIntegrable 0 1) fun t _ => by
          have h6 : ‖u (t, s)‖ ^ 6 = ‖u (t, s)‖ ^ 2 * ‖u (t, s)‖ ^ 4 := by ring
          rw [h6]
          exact mul_le_mul (norm_sq_le_s_int hu hbdry t hs) (hpt_H4 t s) (by positivity) (hG_nn t)
  set A := cylL2Sq u
  set T := cylL2Sq (dt u)
  set S := cylL2Sq (ds u)
  set E := A + T + S
  have hAnn : 0 ≤ A := cylIntSq_nonneg 1 u
  have hTnn : 0 ≤ T := cylIntSq_nonneg 1 (dt u)
  have hSnn : 0 ≤ S := cylIntSq_nonneg 1 (ds u)
  have hEnn : 0 ≤ E := by positivity
  have hIG : ∫ t in (0 : ℝ)..1, G t ≤ E := by
    simp only [G]
    rw [intervalIntegral.integral_const_mul,
      ← cylInt_swap (by norm_num) zero_le_one (hu.continuous.norm.mul hds_cd.continuous.norm)]
    have hcs := cyl_double_mul_le_sqrt (by norm_num : (-1 : ℝ) ≤ 1) zero_le_one
      hu.continuous.norm hds_cd.continuous.norm
    have hcs' : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ * ‖ds u (t, s)‖ ≤
        Real.sqrt A * Real.sqrt S := by simpa [A, S, cylIntSq_eq_interval zero_le_one] using hcs
    have ham : 2 * (Real.sqrt A * Real.sqrt S) ≤ A + S := by
      have := sq_nonneg (Real.sqrt A - Real.sqrt S)
      rw [sub_sq, Real.sq_sqrt hAnn, Real.sq_sqrt hSnn] at this; linarith only [this]
    have h1 := mul_le_mul_of_nonneg_left hcs' (by norm_num : (0 : ℝ) ≤ 2)
    simp only [E]; linarith only [h1, ham, hTnn]
  have hIH4 : ∫ s in (-1 : ℝ)..1, H4 s ≤ cylL4Pow4 u + 4 * Real.sqrt (cylL6Pow6 u) * Real.sqrt T := by
    simp only [H4]
    rw [intervalIntegral.integral_add
      ((continuous_param_integral (hu.continuous.norm.pow 4)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_param_integral ((hu.continuous.norm.pow 3).mul hdt_cd.continuous.norm))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have h4eq : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 4 = cylL4Pow4 u := by
      unfold cylL4Pow4
      rw [integral_Icc_eq_interval (by norm_num)]
      exact intervalIntegral.integral_congr fun s _ => (integral_Icc_eq_interval zero_le_one _).symm
    rw [h4eq]
    have hcs := cyl_double_mul_le_sqrt (by norm_num : (-1 : ℝ) ≤ 1) zero_le_one
      (hu.continuous.norm.pow 3) hdt_cd.continuous.norm
    have h6eq : (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, (‖u (t, s)‖ ^ 3) ^ 2) = cylL6Pow6 u := by
      unfold cylL6Pow6
      rw [integral_Icc_eq_interval (by norm_num)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [integral_Icc_eq_interval zero_le_one]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [h6eq, ← cylIntSq_eq_interval zero_le_one (dt u)] at hcs
    linarith only [hcs]
  have hmul : cylL6Pow6 u ≤ E * (cylL4Pow4 u + 4 * Real.sqrt (cylL6Pow6 u) * Real.sqrt T) :=
    hL6_le.trans (mul_le_mul hIG hIH4 (intervalIntegral.integral_nonneg (by norm_num) fun s _ => hH4_nn s) hEnn)
  have hL4 : cylL4Pow4 u ≤ 4 * E ^ 2 := by
    have h1 := ladyzhenskaya_H1_L4 hu hper hbdry
    have hAE : A ≤ E := by simp only [E]; linarith only [hTnn, hSnn]
    have h1' : cylL4Pow4 u ≤ 4 * A * E := h1
    nlinarith only [h1', hAE, hEnn]
  have hL6_nn : 0 ≤ cylL6Pow6 u := integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hyoung : 4 * E * Real.sqrt (cylL6Pow6 u) * Real.sqrt T ≤ (1 / 2) * cylL6Pow6 u + 8 * E ^ 2 * T := by
    have halg : ∀ a b : ℝ, 4 * a * b ≤ (1 / 2) * a ^ 2 + 8 * b ^ 2 := fun a b => by
      nlinarith only [sq_nonneg (a - 4 * b)]
    have h0 := halg (Real.sqrt (cylL6Pow6 u)) (E * Real.sqrt T)
    rw [Real.sq_sqrt hL6_nn, mul_pow, Real.sq_sqrt hTnn] at h0
    have hrew : 4 * Real.sqrt (cylL6Pow6 u) * (E * Real.sqrt T) =
        4 * E * Real.sqrt (cylL6Pow6 u) * Real.sqrt T := by ring
    have hrew2 : 8 * (E ^ 2 * T) = 8 * E ^ 2 * T := by ring
    rw [hrew, hrew2] at h0
    exact h0
  have hTE : T ≤ E := by simp only [E]; linarith only [hAnn, hSnn]
  have hL6_1 : cylL6Pow6 u ≤ 4 * E ^ 3 + (1 / 2) * cylL6Pow6 u + 8 * E ^ 3 := by
    have hE_L4 : E * cylL4Pow4 u ≤ 4 * E ^ 3 := by nlinarith only [hL4, hEnn]
    have hE_T : 8 * E ^ 2 * T ≤ 8 * E ^ 3 := by nlinarith only [hTE, sq_nonneg E]
    calc cylL6Pow6 u
        ≤ E * (cylL4Pow4 u + 4 * Real.sqrt (cylL6Pow6 u) * Real.sqrt T) := hmul
      _ = E * cylL4Pow4 u + 4 * E * Real.sqrt (cylL6Pow6 u) * Real.sqrt T := by ring
      _ ≤ 4 * E ^ 3 + ((1 / 2) * cylL6Pow6 u + 8 * E ^ 2 * T) := add_le_add hE_L4 hyoung
      _ ≤ 4 * E ^ 3 + ((1 / 2) * cylL6Pow6 u + 8 * E ^ 3) := by gcongr
      _ = 4 * E ^ 3 + (1 / 2) * cylL6Pow6 u + 8 * E ^ 3 := by ring
  have hE3 : 0 ≤ E ^ 3 := pow_nonneg hEnn 3
  have hfin : ∀ x y : ℝ, 0 ≤ y → x ≤ 4 * y + (1 / 2) * x + 8 * y → x ≤ 80 * y := fun x y hy hx => by
    linarith only [hy, hx]
  exact hfin (cylL6Pow6 u) (E ^ 3) hE3 hL6_1

end CylinderIntegrals

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
