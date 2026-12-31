import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PlaneDbar

/-!
# Pointwise operator and formal adjoint identities in a complex local frame

For any local operator `D = ½(∂₀ + J ∂₁) + B` and smooth complex frame `E` whose constant columns
are killed by `D`:
- `localOperator_in_frame`: `D (E u) = E (∂̄ u)`
- `formalAdjoint_in_frame`: `D^* (E^* w) = - E^* (∂̄ w)`
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.NodalIndex
open scoped Topology

private lemma mulVec_sum {ι κ : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (s : Finset κ) (f : κ → ι → ℝ) :
    M.mulVec (∑ k ∈ s, f k) = ∑ k ∈ s, M.mulVec (f k) :=
  map_sum (Matrix.mulVecLin M) f s

/-- Pointwise operator action in a complex frame `E` whose constant columns are killed by `D`:
`D.applySmooth (fun x => E x (u x)) y = E y (dbarVec u y)`. -/
theorem localOperator_in_frame {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (J : PlaneCoord → Matrix ι ι ℝ) (Bmat : PlaneCoord → Matrix ι ι ℝ)
    (E : PlaneCoord → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    {y : PlaneCoord}
    (hJ : ∀ v, E y (Complex.I • v) = (J y).mulVec (E y v))
    (hE_diff : ∀ v, DifferentiableAt ℝ (fun x => E x v) y)
    (hKill : ∀ v : Fin n → ℂ,
      let D : ChartFirstOrder ι :=
        { A := fun x d => (1 / 2 : ℝ) • (if d = 0 then 1 else J x), B := Bmat }
      D.applySmooth (fun x => E x v) y = 0)
    {u : PlaneCoord → (Fin n → ℂ)} (hu : DifferentiableAt ℝ u y) :
    let D : ChartFirstOrder ι :=
      { A := fun x d => (1 / 2 : ℝ) • (if d = 0 then 1 else J x), B := Bmat }
    D.applySmooth (fun x => E x (u x)) y = E y (dbarVec u y) := by
  intro D
  let e1 : Fin n → (Fin n → ℂ) := fun j => Pi.single j (1 : ℂ)
  let eI : Fin n → (Fin n → ℂ) := fun j => Pi.single j Complex.I
  have hdecomp : ∀ x, E x (u x) =
      ∑ j : Fin n, ((u x j).re • E x (e1 j) + (u x j).im • E x (eI j)) := by
    intro x
    have hu_eq : u x = ∑ j : Fin n, ((u x j).re • e1 j + (u x j).im • eI j) := by
      ext k
      simp only [e1, eI, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (Complex.re_add_im (u x k)).symm
    conv_lhs => rw [hu_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul]
  have hderiv : ∀ d : Fin 2,
      fderiv ℝ (fun x => E x (u x)) y (planeDir d) =
        E y (fun j => fderiv ℝ (fun x => u x j) y (planeDir d)) +
          ∑ j : Fin n, ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir d) +
            (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir d)) := by
    intro d
    have hfun : (fun x => E x (u x)) = fun x =>
        ∑ j : Fin n, ((u x j).re • E x (e1 j) + (u x j).im • E x (eI j)) :=
      funext hdecomp
    rw [hfun]
    have hdj : ∀ j : Fin n, DifferentiableAt ℝ (fun x => u x j) y :=
      fun j => differentiableAt_pi.mp hu j
    have hre : ∀ j, DifferentiableAt ℝ (fun x => (u x j).re) y :=
      fun j => Complex.reCLM.differentiableAt.comp y (hdj j)
    have him : ∀ j, DifferentiableAt ℝ (fun x => (u x j).im) y :=
      fun j => Complex.imCLM.differentiableAt.comp y (hdj j)
    have hterm : ∀ j, DifferentiableAt ℝ (fun x =>
        (u x j).re • E x (e1 j) + (u x j).im • E x (eI j)) y :=
      fun j => ((hre j).smul (hE_diff _)).add ((him j).smul (hE_diff _))
    have hsum_fd := (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) => (hterm j).hasFDerivAt).fderiv
    rw [hsum_fd, ContinuousLinearMap.sum_apply]
    have hstep : ∀ j : Fin n,
        fderiv ℝ (fun x => (u x j).re • E x (e1 j) + (u x j).im • E x (eI j)) y (planeDir d) =
          (fderiv ℝ (fun x => (u x j).re) y (planeDir d) • E y (e1 j) +
            fderiv ℝ (fun x => (u x j).im) y (planeDir d) • E y (eI j)) +
          ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir d) +
            (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir d)) := by
      intro j
      rw [fderiv_add ((hre j).smul (hE_diff _)) ((him j).smul (hE_diff _)),
        fderiv_smul (hre j) (hE_diff _), fderiv_smul (him j) (hE_diff _)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply]
      abel
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    have hvec : (fun j => fderiv ℝ (fun x => u x j) y (planeDir d)) =
        ∑ j : Fin n, (fderiv ℝ (fun x => (u x j).re) y (planeDir d) • e1 j +
          fderiv ℝ (fun x => (u x j).im) y (planeDir d) • eI j) := by
      ext j
      have hre_eq : fderiv ℝ (fun x => (u x j).re) y (planeDir d) =
          (fderiv ℝ (fun x => u x j) y (planeDir d)).re := by
        have h := Complex.reCLM.hasFDerivAt.comp y (hdj j).hasFDerivAt
        simpa [Function.comp_def] using congrArg (fun L => L (planeDir d)) h.fderiv
      have him_eq : fderiv ℝ (fun x => (u x j).im) y (planeDir d) =
          (fderiv ℝ (fun x => u x j) y (planeDir d)).im := by
        have h := Complex.imCLM.hasFDerivAt.comp y (hdj j).hasFDerivAt
        simpa [Function.comp_def] using congrArg (fun L => L (planeDir d)) h.fderiv
      simp only [e1, eI, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hre_eq, him_eq]
      exact (Complex.re_add_im _).symm
    rw [hvec, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul]
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, D, Fin.sum_univ_two,
    ↓reduceIte, Fin.one_eq_zero_iff, one_ne_zero]
  rw [hderiv 0, hderiv 1, hdecomp y]
  have hkill_sum :
      ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec
        (∑ j : Fin n, ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir 0) +
          (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir 0))) +
      ((1 / 2 : ℝ) • J y).mulVec
        (∑ j : Fin n, ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir 1) +
          (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir 1))) +
      (Bmat y).mulVec
        (∑ j : Fin n, ((u y j).re • E y (e1 j) + (u y j).im • E y (eI j))) = 0 := by
    have hk := fun v => hKill v
    simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Fin.sum_univ_two,
      ↓reduceIte, Fin.one_eq_zero_iff, one_ne_zero] at hk
    have hsum_eq :
        ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec
          (∑ j : Fin n, ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir 0) +
            (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir 0))) +
        ((1 / 2 : ℝ) • J y).mulVec
          (∑ j : Fin n, ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir 1) +
            (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir 1))) +
        (Bmat y).mulVec
          (∑ j : Fin n, ((u y j).re • E y (e1 j) + (u y j).im • E y (eI j))) =
        ∑ j : Fin n,
          ((u y j).re •
            (((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec (fderiv ℝ (fun x => E x (e1 j)) y (planeDir 0)) +
              ((1 / 2 : ℝ) • J y).mulVec (fderiv ℝ (fun x => E x (e1 j)) y (planeDir 1)) +
              (Bmat y).mulVec (E y (e1 j))) +
           (u y j).im •
            (((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec (fderiv ℝ (fun x => E x (eI j)) y (planeDir 0)) +
              ((1 / 2 : ℝ) • J y).mulVec (fderiv ℝ (fun x => E x (eI j)) y (planeDir 1)) +
              (Bmat y).mulVec (E y (eI j)))) := by
      simp only [mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib,
        smul_add]
      abel
    rw [hsum_eq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hk (e1 j), hk (eI j), smul_zero, smul_zero, add_zero]
  simp only [Matrix.mulVec_add]
  have hrearr :
      ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec (E y fun j => fderiv ℝ (fun x => u x j) y (planeDir 0)) +
      ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec
        (∑ j : Fin n, ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir 0) +
          (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir 0))) +
      (((1 / 2 : ℝ) • J y).mulVec (E y fun j => fderiv ℝ (fun x => u x j) y (planeDir 1)) +
        ((1 / 2 : ℝ) • J y).mulVec
          (∑ j : Fin n, ((u y j).re • fderiv ℝ (fun x => E x (e1 j)) y (planeDir 1) +
            (u y j).im • fderiv ℝ (fun x => E x (eI j)) y (planeDir 1)))) +
      (Bmat y).mulVec
        (∑ j : Fin n, ((u y j).re • E y (e1 j) + (u y j).im • E y (eI j))) =
      ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec (E y fun j => fderiv ℝ (fun x => u x j) y (planeDir 0)) +
      ((1 / 2 : ℝ) • J y).mulVec (E y fun j => fderiv ℝ (fun x => u x j) y (planeDir 1)) := by
    rw [← add_zero (((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).mulVec _ + ((1 / 2 : ℝ) • J y).mulVec _),
      ← hkill_sum]
    abel
  rw [hrearr]
  simp only [Matrix.smul_mulVec_assoc, Matrix.one_mulVec, ← hJ, ← smul_add, ← map_add, ← map_smul]
  congr 1
  ext j
  simp only [dbarVec, dbarScalar, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- Pointwise formal adjoint identity in a complex frame `E` whose constant columns are killed by `D`:
`D.formalAdjoint (fun x => dualFrame (E x) (w x)) y = - dualFrame (E y) (dbarVec w y)`. -/
theorem formalAdjoint_in_frame {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (J : PlaneCoord → Matrix ι ι ℝ) (Bmat : PlaneCoord → Matrix ι ι ℝ)
    (E : PlaneCoord → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    {y : PlaneCoord}
    (hJ : ∀ x, ∀ v, E x (Complex.I • v) = (J x).mulVec (E x v))
    (hE_diff : ∀ v, DifferentiableAt ℝ (fun x => E x v) y)
    (hJ_diff : ∀ i j, DifferentiableAt ℝ (fun x => J x i j) y)
    {w : PlaneCoord → (Fin n → ℂ)}
    (hDual_diff : ∀ i, DifferentiableAt ℝ (fun x => dualFrame (E x) (w x) i) y)
    (hw : DifferentiableAt ℝ w y)
    (hKill : ∀ v : Fin n → ℂ,
      let D : ChartFirstOrder ι :=
        { A := fun x d => (1 / 2 : ℝ) • (if d = 0 then 1 else J x), B := Bmat }
      D.applySmooth (fun x => E x v) y = 0) :
    let D : ChartFirstOrder ι :=
      { A := fun x d => (1 / 2 : ℝ) • (if d = 0 then 1 else J x), B := Bmat }
    D.formalAdjoint (fun x => dualFrame (E x) (w x)) y = - dualFrame (E y) (dbarVec w y) := by
  intro D
  have hpair : ∀ v : Fin n → ℂ,
      ∑ a : ι, E y v a * D.formalAdjoint (fun x => dualFrame (E x) (w x)) y a =
        ∑ a : ι, E y v a * (- dualFrame (E y) (dbarVec w y) a) := by
    intro v
    set ψ : PlaneCoord → ι → ℝ := fun x => dualFrame (E x) (w x)
    have hAdiff : ∀ (d : Fin 2) (a : ι),
        DifferentiableAt ℝ (fun x => ∑ b : ι, D.A x d b a * ψ x b) y := by
      intro d a
      refine DifferentiableAt.sum fun b _ => DifferentiableAt.mul ?_ (hDual_diff b)
      fin_cases d
      · simp only [D, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
        exact differentiableAt_const (c := (1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) b a)
      · simp only [D, Fin.one_eq_zero_iff, one_ne_zero, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
        exact (hJ_diff b a).const_mul (1 / 2 : ℝ)
    have hEv_diff : ∀ a : ι, DifferentiableAt ℝ (fun x => E x v a) y :=
      fun a => differentiableAt_pi.mp (hE_diff v) a
    have hdiv : ∀ d : Fin 2,
        fderiv ℝ (fun x => ∑ a : ι, E x v a * (∑ b : ι, D.A x d b a * ψ x b)) y (planeDir d) =
          (∑ a : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (∑ b : ι, D.A y d b a * ψ y b)) +
          (∑ a : ι, E y v a * fderiv ℝ (fun x => ∑ b : ι, D.A x d b a * ψ x b) y (planeDir d)) := by
      intro d
      have hsum_fd := (HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) =>
        ((hEv_diff a).mul (hAdiff d a)).hasFDerivAt).fderiv
      rw [hsum_fd, ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fderiv_mul (hEv_diff a) (hAdiff d a)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hLHS0 : (fun x => ∑ a : ι, E x v a * (∑ b : ι, D.A x 0 b a * ψ x b)) =
        fun x => (1 / 2 : ℝ) * (∑ j : Fin n, v j * w x j).re := by
      funext x
      have h1 : (∑ a : ι, E x v a * (∑ b : ι, D.A x 0 b a * ψ x b)) =
          (1 / 2 : ℝ) * (∑ a : ι, E x v a * ψ x a) := by
        simp only [D, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, sum_mul_dualFrame]
    have hLHS1 : (fun x => ∑ a : ι, E x v a * (∑ b : ι, D.A x 1 b a * ψ x b)) =
        fun x => (1 / 2 : ℝ) * (∑ j : Fin n, (Complex.I * v j) * w x j).re := by
      funext x
      have h1 : (∑ a : ι, E x v a * (∑ b : ι, D.A x 1 b a * ψ x b)) =
          (1 / 2 : ℝ) * (∑ b : ι, ((J x).mulVec (E x v) b) * ψ x b) := by
        simp only [D, Fin.one_eq_zero_iff, one_ne_zero, ↓reduceIte, Matrix.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rw [h1, ← hJ x v, sum_mul_dualFrame]
      rfl
    have hdw : ∀ j : Fin n, DifferentiableAt ℝ (fun x => w x j) y :=
      fun j => differentiableAt_pi.mp hw j
    have hfd : ∀ (c : Fin n → ℂ) (d : Fin 2),
        fderiv ℝ (fun x => (1 / 2 : ℝ) * (∑ j : Fin n, c j * w x j).re) y (planeDir d) =
          (1 / 2 : ℝ) * (∑ j : Fin n, c j * fderiv ℝ (fun x => w x j) y (planeDir d)).re := by
      intro c d
      have hsum_f : (fun x => (1 / 2 : ℝ) * (∑ j : Fin n, c j * w x j).re) =
          fun x => ∑ j : Fin n, (1 / 2 : ℝ) * (c j * w x j).re := by
        funext x; simp only [Complex.re_sum, Finset.mul_sum]
      have hterm_d : ∀ j : Fin n, DifferentiableAt ℝ (fun x => (1 / 2 : ℝ) * (c j * w x j).re) y :=
        fun j => (differentiableAt_const (1 / 2 : ℝ)).mul
          (Complex.reCLM.differentiableAt.comp y ((differentiableAt_const (c j)).mul (hdw j)))
      have hsum_fd := (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) => (hterm_d j).hasFDerivAt).fderiv
      rw [hsum_f, hsum_fd]
      simp only [ContinuousLinearMap.sum_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : HasFDerivAt (fun x => (1 / 2 : ℝ) * (c j * w x j).re)
          ((1 / 2 : ℝ) • (Complex.reCLM.comp ((c j) • fderiv ℝ (fun x => w x j) y))) y := by
        simpa using (Complex.reCLM.hasFDerivAt.comp y
          ((hdw j).hasFDerivAt.const_mul (c j))).const_mul (1 / 2 : ℝ)
      simpa [Function.comp_def] using congrArg (fun L => L (planeDir d)) hc.fderiv
    have hsum_div :
        (∑ d : Fin 2, fderiv ℝ (fun x => ∑ a : ι, E x v a * (∑ b : ι, D.A x d b a * ψ x b)) y (planeDir d)) =
          (∑ j : Fin n, v j * dbarVec w y j).re := by
      rw [Fin.sum_univ_two, hLHS0, hLHS1, hfd v 0, hfd (fun j => Complex.I * v j) 1]
      simp only [dbarVec, dbarScalar, Complex.re_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : v j * ((1 / 2 : ℂ) * (fderiv ℝ (fun x => w x j) y (planeDir 0) +
          Complex.I * fderiv ℝ (fun x => w x j) y (planeDir 1))) =
        ((1 / 2 : ℝ) : ℂ) * (v j * fderiv ℝ (fun x => w x j) y (planeDir 0)) +
        ((1 / 2 : ℝ) : ℂ) * ((Complex.I * v j) * fderiv ℝ (fun x => w x j) y (planeDir 1)) := by
        push_cast; ring
      rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hkill_pair : ∑ b : ι, D.applySmooth (fun x => E x v) y b * ψ y b = 0 := by
      rw [hKill v]; simp
    have hproj : ∀ (d : Fin 2) (a : ι),
        fderiv ℝ (fun x => E x v a) y (planeDir d) = (fderiv ℝ (fun x => E x v) y (planeDir d)) a := by
      intro d a
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).hasFDerivAt.comp y (hE_diff v).hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L => L (planeDir d)) h.fderiv
    have hkill_exp :
        (∑ d : Fin 2, ∑ a : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (∑ b : ι, D.A y d b a * ψ y b)) +
        (∑ a : ι, E y v a * (∑ b : ι, D.B y b a * ψ y b)) = 0 := by
      rw [← hkill_pair]
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply,
        Finset.sum_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      · calc ∑ d : Fin 2, ∑ a : ι, ∑ b : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (D.A y d b a * ψ y b)
            = ∑ d : Fin 2, ∑ b : ι, ∑ a : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (D.A y d b a * ψ y b) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b : ι, ∑ d : Fin 2, ∑ a : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (D.A y d b a * ψ y b) :=
              Finset.sum_comm
          _ = ∑ b : ι, ∑ d : Fin 2, ∑ a : ι, D.A y d b a * (fderiv ℝ (fun x => E x v) y (planeDir d)) a * ψ y b := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
                Finset.sum_congr rfl fun a _ => by rw [hproj d a]; ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hdiv_sum :
        (∑ j : Fin n, v j * dbarVec w y j).re =
        (∑ d : Fin 2, ∑ a : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (∑ b : ι, D.A y d b a * ψ y b)) +
        (∑ a : ι, E y v a * (∑ d : Fin 2, fderiv ℝ (fun x => ∑ b : ι, D.A x d b a * ψ x b) y (planeDir d))) := by
      rw [← hsum_div]
      calc ∑ d : Fin 2, fderiv ℝ (fun x => ∑ a : ι, E x v a * (∑ b : ι, D.A x d b a * ψ x b)) y (planeDir d)
          = ∑ d : Fin 2, ((∑ a : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (∑ b : ι, D.A y d b a * ψ y b)) +
              (∑ a : ι, E y v a * fderiv ℝ (fun x => ∑ b : ι, D.A x d b a * ψ x b) y (planeDir d))) :=
            Finset.sum_congr rfl fun d _ => hdiv d
        _ = (∑ d : Fin 2, ∑ a : ι, fderiv ℝ (fun x => E x v a) y (planeDir d) * (∑ b : ι, D.A y d b a * ψ y b)) +
            (∑ d : Fin 2, ∑ a : ι, E y v a * fderiv ℝ (fun x => ∑ b : ι, D.A x d b a * ψ x b) y (planeDir d)) :=
            Finset.sum_add_distrib
        _ = _ := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hform :
        ∑ a : ι, E y v a * D.formalAdjoint ψ y a =
          (∑ a : ι, E y v a * (∑ b : ι, D.B y b a * ψ y b)) -
          (∑ a : ι, E y v a * (∑ d : Fin 2, fderiv ℝ (fun x => ∑ b : ι, D.A x d b a * ψ x b) y (planeDir d))) := by
      simp only [ChartFirstOrder.formalAdjoint, mul_sub, Finset.sum_sub_distrib]
    have hrhs : ∑ a : ι, E y v a * (- dualFrame (E y) (dbarVec w y) a) =
        -(∑ j : Fin n, v j * dbarVec w y j).re := by
      simp only [mul_neg, Finset.sum_neg_distrib, sum_mul_dualFrame]
    rw [hform, hrhs]
    linarith
  ext a
  have h1 := hpair ((E y).symm (Pi.single a 1))
  simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact h1

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
