import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.Uniqueness
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.ODEUniqueness

/-!
# Global two-sided periodicized Hamiltonian flow

Pardon §§10.1 & 10.8 (Corollary 10.7.3): from `FlowStatement M` (existence of one-period flows
for all smooth time-periodic Hamiltonians on `M`) together with interval ODE uniqueness
(`floerSolution_eq_on_Icc`), we construct:
1. The time-one diffeomorphism `e : Equiv.Perm X` with smooth inverse `e.symm` via the
   time-reversed Hamiltonian `H_rev(x, t) = -H(x, -t)`.
2. Local representation of `periodicEvolution F e` near every integer time via the half-shifted
   Hamiltonian `H_half(x, t) = H(x, t + 1/2)`.
3. Smoothness of `periodicEvolution F e` on `ℝ × X` and satisfaction of `IsFloerSolutionAt` for
   all `t ∈ ℝ`, establishing `HF08PeriodicConstructionStatement M` and hence
   `HF08GlobalFlowStatement M`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-! ### `AddCircle 1` time-shift helpers -/

theorem floerTime_int (k : ℤ) : ((k : ℝ) : AN.FloerTime) = 0 := by
  induction k using Int.induction_on with
  | hz => simp
  | hp n ih =>
    rw [Int.cast_add, Int.cast_one, AddCircle.coe_add (1 : ℝ), ih,
      AddCircle.coe_period (1 : ℝ), zero_add]
  | hn n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, AddCircle.coe_add (1 : ℝ), ih,
      AddCircle.coe_neg (1 : ℝ), AddCircle.coe_period (1 : ℝ), neg_zero, zero_add]

theorem floerTime_add_int (t : ℝ) (k : ℤ) :
    ((t + (k : ℝ) : ℝ) : AN.FloerTime) = (t : AN.FloerTime) := by
  rw [AddCircle.coe_add (1 : ℝ) t (k : ℝ), floerTime_int k, add_zero]

theorem floerTime_sub_int (t : ℝ) (k : ℤ) :
    ((t - (k : ℝ) : ℝ) : AN.FloerTime) = (t : AN.FloerTime) := by
  have h := floerTime_add_int t (-k)
  push_cast at h
  rw [sub_eq_add_neg]
  exact h

theorem floerTime_one_sub (s : ℝ) :
    ((1 - s : ℝ) : AN.FloerTime) = -((s : ℝ) : AN.FloerTime) := by
  rw [show (1 - s : ℝ) = (1 : ℝ) + (-s) by ring,
    AddCircle.coe_add, AddCircle.coe_period, zero_add, AddCircle.coe_neg]

theorem floerTime_half_eq_neg_half :
    ((-(1 / 2 : ℝ) : ℝ) : AN.FloerTime) = ((1 / 2 : ℝ) : AN.FloerTime) := by
  have h := floerTime_add_int (-(1 / 2 : ℝ)) 1
  push_cast at h
  norm_num at h
  exact h.symm

/-! ### Negated, time-reversed, and time-shifted Hamiltonians -/

omit [FiniteDimensional ℝ E] in
theorem hamiltonianField_neg (M : GW.ClosedSymplectic E X) (f : X → ℝ) (x : X)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :
    AN.hamiltonianField M.symp (fun y => -f y) x = -AN.hamiltonianField M.symp f x := by
  have hneg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => -r) (f x) :=
    (differentiable_neg (f x)).mdifferentiableAt
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => -f y) x =
      -mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((fun r : ℝ => -r) ∘ f) x = _
    rw [mfderiv_comp x hneg hf]
    ext v
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => -r) (f x) =
        -ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv, fderiv_neg, fderiv_id']
    rw [ContinuousLinearMap.comp_apply, h1]
    rfl
  have hzero : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      M.symp.omega x
        (AN.hamiltonianField M.symp (fun y => -f y) x - (-AN.hamiltonianField M.symp f x)) w = 0 := by
    intro w
    rw [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
      AN.hamiltonianField_spec, AN.hamiltonianField_spec, hmf]
    exact sub_self _
  exact sub_eq_zero.mp (M.symp.nondegenerate x _ hzero)

/-- Time-reversed Hamiltonian `H_rev(x, t) = -H(x, -t)`. -/
def reverseHamiltonian {M : GW.ClosedSymplectic E X} (H : Hamiltonian M) : Hamiltonian M where
  value x t := -H.value x (-t)
  smooth := by
    letI := M.symp.manifold
    have harg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : X × ℝ => (p.1, -p.2)) :=
      contMDiff_fst.prod_mk (contDiff_neg.contMDiff.comp contMDiff_snd)
    have hcomp := (contDiff_neg.contMDiff).comp (H.smooth.comp harg)
    have heq : (fun p : X × ℝ => -H.value p.1 (-(p.2 : AN.FloerTime))) =
        (fun r : ℝ => -r) ∘ (fun p : X × ℝ => H.value p.1 (p.2 : AN.FloerTime)) ∘
          (fun p : X × ℝ => (p.1, -p.2)) :=
      funext fun p => by simp only [Function.comp_apply, AddCircle.coe_neg]
    rw [heq]
    exact hcomp

/-- Time-shifted Hamiltonian `H_a(x, t) = H(x, t + a)`. -/
def shiftHamiltonian {M : GW.ClosedSymplectic E X} (H : Hamiltonian M) (a : ℝ) :
    Hamiltonian M where
  value x t := H.value x (t + (a : AN.FloerTime))
  smooth := by
    letI := M.symp.manifold
    have harg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : X × ℝ => (p.1, p.2 + a)) :=
      contMDiff_fst.prod_mk ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)
    have hcomp := H.smooth.comp harg
    have heq : (fun p : X × ℝ => H.value p.1 ((p.2 : AN.FloerTime) + (a : AN.FloerTime))) =
        (fun p : X × ℝ => H.value p.1 (p.2 : AN.FloerTime)) ∘
          (fun p : X × ℝ => (p.1, p.2 + a)) :=
      funext fun p => by simp only [Function.comp_apply, AddCircle.coe_add]
    rw [heq]
    exact hcomp

theorem isFloerSolutionAt_reverse {M : GW.ClosedSymplectic E X} (H : Hamiltonian M)
    (u : ℝ → X) (s : ℝ)
    (hu : AN.IsFloerSolutionAt M.symp H.value u (1 - s)) :
    AN.IsFloerSolutionAt M.symp (reverseHamiltonian H).value (fun r => u (1 - r)) s := by
  letI := M.symp.manifold
  have hg : HasDerivAt (fun r : ℝ => 1 - r) (-1 : ℝ) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  have hgm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => 1 - r) s :=
    hg.differentiableAt.mdifferentiableAt
  refine ⟨hu.1.comp s hgm, ?_⟩
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (u ∘ fun r : ℝ => 1 - r) s (1 : ℝ) = _
  rw [mfderiv_comp s hu.1 hgm]
  have hdg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => 1 - r) s (1 : ℝ) = (-1 : ℝ) := by
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    exact one_smul ℝ (-1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u (1 - s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => 1 - r) s (1 : ℝ)) = _
  rw [hdg, map_neg, hu.2]
  have hslice : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (fun x : X => H.value x (-(s : AN.FloerTime))) (u (1 - s)) := by
    have h := (contMDiff_hamiltonian_slice M H (-s) (u (1 - s))).mdifferentiableAt
      (by exact_mod_cast le_top)
    simpa [AddCircle.coe_neg] using h
  have hfn : (fun x : X => (reverseHamiltonian H).value x (s : AN.FloerTime)) =
      fun x : X => -H.value x (-(s : AN.FloerTime)) := rfl
  rw [hfn, hamiltonianField_neg M _ _ hslice, floerTime_one_sub]

omit [FiniteDimensional ℝ E] in
theorem isFloerSolutionAt_shift {M : GW.ClosedSymplectic E X} (H : Hamiltonian M)
    (a : ℝ) (u : ℝ → X) (s : ℝ)
    (hu : AN.IsFloerSolutionAt M.symp H.value u (s + a)) :
    AN.IsFloerSolutionAt M.symp (shiftHamiltonian H a).value (fun r => u (r + a)) s := by
  letI := M.symp.manifold
  have hg : HasDerivAt (fun r : ℝ => r + a) (1 : ℝ) s := by
    simpa using (hasDerivAt_id s).add_const a
  have hgm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + a) s :=
    hg.differentiableAt.mdifferentiableAt
  refine ⟨hu.1.comp s hgm, ?_⟩
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (u ∘ fun r : ℝ => r + a) s (1 : ℝ) = _
  rw [mfderiv_comp s hu.1 hgm]
  have hdg : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + a) s (1 : ℝ) = (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    exact one_smul ℝ (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u (s + a)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + a) s (1 : ℝ)) = _
  rw [hdg, hu.2]
  change AN.hamiltonianField M.symp (fun x => H.value x ((s + a : ℝ) : AN.FloerTime)) (u (s + a)) =
    AN.hamiltonianField M.symp
      (fun x => H.value x ((s : AN.FloerTime) + (a : AN.FloerTime))) (u (s + a))
  rw [AddCircle.coe_add]

/-! ### Time-one diffeomorphism and smooth integer powers -/

theorem exists_timeOneEquiv {M : GW.ClosedSymplectic E X} (hflow : FlowStatement M)
    (H : Hamiltonian M) (F : Flow H) :
    ∃ e : Equiv.Perm X, (∀ x, e x = timeOne F x) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e.symm : X → X) := by
  obtain ⟨G⟩ := (hflow (reverseHamiltonian H)).1
  have hleft : ∀ x : X, G.evolution 1 (F.evolution 1 x) = x := by
    intro x
    have hu : ∀ s ∈ Icc (0 : ℝ) 1,
        AN.IsFloerSolutionAt M.symp (reverseHamiltonian H).value
          (fun r => F.evolution (1 - r) x) s := by
      intro s hs
      exact isFloerSolutionAt_reverse H (fun r => F.evolution r x) s
        (F.solves x (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hv : ∀ s ∈ Icc (0 : ℝ) 1,
        AN.IsFloerSolutionAt M.symp (reverseHamiltonian H).value
          (fun r => G.evolution r (F.evolution 1 x)) s :=
      fun s hs => G.solves (F.evolution 1 x) s hs
    have h0 : F.evolution (1 - 0) x = G.evolution 0 (F.evolution 1 x) := by
      rw [sub_zero, G.initial]
    have heq := floerSolution_eq_on_Icc M (reverseHamiltonian H) zero_le_one hu hv h0 1
      (right_mem_Icc.mpr zero_le_one)
    rw [sub_self, F.initial] at heq
    exact heq.symm
  have hright : ∀ y : X, F.evolution 1 (G.evolution 1 y) = y := by
    intro y
    have hrev_rev : (reverseHamiltonian (reverseHamiltonian H)).value = H.value := by
      funext x t
      change -(-H.value x (- -t)) = H.value x t
      rw [neg_neg, neg_neg]
    have hu : ∀ s ∈ Icc (0 : ℝ) 1,
        AN.IsFloerSolutionAt M.symp H.value (fun r => G.evolution (1 - r) y) s := by
      intro s hs
      have h := isFloerSolutionAt_reverse (reverseHamiltonian H)
        (fun r => G.evolution r y) s
        (G.solves y (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      rwa [hrev_rev] at h
    have hv : ∀ s ∈ Icc (0 : ℝ) 1,
        AN.IsFloerSolutionAt M.symp H.value (fun r => F.evolution r (G.evolution 1 y)) s :=
      fun s hs => F.solves (G.evolution 1 y) s hs
    have h0 : G.evolution (1 - 0) y = F.evolution 0 (G.evolution 1 y) := by
      rw [sub_zero, F.initial]
    have heq := floerSolution_eq_on_Icc M H zero_le_one hu hv h0 1
      (right_mem_Icc.mpr zero_le_one)
    rw [sub_self, G.initial] at heq
    exact heq.symm
  refine ⟨⟨F.evolution 1, G.evolution 1, hleft, hright⟩, fun _ => rfl, G.slice 1 (by simp)⟩

omit [FiniteDimensional ℝ E] in
theorem contMDiff_zpow_perm (e : Equiv.Perm X)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e : X → X))
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e.symm : X → X))
    (k : ℤ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : X => (e ^ k) x) := by
  induction k using Int.induction_on with
  | hz =>
    simpa using (contMDiff_id : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (id : X → X))
  | hp n ih =>
    have heq : (fun x : X => (e ^ ((n : ℤ) + 1)) x) = (fun x => (e ^ (n : ℤ)) (e x)) := by
      funext x
      rw [zpow_add_one]
      rfl
    rw [heq]
    exact ih.comp hf
  | hn n ih =>
    have heq : (fun x : X => (e ^ (-(n : ℤ) - 1)) x) = (fun x => (e ^ (-(n : ℤ))) (e.symm x)) := by
      funext x
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      rfl
    rw [heq]
    exact ih.comp hb

/-! ### Half-shifted representation across integer times -/

theorem periodicEvolution_eq_halfShift {M : GW.ClosedSymplectic E X}
    {H : Hamiltonian M} (F : Flow H) (e : Equiv.Perm X) (he : ∀ x, e x = timeOne F x)
    (Fhalf : Flow (shiftHamiltonian H (1 / 2))) (t : ℝ)
    (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) (x : X) :
    periodicEvolution F e t x = Fhalf.evolution (t - 1 / 2) (F.evolution (1 / 2) x) := by
  -- Step 1: agreement on [0, 1/2] of shifted time s = t - 1/2
  have h1 : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      F.evolution (s + 1 / 2) x = Fhalf.evolution s (F.evolution (1 / 2) x) := by
    have hu : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        AN.IsFloerSolutionAt M.symp (shiftHamiltonian H (1 / 2)).value
          (fun r => F.evolution (r + 1 / 2) x) s := fun s hs =>
      isFloerSolutionAt_shift H (1 / 2) (fun r => F.evolution r x) s
        (F.solves x (s + 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hv : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        AN.IsFloerSolutionAt M.symp (shiftHamiltonian H (1 / 2)).value
          (fun r => Fhalf.evolution r (F.evolution (1 / 2) x)) s := fun s hs =>
      Fhalf.solves (F.evolution (1 / 2) x) s ⟨hs.1, by linarith [hs.2]⟩
    have h0 : F.evolution (0 + 1 / 2) x = Fhalf.evolution 0 (F.evolution (1 / 2) x) := by
      rw [zero_add, Fhalf.initial]
    exact floerSolution_eq_on_Icc M (shiftHamiltonian H (1 / 2)) (by norm_num) hu hv h0
  -- Step 2: value at s = 1/2
  have hmid : Fhalf.evolution (1 / 2) (F.evolution (1 / 2) x) = e x := by
    have hm := h1 (1 / 2) ⟨by norm_num, le_rfl⟩
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hm
    rw [← hm, he]
    rfl
  -- Step 3: agreement on [1/2, 1] of shifted time s = t - 1/2
  have h2 : ∀ s ∈ Icc (1 / 2 : ℝ) 1,
      F.evolution (s - 1 / 2) (e x) = Fhalf.evolution s (F.evolution (1 / 2) x) := by
    have hshift_eq : (shiftHamiltonian H (-(1 / 2 : ℝ))).value =
        (shiftHamiltonian H (1 / 2)).value := by
      funext y τ
      change H.value y (τ + ((-(1 / 2 : ℝ) : ℝ) : AN.FloerTime)) =
        H.value y (τ + ((1 / 2 : ℝ) : AN.FloerTime))
      rw [floerTime_half_eq_neg_half]
    have hu : ∀ s ∈ Icc (1 / 2 : ℝ) 1,
        AN.IsFloerSolutionAt M.symp (shiftHamiltonian H (1 / 2)).value
          (fun r => F.evolution (r - 1 / 2) (e x)) s := by
      intro s hs
      have h := isFloerSolutionAt_shift H (-(1 / 2 : ℝ)) (fun r => F.evolution r (e x)) s
        (F.solves (e x) (s + -(1 / 2)) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [hshift_eq] at h
      simpa [sub_eq_add_neg] using h
    have hv : ∀ s ∈ Icc (1 / 2 : ℝ) 1,
        AN.IsFloerSolutionAt M.symp (shiftHamiltonian H (1 / 2)).value
          (fun r => Fhalf.evolution r (F.evolution (1 / 2) x)) s := fun s hs =>
      Fhalf.solves (F.evolution (1 / 2) x) s ⟨by linarith [hs.1], hs.2⟩
    have h0 : F.evolution (1 / 2 - 1 / 2) (e x) =
        Fhalf.evolution (1 / 2) (F.evolution (1 / 2) x) := by
      rw [sub_self, F.initial, hmid]
    exact floerSolution_eq_on_Icc M (shiftHamiltonian H (1 / 2)) (by norm_num) hu hv h0
  -- Combine for t ∈ [1/2, 3/2]
  by_cases hlt : t < 1
  · have hfl : ⌊t⌋ = (0 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith [ht.1], by simpa using hlt⟩
    unfold periodicEvolution
    rw [hfl, Int.cast_zero, sub_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
    have hs := h1 (t - 1 / 2) ⟨by linarith [ht.1], by linarith⟩
    simpa [sub_add_cancel] using hs
  · push_neg at hlt
    have hfl : ⌊t⌋ = (1 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by simpa using hlt, by norm_num; linarith [ht.2]⟩
    unfold periodicEvolution
    rw [hfl, Int.cast_one, zpow_one]
    have hs := h2 (t - 1 / 2) ⟨by linarith, by linarith [ht.2]⟩
    have hsub : t - 1 / 2 - 1 / 2 = t - 1 := by ring
    rwa [hsub] at hs

/-! ### Smoothness and global ODE satisfaction of `periodicEvolution F e` -/

theorem periodicConstruction_of_flowStatement {M : GW.ClosedSymplectic E X}
    (hflow : FlowStatement M) : HF08PeriodicConstructionStatement M := by
  letI := M.symp.manifold
  intro H F
  obtain ⟨e, he, hinv_smooth⟩ := exists_timeOneEquiv hflow H F
  have he_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e : X → X) := by
    have h : (e : X → X) = F.evolution 1 := funext he
    rw [h]
    exact F.slice 1 (by simp)
  have hpow_smooth : ∀ k : ℤ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : X => (e ^ k) x) :=
    contMDiff_zpow_perm e he_smooth hinv_smooth
  obtain ⟨Fhalf⟩ := (hflow (shiftHamiltonian H (1 / 2))).1
  have hrec : ∀ (k : ℤ) (s : ℝ) (x : X),
      periodicEvolution F e (s + k) x = periodicEvolution F e s ((e ^ k) x) :=
    recurrence_integer F e he (periodicEvolution F e) (periodicEvolution_succ F e he)
  -- Local formula on (k, k + 1)
  have hopen1 : ∀ (k : ℤ) (t : ℝ) (x : X), t ∈ Ioo (k : ℝ) ((k : ℝ) + 1) →
      periodicEvolution F e t x = F.evolution (t - k) ((e ^ k) x) := by
    intro k t x ht
    have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
    unfold periodicEvolution
    rw [hfl]
  -- Local formula on (k + 1/2, k + 3/2)
  have hopen2 : ∀ (k : ℤ) (t : ℝ) (x : X),
      t ∈ Ioo ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2) →
      periodicEvolution F e t x =
        Fhalf.evolution (t - k - 1 / 2) (F.evolution (1 / 2) ((e ^ k) x)) := by
    intro k t x ht
    have h1 := hrec k (t - k) x
    rw [sub_add_cancel] at h1
    rw [h1]
    exact periodicEvolution_eq_halfShift F e he Fhalf (t - k)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ((e ^ k) x)
  -- Open cover of ℝ: every t lies in (k, k + 1) or (k + 1/2, k + 3/2) for some k : ℤ
  have hcover : ∀ t : ℝ, (∃ k : ℤ, t ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) ∨
      (∃ k : ℤ, t ∈ Ioo ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2)) := by
    intro t
    have hfl_le : ((⌊t⌋ : ℤ) : ℝ) ≤ t := Int.floor_le t
    have hfl_lt : t < ((⌊t⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one t
    rcases lt_or_eq_of_le hfl_le with hlt | heq
    · exact Or.inl ⟨⌊t⌋, hlt, hfl_lt⟩
    · refine Or.inr ⟨⌊t⌋ - 1, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
  refine ⟨e, he, hinv_smooth, ?_, ?_⟩
  · -- Smoothness of periodicEvolution F e on ℝ × X
    intro p
    rcases hcover p.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hU : IsOpen (Ioo (k : ℝ) ((k : ℝ) + 1) ×ˢ (univ : Set X)) :=
        isOpen_Ioo.prod isOpen_univ
      have hev : (fun q : ℝ × X => periodicEvolution F e q.1 q.2) =ᶠ[𝓝 p]
          fun q : ℝ × X => F.evolution (q.1 - k) ((e ^ k) q.2) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds ⟨hk, mem_univ p.2⟩)
          fun q hq => hopen1 k q.1 q.2 hq.1
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hsub : Icc (0 : ℝ) 1 ×ˢ (univ : Set X) ∈ 𝓝 (p.1 - k, (e ^ k) p.2) :=
        Filter.mem_of_superset
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds
            ⟨⟨by dsimp only; linarith [hk.1], by dsimp only; linarith [hk.2]⟩, mem_univ _⟩)
          (prod_mono Ioo_subset_Icc_self subset_rfl)
      have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (fun q : ℝ × X => F.evolution q.1 q.2) (p.1 - k, (e ^ k) p.2) :=
        F.smooth.contMDiffAt hsub
      have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun q : ℝ × X => (q.1 - (k : ℝ), (e ^ k) q.2)) p :=
        ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).contMDiffAt.prod_mk
          ((hpow_smooth k).comp contMDiff_snd).contMDiffAt
      exact hF.comp p harg
    · have hU : IsOpen (Ioo ((k : ℝ) + 1 / 2) ((k : ℝ) + 3 / 2) ×ˢ (univ : Set X)) :=
        isOpen_Ioo.prod isOpen_univ
      have hev : (fun q : ℝ × X => periodicEvolution F e q.1 q.2) =ᶠ[𝓝 p]
          fun q : ℝ × X =>
            Fhalf.evolution (q.1 - k - 1 / 2) (F.evolution (1 / 2) ((e ^ k) q.2)) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds ⟨hk, mem_univ p.2⟩)
          fun q hq => hopen2 k q.1 q.2 hq.1
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hsub : Icc (0 : ℝ) 1 ×ˢ (univ : Set X) ∈
          𝓝 (p.1 - k - 1 / 2, F.evolution (1 / 2) ((e ^ k) p.2)) :=
        Filter.mem_of_superset
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds
            ⟨⟨by dsimp only; linarith [hk.1], by dsimp only; linarith [hk.2]⟩, mem_univ _⟩)
          (prod_mono Ioo_subset_Icc_self subset_rfl)
      have hFh : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (fun q : ℝ × X => Fhalf.evolution q.1 q.2)
          (p.1 - k - 1 / 2, F.evolution (1 / 2) ((e ^ k) p.2)) :=
        Fhalf.smooth.contMDiffAt hsub
      have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F.evolution (1 / 2)) :=
        F.slice (1 / 2) ⟨by norm_num, by norm_num⟩
      have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun q : ℝ × X => (q.1 - (k : ℝ) - 1 / 2, F.evolution (1 / 2) ((e ^ k) q.2))) p :=
        (((contDiff_id.sub contDiff_const).sub contDiff_const).contMDiff.comp
          contMDiff_fst).contMDiffAt.prod_mk
          ((hslice.comp (hpow_smooth k)).comp contMDiff_snd).contMDiffAt
      exact hFh.comp p harg
  · -- Global ODE satisfaction of periodicEvolution F e
    intro x t
    rcases hcover t with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hev : (fun s : ℝ => periodicEvolution F e s x) =ᶠ[𝓝 t]
          fun s : ℝ => F.evolution (s + -(k : ℝ)) ((e ^ k) x) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) fun s hs => by
          simpa [sub_eq_add_neg] using hopen1 k s x hs
      have hsol := isFloerSolutionAt_shift H (-(k : ℝ))
        (fun r => F.evolution r ((e ^ k) x)) t
        (F.solves ((e ^ k) x) (t + -(k : ℝ)) ⟨by linarith [hk.1], by linarith [hk.2]⟩)
      have hval : (fun y : X => (shiftHamiltonian H (-(k : ℝ))).value y (t : AN.FloerTime)) =
          fun y : X => H.value y (t : AN.FloerTime) := by
        funext y
        change H.value y ((t : AN.FloerTime) + ((-(k : ℝ) : ℝ) : AN.FloerTime)) =
          H.value y (t : AN.FloerTime)
        rw [← AddCircle.coe_add, ← sub_eq_add_neg, floerTime_sub_int]
      refine ⟨hsol.1.congr_of_eventuallyEq hev, ?_⟩
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => periodicEvolution F e s x) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => F.evolution (s + -(k : ℝ)) ((e ^ k) x)) t (1 : ℝ) :=
        congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) hev.mfderiv_eq
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun s : ℝ => F.evolution (s + -(k : ℝ)) ((e ^ k) x)) t (1 : ℝ) =
          AN.hamiltonianField M.symp (fun y : X => H.value y (t : AN.FloerTime))
            (F.evolution (t + -(k : ℝ)) ((e ^ k) x)) := by
        simpa only [hval] using hsol.2
      exact (h1.trans h2).trans
        (congrArg (AN.hamiltonianField M.symp (fun y : X => H.value y (t : AN.FloerTime)))
          hev.eq_of_nhds.symm)
    · have hev : (fun s : ℝ => periodicEvolution F e s x) =ᶠ[𝓝 t]
          fun s : ℝ =>
            Fhalf.evolution (s + (-(k : ℝ) - 1 / 2)) (F.evolution (1 / 2) ((e ^ k) x)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hk) fun s hs => by
          have h := hopen2 k s x hs
          rwa [show s - (k : ℝ) - 1 / 2 = s + (-(k : ℝ) - 1 / 2) by ring] at h
      have hsol := isFloerSolutionAt_shift (shiftHamiltonian H (1 / 2)) (-(k : ℝ) - 1 / 2)
        (fun r => Fhalf.evolution r (F.evolution (1 / 2) ((e ^ k) x))) t
        (Fhalf.solves (F.evolution (1 / 2) ((e ^ k) x)) (t + (-(k : ℝ) - 1 / 2))
          ⟨by linarith [hk.1], by linarith [hk.2]⟩)
      have hval : (fun y : X =>
            (shiftHamiltonian (shiftHamiltonian H (1 / 2)) (-(k : ℝ) - 1 / 2)).value y
              (t : AN.FloerTime)) =
          fun y : X => H.value y (t : AN.FloerTime) := by
        funext y
        change H.value y
            (((t : AN.FloerTime) + ((-(k : ℝ) - 1 / 2 : ℝ) : AN.FloerTime)) +
              ((1 / 2 : ℝ) : AN.FloerTime)) =
          H.value y (t : AN.FloerTime)
        rw [← AddCircle.coe_add, ← AddCircle.coe_add,
          show t + (-(k : ℝ) - 1 / 2) + 1 / 2 = t - (k : ℝ) by ring, floerTime_sub_int]
      refine ⟨hsol.1.congr_of_eventuallyEq hev, ?_⟩
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => periodicEvolution F e s x) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun s : ℝ => Fhalf.evolution (s + (-(k : ℝ) - 1 / 2))
              (F.evolution (1 / 2) ((e ^ k) x))) t (1 : ℝ) :=
        congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) hev.mfderiv_eq
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun s : ℝ => Fhalf.evolution (s + (-(k : ℝ) - 1 / 2))
              (F.evolution (1 / 2) ((e ^ k) x))) t (1 : ℝ) =
          AN.hamiltonianField M.symp (fun y : X => H.value y (t : AN.FloerTime))
            (Fhalf.evolution (t + (-(k : ℝ) - 1 / 2)) (F.evolution (1 / 2) ((e ^ k) x))) := by
        simpa only [hval] using hsol.2
      exact (h1.trans h2).trans
        (congrArg (AN.hamiltonianField M.symp (fun y : X => H.value y (t : AN.FloerTime)))
          hev.eq_of_nhds.symm)

/-- Global two-sided periodicized Hamiltonian flow existence and uniqueness
(`HF08GlobalFlowStatement M`), derived from `FlowStatement M`. -/
theorem globalFlow_of_flowStatement {M : GW.ClosedSymplectic E X}
    (hflow : FlowStatement M) : HF08GlobalFlowStatement M :=
  globalFlow_of_construction M (periodicConstruction_of_flowStatement hflow)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow
end
