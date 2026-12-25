import ImplicitAtlas.Specs.Full.EL.FloerEnds

/-! Pardon, arXiv:1309.2370, C.1.6 and C.4.1: smooth local frames of the tangent bundle pulled
back along a loop in a symplectic target, all inducing the orientation of the top exterior power
of the symplectic form. No compatible almost complex structure is used. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff Topology

/-! ### Shared data -/

/-- Smooth local frames of the tangent bundle along a loop, on open patches of the circle, such
that all changes of frame have positive determinant. Off its patch a frame is arbitrary. -/
structure OrientedLoopAtlas (T : FloerTarget) (γ : FloerTime → T.M) (n : ℕ) where
  ι : Type
  dom : ι → Set FloerTime
  isOpen_dom : ∀ i, IsOpen (dom i)
  cover : ∀ t, ∃ i, t ∈ dom i
  frame : ι → ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ t)
  smooth : ∀ i, letI := T.σ.manifold
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
      (fun z : ℝ × (Fin n → ℝ) =>
        (⟨γ (z.1 : FloerTime), frame i (z.1 : FloerTime) z.2⟩ : TangentBundle T.I T.M))
      {z | (z.1 : FloerTime) ∈ dom i}
  positive : ∀ i j t, t ∈ dom i → t ∈ dom j →
    0 < LinearMap.det ((frame i t).trans (frame j t).symm).toLinearEquiv.toLinearMap

/-- A smooth frame along the lifted interval `(-1, 2)` with the orientation of the atlas. -/
structure OrientedIntervalFrame {T : FloerTarget} {γ : FloerTime → T.M} {n : ℕ}
    (A : OrientedLoopAtlas T γ n) where
  frame : ∀ s : ℝ, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ (s : FloerTime))
  smooth : letI := T.σ.manifold
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
      (fun z : ℝ × (Fin n → ℝ) =>
        (⟨γ (z.1 : FloerTime), frame z.1 z.2⟩ : TangentBundle T.I T.M))
      (Set.Ioo (-1) 2 ×ˢ Set.univ)
  positive : ∀ (i : A.ι) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 2 → (s : FloerTime) ∈ A.dom i →
    0 < LinearMap.det
      ((frame s).trans (A.frame i (s : FloerTime)).symm).toLinearEquiv.toLinearMap

/-! ### The top power of a two form -/

/-- Gram matrix of a symplectic family indexed by pairs. -/
def pairStd {m : ℕ} (p q : Fin m × Fin 2) : ℝ :=
  if p.1 = q.1 then
    (if p.2 = 0 ∧ q.2 = 1 then 1 else if p.2 = 1 ∧ q.2 = 0 then -1 else 0)
  else 0

theorem pairProduct_update {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) {m : ℕ} [DecidableEq (Fin m × Fin 2)]
    (v : Fin m × Fin 2 → V) (p : Fin m × Fin 2) (z : V) :
    ∏ k, Bf (Function.update v p z (k, 0)) (Function.update v p z (k, 1)) =
      (if p.2 = 0 then Bf z (v (p.1, 1)) else Bf (v (p.1, 0)) z) *
        ∏ k ∈ Finset.univ.erase p.1, Bf (v (k, 0)) (v (k, 1)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1)]
  congr 1
  · obtain ⟨a, i⟩ := p
    fin_cases i
    · simp [Function.update_apply, Prod.ext_iff]
    · simp [Function.update_apply, Prod.ext_iff]
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ p.1 := (Finset.mem_erase.mp hk).1
    have h0 : ((k, 0) : Fin m × Fin 2) ≠ p := fun h => hk' (congrArg Prod.fst h)
    have h1 : ((k, 1) : Fin m × Fin 2) ≠ p := fun h => hk' (congrArg Prod.fst h)
    rw [Function.update_apply, Function.update_apply, if_neg h0, if_neg h1]

def pairProduct {V : Type*} [AddCommGroup V] [Module ℝ V] (Bf : LinearMap.BilinForm ℝ V)
    (m : ℕ) : MultilinearMap ℝ (fun _ : Fin m × Fin 2 => V) ℝ where
  toFun v := ∏ k, Bf (v (k, 0)) (v (k, 1))
  map_update_add' := by
    intro _ v p x y
    simp only [pairProduct_update]
    split_ifs <;> simp [add_mul]
  map_update_smul' := by
    intro _ v p c x
    simp only [pairProduct_update]
    split_ifs <;> simp [mul_assoc]

/-- The permutation sum representing the top exterior power of a two form. -/
def pfaffian {V : Type*} [AddCommGroup V] [Module ℝ V] (Bf : LinearMap.BilinForm ℝ V) (m : ℕ) :
    AlternatingMap ℝ V ℝ (Fin m × Fin 2) :=
  MultilinearMap.alternatization (pairProduct Bf m)

theorem pfaffian_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) {m : ℕ} (v : Fin m × Fin 2 → V) :
    pfaffian Bf m v = ∑ σ : Equiv.Perm (Fin m × Fin 2),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k, Bf (v (σ (k, 0))) (v (σ (k, 1))) := by
  simp only [pfaffian, MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem pfaffian_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) {m : ℕ} (b : Fin m × Fin 2 → V)
    (hb : ∀ p q, Bf (b p) (b q) = pairStd p q) : 0 < pfaffian Bf m b := by
  rw [pfaffian_apply]
  simp only [hb]
  refine Finset.sum_pos' (fun σ _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
  · by_cases h : ∏ k, pairStd (σ (k, 0)) (σ (k, 1)) = 0
    · rw [h, mul_zero]
    have hk : ∀ k, (σ (k, 0)).1 = (σ (k, 1)).1 ∧ (σ (k, 0)).2 ≠ (σ (k, 1)).2 := by
      intro k
      have hk0 := Finset.prod_ne_zero_iff.mp h k (Finset.mem_univ k)
      unfold pairStd at hk0
      split_ifs at hk0 with h1 h2 h3
      · exact ⟨h1, by rw [h2.1, h2.2]; decide⟩
      · exact ⟨h1, by rw [h3.1, h3.2]; decide⟩
      all_goals exact absurd rfl hk0
    have inj : Function.Injective fun k => (σ (k, 0)).1 := by
      intro k k' e
      have two : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
      rcases two _ _ (σ (k', 0)).2 (hk k).2 with h2 | h2
      · have : σ (k', 0) = σ (k, 0) := Prod.ext e.symm h2
        exact (congrArg Prod.fst (σ.injective this)).symm
      · have : σ (k', 0) = σ (k, 1) := Prod.ext (e.symm.trans (hk k).1) h2
        exact absurd (show (0 : Fin 2) = 1 from congrArg Prod.snd (σ.injective this)) (by decide)
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
    let ε : Fin m → Equiv.Perm (Fin 2) := fun k =>
      if (σ (k, 0)).2 = 0 then 1 else Equiv.swap 0 1
    have two : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    have hσ : σ = (Equiv.prodCongrRight ε).trans (Equiv.prodCongrLeft fun _ : Fin 2 => π) := by
      refine Equiv.ext fun ⟨k, i⟩ => ?_
      show σ (k, i) = (π k, ε k i)
      rcases two _ _ (hk k).2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have he : ε k = 1 := if_pos h0
        rw [he]
        fin_cases i
        · exact Prod.ext rfl h0
        · exact Prod.ext (hk k).1.symm h1
      · have he : ε k = Equiv.swap 0 1 := if_neg (by rw [h0]; decide)
        rw [he]
        fin_cases i
        · exact Prod.ext rfl (h0.trans (Equiv.swap_apply_left (0 : Fin 2) 1).symm)
        · exact Prod.ext (hk k).1.symm (h1.trans (Equiv.swap_apply_right (0 : Fin 2) 1).symm)
    have hs : Equiv.Perm.sign σ = ∏ k, Equiv.Perm.sign (ε k) := by
      have e : (Equiv.prodCongrRight ε).trans (Equiv.prodCongrLeft fun _ : Fin 2 => π) =
          Equiv.prodCongrLeft (fun _ : Fin 2 => π) * Equiv.prodCongrRight ε := rfl
      conv_lhs => rw [hσ, e]
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight]
      simp [Fin.prod_univ_two, Int.units_mul_self]
    have hp : ∀ k, pairStd (σ (k, 0)) (σ (k, 1)) = ((Equiv.Perm.sign (ε k) : ℤ) : ℝ) := by
      intro k
      unfold pairStd
      rw [if_pos (hk k).1]
      rcases two _ _ (hk k).2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have he : ε k = 1 := if_pos h0
        simp [he, h0, h1]
      · have he : ε k = Equiv.swap 0 1 := if_neg (by rw [h0]; decide)
        simp [he, h0, h1, Equiv.Perm.sign_swap]
    simp only [hp, hs]
    push_cast
    exact mul_self_nonneg _
  · simp [pairStd]

theorem exists_pair_family : ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V], Module.finrank ℝ V = d → ∀ Bf : LinearMap.BilinForm ℝ V,
    (∀ v w, Bf v w = -Bf w v) → (∀ v, (∀ w, Bf v w = 0) → v = 0) →
    ∃ m, m * 2 = d ∧ ∃ b : Fin m × Fin 2 → V, ∀ p q, Bf (b p) (b q) = pairStd p q := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V _ _ _ hd Bf skew nd
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · exact ⟨0, by omega, fun p => p.1.elim0, fun p => p.1.elim0⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    obtain ⟨x, hx⟩ : ∃ x, Bf u x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (nd u h)
    obtain ⟨v, huv⟩ : ∃ v, Bf u v = 1 :=
      ⟨(Bf u x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
    have huu : Bf u u = 0 := by have := skew u u; linarith
    have hvv : Bf v v = 0 := by have := skew v v; linarith
    have hvu : Bf v u = -1 := by rw [skew, huv]
    let L : V →ₗ[ℝ] ℝ × ℝ := (Bf u).prod (Bf v)
    have surj : Function.Surjective L := by
      rintro ⟨a, c⟩
      refine ⟨a • v - c • u, ?_⟩
      simp [L, huv, huu, hvv, hvu]
    have hrank : Module.finrank ℝ (LinearMap.ker L) + 2 = d := by
      have h := LinearMap.finrank_range_add_finrank_ker L
      rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_prod,
        Module.finrank_self] at h
      omega
    have hW : ∀ w : LinearMap.ker L, Bf u w = 0 ∧ Bf v w = 0 := fun w => by
      have h : L w = 0 := w.2
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨m, hm, b, hb⟩ := ih (d - 2) (by omega) (LinearMap.ker L) (by omega)
      (Bf.compl₁₂ (LinearMap.ker L).subtype (LinearMap.ker L).subtype) (fun a c => skew _ _)
      (fun w hw => by
        apply Subtype.ext
        refine nd _ fun y => ?_
        have hy : y - (Bf y v) • u + (Bf y u) • v ∈ LinearMap.ker L := by
          have e1 : Bf u (y - (Bf y v) • u + (Bf y u) • v) = 0 := by
            rw [map_add, map_sub, map_smul, map_smul, huu, huv]
            simp only [smul_eq_mul, mul_zero, mul_one, sub_zero]
            linarith [skew u y]
          have e2 : Bf v (y - (Bf y v) • u + (Bf y u) • v) = 0 := by
            rw [map_add, map_sub, map_smul, map_smul, hvu, hvv]
            simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, sub_neg_eq_add, add_zero]
            linarith [skew v y]
          rw [LinearMap.mem_ker]
          exact Prod.ext e1 e2
        have h1 : Bf w.1 (y - (Bf y v) • u + (Bf y u) • v) = 0 := hw ⟨_, hy⟩
        rw [map_add, map_sub, map_smul, map_smul, skew w.1 u, skew w.1 v, (hW w).1,
          (hW w).2] at h1
        simpa using h1)
    refine ⟨m + 1, by omega,
      fun p => Fin.cases (if p.2 = 0 then u else v) (fun k => (b (k, p.2) : V)) p.1, ?_⟩
    rintro ⟨k, i⟩ ⟨l, j⟩
    induction k using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => fin_cases i <;> fin_cases j <;> simp [pairStd, huu, huv, hvu, hvv]
      | succ l =>
        have hz : pairStd ((0 : Fin (m + 1)), i) (l.succ, j) = 0 :=
          if_neg (Fin.succ_ne_zero l).symm
        rw [hz]
        fin_cases i <;> simp [(hW (b (l, j))).1, (hW (b (l, j))).2]
    | succ k =>
      induction l using Fin.cases with
      | zero =>
        have hz : pairStd (k.succ, i) ((0 : Fin (m + 1)), j) = 0 :=
          if_neg (Fin.succ_ne_zero k)
        rw [hz]
        simp only [Fin.cases_succ, Fin.cases_zero]
        rw [skew]
        fin_cases j <;> simp [(hW (b (k, i))).1, (hW (b (k, i))).2]
      | succ l =>
        have hz : pairStd (k.succ, i) (l.succ, j) = pairStd (k, i) (l, j) := by
          simp [pairStd, Fin.succ_inj]
        rw [hz]
        exact hb (k, i) (l, j)

theorem frame_equiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) {m : ℕ} (c : Fin m × Fin 2 → V) (h : pfaffian Bf m c ≠ 0)
    (hm : m * 2 = Module.finrank ℝ V) :
    ∃ C : (Fin (m * 2) → ℝ) ≃L[ℝ] V, ∀ p, C (Pi.single (finProdFinEquiv p) 1) = c p := by
  have li : LinearIndependent ℝ c := by
    by_contra hc
    exact h ((pfaffian Bf m).map_linearDependent c hc)
  let L : (Fin (m * 2) → ℝ) →ₗ[ℝ] V :=
    ∑ i, (LinearMap.proj i).smulRight (c (finProdFinEquiv.symm i))
  have hL : ∀ a, L a = ∑ p, a (finProdFinEquiv p) • c p := by
    intro a
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun p => by simp)).symm
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [hL] at ha
    funext i
    have := Fintype.linearIndependent_iff.mp li _ ha (finProdFinEquiv.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this
  refine ⟨(L.linearEquivOfInjective inj (by simp [hm])).toContinuousLinearEquiv, fun p => ?_⟩
  show L (Pi.single (finProdFinEquiv p) 1) = c p
  rw [hL, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [Pi.single_eq_of_ne (finProdFinEquiv.injective.ne hq), zero_smul]
  · exact fun h => absurd (Finset.mem_univ p) h

theorem pfaffian_change {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) {m : ℕ} (f g : (Fin (m * 2) → ℝ) →ₗ[ℝ] V)
    (D : (Fin (m * 2) → ℝ) →ₗ[ℝ] (Fin (m * 2) → ℝ)) (h : f = g.comp D) :
    pfaffian Bf m (fun p => f (Pi.single (finProdFinEquiv p) 1)) =
      LinearMap.det D * pfaffian Bf m (fun p => g (Pi.single (finProdFinEquiv p) 1)) := by
  let e : Basis (Fin m × Fin 2) ℝ (Fin (m * 2) → ℝ) :=
    (Pi.basisFun ℝ (Fin (m * 2))).reindex finProdFinEquiv.symm
  have he : ∀ p, e p = Pi.single (finProdFinEquiv p) 1 := fun p => by
    simp [e, Basis.reindex_apply]
  have key := ((pfaffian Bf m).compLinearMap g).eq_smul_basis_det e
  have l : (fun p => f (Pi.single (finProdFinEquiv p) 1)) = fun p => g ((D ∘ e) p) := by
    funext p
    simp [h, he]
  have r : (fun p => g (Pi.single (finProdFinEquiv p) 1)) = fun p => g (e p) := by
    funext p
    rw [he]
  rw [l, r]
  change (pfaffian Bf m).compLinearMap g (D ∘ e) =
    LinearMap.det D * (pfaffian Bf m).compLinearMap g e
  rw [key]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_comp, Basis.det_self]
  ring

/-! ### Chart frames -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

variable (I) in
/-- Derivative of the inverse extended chart. -/
def chartDeriv (x : M) (y : E) : E →L[ℝ] E :=
  mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target y

variable (I) in
/-- Derivative of the extended chart at the corresponding point. -/
def chartDerivInv (x : M) (y : E) : E →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm y)

theorem chartDeriv_inverse (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) :
    (chartDerivInv I x y).comp (chartDeriv I x y) = ContinuousLinearMap.id ℝ E ∧
    (chartDeriv I x y).comp (chartDerivInv I x y) = ContinuousLinearMap.id ℝ E := by
  have ho : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hz : (extChartAt I x).symm y ∈ (extChartAt I x).source := (extChartAt I x).map_target hy
  have hzc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
    rwa [extChartAt_source] at hz
  have dψ : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have dφ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm y) :=
    mdifferentiableAt_extChartAt hzc
  have w : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target y =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y := mfderivWithin_of_isOpen ho hy
  have ry : (extChartAt I x) ((extChartAt I x).symm y) = y := (extChartAt I x).right_inv hy
  constructor
  · have h := mfderiv_comp y dφ dψ
    have e : ((extChartAt I x) ∘ (extChartAt I x).symm) =ᶠ[𝓝 y] id := by
      filter_upwards [ho.mem_nhds hy] with u hu
      exact (extChartAt I x).right_inv hu
    rw [e.mfderiv_eq, mfderiv_id] at h
    show (mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm y)).comp
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target y) = _
    rw [w]
    exact h.symm
  · have dψ' : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm
        ((extChartAt I x) ((extChartAt I x).symm y)) := by
      rw [ry]
      exact dψ
    have h := mfderiv_comp ((extChartAt I x).symm y) dψ' dφ
    have e : ((extChartAt I x).symm ∘ (extChartAt I x)) =ᶠ[𝓝 ((extChartAt I x).symm y)] id := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hz] with u hu
      exact (extChartAt I x).left_inv hu
    rw [e.mfderiv_eq, mfderiv_id] at h
    show (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x).target y).comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm y)) = _
    rw [w]
    rw [ry] at h
    exact h.symm

variable (I) in
/-- The chart derivative as a linear isomorphism. -/
def chartEquiv (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (chartDeriv I x y) (chartDerivInv I x y)
    (fun v => DFunLike.congr_fun (chartDeriv_inverse x hy).1 v)
    (fun v => DFunLike.congr_fun (chartDeriv_inverse x hy).2 v)

theorem smooth_chart_frame (x : M) {k : ℕ} (C : (Fin k → ℝ) →L[ℝ] E) (β : ℝ → M)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) I.tangent ∞
      (fun z : ℝ × (Fin k → ℝ) => tangentMapWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (extChartAt I x).target ⟨extChartAt I x (β z.1), C z.2⟩)
      {z | β z.1 ∈ (chartAt H x).source} := by
  have ho : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × (Fin k → ℝ) => extChartAt I x (β z.1))
      {z | β z.1 ∈ (chartAt H x).source} :=
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := x)).comp
      (hβ.comp contMDiff_fst).contMDiffOn (fun _ hz => hz)
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × (Fin k → ℝ) => C z.2) {z | β z.1 ∈ (chartAt H x).source} :=
    (C.contMDiff.comp contMDiff_snd).contMDiffOn
  have h12 := h1.prod_mk h2
  rw [chartedSpaceSelf_prod (H := E) (H' := E)] at h12
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E).tangent ∞
      (fun z : ℝ × (Fin k → ℝ) => (⟨extChartAt I x (β z.1), C z.2⟩ : TangentBundle 𝓘(ℝ, E) E))
      {z | β z.1 ∈ (chartAt H x).source} :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, E)) (n := ⊤) :
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm).comp_contMDiffOn
      (M' := ModelProd E E) h12
  have h4 := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) ho.uniqueMDiffOn
  refine h4.comp h3 (fun z hz => ?_)
  exact (extChartAt I x).map_source (by rwa [extChartAt_source])

end Chart

/-! ### The atlas -/

theorem orientedLocalFrames : ∀ (T : FloerTarget) (γ : FloerTime → T.M),
    ContMDiff 𝓘(ℝ, ℝ) T.I ∞ (fun t : ℝ => γ (t : FloerTime)) →
    ∃ n : ℕ, Nonempty (OrientedLoopAtlas T γ n) := by
  classical
  intro T γ hγ
  letI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let Ω : T.M → LinearMap.BilinForm ℝ T.E := fun x => T.σ.omega x
  have fam : ∀ x : T.M, ∃ m, m * 2 = Module.finrank ℝ T.E ∧
      ∃ b : Fin m × Fin 2 → T.E, ∀ p q, Ω x (b p) (b q) = pairStd p q :=
    fun x => exists_pair_family _ T.E rfl (Ω x) (T.σ.skew x) (T.σ.nondegenerate x)
  obtain ⟨m, hm, -⟩ := fam (γ 0)
  have cont : Continuous γ :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hγ.continuous
  have patch : ∀ t₀ : FloerTime, ∃ (U : Set FloerTime)
      (f : ∀ _ : FloerTime, (Fin (m * 2) → ℝ) ≃L[ℝ] T.E),
      IsOpen U ∧ t₀ ∈ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m * 2) → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin (m * 2) → ℝ) =>
          (⟨γ (z.1 : FloerTime), f (z.1 : FloerTime) z.2⟩ : TangentBundle T.I T.M))
        {z | (z.1 : FloerTime) ∈ U} ∧
      ∀ t ∈ U, 0 < pfaffian (Ω (γ t)) m (fun p => f t (Pi.single (finProdFinEquiv p) 1)) := by
    intro t₀
    obtain ⟨x, hx⟩ : ∃ x, x = γ t₀ := ⟨_, rfl⟩
    obtain ⟨m', hm', b, hb⟩ := fam x
    obtain rfl : m = m' := by omega
    have hy₀ : extChartAt T.I x x ∈ (extChartAt T.I x).target := mem_extChartAt_target x
    have hback : (extChartAt T.I x).symm (extChartAt T.I x x) = x := extChartAt_to_inv x
    obtain ⟨c, hcdef⟩ : ∃ c : Fin m × Fin 2 → T.E,
        c = fun p => chartDerivInv T.I x (extChartAt T.I x x) (b p) := ⟨_, rfl⟩
    have hc : ∀ p, chartDeriv T.I x (extChartAt T.I x x) (c p) = b p := fun p => by
      rw [hcdef]
      exact DFunLike.congr_fun (chartDeriv_inverse (I := T.I) x hy₀).2 (b p)
    obtain ⟨F, hF⟩ : ∃ F : T.E → ℝ, F = fun y =>
        pfaffian (Ω ((extChartAt T.I x).symm y)) m (fun p => chartDeriv T.I x y (c p)) := ⟨_, rfl⟩
    have Fc : ContinuousOn F (extChartAt T.I x).target := by
      have e : F = fun y => ∑ σ : Equiv.Perm (Fin m × Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k, chartTwoForm T.I T.M T.σ.omega x y (c (σ (k, 0))) (c (σ (k, 1))) := by
        rw [hF]
        funext y
        rw [pfaffian_apply]
        rfl
      rw [e]
      refine continuousOn_finset_sum _ fun σ _ => continuousOn_const.mul ?_
      exact continuousOn_finset_prod _ fun k _ => (T.σ.smooth x _ _).continuousOn
    have bpos : 0 < pfaffian (Ω x) m b := pfaffian_pos (Ω x) b hb
    have F0 : 0 < F (extChartAt T.I x x) := by
      have e : (fun p => chartDeriv T.I x (extChartAt T.I x x) (c p)) = b := funext hc
      rw [hF]
      dsimp only
      rw [e, hback]
      exact bpos
    obtain ⟨C₀, hC₀⟩ := frame_equiv (Ω x) b bpos.ne' hm'
    obtain ⟨C, hCdef⟩ : ∃ C : (Fin (m * 2) → ℝ) ≃L[ℝ] T.E,
        C = C₀.trans (chartEquiv T.I x hy₀).symm := ⟨_, rfl⟩
    have hC : ∀ p, C (Pi.single (finProdFinEquiv p) 1) = c p := fun p => by
      rw [hCdef, hcdef]
      show (chartEquiv T.I x hy₀).symm (C₀ (Pi.single (finProdFinEquiv p) 1)) = _
      rw [hC₀ p]
      rfl
    obtain ⟨f, hf⟩ : ∃ f : ∀ _ : FloerTime, (Fin (m * 2) → ℝ) ≃L[ℝ] T.E, f = fun t =>
        if h : γ t ∈ (extChartAt T.I x).source then
          C.trans (chartEquiv T.I x ((extChartAt T.I x).map_source h))
        else C := ⟨_, rfl⟩
    have hfs : ∀ t (h : γ t ∈ (extChartAt T.I x).source),
        f t = C.trans (chartEquiv T.I x ((extChartAt T.I x).map_source h)) := fun t h => by
      rw [hf]
      exact dif_pos h
    refine ⟨{t | γ t ∈ (extChartAt T.I x).source ∧ 0 < F (extChartAt T.I x (γ t))}, f,
      ?_, ?_, ?_, ?_⟩
    · have h1 : ContinuousOn (fun t => F (extChartAt T.I x (γ t)))
          (γ ⁻¹' (extChartAt T.I x).source) :=
        Fc.comp ((continuousOn_extChartAt x).comp cont.continuousOn (fun _ ht => ht))
          (fun _ ht => (extChartAt T.I x).map_source ht)
      exact h1.isOpen_inter_preimage ((isOpen_extChartAt_source x).preimage cont) isOpen_Ioi
    · show γ t₀ ∈ (extChartAt T.I x).source ∧ 0 < F (extChartAt T.I x (γ t₀))
      rw [← hx]
      exact ⟨mem_extChartAt_source x, F0⟩
    · have base := smooth_chart_frame (I := T.I) x C.toContinuousLinearMap
        (fun t : ℝ => γ (t : FloerTime)) hγ
      refine (base.mono fun z hz => ?_).congr fun z hz => ?_
      · have h := hz.1
        rwa [extChartAt_source] at h
      · have hs : γ (z.1 : FloerTime) ∈ (extChartAt T.I x).source := hz.1
        rw [hfs _ hs]
        exact Bundle.TotalSpace.ext ((extChartAt T.I x).left_inv hs).symm (heq_of_eq rfl)
    · intro t ht
      have hs := ht.1
      have e : (fun p => f t (Pi.single (finProdFinEquiv p) 1)) =
          fun p => chartDeriv T.I x (extChartAt T.I x (γ t)) (c p) := by
        funext p
        rw [hfs t hs]
        show chartDeriv T.I x (extChartAt T.I x (γ t)) (C (Pi.single (finProdFinEquiv p) 1)) = _
        rw [hC p]
      rw [e]
      have h2 := ht.2
      rw [hF] at h2
      dsimp only at h2
      rwa [(extChartAt T.I x).left_inv hs] at h2
  choose U f hU hmem hsm hpos using patch
  refine ⟨m * 2, ⟨⟨FloerTime, U, hU, fun t => ⟨t, hmem t⟩, f, hsm, fun i j t hi hj => ?_⟩⟩⟩
  have h := pfaffian_change (Ω (γ t)) (m := m) (f i t).toLinearEquiv.toLinearMap
    (f j t).toLinearEquiv.toLinearMap ((f i t).trans (f j t).symm).toLinearEquiv.toLinearMap
    (LinearMap.ext fun v => ((f j t).apply_symm_apply _).symm)
  have a := hpos i t hi
  have b := hpos j t hj
  change pfaffian (Ω (γ t)) m (fun p => f i t (Pi.single (finProdFinEquiv p) 1)) =
    LinearMap.det ((f i t).trans (f j t).symm).toLinearEquiv.toLinearMap *
      pfaffian (Ω (γ t)) m (fun p => f j t (Pi.single (finProdFinEquiv p) 1)) at h
  rw [h] at a
  exact pos_of_mul_pos_left a b.le

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
