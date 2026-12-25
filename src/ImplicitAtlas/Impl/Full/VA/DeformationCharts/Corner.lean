import Mathlib
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
Corners and half spaces: `[0,∞)^k × ℝ^r` as a half space, keeping track of one distinguished
face.  Used for the local charts of the deformation to the normal cone (Pardon, Lemma 4.3.1).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.VA.DeformationCharts

open ImplicitAtlas.Full Set

/-- The closed half line. -/
abbrev R0 : Type := Set.Ici (0 : ℝ)

theorem continuous_finCons {Z α : Type*} [TopologicalSpace Z] [TopologicalSpace α] {n : ℕ}
    {f : Z → α} {g : Z → Fin n → α} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (Fin.cons (f z) (g z) : Fin (n + 1) → α) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ ?_ i
  · simpa using hf
  · intro j
    simp only [Fin.cons_succ]
    exact (continuous_apply j).comp hg

theorem continuous_finTail {Z α : Type*} [TopologicalSpace Z] [TopologicalSpace α] {n : ℕ}
    {g : Z → Fin (n + 1) → α} (hg : Continuous g) :
    Continuous fun z => (Fin.tail (g z) : Fin n → α) :=
  continuous_pi fun i => (continuous_apply i.succ).comp hg

/-- The squaring map of the quadrant onto the half plane. -/
def quadrant : (R0 × R0) ≃ₜ (R0 × ℝ) where
  toFun w := (⟨2 * w.1.1 * w.2.1, show (0 : ℝ) ≤ 2 * w.1.1 * w.2.1 from
      mul_nonneg (mul_nonneg zero_le_two w.1.2) w.2.2⟩,
    w.1.1 ^ 2 - w.2.1 ^ 2)
  invFun v := (⟨Real.sqrt ((Real.sqrt (v.1.1 ^ 2 + v.2 ^ 2) + v.2) / 2), Real.sqrt_nonneg _⟩,
    ⟨Real.sqrt ((Real.sqrt (v.1.1 ^ 2 + v.2 ^ 2) - v.2) / 2), Real.sqrt_nonneg _⟩)
  left_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hR : Real.sqrt ((2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2) = a ^ 2 + b ^ 2 := by
      rw [show (2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show Real.sqrt ((Real.sqrt ((2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2) + (a ^ 2 - b ^ 2)) / 2)
        = a
      rw [hR, show (a ^ 2 + b ^ 2 + (a ^ 2 - b ^ 2)) / 2 = a ^ 2 by ring, Real.sqrt_sq ha]
    · show Real.sqrt ((Real.sqrt ((2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2) - (a ^ 2 - b ^ 2)) / 2)
        = b
      rw [hR, show (a ^ 2 + b ^ 2 - (a ^ 2 - b ^ 2)) / 2 = b ^ 2 by ring, Real.sqrt_sq hb]
  right_inv := by
    rintro ⟨⟨p, hp⟩, q⟩
    have hp' : 0 ≤ p := hp
    have hR2 : Real.sqrt (p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
    have hq : |q| ≤ Real.sqrt (p ^ 2 + q ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p])
    have hA : 0 ≤ (Real.sqrt (p ^ 2 + q ^ 2) + q) / 2 := by linarith [neg_abs_le q]
    have hB : 0 ≤ (Real.sqrt (p ^ 2 + q ^ 2) - q) / 2 := by linarith [le_abs_self q]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show 2 * Real.sqrt ((Real.sqrt (p ^ 2 + q ^ 2) + q) / 2) *
        Real.sqrt ((Real.sqrt (p ^ 2 + q ^ 2) - q) / 2) = p
      have h4 : (Real.sqrt (p ^ 2 + q ^ 2) + q) / 2 * ((Real.sqrt (p ^ 2 + q ^ 2) - q) / 2)
          = (p / 2) ^ 2 := by
        linear_combination hR2 / 4
      rw [mul_assoc, ← Real.sqrt_mul hA, h4, Real.sqrt_sq (by linarith)]
      ring
    · show Real.sqrt ((Real.sqrt (p ^ 2 + q ^ 2) + q) / 2) ^ 2 -
        Real.sqrt ((Real.sqrt (p ^ 2 + q ^ 2) - q) / 2) ^ 2 = q
      rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
      ring
  continuous_toFun := by
    refine Continuous.prod_mk (Continuous.subtype_mk ?_ _) ?_ <;> fun_prop
  continuous_invFun := by
    refine Continuous.prod_mk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;>
      fun_prop

theorem quadrant_fst_eq_zero (a b : R0) : (quadrant (a, b)).1.1 = 0 ↔ a.1 = 0 ∨ b.1 = 0 := by
  show 2 * a.1 * b.1 = 0 ↔ a.1 = 0 ∨ b.1 = 0
  simp

theorem quadrant_snd_face (a b : R0) :
    b.1 = 0 ↔ (quadrant (a, b)).1.1 = 0 ∧ 0 ≤ (quadrant (a, b)).2 := by
  show b.1 = 0 ↔ 2 * a.1 * b.1 = 0 ∧ 0 ≤ a.1 ^ 2 - b.1 ^ 2
  have ha : 0 ≤ a.1 := a.2
  have hb : 0 ≤ b.1 := b.2
  constructor
  · intro h
    rw [h]
    exact ⟨by ring, by nlinarith [sq_nonneg a.1]⟩
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.1 h1 with h | h
    · have h0 : a.1 = 0 := by linarith
      rw [h0] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    · exact h

/-- The orthant `[0,∞)^(k+1)` is a half space, the boundary going to the boundary. -/
theorem exists_orthant (k : ℕ) : ∃ e : (Fin (k + 1) → R0) ≃ₜ (R0 × (Fin k → ℝ)),
    ∀ t, (e t).1.1 = 0 ↔ ∃ i, (t i).1 = 0 := by
  induction k with
  | zero =>
    refine ⟨{ toFun := fun t => (t 0, fun i => i.elim0)
              invFun := fun w _ => w.1
              left_inv := fun t => ?_
              right_inv := fun w => Prod.ext rfl (funext fun i => i.elim0)
              continuous_toFun := Continuous.prod_mk (continuous_apply 0)
                (continuous_pi fun i => i.elim0)
              continuous_invFun := continuous_pi fun _ => continuous_fst }, fun t => ?_⟩
    · funext i
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      rfl
    · show (t 0).1 = 0 ↔ _
      rw [Fin.exists_fin_one]
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := fun t =>
        ((quadrant (t 0, (e (Fin.tail t)).1)).1,
          Fin.cons (quadrant (t 0, (e (Fin.tail t)).1)).2 (e (Fin.tail t)).2)
      invFun := fun w =>
        Fin.cons (quadrant.symm (w.1, w.2 0)).1
          (e.symm ((quadrant.symm (w.1, w.2 0)).2, Fin.tail w.2))
      left_inv := fun t => ?_
      right_inv := fun w => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun t => ?_⟩
    · have h1 : quadrant.symm ((quadrant (t 0, (e (Fin.tail t)).1)).1,
          (quadrant (t 0, (e (Fin.tail t)).1)).2) = (t 0, (e (Fin.tail t)).1) :=
        quadrant.symm_apply_apply _
      simp only [Fin.cons_zero, Fin.tail_cons, h1, Prod.mk.eta, Homeomorph.symm_apply_apply,
        Fin.cons_self_tail]
    · have h2 : (quadrant.symm (w.1, w.2 0)).1 = (quadrant.symm (w.1, w.2 0)).1 := rfl
      simp only [Fin.cons_zero, Fin.tail_cons, Homeomorph.apply_symm_apply, Prod.mk.eta,
        Fin.cons_self_tail]
    · have h0 : Continuous fun t : Fin (k + 1 + 1) → R0 => e (Fin.tail t) :=
        e.continuous.comp (continuous_finTail continuous_id)
      have h1 : Continuous fun t : Fin (k + 1 + 1) → R0 => quadrant (t 0, (e (Fin.tail t)).1) :=
        quadrant.continuous.comp ((continuous_apply 0).prod_mk h0.fst)
      exact h1.fst.prod_mk (continuous_finCons h1.snd h0.snd)
    · have h1 : Continuous fun w : R0 × (Fin (k + 1) → ℝ) => quadrant.symm (w.1, w.2 0) :=
        quadrant.symm.continuous.comp
          (continuous_fst.prod_mk ((continuous_apply 0).comp continuous_snd))
      exact continuous_finCons h1.fst
        (e.symm.continuous.comp (h1.snd.prod_mk (continuous_finTail continuous_snd)))
    · show (quadrant (t 0, (e (Fin.tail t)).1)).1.1 = 0 ↔ _
      rw [quadrant_fst_eq_zero, he, Fin.exists_fin_succ (P := fun i => (t i).1 = 0)]
      rfl

/-- Half-space coordinates: the normal coordinate first. -/
def halfOf (N : ℕ) : (R0 × (Fin N → ℝ)) ≃ₜ EuclideanHalfSpace (N + 1) where
  toFun w := ⟨(EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.cons w.1.1 w.2), w.1.2⟩
  invFun y := (⟨y.1 0, y.2⟩, fun i => y.1 i.succ)
  left_inv w := rfl
  right_inv y := by
    refine Subtype.ext ?_
    show (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.cons (y.1 0) fun i => y.1 i.succ) = y.1
    refine (EuclideanSpace.equiv (Fin (N + 1)) ℝ).injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Fin.cons_self_tail ((EuclideanSpace.equiv (Fin (N + 1)) ℝ) y.1)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.continuous.comp
      (continuous_finCons (continuous_subtype_val.comp continuous_fst) continuous_snd)
  continuous_invFun := by
    have h : ∀ i, Continuous fun y : EuclideanHalfSpace (N + 1) => y.1 i := fun i =>
      (continuous_apply i).comp
        ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).continuous.comp continuous_subtype_val)
    exact (Continuous.subtype_mk (h 0) _).prod_mk (continuous_pi fun i => h i.succ)

/-- A corner `[0,∞)^k × Z` with `k + dim Z = n ≥ 1` embeds openly into the half space with the
corner going to the boundary. -/
theorem interiorCorner (k r n : ℕ) [NeZero n] (h : k + r = n) (Z : Type) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (hZ : Module.finrank ℝ Z = r) :
    ∃ Θ : PartialHomeomorph ((Fin k → R0) × Z) (EuclideanHalfSpace n), Θ.source = univ ∧
      ∀ w, (Θ w).1 0 = 0 ↔ ∃ i, (w.1 i).1 = 0 := by
  have hn : n ≠ 0 := NeZero.ne n
  cases k with
  | zero =>
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    let L : Z ≃L[ℝ] (Fin (N + 1) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hZ, Module.finrank_fin_fun]; omega)
    have hc : ∀ i, Continuous fun y : EuclideanHalfSpace (N + 1) => y.1 i := fun i =>
      (continuous_apply i).comp
        ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).continuous.comp continuous_subtype_val)
    refine ⟨{
      toFun := fun w => halfOf N (⟨Real.exp (L w.2 0), (Real.exp_pos _).le⟩, Fin.tail (L w.2))
      invFun := fun y => (fun i => i.elim0,
        L.symm (Fin.cons (Real.log (y.1 0)) fun i => y.1 i.succ))
      source := univ
      target := {y | 0 < y.1 0}
      map_source' := fun w _ => Real.exp_pos (L w.2 0)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun w _ => ?_
      right_inv' := fun y hy => ?_
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const (hc 0)
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, rfl, fun w => ?_⟩
    · refine Prod.ext (funext fun i => i.elim0) ?_
      show L.symm (Fin.cons (Real.log (Real.exp (L w.2 0))) (Fin.tail (L w.2))) = w.2
      rw [Real.log_exp, Fin.cons_self_tail, L.symm_apply_apply]
    · have hy' : 0 < y.1 0 := hy
      refine (halfOf N).symm.injective ?_
      rw [(halfOf N).symm_apply_apply]
      refine Prod.ext (Subtype.ext ?_) ?_
      · show Real.exp (L (L.symm (Fin.cons (Real.log (y.1 0)) fun i => y.1 i.succ)) 0) = y.1 0
        rw [L.apply_symm_apply, Fin.cons_zero, Real.exp_log hy']
      · show Fin.tail (L (L.symm (Fin.cons (Real.log (y.1 0)) fun i => y.1 i.succ)))
          = fun i => y.1 i.succ
        rw [L.apply_symm_apply, Fin.tail_cons]
    · have hL : Continuous fun w : (Fin 0 → R0) × Z => L w.2 := L.continuous.comp continuous_snd
      exact ((halfOf N).continuous.comp ((Continuous.subtype_mk
        (Real.continuous_exp.comp ((continuous_apply 0).comp hL)) _).prod_mk
        (continuous_finTail hL))).continuousOn
    · refine ContinuousOn.prod (continuous_const.continuousOn) ?_
      refine L.symm.continuous.comp_continuousOn ?_
      refine continuousOn_pi.2 fun i => ?_
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]
        exact ((hc 0).continuousOn).log fun y hy => ne_of_gt hy
      · intro j
        simp only [Fin.cons_succ]
        exact (hc j.succ).continuousOn
    · show Real.exp (L w.2 0) = 0 ↔ _
      simp [(Real.exp_pos (L w.2 0)).ne']
  | succ j =>
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, he⟩ := exists_orthant j
    let L : ((Fin j → ℝ) × Z) ≃L[ℝ] (Fin N → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, hZ]; omega)
    let Θ := (e.prodCongr (Homeomorph.refl Z)).trans
      ((Homeomorph.prodAssoc _ _ _).trans
        (((Homeomorph.refl R0).prodCongr L.toHomeomorph).trans (halfOf N)))
    exact ⟨Θ.toPartialHomeomorph, rfl, fun w => he w.1⟩

/-- A corner with one distinguished face `b = 0` is a half space in which that face is one of the
tame models. -/
theorem boundaryCorner (k r n : ℕ) [NeZero n] (h : k + 1 + r = n) (Z : Type)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (hZ : Module.finrank ℝ Z = r) :
    ∃ Θ : PartialHomeomorph ((R0 × (Fin k → R0)) × Z) (EuclideanHalfSpace n), Θ.source = univ ∧
      (∀ w, (Θ w).1 0 = 0 ↔ w.1.1.1 = 0 ∨ ∃ i, (w.1.2 i).1 = 0) ∧
      ∃ S ∈ HA.tameModels n, ∀ w, w.1.1.1 = 0 ↔ Θ w ∈ S := by
  cases k with
  | zero =>
    obtain rfl : n = r + 1 := by omega
    let L : Z ≃L[ℝ] (Fin r → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hZ, Module.finrank_fin_fun])
    let f : (R0 × (Fin 0 → R0)) ≃ₜ R0 :=
      { toFun := Prod.fst
        invFun := fun a => (a, fun i => i.elim0)
        left_inv := fun w => Prod.ext rfl (funext fun i => i.elim0)
        right_inv := fun _ => rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prod_mk (continuous_pi fun i => i.elim0) }
    let Θ := (f.prodCongr L.toHomeomorph).trans (halfOf r)
    refine ⟨Θ.toPartialHomeomorph, rfl, fun w => ?_, {y | y.1 0 = 0}, ?_, fun w => Iff.rfl⟩
    · show w.1.1.1 = 0 ↔ _
      simp
    · exact Or.inr (Or.inl rfl)
  | succ j =>
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + 1 := ⟨n - 2, by omega⟩
    obtain ⟨e, he⟩ := exists_orthant j
    let L : ((Fin j → ℝ) × Z) ≃L[ℝ] (Fin N → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, hZ]; omega)
    let G : ((R0 × (Fin (j + 1) → R0)) × Z) ≃ₜ (R0 × (Fin (N + 1) → ℝ)) :=
      { toFun := fun w => ((quadrant ((e w.1.2).1, w.1.1)).1,
          Fin.cons (quadrant ((e w.1.2).1, w.1.1)).2 (L ((e w.1.2).2, w.2)))
        invFun := fun v => (((quadrant.symm (v.1, v.2 0)).2,
            e.symm ((quadrant.symm (v.1, v.2 0)).1, (L.symm (Fin.tail v.2)).1)),
          (L.symm (Fin.tail v.2)).2)
        left_inv := fun w => by
          have h1 : quadrant.symm ((quadrant ((e w.1.2).1, w.1.1)).1,
              (quadrant ((e w.1.2).1, w.1.1)).2) = ((e w.1.2).1, w.1.1) :=
            quadrant.symm_apply_apply _
          simp only [Fin.cons_zero, Fin.tail_cons, h1, L.symm_apply_apply, Prod.mk.eta,
            Homeomorph.symm_apply_apply]
        right_inv := fun v => by
          simp only [Homeomorph.apply_symm_apply, Prod.mk.eta, L.apply_symm_apply,
            Fin.cons_self_tail]
        continuous_toFun := by
          have h0 : Continuous fun w : (R0 × (Fin (j + 1) → R0)) × Z => e w.1.2 :=
            e.continuous.comp (continuous_snd.comp continuous_fst)
          have h1 : Continuous fun w : (R0 × (Fin (j + 1) → R0)) × Z =>
              quadrant ((e w.1.2).1, w.1.1) :=
            quadrant.continuous.comp (h0.fst.prod_mk (continuous_fst.comp continuous_fst))
          exact h1.fst.prod_mk (continuous_finCons h1.snd
            (L.continuous.comp (h0.snd.prod_mk continuous_snd)))
        continuous_invFun := by
          have h1 : Continuous fun v : R0 × (Fin (N + 1) → ℝ) => quadrant.symm (v.1, v.2 0) :=
            quadrant.symm.continuous.comp
              (continuous_fst.prod_mk ((continuous_apply 0).comp continuous_snd))
          have h2 : Continuous fun v : R0 × (Fin (N + 1) → ℝ) => L.symm (Fin.tail v.2) :=
            L.symm.continuous.comp (continuous_finTail continuous_snd)
          exact (h1.snd.prod_mk (e.symm.continuous.comp (h1.fst.prod_mk h2.fst))).prod_mk
            h2.snd }
    let Θ := G.trans (halfOf (N + 1))
    have h1N : 1 < N + 1 + 1 := by omega
    refine ⟨Θ.toPartialHomeomorph, rfl, fun w => ?_,
      {y | y.1 0 = 0 ∧ ∃ h : 1 < N + 1 + 1, 0 ≤ y.1 ⟨1, h⟩}, ?_, fun w => ?_⟩
    · show (quadrant ((e w.1.2).1, w.1.1)).1.1 = 0 ↔ _
      rw [quadrant_fst_eq_zero, he, or_comm]
    · exact Or.inr (Or.inr rfl)
    · rw [quadrant_snd_face (e w.1.2).1 w.1.1]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h1N, h2⟩
      · rintro ⟨h1, _, h2⟩
        exact ⟨h1, h2⟩

end ImplicitAtlas.Impl.Full.VA.DeformationCharts
end
