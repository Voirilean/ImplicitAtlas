/-
The coefficient of the Eilenberg–Zilber map on a lattice path flag: only the pair of flags
it was built from, and that lattice path, contribute.  (XT3_FLOER_AUG_BDRY_PROD)
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Supp

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

/-! ## Coefficients of a flag -/

section Comp

variable {S : Type} [PartialOrder S] [Fintype S] (G : Diagram R S)

/-- The coefficient of the flag `ρ`. -/
def flagComp (n : ℕ) (ρ : BarFlag S n) (q : ℤ) :
    flagSum G q →ₗ[R] (flagValue G ρ).X (q + (n : ℤ)) :=
  (DirectSum.component R (BarFlag S n) (fun τ => (flagValue G τ).X (q + (n : ℤ))) ρ).comp
    (DirectSum.component R ℕ (fun k => flagColumn G k (q + (k : ℤ))) n)

theorem flagComp_self (n : ℕ) (ρ : BarFlag S n) (q : ℤ) (a : (flagValue G ρ).X (q + (n : ℤ))) :
    flagComp G n ρ q (flagSumIn G n q (flagIn G n (q + (n : ℤ)) ρ a)) = a := by
  unfold flagComp flagSumIn flagIn
  rw [LinearMap.comp_apply, DirectSum.component.lof_self, DirectSum.component.lof_self]

theorem flagComp_ne (n : ℕ) (ρ : BarFlag S n) (q : ℤ) (m : ℕ) (σ : BarFlag S m)
    (a : (flagValue G σ).X (q + (m : ℤ))) (h : ∀ e : m = n, ¬ HEq σ ρ) :
    flagComp G n ρ q (flagSumIn G m q (flagIn G m (q + (m : ℤ)) σ a)) = 0 := by
  unfold flagComp flagSumIn flagIn
  rw [LinearMap.comp_apply]
  by_cases e : m = n
  · subst e
    rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg]
    exact fun h' => h rfl (heq_of_eq h')
  · rw [DirectSum.component.of, dif_neg e, map_zero]

end Comp

/-! ## The lattice path flags determine their data -/

theorem path_surj {p q : ℕ} (π : LatticePath p q) (f : Fin (p + 1) × Fin (q + 1) → ℕ)
    (N : ℕ) (h0 : f (π.pos 0) = 0) (hN : f (π.pos (Fin.last (p + q))) = N)
    (hstep : ∀ k : Fin (p + q), f (π.pos k.succ) ≤ f (π.pos k.castSucc) + 1) (i : ℕ)
    (hi : i ≤ N) : ∃ k, f (π.pos k) = i := by
  have key : ∀ (n : ℕ) (hn : n < p + q + 1) (i : ℕ), i ≤ f (π.pos ⟨n, hn⟩) →
      ∃ k, f (π.pos k) = i := by
    intro n
    induction n with
    | zero =>
      intro hn i hi
      have : (⟨0, hn⟩ : Fin (p + q + 1)) = 0 := rfl
      rw [this, h0] at hi
      exact ⟨0, by omega⟩
    | succ n ih =>
      intro hn i hi
      have hn' : n < p + q := by omega
      have hs := hstep ⟨n, hn'⟩
      by_cases h : i ≤ f (π.pos ⟨n, by omega⟩)
      · exact ih (by omega) i h
      · refine ⟨⟨n + 1, hn⟩, ?_⟩
        have e1 : (⟨n, hn'⟩ : Fin (p + q)).succ = ⟨n + 1, hn⟩ := rfl
        have e2 : (⟨n, hn'⟩ : Fin (p + q)).castSucc = ⟨n, by omega⟩ := rfl
        rw [e1, e2] at hs
        omega
  exact key (p + q) (Nat.lt_succ_self _) i (by
    have : (⟨p + q, Nat.lt_succ_self _⟩ : Fin (p + q + 1)) = Fin.last (p + q) := rfl
    rw [this, hN]
    exact hi)

theorem path_surj_fst {p q : ℕ} (π : LatticePath p q) (i : Fin (p + 1)) :
    ∃ k, (π.pos k).1 = i := by
  obtain ⟨k, hk⟩ := path_surj π (fun x => x.1.val) p (by simp only [π.start]; rfl)
    (by simp only [π.stop]; rfl) (fun k => by
      rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> omega) i.val
    (Nat.le_of_lt_succ i.isLt)
  exact ⟨k, Fin.ext hk⟩

theorem path_surj_snd {p q : ℕ} (π : LatticePath p q) (i : Fin (q + 1)) :
    ∃ k, (π.pos k).2 = i := by
  obtain ⟨k, hk⟩ := path_surj π (fun x => x.2.val) q (by simp only [π.start]; rfl)
    (by simp only [π.stop]; rfl) (fun k => by
      rcases π.step k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> omega) i.val
    (Nat.le_of_lt_succ i.isLt)
  exact ⟨k, Fin.ext hk⟩

section Flag

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

theorem flag_data {p q p' q' : ℕ} (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q)
    (π' : LatticePath p' q') (σ' : BarFlag S p') (τ' : BarFlag T q') (hn : p' + q' = p + q)
    (h : HEq (π'.flag σ' τ') (π.flag σ τ)) : p' = p ∧ q' = q := by
  have h' : Set.range (fun k => π'.flag σ' τ' k) = Set.range (fun k => π.flag σ τ k) := by
    revert h
    generalize π'.flag σ' τ' = a
    generalize π.flag σ τ = b
    revert a
    rw [hn]
    intro a h
    rw [eq_of_heq h]
  have r1 : ∀ {a b : ℕ} (π : LatticePath a b) (σ : BarFlag S a) (τ : BarFlag T b),
      Prod.fst '' Set.range (fun k => π.flag σ τ k) = Set.range σ := by
    intro a b π σ τ
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := path_surj_fst π i
      exact ⟨_, ⟨k, rfl⟩, congrArg σ hk⟩
  have r2 : ∀ {a b : ℕ} (π : LatticePath a b) (σ : BarFlag S a) (τ : BarFlag T b),
      Prod.snd '' Set.range (fun k => π.flag σ τ k) = Set.range τ := by
    intro a b π σ τ
    ext x
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := path_surj_snd π i
      exact ⟨_, ⟨k, rfl⟩, congrArg τ hk⟩
  have e1 : Set.range σ' = Set.range σ := by rw [← r1 π' σ' τ', ← r1 π σ τ, h']
  have e2 : Set.range τ' = Set.range τ := by rw [← r2 π' σ' τ', ← r2 π σ τ, h']
  have card : ∀ {X : Type} [PartialOrder X] [Fintype X] {m : ℕ} (f : BarFlag X m),
      (Set.range f).ncard = m + 1 := by
    intro X _ _ m f
    rw [← Set.image_univ, Set.ncard_image_of_injective _ f.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have c1 := congrArg Set.ncard e1
  have c2 := congrArg Set.ncard e2
  rw [card, card] at c1 c2
  omega

theorem flag_data_eq {p q : ℕ} (π π' : LatticePath p q) (σ σ' : BarFlag S p)
    (τ τ' : BarFlag T q) (h : π'.flag σ' τ' = π.flag σ τ) : σ' = σ ∧ τ' = τ ∧ π' = π := by
  have hk : ∀ k, σ' (π'.pos k).1 = σ (π.pos k).1 ∧ τ' (π'.pos k).2 = τ (π.pos k).2 := by
    intro k
    have := DFunLike.congr_fun h k
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have e1 : σ' = σ := by
    have : Set.range σ' = Set.range σ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_fst π' i
        exact ⟨_, (hk k).1.symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_fst π i
        exact ⟨_, (hk k).1⟩
    exact DFunLike.coe_injective ((StrictMono.range_inj σ'.strictMono σ.strictMono).1 this)
  have e2 : τ' = τ := by
    have : Set.range τ' = Set.range τ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_snd π' i
        exact ⟨_, (hk k).2.symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := path_surj_snd π i
        exact ⟨_, (hk k).2⟩
    exact DFunLike.coe_injective ((StrictMono.range_inj τ'.strictMono τ.strictMono).1 this)
  refine ⟨e1, e2, ?_⟩
  subst e1 e2
  have : π'.pos = π.pos := by
    funext k
    exact Prod.ext (σ'.injective (hk k).1) (τ'.injective (hk k).2)
  cases π
  cases π'
  cases this
  rfl

end Flag

/-! ## The coefficient of the Eilenberg–Zilber map -/

section Coeff

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
  (F : Diagram R S) (G : Diagram R T)

theorem flagSum_induction' {q : ℤ} {motive : flagSum F q → Prop} (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (gen : ∀ (p : ℕ) (σ : BarFlag S p) (x : (flagValue F σ).X (q + (p : ℤ))),
      motive (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ x))) (z : flagSum F q) : motive z := by
  induction z using DirectSum.induction_on with
  | H_zero => exact zero
  | H_basic p y =>
    induction y using DirectSum.induction_on with
    | H_zero =>
      rw [map_zero]
      exact zero
    | H_basic σ x => exact gen p σ x
    | H_plus a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
  | H_plus a b ha hb => exact add _ _ ha hb

/-- On the flag of the lattice path `π` over `σ`, `τ`, the Eilenberg–Zilber map of `x ⊗ y`
is the `π`-term applied to the coefficients of `x` on `σ` and of `y` on `τ`. -/
theorem flagComp_ezBilin (n i j : ℤ) (h : i + j = n) {p q : ℕ} (π : LatticePath p q)
    (σ : BarFlag S p) (τ : BarFlag T q) (x : flagSum F i) (y : flagSum G j) :
    flagComp (F.tensor G) (p + q) (π.flag σ τ) n (ezBilin F G n i j h x y) =
      (exchangeSign R (parityOf i) (parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
        ((π.embed F G σ τ).f (n + ((p + q : ℕ) : ℤ))).hom
          (tensorIn (flagValue F σ) (flagValue G τ) (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ))
            (j + (q : ℤ)) (by omega) (flagComp F p σ i x ⊗ₜ[R] flagComp G q τ j y)) := by
  induction x using flagSum_induction' F with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, smul_add]
    rw [ha, hb]
  | gen p' σ' a =>
    induction y using flagSum_induction' G with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, smul_zero]
    | add b c hb hc =>
      simp only [map_add, TensorProduct.tmul_add, smul_add]
      rw [hb, hc]
    | gen q' τ' b =>
      rw [ezBilin_gen]
      by_cases hc : ∃ (e1 : p' = p) (e2 : q' = q), HEq σ' σ ∧ HEq τ' τ
      · obtain ⟨rfl, rfl, hσ, hτ⟩ := hc
        obtain rfl := eq_of_heq hσ
        obtain rfl := eq_of_heq hτ
        rw [flagComp_self, flagComp_self]
        unfold ezTerm
        rw [LinearMap.sum_apply, map_sum, map_sum]
        rw [Finset.sum_eq_single π]
        · rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
            flagComp_self]
          rfl
        · intro π' _ hne
          rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
            flagComp_ne, smul_zero]
          intro _ hh
          exact hne (flag_data_eq π π' σ' σ' τ' τ' (eq_of_heq hh)).2.2
        · exact fun hh => absurd (Finset.mem_univ π) hh
      · have h0 : flagComp F p σ i (flagSumIn F p' i (flagIn F p' (i + (p' : ℤ)) σ' a)) ⊗ₜ[R]
            flagComp G q τ j (flagSumIn G q' j (flagIn G q' (j + (q' : ℤ)) τ' b)) = 0 := by
          by_cases h1 : ∃ _ : p' = p, HEq σ' σ
          · have h2 : ¬ ∃ _ : q' = q, HEq τ' τ := fun ⟨e2, hτ⟩ =>
              hc ⟨h1.1, e2, h1.2, hτ⟩
            rw [flagComp_ne G q τ j q' τ' b (fun e hh => h2 ⟨e, hh⟩), TensorProduct.tmul_zero]
          · rw [flagComp_ne F p σ i p' σ' a (fun e hh => h1 ⟨e, hh⟩), TensorProduct.zero_tmul]
        simp only [h0, map_zero, smul_zero]
        unfold ezTerm
        rw [LinearMap.sum_apply, map_sum, map_sum]
        refine Finset.sum_eq_zero fun π' _ => ?_
        rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
          flagComp_ne, smul_zero]
        intro e hh
        obtain ⟨e1, e2⟩ := flag_data π σ τ π' σ' τ' e hh
        subst e1 e2
        obtain ⟨hσ, hτ, _⟩ := flag_data_eq π π' σ σ' τ τ' (eq_of_heq hh)
        exact hc ⟨rfl, rfl, heq_of_eq hσ, heq_of_eq hτ⟩

end Coeff

end ImplicitAtlas.Full.FA.AugBoundaryProd
end
