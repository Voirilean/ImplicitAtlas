import ImplicitAtlas.Specs.Full.HA.HomotopyTensor


/-!
# Column calculus for the total complex of a homotopy diagram

Pardon, arXiv:1309.2370, Definition A.7.2 and the stalk computation in the proof of
Lemma A.8.2.  Instead of the spectral sequence of the column filtration, cocycles are
reduced column by column, and the degree zero row is contracted by appending the maximal
element of the support poset to a chain.
-/

open CategoryTheory
open scoped Classical DirectSum
noncomputable section

namespace ImplicitAtlas.Full.HA.PureGluingProof

variable {R : Type} [CommRing R]

/-- Every degree `b` cocycle is a boundary. -/
def Ex (C : CochainComplex (ModuleCat.{0} R) ℤ) (b : ℤ) : Prop :=
  ∀ z : C.X b, C.d b (b + 1) z = 0 → ∃ y : C.X (b - 1), C.d (b - 1) b y = z

theorem Ex_of_succ (C : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ)
    (h : ∀ z : C.X (a + 1), C.d (a + 1) (a + 1 + 1) z = 0 →
      ∃ y : C.X a, C.d a (a + 1) y = z) : Ex C (a + 1) := by
  intro z hz
  have key : ∀ a' : ℤ, a' = a → ∃ y : C.X a', C.d a' (a + 1) y = z := by
    rintro _ rfl
    exact h z hz
  exact key (a + 1 - 1) (by ring)

variable {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S)

instance finiteFlag (p : ℕ) : Finite (BarFlag S p) :=
  Finite.of_injective (fun σ => (σ : Fin (p + 1) → S)) DFunLike.coe_injective

/-- The component of a total cochain in column `p`. -/
def col (p : ℕ) (q : ℤ) : flagSum F q →ₗ[R] flagColumn F p (q + (p : ℤ)) :=
  DirectSum.component R ℕ (fun r => flagColumn F r (q + (r : ℤ))) p

/-- The component of a column cochain on a chain. -/
def cmp (p : ℕ) (a : ℤ) (σ : BarFlag S p) : flagColumn F p a →ₗ[R] (flagValue F σ).X a :=
  DirectSum.component R (BarFlag S p) (fun τ => ↥((flagValue F τ).X a)) σ

theorem col_in (p : ℕ) (q : ℤ) (w : flagColumn F p (q + (p : ℤ))) :
    col F p q (flagSumIn F p q w) = w := by
  rw [col, flagSumIn, DirectSum.component.of, dif_pos rfl]

theorem col_in_ne {p r : ℕ} (h : r ≠ p) (q : ℤ) (w : flagColumn F r (q + (r : ℤ))) :
    col F p q (flagSumIn F r q w) = 0 := by
  rw [col, flagSumIn, DirectSum.component.of, dif_neg h]

theorem col_ext {q : ℤ} {x y : flagSum F q} (h : ∀ p, col F p q x = col F p q y) : x = y :=
  DirectSum.ext_component R h

theorem cmp_in (p : ℕ) (a : ℤ) (σ : BarFlag S p) (w : (flagValue F σ).X a) :
    cmp F p a σ (flagIn F p a σ w) = w := by
  rw [cmp, flagIn, DirectSum.component.of, dif_pos rfl]

theorem cmp_in_ne {p : ℕ} {a : ℤ} {σ τ : BarFlag S p} (h : τ ≠ σ) (w : (flagValue F τ).X a) :
    cmp F p a σ (flagIn F p a τ w) = 0 := by
  rw [cmp, flagIn, DirectSum.component.of, dif_neg h]

theorem cmp_ext {p : ℕ} {a : ℤ} {x y : flagColumn F p a} (h : ∀ σ, cmp F p a σ x = cmp F p a σ y) :
    x = y :=
  DirectSum.ext_component R h

theorem sum_in {p : ℕ} {a : ℤ} [Fintype (BarFlag S p)] (w : flagColumn F p a) :
    ∑ σ, flagIn F p a σ (cmp F p a σ w) = w := by
  refine cmp_ext F fun τ => ?_
  rw [map_sum, Finset.sum_eq_single τ]
  · exact cmp_in F p a τ _
  · intro σ _ h
    exact cmp_in_ne F h _
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cmp_internal (p : ℕ) (a b : ℤ) (σ : BarFlag S p) (w : flagColumn F p a) :
    cmp F p b σ (flagInternal F p a b w) = (flagValue F σ).d a b (cmp F p a σ w) := by
  have key : (cmp F p b σ).comp (flagInternal F p a b) =
      ((flagValue F σ).d a b).hom.comp (cmp F p a σ) := by
    refine DirectSum.linearMap_ext R fun τ => LinearMap.ext fun y => ?_
    change cmp F p b σ (flagInternal F p a b (flagIn F p a τ y)) =
      (flagValue F σ).d a b (cmp F p a σ (flagIn F p a τ y))
    rw [flagInternal_in]
    by_cases h : τ = σ
    · subst h
      rw [cmp_in, cmp_in]
    · rw [cmp_in_ne F h, cmp_in_ne F h, map_zero]
  exact LinearMap.congr_fun key w

/-- Termwise exact cochains of a column are exact. -/
theorem exact_of_cmp (p : ℕ) (a b : ℤ) (w : flagColumn F p b)
    (h : ∀ σ : BarFlag S p, ∃ v : (flagValue F σ).X a, (flagValue F σ).d a b v = cmp F p b σ w) :
    ∃ s : flagColumn F p a, flagInternal F p a b s = w := by
  haveI := Fintype.ofFinite (BarFlag S p)
  choose v hv using h
  refine ⟨∑ σ, flagIn F p a σ (v σ), ?_⟩
  rw [map_sum]
  simp_rw [flagInternal_in, hv]
  exact sum_in F w

theorem internal_exact (p : ℕ) {a b c : ℤ} (ha : a + 1 = b) (hc : b + 1 = c)
    (hex : ∀ σ : BarFlag S p, Ex (flagValue F σ) b) (w : flagColumn F p b)
    (hw : flagInternal F p b c w = 0) : ∃ s : flagColumn F p a, flagInternal F p a b s = w := by
  obtain rfl : a = b - 1 := by omega
  subst hc
  refine exact_of_cmp F p _ _ w fun σ => hex σ _ ?_
  rw [← cmp_internal, hw, map_zero]

/-- The total differential in column `p`. -/
theorem col_barD (q : ℤ) (z : flagSum F q) (p : ℕ) :
    col F p (q + 1) (flagD F q z) =
      flagHStep F p (flag_succ_eq q p) (col F (p + 1) q z) +
        (-1 : R) ^ p • flagInternal F p (q + (p : ℤ)) (q + 1 + (p : ℤ)) (col F p q z) := by
  have key : (col F p (q + 1)).comp (flagD F q) =
      (flagHStep F p (flag_succ_eq q p)).comp (col F (p + 1) q) +
        ((-1 : R) ^ p • flagInternal F p (q + (p : ℤ)) (q + 1 + (p : ℤ))).comp (col F p q) := by
    refine DirectSum.linearMap_ext R fun r => LinearMap.ext fun y => ?_
    change col F p (q + 1) (flagD F q (flagSumIn F r q y)) =
      flagHStep F p (flag_succ_eq q p) (col F (p + 1) q (flagSumIn F r q y)) +
        (-1 : R) ^ p • flagInternal F p (q + (p : ℤ)) (q + 1 + (p : ℤ))
          (col F p q (flagSumIn F r q y))
    rw [flagD, LinearMap.add_apply, map_add, flagVer_in, map_smul]
    cases r with
    | zero =>
      rw [flagHor_in_zero, map_zero, zero_add, col_in_ne F (by omega : (0 : ℕ) ≠ p + 1),
        map_zero, zero_add]
      by_cases h : p = 0
      · subst h
        rw [col_in, col_in]
      · rw [col_in_ne F (Ne.symm h), col_in_ne F (Ne.symm h), map_zero, smul_zero, smul_zero]
    | succ r =>
      rw [flagHor_in_succ]
      by_cases h : r = p
      · subst h
        rw [col_in, col_in_ne F (by omega : r + 1 ≠ r), col_in_ne F (by omega : r + 1 ≠ r),
          col_in, map_zero, smul_zero, smul_zero]
      · rw [col_in_ne F h, zero_add, col_in_ne F (by omega : r + 1 ≠ p + 1), map_zero, zero_add]
        by_cases h' : r + 1 = p
        · subst h'
          rw [col_in, col_in]
        · rw [col_in_ne F h', col_in_ne F h', map_zero, smul_zero, smul_zero]
  exact LinearMap.congr_fun key z

theorem col_card (q : ℤ) (z : flagSum F q) (p : ℕ) (h : Fintype.card S ≤ p) :
    col F p q z = 0 := by
  refine cmp_ext F fun σ => ?_
  have h' := Fintype.card_le_of_injective σ σ.injective
  rw [Fintype.card_fin] at h'
  omega

/-- Removal of the columns `p ≥ m` when the summands are exact there. -/
theorem reduce (q : ℤ) (m k : ℕ)
    (hex : ∀ p, m ≤ p → p < m + k → ∀ σ : BarFlag S p, Ex (flagValue F σ) (q + 1 + (p : ℤ)))
    (y : flagSum F (q + 1)) (hN : ∀ p, m + k ≤ p → col F p (q + 1) y = 0)
    (hD : ∀ p, m ≤ p → col F p (q + 1 + 1) (flagD F (q + 1) y) = 0) :
    ∃ s : flagSum F q, ∀ p, m ≤ p → col F p (q + 1) (y - flagD F q s) = 0 := by
  induction k generalizing y with
  | zero =>
    exact ⟨0, fun p hp => by
      rw [map_zero, sub_zero]
      exact hN p (by omega)⟩
  | succ k ih =>
    have hP := hD (m + k) (by omega)
    rw [col_barD, hN (m + k + 1) (by omega), map_zero, zero_add] at hP
    have hw := (IsUnit.smul_eq_zero ((isUnit_one.neg : IsUnit (-1 : R)).pow _)).mp hP
    obtain ⟨w, hw'⟩ := internal_exact F (m + k) (a := q + ((m + k : ℕ) : ℤ)) (by ring) (by ring)
      (hex (m + k) (by omega) (by omega)) _ hw
    have hDt : ∀ p, m + k ≤ p →
        col F p (q + 1) (y - flagD F q (flagSumIn F (m + k) q ((-1 : R) ^ (m + k) • w))) = 0 := by
      intro p hp
      rw [map_sub, col_barD, col_in_ne F (by omega : m + k ≠ p + 1), map_zero, zero_add]
      by_cases h : p = m + k
      · subst h
        rw [col_in, map_smul, smul_smul, ← mul_pow, hw']
        simp
      · rw [col_in_ne F (Ne.symm h), map_zero, smul_zero, sub_zero]
        exact hN p (by omega)
    obtain ⟨s, hs⟩ := ih (fun p h1 h2 => hex p h1 (by omega)) _ hDt
      (fun p hp => by
        rw [map_sub, flagD_sq, sub_zero]
        exact hD p hp)
    refine ⟨flagSumIn F (m + k) q ((-1 : R) ^ (m + k) • w) + s, fun p hp => ?_⟩
    rw [map_add, ← sub_sub]
    exact hs p hp

/-! ## The support poset -/

/-- The data of the diagram at a point `x`: `P` is the set of indices whose open set
contains `x`. -/
structure Local (P : Set S) : Prop where
  convex : ∀ a b c : S, a ≤ b → b ≤ c → a ∈ P → c ∈ P → b ∈ P
  top : P.Nonempty → ∃ M ∈ P, ∀ a ∈ P, a ≤ M
  zero : ∀ (a b : S) (h : a ≤ b), ¬ (a ∈ P ∧ b ∈ P) →
    ∀ z : (F.obj a b h).X 0, (F.obj a b h).d 0 1 z = 0 →
      ∃ y : (F.obj a b h).X (-1), (F.obj a b h).d (-1) 0 y = z
  surj : ∀ (a b c d : S) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b),
    a ∈ P → b ∈ P → c ∈ P → d ∈ P →
    ∀ w : (F.obj c d i).X 0, (F.obj c d i).d 0 1 w = 0 →
      ∃ u : (F.obj a b h).X 0, (F.obj a b h).d 0 1 u = 0 ∧
        ∃ v : (F.obj c d i).X (-1), (F.map h i l r).f 0 u = w + (F.obj c d i).d (-1) 0 v
  inj : ∀ (a b c d : S) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b),
    a ∈ P → b ∈ P → c ∈ P → d ∈ P →
    ∀ u : (F.obj a b h).X 0, (F.obj a b h).d 0 1 u = 0 →
      (∃ v : (F.obj c d i).X (-1), (F.obj c d i).d (-1) 0 v = (F.map h i l r).f 0 u) →
      ∃ v : (F.obj a b h).X (-1), (F.obj a b h).d (-1) 0 v = u

/-- Chains of the support poset ending at `M`. -/
def Good (P : Set S) (M : S) {m : ℕ} (σ : BarFlag S m) : Prop := σ (Fin.last m) = M ∧ σ 0 ∈ P

/-- Degree zero column cocycles supported on good chains. -/
def goodE (P : Set S) (M : S) (m : ℕ) : Submodule R (flagColumn F m 0) :=
  LinearMap.ker (flagInternal F m 0 1) ⊓
    ⨅ σ : {σ : BarFlag S m // ¬ Good P M σ}, LinearMap.ker (cmp F m 0 σ.1)

/-- Horizontal boundaries of cocycles plus internal boundaries. -/
def bdyR (m : ℕ) : Submodule R (flagColumn F m 0) :=
  (LinearMap.ker (flagInternal F (m + 1) 0 1)).map (flagHorizontal F m 0) ⊔
    LinearMap.range (flagInternal F m (-1) 0)

theorem goodE_cmp {P : Set S} {M : S} {m : ℕ} {e : flagColumn F m 0} (he : e ∈ goodE F P M m)
    (σ : BarFlag S m) (h : ¬ Good P M σ) : cmp F m 0 σ e = 0 :=
  (Submodule.mem_iInf _).1 he.2 ⟨σ, h⟩

theorem in_goodE {P : Set S} {M : S} {m : ℕ} (σ : BarFlag S m) (hσ : Good P M σ)
    (x : (flagValue F σ).X 0) (hx : (flagValue F σ).d 0 1 x = 0) :
    flagIn F m 0 σ x ∈ goodE F P M m := by
  refine ⟨?_, (Submodule.mem_iInf _).2 fun τ => ?_⟩
  · show flagInternal F m 0 1 (flagIn F m 0 σ x) = 0
    rw [flagInternal_in, hx, map_zero]
  · exact cmp_in_ne F (fun h => τ.2 (by rw [← h]; exact hσ)) _

theorem face_cocycle {m : ℕ} (σ : BarFlag S (m + 1)) (i : Fin (m + 2)) (x : (flagValue F σ).X 0)
    (hx : (flagValue F σ).d 0 1 x = 0) :
    (flagValue F (flagFace σ i)).d 0 1 ((flagFaceMap F σ i).f 0 x) = 0 := by
  rw [flagFaceMap_comm, hx, map_zero]

/-- The vertex chain. -/
def vflag (a : S) : BarFlag S 0 :=
  OrderEmbedding.ofStrictMono (fun _ => a) fun i j h => absurd h (by
    have : i = j := Fin.ext (by omega)
    rw [this]
    exact lt_irrefl _)

omit [Fintype S] in
theorem vflag_eq (σ : BarFlag S 0) : σ = vflag (σ 0) :=
  DFunLike.ext _ _ fun i => by
    have : i = 0 := Fin.ext (by
      have := i.isLt
      simp only [Fin.val_zero]
      omega)
    rw [this]
    rfl

/-- Append a larger element to a chain. -/
def snoc {m : ℕ} (σ : BarFlag S m) (M : S) (h : σ (Fin.last m) < M) : BarFlag S (m + 1) :=
  OrderEmbedding.ofStrictMono (Fin.snoc (α := fun _ => S) (fun i => σ i) M) (by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (σ.monotone (Fin.le_last i)) h
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact σ.strictMono (Fin.castSucc_lt_castSucc_iff.1 hij))

omit [Fintype S] in
theorem snoc_castSucc {m : ℕ} (σ : BarFlag S m) (M : S) (h : σ (Fin.last m) < M)
    (i : Fin (m + 1)) : snoc σ M h i.castSucc = σ i :=
  Fin.snoc_castSucc (α := fun _ => S) M (fun i => σ i) i

omit [Fintype S] in
theorem snoc_last {m : ℕ} (σ : BarFlag S m) (M : S) (h : σ (Fin.last m) < M) :
    snoc σ M h (Fin.last (m + 1)) = M :=
  Fin.snoc_last (α := fun _ => S) M (fun i => σ i)

omit [Fintype S] in
theorem face_snoc_last {m : ℕ} (σ : BarFlag S m) (M : S) (h : σ (Fin.last m) < M) :
    flagFace (snoc σ M h) (Fin.last (m + 1)) = σ :=
  DFunLike.ext _ _ fun k => by
    show snoc σ M h ((Fin.last (m + 1)).succAbove k) = σ k
    rw [Fin.succAbove_last, snoc_castSucc]

omit [Fintype S] in
theorem face_last_entry {m : ℕ} (σ : BarFlag S (m + 1)) (i : Fin (m + 2))
    (hi : i ≠ Fin.last (m + 1)) : flagFace σ i (Fin.last m) = σ (Fin.last (m + 1)) := by
  show σ (i.succAbove (Fin.last m)) = σ (Fin.last (m + 1))
  rw [Fin.succAbove_ne_last_last hi]

theorem good_face_snoc {P : Set S} {M : S} (hP : Local F P) (hM : M ∈ P) {m : ℕ}
    (σ : BarFlag S m) (h : σ (Fin.last m) < M) (hσ : σ 0 ∈ P) (i : Fin (m + 1)) :
    Good P M (flagFace (snoc σ M h) i.castSucc) := by
  have h0 : snoc σ M h 0 = σ 0 := by
    have := snoc_castSucc σ M h 0
    rwa [Fin.castSucc_zero] at this
  refine ⟨?_, ?_⟩
  · rw [face_last_entry _ _ (Fin.castSucc_lt_last i).ne, snoc_last]
  · show snoc σ M h (i.castSucc.succAbove 0) ∈ P
    refine hP.convex (σ 0) _ M ?_ ?_ hσ hM
    · rw [← h0]
      exact (snoc σ M h).monotone (Fin.zero_le _)
    · conv_rhs => rw [← snoc_last σ M h]
      exact (snoc σ M h).monotone (Fin.le_last _)

theorem zero_in_bdy {P : Set S} (hP : Local F P) {m : ℕ} (σ : BarFlag S m)
    (hσ : ¬ (σ 0 ∈ P ∧ σ (Fin.last m) ∈ P)) (x : (flagValue F σ).X 0)
    (hx : (flagValue F σ).d 0 1 x = 0) :
    flagIn F m 0 σ x ∈ LinearMap.range (flagInternal F m (-1) 0) := by
  obtain ⟨v, hv⟩ := hP.zero _ _ (σ.monotone (Fin.zero_le _)) hσ x hx
  refine ⟨flagIn F m (-1) σ v, ?_⟩
  rw [flagInternal_in]
  exact congrArg _ hv

/-- Modulo boundaries every column cocycle is supported on chains ending at `M`. -/
theorem push {P : Set S} (hP : Local F P) {M : S} (hM : M ∈ P) (htop : ∀ a ∈ P, a ≤ M) (m : ℕ)
    (z : flagColumn F m 0) (hz : flagInternal F m 0 1 z = 0) :
    z ∈ goodE F P M m ⊔ bdyR F m := by
  haveI := Fintype.ofFinite (BarFlag S m)
  rw [← sum_in F z]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hx : (flagValue F σ).d 0 1 (cmp F m 0 σ z) = 0 := by
    rw [← cmp_internal, hz, map_zero]
  generalize cmp F m 0 σ z = x at hx ⊢
  by_cases hσ : σ 0 ∈ P ∧ σ (Fin.last m) ∈ P
  swap
  · exact Submodule.mem_sup_right (Submodule.mem_sup_right (zero_in_bdy F hP σ hσ x hx))
  by_cases hlast : σ (Fin.last m) = M
  · exact Submodule.mem_sup_left (in_goodE F σ ⟨hlast, hσ.1⟩ x hx)
  have hlt : σ (Fin.last m) < M := lt_of_le_of_ne (htop _ hσ.2) hlast
  have h0 : snoc σ M hlt 0 = σ 0 := by
    have := snoc_castSucc σ M hlt 0
    rwa [Fin.castSucc_zero] at this
  have hl : snoc σ M hlt (Fin.last (m + 1)) = M := snoc_last σ M hlt
  obtain ⟨u, hu, v, huv⟩ := hP.surj (snoc σ M hlt 0) (snoc σ M hlt (Fin.last (m + 1))) (σ 0)
    (σ (Fin.last m)) ((snoc σ M hlt).monotone (Fin.zero_le _)) (σ.monotone (Fin.zero_le _))
    h0.le (hl.symm ▸ hlt.le) (h0.symm ▸ hσ.1) (hl.symm ▸ hM) hσ.1 hσ.2 x hx
  have hface : flagIn F m 0 (flagFace (snoc σ M hlt) (Fin.last (m + 1)))
      ((flagFaceMap F (snoc σ M hlt) (Fin.last (m + 1))).f 0 u) =
      flagIn F m 0 σ (x + (flagValue F σ).d (-1) 0 v) := by
    refine (flagIn_map_congr F m 0 (face_snoc_last σ M hlt)
      ((snoc σ M hlt).monotone (Fin.zero_le _)) _ _ h0.le (hl.symm ▸ hlt.le) u).trans ?_
    exact congrArg _ huv
  have hh := flagHorizontal_in F m 0 (snoc σ M hlt) u
  rw [Fin.sum_univ_castSucc, hface, Fin.val_last] at hh
  set G := ∑ i : Fin (m + 1), (-1 : R) ^ (i.castSucc : ℕ) •
      flagIn F m 0 (flagFace (snoc σ M hlt) i.castSucc)
        ((flagFaceMap F (snoc σ M hlt) i.castSucc).f 0 u) with hG
  have hGmem : G ∈ goodE F P M m :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (in_goodE F _ (good_face_snoc F hP hM σ hlt hσ.1 i) _ (face_cocycle F _ _ u hu))
  have hsq : ((-1 : R) ^ (m + 1)) * ((-1 : R) ^ (m + 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  have key : flagIn F m 0 σ x =
      -((-1 : R) ^ (m + 1) • G) +
        (flagHorizontal F m 0 ((-1 : R) ^ (m + 1) • flagIn F (m + 1) 0 (snoc σ M hlt) u) +
          flagInternal F m (-1) 0 (-flagIn F m (-1) σ v)) := by
    rw [map_smul, hh, map_neg, flagInternal_in, smul_add, smul_smul, hsq, one_smul, map_add]
    abel
  rw [key]
  refine Submodule.add_mem_sup (Submodule.neg_mem _ (Submodule.smul_mem _ _ hGmem))
    (Submodule.add_mem_sup (Submodule.mem_map_of_mem ?_) (LinearMap.mem_range_self _ _))
  show flagInternal F (m + 1) 0 1 ((-1 : R) ^ (m + 1) • flagIn F (m + 1) 0 (snoc σ M hlt) u) = 0
  have : (flagValue F (snoc σ M hlt)).d 0 1 u = 0 := hu
  rw [map_smul, flagInternal_in, this, map_zero, smul_zero]

/-- A good component is exact as soon as the corresponding face component of the
horizontal differential is. -/
theorem good_exact {P : Set S} (hP : Local F P) {M : S} (hM : M ∈ P) (n : ℕ)
    (e : flagColumn F (n + 1) 0) (he : e ∈ goodE F P M (n + 1)) (σ : BarFlag S (n + 1))
    (hσ : Good P M σ) (y : (flagValue F (flagFace σ (Fin.last (n + 1)))).X (-1))
    (hy : cmp F n 0 (flagFace σ (Fin.last (n + 1))) (flagHorizontal F n 0 e) =
      (flagValue F (flagFace σ (Fin.last (n + 1)))).d (-1) 0 y) :
    ∃ v : (flagValue F σ).X (-1), (flagValue F σ).d (-1) 0 v = cmp F (n + 1) 0 σ e := by
  haveI := Fintype.ofFinite (BarFlag S (n + 1))
  have hlt : flagFace σ (Fin.last (n + 1)) (Fin.last n) < M := by
    show σ ((Fin.last (n + 1)).succAbove (Fin.last n)) < M
    rw [Fin.succAbove_last, ← hσ.1]
    exact σ.strictMono (Fin.castSucc_lt_last _)
  have hne : ∀ (σ' : BarFlag S (n + 1)), σ' (Fin.last (n + 1)) = M → ∀ i : Fin (n + 2),
      flagFace σ' i = flagFace σ (Fin.last (n + 1)) → i = Fin.last (n + 1) ∧ σ' = σ := by
    intro σ' h' i h
    have hi : i = Fin.last (n + 1) := by
      by_contra hi
      have := DFunLike.congr_fun h (Fin.last n)
      rw [face_last_entry σ' i hi, h'] at this
      exact hlt.ne this.symm
    refine ⟨hi, DFunLike.ext _ _ fun k => ?_⟩
    subst hi
    induction k using Fin.lastCases with
    | last => rw [h', hσ.1]
    | cast k =>
      have := DFunLike.congr_fun h k
      change σ' ((Fin.last (n + 1)).succAbove k) = σ ((Fin.last (n + 1)).succAbove k) at this
      rwa [Fin.succAbove_last] at this
  have hcomp : cmp F n 0 (flagFace σ (Fin.last (n + 1))) (flagHorizontal F n 0 e) =
      (-1 : R) ^ (n + 1) •
        (flagFaceMap F σ (Fin.last (n + 1))).f 0 (cmp F (n + 1) 0 σ e) := by
    conv_lhs => rw [← sum_in F e]
    rw [map_sum, map_sum, Finset.sum_eq_single σ]
    · rw [flagHorizontal_in, map_sum, Finset.sum_eq_single (Fin.last (n + 1))]
      · rw [map_smul, cmp_in, Fin.val_last]
      · intro i _ hi
        rw [map_smul, cmp_in_ne F (fun h => hi (hne σ hσ.1 i h).1), smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro σ' _ hσ'
      by_cases hg : Good P M σ'
      · rw [flagHorizontal_in, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, cmp_in_ne F (fun h => hσ' (hne σ' hg.1 i h).2), smul_zero]
      · rw [goodE_cmp F he σ' hg, map_zero, map_zero, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h0 : flagFace σ (Fin.last (n + 1)) 0 = σ 0 := by
    show σ ((Fin.last (n + 1)).succAbove 0) = σ 0
    rw [Fin.succAbove_last, Fin.castSucc_zero]
  have hcP : flagFace σ (Fin.last (n + 1)) (Fin.last n) ∈ P := by
    refine hP.convex (σ 0) _ M ?_ hlt.le hσ.2 hM
    rw [← h0]
    exact (flagFace σ (Fin.last (n + 1))).monotone (Fin.zero_le _)
  have hsq : ((-1 : R) ^ (n + 1)) * ((-1 : R) ^ (n + 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  refine hP.inj (σ 0) (σ (Fin.last (n + 1))) (flagFace σ (Fin.last (n + 1)) 0)
    (flagFace σ (Fin.last (n + 1)) (Fin.last n)) (σ.monotone (Fin.zero_le _))
    ((flagFace σ (Fin.last (n + 1))).monotone (Fin.zero_le _))
    (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.le_last _))
    hσ.2 (hσ.1.symm ▸ hM) (h0.symm ▸ hσ.2) hcP (cmp F (n + 1) 0 σ e) ?_
    ⟨(-1 : R) ^ (n + 1) • y, ?_⟩
  · show (flagValue F σ).d 0 1 (cmp F (n + 1) 0 σ e) = 0
    have hz : flagInternal F (n + 1) 0 1 e = 0 := he.1
    rw [← cmp_internal, hz, map_zero]
  · change (flagValue F (flagFace σ (Fin.last (n + 1)))).d (-1) 0 ((-1 : R) ^ (n + 1) • y) =
      (flagFaceMap F σ (Fin.last (n + 1))).f 0 (cmp F (n + 1) 0 σ e)
    rw [map_smul, ← hy, hcomp, smul_smul, hsq, one_smul]

/-- Exactness of the degree zero row in positive columns. -/
theorem contraction {P : Set S} (hP : Local F P) (n : ℕ) (z : flagColumn F (n + 1) 0)
    (hz : flagInternal F (n + 1) 0 1 z = 0) (y : flagColumn F n (-1))
    (hy : flagHorizontal F n 0 z = flagInternal F n (-1) 0 y) : z ∈ bdyR F (n + 1) := by
  haveI := Fintype.ofFinite (BarFlag S (n + 1))
  by_cases hne : P.Nonempty
  swap
  · rw [← sum_in F z]
    refine Submodule.sum_mem _ fun σ _ => Submodule.mem_sup_right
      (zero_in_bdy F hP σ (fun h => hne ⟨_, h.1⟩) _ ?_)
    rw [← cmp_internal, hz, map_zero]
  obtain ⟨M, hM, htop⟩ := hP.top hne
  obtain ⟨e, he, r, hr, hzer⟩ := Submodule.mem_sup.1 (push F hP hM htop (n + 1) z hz)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hr
  obtain ⟨u, _, rfl⟩ := Submodule.mem_map.1 ha
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hb
  have hhe : flagHorizontal F n 0 e =
      flagInternal F n (-1) 0 (y - flagHorizontal F n (-1) v) := by
    have := congrArg (flagHorizontal F n 0) hzer
    rw [← hab, map_add, map_add, flagHorizontal_sq, zero_add, hy,
      ← flagInternal_flagHorizontal] at this
    rw [map_sub]
    exact eq_sub_of_add_eq this
  have hexe : ∃ s : flagColumn F (n + 1) (-1), flagInternal F (n + 1) (-1) 0 s = e := by
    refine exact_of_cmp F (n + 1) (-1) 0 e fun σ => ?_
    by_cases hg : Good P M σ
    · exact good_exact F hP hM n e he σ hg
        (cmp F n (-1) (flagFace σ (Fin.last (n + 1))) (y - flagHorizontal F n (-1) v))
        (by rw [hhe, cmp_internal])
    · exact ⟨0, by rw [map_zero, goodE_cmp F he σ hg]⟩
  rw [← hzer]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (LinearMap.mem_range.2 hexe)) hr

/-- The same statement with the internal degrees as variables. -/
theorem contraction' {P : Set S} (hP : Local F P) (n : ℕ) {b c ay av bu cu : ℤ} (hb : b = 0)
    (hc : c = 1) (hay : ay = -1) (hav : av = -1) (hbu : bu = 0) (hcu : cu = 1)
    (z : flagColumn F (n + 1) b) (hz : flagInternal F (n + 1) b c z = 0) (y : flagColumn F n ay)
    (hy : flagHorizontal F n b z = flagInternal F n ay b y) :
    ∃ (u : flagColumn F (n + 2) bu) (v : flagColumn F (n + 1) av),
      flagInternal F (n + 2) bu cu u = 0 ∧
        z = flagHStep F (n + 1) (hbu.trans hb.symm) u + flagInternal F (n + 1) av b v := by
  subst hb hc hay hav hbu hcu
  obtain ⟨a, ha, w, hw, hsum⟩ := Submodule.mem_sup.1 (contraction F hP n z hz y hy)
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 ha
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hw
  exact ⟨u, v, hu, hsum.symm⟩

/-! ## The stalk of the total complex -/

theorem kill_top {P : Set S} (hP : Local F P) (n : ℕ) (q : ℤ)
    (hq : q + 1 + ((n + 1 : ℕ) : ℤ) = 0) (z : flagSum F (q + 1))
    (hz : flagD F (q + 1) z = 0) (htop : ∀ p, n + 2 ≤ p → col F p (q + 1) z = 0) :
    ∃ s : flagSum F q, ∀ p, n + 1 ≤ p → col F p (q + 1) (z - flagD F q s) = 0 := by
  have h1 := col_barD F (q + 1) z (n + 1)
  rw [hz, map_zero, htop (n + 1 + 1) le_rfl, map_zero, zero_add] at h1
  have hw := (IsUnit.smul_eq_zero ((isUnit_one.neg : IsUnit (-1 : R)).pow _)).mp h1.symm
  have h2 := col_barD F (q + 1) z n
  rw [hz, map_zero] at h2
  have key : ∀ (b' : ℤ) (e : q + 1 + ((n + 1 : ℕ) : ℤ) = b'),
      0 = flagHStep F n e (col F (n + 1) (q + 1) z) +
        (-1 : R) ^ n • flagInternal F n (q + 1 + (n : ℤ)) b' (col F n (q + 1) z) →
      flagHorizontal F n (q + 1 + ((n + 1 : ℕ) : ℤ)) (col F (n + 1) (q + 1) z) =
        flagInternal F n (q + 1 + (n : ℤ)) (q + 1 + ((n + 1 : ℕ) : ℤ))
          (-((-1 : R) ^ n • col F n (q + 1) z)) := by
    intro b' e h
    subst e
    rw [map_neg, map_smul]
    exact eq_neg_of_add_eq_zero_left h.symm
  have hy := key _ (flag_succ_eq (q + 1) n) h2
  obtain ⟨u, v, hu, huv⟩ := contraction' F hP n (bu := q + ((n + 2 : ℕ) : ℤ))
    (cu := q + 1 + ((n + 2 : ℕ) : ℤ)) (av := q + ((n + 1 : ℕ) : ℤ)) hq
    (by push_cast at hq ⊢; omega) (by push_cast at hq ⊢; omega) (by push_cast at hq ⊢; omega)
    (by push_cast at hq ⊢; omega) (by push_cast at hq ⊢; omega)
    (col F (n + 1) (q + 1) z) hw _ hy
  set w : flagColumn F (n + 1) (q + ((n + 1 : ℕ) : ℤ)) := (-1 : R) ^ (n + 1) • v with hwdef
  set t : flagSum F q := flagSumIn F (n + 1 + 1) q u + flagSumIn F (n + 1) q w with htdef
  refine ⟨t, fun p hp => ?_⟩
  have hsq : ((-1 : R) ^ (n + 1)) * ((-1 : R) ^ (n + 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  have hcol : ∀ r, col F r q t =
      col F r q (flagSumIn F (n + 1 + 1) q u) + col F r q (flagSumIn F (n + 1) q w) :=
    fun r => map_add _ _ _
  rcases (show p = n + 1 ∨ p = n + 1 + 1 ∨ n + 3 ≤ p by omega) with rfl | rfl | h
  · have c₁ : col F (n + 1 + 1) q t = u := by
      rw [hcol, col_in, col_in_ne F (by omega : n + 1 ≠ n + 1 + 1), add_zero]
    have c₀ : col F (n + 1) q t = w := by
      rw [hcol, col_in, col_in_ne F (by omega : n + 1 + 1 ≠ n + 1), zero_add]
    rw [map_sub, col_barD, c₁, c₀, hwdef, map_smul, smul_smul, hsq, one_smul]
    exact sub_eq_zero.2 huv
  · have c₁ : col F (n + 1 + 1 + 1) q t = 0 := by
      rw [hcol, col_in_ne F (by omega : n + 1 + 1 ≠ n + 1 + 1 + 1),
        col_in_ne F (by omega : n + 1 ≠ n + 1 + 1 + 1), add_zero]
    have c₀ : col F (n + 1 + 1) q t = u := by
      rw [hcol, col_in, col_in_ne F (by omega : n + 1 ≠ n + 1 + 1), add_zero]
    have hu' : flagInternal F (n + 1 + 1) (q + ((n + 1 + 1 : ℕ) : ℤ))
        (q + 1 + ((n + 1 + 1 : ℕ) : ℤ)) u = 0 := hu
    rw [map_sub, col_barD, c₁, c₀, hu', map_zero, smul_zero, add_zero, sub_zero]
    exact htop _ le_rfl
  · have c₁ : col F (p + 1) q t = 0 := by
      rw [hcol, col_in_ne F (by omega : n + 1 + 1 ≠ p + 1),
        col_in_ne F (by omega : n + 1 ≠ p + 1), add_zero]
    have c₀ : col F p q t = 0 := by
      rw [hcol, col_in_ne F (by omega : n + 1 + 1 ≠ p), col_in_ne F (by omega : n + 1 ≠ p),
        add_zero]
    rw [map_sub, col_barD, c₁, c₀, map_zero, map_zero, smul_zero, add_zero, sub_zero]
    exact htop _ (by omega)

/-- The total complex has no cohomology outside degree zero at a point. -/
theorem stalk_acyclic {P : Set S} (hP : Local F P)
    (hne : ∀ (a b : S) (h : a ≤ b) (i : ℤ), i ≠ 0 → Ex (F.obj a b h) i) (i : ℤ) (hi : i ≠ 0) :
    Ex (totalDiagram F) i := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
  refine Ex_of_succ _ q fun (z : flagSum F (q + 1)) hz => ?_
  rw [totalDiagram_d] at hz
  change flagD F (q + 1) z = 0 at hz
  suffices h : ∃ s : flagSum F q, flagD F q s = z by
    obtain ⟨s, hs⟩ := h
    exact ⟨s, by rw [totalDiagram_d]; exact hs⟩
  have finish : ∀ s : flagSum F q, (∀ p, 0 ≤ p → col F p (q + 1) (z - flagD F q s) = 0) →
      flagD F q s = z := by
    intro s hs
    have : z - flagD F q s = 0 := col_ext F fun p => by rw [hs p (Nat.zero_le _), map_zero]
    exact (sub_eq_zero.1 this).symm
  have hclosed : ∀ s : flagSum F q, flagD F (q + 1) (z - flagD F q s) = 0 := fun s => by
    rw [map_sub, flagD_sq, sub_zero, hz]
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, q + 1 + ((n + 1 : ℕ) : ℤ) = 0 :=
      ⟨(-(q + 1) - 1).toNat, by push_cast; omega⟩
    have hn' : q + 1 + (n : ℤ) + 1 = 0 := by push_cast at hn; omega
    obtain ⟨s₁, h₁⟩ := reduce F q (n + 2) (Fintype.card S)
      (fun p hp _ σ => hne _ _ _ _ (by omega)) z
      (fun p hp => col_card F _ _ _ (by omega))
      (fun p _ => by rw [hz, map_zero])
    obtain ⟨s₂, h₂⟩ := kill_top F hP n q hn _ (hclosed s₁) h₁
    have e₂ : z - flagD F q s₁ - flagD F q s₂ = z - flagD F q (s₁ + s₂) := by
      rw [map_add, sub_sub]
    rw [e₂] at h₂
    obtain ⟨s₃, h₃⟩ := reduce F q 0 (n + 1)
      (fun p _ hp σ => hne _ _ _ _ (by omega)) _
      (fun p hp => h₂ p (by omega))
      (fun p _ => by rw [hclosed, map_zero])
    refine ⟨s₁ + s₂ + s₃, finish _ fun p hp => ?_⟩
    rw [map_add, ← sub_sub]
    exact h₃ p hp
  · obtain ⟨s, hs⟩ := reduce F q 0 (Fintype.card S)
      (fun p _ _ σ => hne _ _ _ _ (by omega)) z
      (fun p hp => col_card F _ _ _ (by omega))
      (fun p _ => by rw [hz, map_zero])
    exact ⟨s, finish s hs⟩

/-- The total complex is acyclic in degree `i` as soon as the columns are. -/
theorem total_ex (i : ℤ)
    (h : ∀ p, p < Fintype.card S → ∀ σ : BarFlag S p, Ex (flagValue F σ) (i + (p : ℤ))) :
    Ex (totalDiagram F) i := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
  refine Ex_of_succ _ q fun (z : flagSum F (q + 1)) hz => ?_
  rw [totalDiagram_d] at hz
  change flagD F (q + 1) z = 0 at hz
  obtain ⟨s, hs⟩ := reduce F q 0 (Fintype.card S)
    (fun p _ hp σ => h p (by omega) σ) z
    (fun p hp => col_card F _ _ _ (by omega))
    (fun p _ => by rw [hz, map_zero])
  have : z - flagD F q s = 0 := col_ext F fun p => by rw [hs p (Nat.zero_le _), map_zero]
  refine ⟨s, ?_⟩
  rw [totalDiagram_d]
  exact (sub_eq_zero.1 this).symm

/-! ## The vertex inclusion on degree zero cohomology -/

theorem vertex_surj {P : Set S} (hP : Local F P) (σ : BarFlag S 0) (hσ : σ 0 ∈ P)
    (w : flagColumn F 0 0) (hw : flagInternal F 0 0 1 w = 0) :
    ∃ x : (flagValue F σ).X 0, (flagValue F σ).d 0 1 x = 0 ∧ w - flagIn F 0 0 σ x ∈ bdyR F 0 := by
  haveI := Fintype.ofFinite (BarFlag S 0)
  obtain ⟨M, hM, htop⟩ := hP.top ⟨_, hσ⟩
  obtain ⟨e, he, r, hr, hsum⟩ := Submodule.mem_sup.1 (push F hP hM htop 0 w hw)
  have heM : flagIn F 0 0 (vflag M) (cmp F 0 0 (vflag M) e) = e := by
    conv_rhs => rw [← sum_in F e]
    rw [Finset.sum_eq_single (vflag M)]
    · intro τ _ hτ
      rw [goodE_cmp F he τ, map_zero]
      intro hg
      apply hτ
      rw [vflag_eq τ]
      exact congrArg vflag hg.1
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hy : (flagValue F (vflag M)).d 0 1 (cmp F 0 0 (vflag M) e) = 0 := by
    have hz : flagInternal F 0 0 1 e = 0 := he.1
    rw [← cmp_internal, hz, map_zero]
  by_cases hσM : σ 0 = M
  · have hv : σ = vflag M := (vflag_eq σ).trans (congrArg vflag hσM)
    subst hv
    refine ⟨cmp F 0 0 (vflag M) e, hy, ?_⟩
    rw [heM, ← hsum, add_sub_cancel_left]
    exact hr
  have hlt : σ (Fin.last 0) < M := lt_of_le_of_ne (htop _ hσ) hσM
  have h0 : snoc σ M hlt 0 = σ 0 := by
    have := snoc_castSucc σ M hlt 0
    rwa [Fin.castSucc_zero] at this
  have hl : snoc σ M hlt (Fin.last 1) = M := snoc_last σ M hlt
  obtain ⟨u, hu, v, huv⟩ := hP.surj (snoc σ M hlt 0) (snoc σ M hlt (Fin.last 1)) M M
    ((snoc σ M hlt).monotone (Fin.zero_le _)) le_rfl (h0.le.trans hlt.le) hl.ge
    (h0.symm ▸ hσ) (hl.symm ▸ hM) hM hM (cmp F 0 0 (vflag M) e) hy
  have hface0 : flagFace (snoc σ M hlt) 0 = vflag M :=
    (vflag_eq _).trans (congrArg vflag (by
      show snoc σ M hlt ((0 : Fin 2).succAbove 0) = M
      rw [Fin.zero_succAbove]
      exact hl))
  have hA : flagIn F 0 0 (flagFace (snoc σ M hlt) 0)
      ((flagFaceMap F (snoc σ M hlt) 0).f 0 u) =
      flagIn F 0 0 (vflag M) (cmp F 0 0 (vflag M) e + (flagValue F (vflag M)).d (-1) 0 v) := by
    refine (flagIn_map_congr F 0 0 hface0
      ((snoc σ M hlt).monotone (Fin.zero_le _)) _ _ (h0.le.trans hlt.le) hl.ge u).trans ?_
    exact congrArg _ huv
  have h01 : snoc σ M hlt 0 ≤ σ (Fin.last 0) := h0.le
  have h02 : σ (Fin.last 0) ≤ snoc σ M hlt (Fin.last 1) := hl.symm ▸ hlt.le
  have hB : flagIn F 0 0 (flagFace (snoc σ M hlt) 1)
      ((flagFaceMap F (snoc σ M hlt) 1).f 0 u) =
      flagIn F 0 0 σ ((F.map ((snoc σ M hlt).monotone (Fin.zero_le _))
        (σ.monotone (Fin.zero_le _)) h0.le h02).f 0 u) :=
    flagIn_map_congr F 0 0 (face_snoc_last σ M hlt)
      ((snoc σ M hlt).monotone (Fin.zero_le _)) _ _ h0.le h02 u
  refine ⟨(F.map ((snoc σ M hlt).monotone (Fin.zero_le _))
    (σ.monotone (Fin.zero_le _)) h0.le h02).f 0 u, ?_, ?_⟩
  · have hu' : (flagValue F (snoc σ M hlt)).d 0 1 u = 0 := hu
    have hc := face_cocycle F (snoc σ M hlt) (Fin.last 1) u hu'
    have h1 : flagInternal F 0 0 1 (flagIn F 0 0 σ ((F.map ((snoc σ M hlt).monotone (Fin.zero_le _))
        (σ.monotone (Fin.zero_le _)) h0.le h02).f 0 u)) = 0 := by
      rw [← hB, flagInternal_in]
      exact (congrArg _ hc).trans (map_zero _)
    have h2 := congrArg (cmp F 0 1 σ) h1
    rwa [flagInternal_in, cmp_in, map_zero (cmp F 0 1 σ)] at h2
  have hh := flagHorizontal_in F 0 0 (snoc σ M hlt) u
  rw [Fin.sum_univ_two, hA, hB] at hh
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_add] at hh
  have key : w - flagIn F 0 0 σ ((F.map ((snoc σ M hlt).monotone (Fin.zero_le _))
        (σ.monotone (Fin.zero_le _)) h0.le h02).f 0 u) =
      (flagHorizontal F 0 0 (flagIn F 1 0 (snoc σ M hlt) u) +
        flagInternal F 0 (-1) 0 (-flagIn F 0 (-1) (vflag M) v)) + r := by
    rw [hh, map_neg, flagInternal_in, ← hsum, heM]
    abel
  rw [key]
  refine Submodule.add_mem _ (Submodule.add_mem_sup (Submodule.mem_map_of_mem ?_)
    (LinearMap.mem_range_self _ _)) hr
  show flagInternal F 1 0 1 (flagIn F 1 0 (snoc σ M hlt) u) = 0
  have hu' : (flagValue F (snoc σ M hlt)).d 0 1 u = 0 := hu
  rw [flagInternal_in, hu', map_zero]

theorem vertex_inj {P : Set S} (hP : Local F P) (σ : BarFlag S 0) (hσ : σ 0 ∈ P)
    (x : (flagValue F σ).X 0) (hx : (flagValue F σ).d 0 1 x = 0) (u : flagColumn F 1 0)
    (hu : flagInternal F 1 0 1 u = 0) (t : flagColumn F 0 (-1))
    (heq : flagHorizontal F 0 0 u + flagInternal F 0 (-1) 0 t = flagIn F 0 0 σ x) :
    ∃ v : (flagValue F σ).X (-1), (flagValue F σ).d (-1) 0 v = x := by
  haveI := Fintype.ofFinite (BarFlag S 1)
  obtain ⟨M, hM, htop⟩ := hP.top ⟨_, hσ⟩
  obtain ⟨e, he, r, hr, hsum⟩ := Submodule.mem_sup.1 (push F hP hM htop 1 u hu)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hr
  obtain ⟨u₂, _, rfl⟩ := Submodule.mem_map.1 ha
  obtain ⟨v₂, rfl⟩ := LinearMap.mem_range.1 hb
  obtain ⟨t', ht'⟩ : ∃ t' : flagColumn F 0 (-1),
      flagHorizontal F 0 0 e + flagInternal F 0 (-1) 0 t' = flagIn F 0 0 σ x := by
    refine ⟨t + flagHorizontal F 0 (-1) v₂, ?_⟩
    have hv : flagHorizontal F 0 0 (flagInternal F 1 (-1) 0 v₂) =
        flagInternal F 0 (-1) 0 (flagHorizontal F 0 (-1) v₂) :=
      (flagInternal_flagHorizontal F 0 (-1) 0 v₂).symm
    have hsq : flagHorizontal F 0 0 (flagHorizontal F 1 0 u₂) = 0 := flagHorizontal_sq F 0 0 u₂
    rw [← heq, ← hsum, ← hab, map_add, map_add, map_add, hsq, hv]
    abel
  -- components at vertex chains other than `σ` are exact
  have hexA : ∀ ρ : BarFlag S 1, Good P M ρ → ρ 0 ≠ σ 0 →
      ∃ v : (flagValue F ρ).X (-1), (flagValue F ρ).d (-1) 0 v = cmp F 1 0 ρ e := by
    intro ρ hρ hρ0
    have hκ : σ ≠ flagFace ρ (Fin.last 1) := by
      intro h
      apply hρ0
      have := DFunLike.congr_fun h 0
      change σ 0 = ρ ((Fin.last 1).succAbove 0) at this
      rw [Fin.succAbove_last, Fin.castSucc_zero] at this
      exact this.symm
    refine good_exact F hP hM 0 e he ρ hρ (-cmp F 0 (-1) (flagFace ρ (Fin.last 1)) t') ?_
    have h := congrArg (cmp F 0 0 (flagFace ρ (Fin.last 1))) ht'
    rw [map_add, cmp_internal, cmp_in_ne F hκ] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h
  have finish : ∀ t'' : flagColumn F 0 (-1), flagInternal F 0 (-1) 0 t'' = flagIn F 0 0 σ x →
      ∃ v : (flagValue F σ).X (-1), (flagValue F σ).d (-1) 0 v = x := by
    intro t'' h
    refine ⟨cmp F 0 (-1) σ t'', ?_⟩
    rw [← cmp_internal, h, cmp_in]
  have hgoodexact : ∀ e' : flagColumn F 1 0,
      (∀ ρ : BarFlag S 1, ∃ v : (flagValue F ρ).X (-1), (flagValue F ρ).d (-1) 0 v = cmp F 1 0 ρ e') →
      ∃ w : flagColumn F 0 (-1), flagInternal F 0 (-1) 0 w = flagHorizontal F 0 0 e' := by
    intro e' h
    obtain ⟨s, hs⟩ := exact_of_cmp F 1 (-1) 0 e' h
    exact ⟨flagHorizontal F 0 (-1) s, by rw [flagInternal_flagHorizontal, hs]⟩
  by_cases hσM : σ 0 = M
  · obtain ⟨w, hw⟩ := hgoodexact e fun ρ => by
      by_cases hg : Good P M ρ
      · refine hexA ρ hg fun h => ?_
        have hlt : ρ 0 < ρ (Fin.last 1) := ρ.strictMono (by decide)
        rw [hg.1, h, hσM] at hlt
        exact lt_irrefl _ hlt
      · exact ⟨0, by rw [map_zero, goodE_cmp F he ρ hg]⟩
    exact finish (w + t') (by rw [map_add, hw, ht'])
  have hlt : σ (Fin.last 0) < M := lt_of_le_of_ne (htop _ hσ) hσM
  have h0 : snoc σ M hlt 0 = σ 0 := by
    have := snoc_castSucc σ M hlt 0
    rwa [Fin.castSucc_zero] at this
  have hl : snoc σ M hlt (Fin.last 1) = M := snoc_last σ M hlt
  have hgood : Good P M (snoc σ M hlt) := ⟨hl, h0.symm ▸ hσ⟩
  have hy₀ : (flagValue F (snoc σ M hlt)).d 0 1 (cmp F 1 0 (snoc σ M hlt) e) = 0 := by
    have hz : flagInternal F 1 0 1 e = 0 := he.1
    rw [← cmp_internal, hz, map_zero]
  obtain ⟨w, hw⟩ := hgoodexact (e - flagIn F 1 0 (snoc σ M hlt) (cmp F 1 0 (snoc σ M hlt) e))
    fun ρ => by
      by_cases hρ : snoc σ M hlt = ρ
      · subst hρ
        exact ⟨0, by rw [map_zero, map_sub, cmp_in, sub_self]⟩
      rw [map_sub, cmp_in_ne F hρ, sub_zero]
      by_cases hg : Good P M ρ
      · refine hexA ρ hg fun h => hρ ?_
        refine DFunLike.ext _ _ fun k => ?_
        induction k using Fin.lastCases with
        | last => rw [hl, hg.1]
        | cast k =>
          have : k = 0 := Fin.ext (by
            have := k.isLt
            simp only [Fin.val_zero]
            omega)
          rw [this, Fin.castSucc_zero, h0, h]
      · exact ⟨0, by rw [map_zero, goodE_cmp F he ρ hg]⟩
  have ht'' : flagHorizontal F 0 0 (flagIn F 1 0 (snoc σ M hlt) (cmp F 1 0 (snoc σ M hlt) e)) +
      flagInternal F 0 (-1) 0 (w + t') = flagIn F 0 0 σ x := by
    rw [map_add, hw, map_sub, ← ht']
    abel
  have hcomp : ∃ v : (flagValue F (snoc σ M hlt)).X (-1),
      (flagValue F (snoc σ M hlt)).d (-1) 0 v = cmp F 1 0 (snoc σ M hlt) e := by
    have h1face : flagFace (snoc σ M hlt) 1 = σ := face_snoc_last σ M hlt
    have h00 : flagFace (snoc σ M hlt) 0 0 = M := by
      show snoc σ M hlt ((0 : Fin 2).succAbove 0) = M
      rw [Fin.zero_succAbove]
      exact hl
    have h0l : flagFace (snoc σ M hlt) 0 (Fin.last 0) = M := h00
    have hne0 : σ ≠ flagFace (snoc σ M hlt) 0 := fun h =>
      hσM ((DFunLike.congr_fun h 0).trans h00)
    have hh := flagHorizontal_in F 0 0 (snoc σ M hlt) (cmp F 1 0 (snoc σ M hlt) e)
    rw [Fin.sum_univ_two] at hh
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at hh
    have h := congrArg (cmp F 0 0 (flagFace (snoc σ M hlt) 0)) ht''
    rw [hh, map_add, map_add, map_neg, cmp_in,
      cmp_in_ne F (fun h => hne0 (h1face.symm.trans h)), neg_zero, add_zero, cmp_internal,
      cmp_in_ne F hne0] at h
    refine hP.inj (snoc σ M hlt 0) (snoc σ M hlt (Fin.last 1)) (flagFace (snoc σ M hlt) 0 0)
      (flagFace (snoc σ M hlt) 0 (Fin.last 0)) ((snoc σ M hlt).monotone (Fin.zero_le _))
      ((flagFace (snoc σ M hlt) 0).monotone (Fin.zero_le _))
      (show snoc σ M hlt 0 ≤ flagFace (snoc σ M hlt) 0 0 by
        rw [h00, h0]
        exact htop _ hσ)
      (show flagFace (snoc σ M hlt) 0 (Fin.last 0) ≤ snoc σ M hlt (Fin.last 1) from
        h0l.le.trans hl.ge)
      (h0.symm ▸ hσ) (hl.symm ▸ hM) (h00.symm ▸ hM) (h0l.symm ▸ hM)
      (cmp F 1 0 (snoc σ M hlt) e) hy₀
      ⟨-cmp F 0 (-1) (flagFace (snoc σ M hlt) 0) (w + t'), ?_⟩
    change (flagValue F (flagFace (snoc σ M hlt) 0)).d (-1) 0
      (-cmp F 0 (-1) (flagFace (snoc σ M hlt) 0) (w + t')) =
      (flagFaceMap F (snoc σ M hlt) 0).f 0 (cmp F 1 0 (snoc σ M hlt) e)
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h).symm
  obtain ⟨v, hv⟩ := hcomp
  refine finish (flagHorizontal F 0 (-1) (flagIn F 1 (-1) (snoc σ M hlt) v) + (w + t')) ?_
  rw [map_add, flagInternal_flagHorizontal, flagInternal_in, hv, ht'']

/-- Every degree zero total cocycle at a point comes from the vertex `σ`. -/
theorem stalk_surj {P : Set S} (hP : Local F P)
    (hne : ∀ (a b : S) (h : a ≤ b) (i : ℤ), i ≠ 0 → Ex (F.obj a b h) i) (σ : BarFlag S 0)
    (hσ : σ 0 ∈ P) (z : flagSum F (-1 + 1)) (hz : flagD F (-1 + 1) z = 0) :
    ∃ x : (flagValue F σ).X 0, (flagValue F σ).d 0 1 x = 0 ∧
      ∃ s : flagSum F (-1), z = flagSumIn F 0 (-1 + 1) (flagIn F 0 0 σ x) + flagD F (-1) s := by
  obtain ⟨s₁, h₁⟩ := reduce F (-1) 1 (Fintype.card S)
    (fun p hp _ τ => hne _ _ _ _ (by omega)) z
    (fun p hp => col_card F _ _ _ (by omega))
    (fun p _ => by rw [hz, map_zero])
  have hz₁ : flagD F (-1 + 1) (z - flagD F (-1) s₁) = 0 := by rw [map_sub, flagD_sq, sub_zero, hz]
  have hw : flagInternal F 0 0 1 (col F 0 (-1 + 1) (z - flagD F (-1) s₁)) = 0 := by
    have h := col_barD F (-1 + 1) (z - flagD F (-1) s₁) 0
    rw [hz₁, map_zero, h₁ 1 le_rfl, map_zero, zero_add, pow_zero, one_smul] at h
    exact h.symm
  obtain ⟨x, hx, hmem⟩ := vertex_surj F hP σ hσ _ hw
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 ha
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hb
  set t : flagSum F (-1) := flagSumIn F 1 (-1) u + flagSumIn F 0 (-1) v with htdef
  refine ⟨x, hx, s₁ + t, ?_⟩
  have hcol : ∀ r, col F r (-1) t =
      col F r (-1) (flagSumIn F 1 (-1) u) + col F r (-1) (flagSumIn F 0 (-1) v) :=
    fun r => map_add _ _ _
  have key : z - flagD F (-1) s₁ - flagD F (-1) t =
      flagSumIn F 0 (-1 + 1) (flagIn F 0 0 σ x) := by
    refine col_ext F fun p => ?_
    rcases (show p = 0 ∨ p = 1 ∨ 2 ≤ p by omega) with rfl | rfl | h
    · have c₁ : col F (0 + 1) (-1) t = u := by
        show col F 1 (-1) t = u
        rw [hcol, col_in, col_in_ne F (by omega : (0 : ℕ) ≠ 1), add_zero]
      have c₀ : col F 0 (-1) t = v := by
        rw [hcol, col_in, col_in_ne F (by omega : (1 : ℕ) ≠ 0), zero_add]
      have c₂ : col F 0 (-1 + 1) (flagSumIn F 0 (-1 + 1) (flagIn F 0 0 σ x)) = flagIn F 0 0 σ x :=
        col_in F 0 (-1 + 1) _
      rw [map_sub, col_barD, c₁, c₀, c₂, pow_zero, one_smul]
      have goal : col F 0 (-1 + 1) (z - flagD F (-1) s₁) -
          (flagHStep F 0 (flag_succ_eq (-1) 0) u +
            flagInternal F 0 (-1 + ((0 : ℕ) : ℤ)) (-1 + 1 + ((0 : ℕ) : ℤ)) v) =
          flagIn F 0 (-1 + 1 + ((0 : ℕ) : ℤ)) σ x := by
        rw [show flagHStep F 0 (flag_succ_eq (-1) 0) u +
              flagInternal F 0 (-1 + ((0 : ℕ) : ℤ)) (-1 + 1 + ((0 : ℕ) : ℤ)) v =
            col F 0 (-1 + 1) (z - flagD F (-1) s₁) - flagIn F 0 (-1 + 1 + ((0 : ℕ) : ℤ)) σ x
          from hab]
        exact sub_sub_cancel _ _
      exact goal
    · have c₁ : col F (1 + 1) (-1) t = 0 := by
        rw [hcol, col_in_ne F (by omega : (1 : ℕ) ≠ 1 + 1),
          col_in_ne F (by omega : (0 : ℕ) ≠ 1 + 1), add_zero]
      have c₀ : col F 1 (-1) t = u := by
        rw [hcol, col_in, col_in_ne F (by omega : (0 : ℕ) ≠ 1), add_zero]
      have hu' : flagInternal F 1 (-1 + ((1 : ℕ) : ℤ)) (-1 + 1 + ((1 : ℕ) : ℤ)) u = 0 := hu
      rw [map_sub, col_barD, c₁, c₀, hu', h₁ 1 le_rfl, map_zero, smul_zero, add_zero, sub_zero,
        col_in_ne F (by omega : (0 : ℕ) ≠ 1)]
    · have c₁ : col F (p + 1) (-1) t = 0 := by
        rw [hcol, col_in_ne F (by omega : (1 : ℕ) ≠ p + 1),
          col_in_ne F (by omega : (0 : ℕ) ≠ p + 1), add_zero]
      have c₀ : col F p (-1) t = 0 := by
        rw [hcol, col_in_ne F (by omega : (1 : ℕ) ≠ p), col_in_ne F (by omega : (0 : ℕ) ≠ p),
          add_zero]
      rw [map_sub, col_barD, c₁, c₀, h₁ p (by omega), map_zero, map_zero, smul_zero, add_zero,
        sub_zero, col_in_ne F (by omega : (0 : ℕ) ≠ p)]
  rw [← key, map_add (flagD F (-1)) s₁ t]
  abel

/-- A vertex cocycle which bounds in the total complex bounds at the vertex. -/
theorem stalk_inj {P : Set S} (hP : Local F P)
    (hne : ∀ (a b : S) (h : a ≤ b) (i : ℤ), i ≠ 0 → Ex (F.obj a b h) i) (σ : BarFlag S 0)
    (hσ : σ 0 ∈ P) (x : (flagValue F σ).X 0) (hx : (flagValue F σ).d 0 1 x = 0)
    (s : flagSum F (-2 + 1))
    (hs : flagD F (-2 + 1) s = flagSumIn F 0 (-2 + 1 + 1) (flagIn F 0 0 σ x)) :
    ∃ v : (flagValue F σ).X (-1), (flagValue F σ).d (-1) 0 v = x := by
  obtain ⟨s₁, h₁⟩ := reduce F (-2) 2 (Fintype.card S)
    (fun p hp _ τ => hne _ _ _ _ (by omega)) s
    (fun p hp => col_card F _ _ _ (by omega))
    (fun p hp => by rw [hs, col_in_ne F (by omega : (0 : ℕ) ≠ p)])
  have hs₁ : flagD F (-2 + 1) (s - flagD F (-2) s₁) =
      flagSumIn F 0 (-2 + 1 + 1) (flagIn F 0 0 σ x) := by rw [map_sub, flagD_sq, sub_zero, hs]
  have hu : flagInternal F 1 0 1 (col F 1 (-2 + 1) (s - flagD F (-2) s₁)) = 0 := by
    have h := col_barD F (-2 + 1) (s - flagD F (-2) s₁) 1
    rw [hs₁, col_in_ne F (by omega : (0 : ℕ) ≠ 1), h₁ (1 + 1) le_rfl, map_zero, zero_add,
      pow_one, neg_one_smul] at h
    exact neg_eq_zero.1 h.symm
  have heq : flagHorizontal F 0 0 (col F 1 (-2 + 1) (s - flagD F (-2) s₁)) +
      flagInternal F 0 (-1) 0 (col F 0 (-2 + 1) (s - flagD F (-2) s₁)) = flagIn F 0 0 σ x := by
    have h := col_barD F (-2 + 1) (s - flagD F (-2) s₁) 0
    rw [hs₁, pow_zero, one_smul,
      show col F 0 (-2 + 1 + 1) (flagSumIn F 0 (-2 + 1 + 1) (flagIn F 0 0 σ x)) = flagIn F 0 0 σ x
        from col_in F 0 (-2 + 1 + 1) _] at h
    exact h.symm
  exact vertex_inj F hP σ hσ x hx _ hu _ heq

end ImplicitAtlas.Full.HA.PureGluingProof
end

