import ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality.Chains

/-!
# Cofinal restriction of derived limits

Pardon arXiv:1309.2370v6, Lemma A.9.7, equation (A.9.6).  The chain-level comparison and
homotopies of `Chains.lean` are transported to the product totalizations.  No boundedness
of the coefficient complexes is used.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality

open CategoryTheory
open ImplicitAtlas.Full.SA

variable {R I J K L : Type} [CommRing R] [Preorder I] [Preorder J] [Preorder K] [Preorder L]
variable (F : InverseComplex R I)

/-! ## Evaluation of cochains on combinations of chains -/

/-- Evaluate a column on a finite combination of chains, transported to the index `s`. -/
def ev (w : K →o I) (q : ℕ) (m : ℤ) (s : I) (y : (F.reindex w).Column q m) :
    Comb R K q →ₗ[R] (F.obj s).X m := by
  classical
  exact Finsupp.linearCombination R (fun τ : Chain K q =>
    if h : s ≤ w (τ 0) then (F.step h).f m (y τ) else 0)

theorem ev_single_of_le (w : K →o I) {q : ℕ} {m : ℤ} {s : I} (y : (F.reindex w).Column q m)
    (τ : Chain K q) (h : s ≤ w (τ 0)) :
    ev F w q m s y (Finsupp.single τ 1) = (F.step h).f m (y τ) := by
  classical
  unfold ev
  rw [Finsupp.linearCombination_single, one_smul, dif_pos h]

theorem ev_single_of_not_le (w : K →o I) {q : ℕ} {m : ℤ} {s : I} (y : (F.reindex w).Column q m)
    (τ : Chain K q) (h : ¬ s ≤ w (τ 0)) :
    ev F w q m s y (Finsupp.single τ 1) = 0 := by
  classical
  unfold ev
  rw [Finsupp.linearCombination_single, one_smul, dif_neg h]

theorem ev_add (w : K →o I) {q : ℕ} {m : ℤ} {s : I} (y y' : (F.reindex w).Column q m)
    (c : Comb R K q) :
    ev F w q m s (y + y') c = ev F w q m s y c + ev F w q m s y' c := by
  have h := eq_on_support c (ev F w q m s (y + y')) (ev F w q m s y + ev F w q m s y')
    (fun τ _ => by
      rw [LinearMap.add_apply]
      by_cases hs : s ≤ w (τ 0)
      · rw [ev_single_of_le F w _ τ hs, ev_single_of_le F w _ τ hs, ev_single_of_le F w _ τ hs]
        exact map_add _ (y τ) (y' τ)
      · rw [ev_single_of_not_le F w _ τ hs, ev_single_of_not_le F w _ τ hs,
          ev_single_of_not_le F w _ τ hs, add_zero])
  exact h

theorem ev_smul (w : K →o I) {q : ℕ} {m : ℤ} {s : I} (r : R) (y : (F.reindex w).Column q m)
    (c : Comb R K q) :
    ev F w q m s (r • y) c = r • ev F w q m s y c := by
  have h := eq_on_support c (ev F w q m s (r • y)) (r • ev F w q m s y)
    (fun τ _ => by
      rw [LinearMap.smul_apply]
      by_cases hs : s ≤ w (τ 0)
      · rw [ev_single_of_le F w _ τ hs, ev_single_of_le F w _ τ hs]
        exact map_smul ((F.step hs).f m).hom r (y τ)
      · rw [ev_single_of_not_le F w _ τ hs, ev_single_of_not_le F w _ τ hs, smul_zero])
  exact h

theorem ev_step (w : K →o I) {q : ℕ} {m : ℤ} {s s' : I} (h : s' ≤ s)
    (y : (F.reindex w).Column q m) (c : Comb R K q) (hc : ∀ τ ∈ c.support, s ≤ w (τ 0)) :
    (F.step h).f m (ev F w q m s y c) = ev F w q m s' y c := by
  have e := eq_on_support c (((F.step h).f m).hom ∘ₗ ev F w q m s y) (ev F w q m s' y)
    (fun τ hτ => by
      rw [LinearMap.comp_apply, ev_single_of_le F w y τ (hc τ hτ),
        ev_single_of_le F w y τ (h.trans (hc τ hτ))]
      exact F.step_twice h (hc τ hτ) m (y τ))
  exact e

theorem ev_d (w : K →o I) {q : ℕ} {i j : ℤ} {s : I} (y : (F.reindex w).Column q i)
    (c : Comb R K q) :
    (F.obj s).d i j (ev F w q i s y c) =
      ev F w q j s (fun τ => (F.obj (w (τ 0))).d i j (y τ)) c := by
  have e := eq_on_support c (((F.obj s).d i j).hom ∘ₗ ev F w q i s y)
    (ev F w q j s (fun τ => (F.obj (w (τ 0))).d i j (y τ)))
    (fun τ _ => by
      rw [LinearMap.comp_apply]
      by_cases hs : s ≤ w (τ 0)
      · rw [ev_single_of_le F w _ τ hs, ev_single_of_le F w _ τ hs]
        exact F.step_d hs i j (y τ)
      · rw [ev_single_of_not_le F w _ τ hs, ev_single_of_not_le F w _ τ hs, map_zero])
  exact e

theorem ev_horizontal (w : K →o I) {q : ℕ} {m : ℤ} {s : I} (y : (F.reindex w).Column q m)
    (c : Comb R K (q+1)) (hc : ∀ σ ∈ c.support, s ≤ w (σ 0)) :
    ev F w (q+1) m s ((F.reindex w).horizontal q m y) c = ev F w q m s y (bd q c) := by
  have e := eq_on_support c (ev F w (q+1) m s ((F.reindex w).horizontal q m y))
    (ev F w q m s y ∘ₗ bd q)
    (fun σ hσ => by
      rw [ev_single_of_le F w _ σ (hc σ hσ), LinearMap.comp_apply, bd_single, map_sum]
      simp only [InverseComplex.horizontal, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h' : s ≤ w (faceChain σ k 0) := (hc σ hσ).trans (w.mono (first_le_face σ k))
      rw [map_smul, map_smul, ev_single_of_le F w y _ h']
      exact congrArg (fun z => (-1 : R)^k.val • z)
        (F.step_twice (hc σ hσ) (w.mono (first_le_face σ k)) m (y (faceChain σ k))))
  exact e

theorem ev_self (w : K →o I) {q : ℕ} {m : ℤ} (y : (F.reindex w).Column q m) (σ : Chain K q) :
    ev F w q m (w (σ 0)) y (Finsupp.single σ 1) = y σ := by
  rw [ev_single_of_le F w y σ le_rfl, F.step_id]
  rfl

/-! ## Column maps given by a family of combinations of chains -/

/-- The map of columns dual to `φ`. -/
def pull (w : K →o I) (w' : L →o I) {q p : ℕ} (φ : Chain L p → Comb R K q) (m : ℤ) :
    (F.reindex w).Column q m →ₗ[R] (F.reindex w').Column p m where
  toFun y σ := ev F w q m (w' (σ 0)) y (φ σ)
  map_add' y y' := by
    funext σ
    exact ev_add F w y y' (φ σ)
  map_smul' r y := by
    funext σ
    exact ev_smul F w r y (φ σ)

theorem pull_apply (w : K →o I) (w' : L →o I) {q p : ℕ} (φ : Chain L p → Comb R K q) (m : ℤ)
    (y : (F.reindex w).Column q m) (σ : Chain L p) :
    pull F w w' φ m y σ = ev F w q m (w' (σ 0)) y (φ σ) := rfl

theorem pull_vertical (w : K →o I) (w' : L →o I) {q p : ℕ} (φ : Chain L p → Comb R K q)
    (i j : ℤ) (y : (F.reindex w).Column q i) (σ : Chain L p) :
    pull F w w' φ j ((F.reindex w).vertical q i j y) σ =
      (-1 : R)^q • (F.obj (w' (σ 0))).d i j (ev F w q i (w' (σ 0)) y (φ σ)) := by
  rw [pull_apply, ev_d]
  exact ev_smul F w ((-1 : R)^q) (fun τ => (F.obj (w (τ 0))).d i j (y τ)) (φ σ)

theorem pull_vertical_same (w : K →o I) (w' : L →o I) {q : ℕ} (φ : Chain L q → Comb R K q)
    (i j : ℤ) (y : (F.reindex w).Column q i) :
    pull F w w' φ j ((F.reindex w).vertical q i j y) =
      (F.reindex w').vertical q i j (pull F w w' φ i y) := by
  funext σ
  rw [pull_vertical]
  rfl

theorem pull_vertical_lower (w : K →o I) (w' : L →o I) {p : ℕ}
    (φ : Chain L p → Comb R K (p+1)) (i j : ℤ) (y : (F.reindex w).Column (p+1) i) :
    pull F w w' φ j ((F.reindex w).vertical (p+1) i j y) =
      -((F.reindex w').vertical p i j (pull F w w' φ i y)) := by
  funext σ
  rw [pull_vertical, pow_succ, mul_neg_one, neg_smul]
  rfl

theorem pull_horizontal (w : K →o I) (w' : L →o I) {q p : ℕ} (φ : Chain L p → Comb R K q)
    (hφ : ∀ σ : Chain L p, ∀ τ ∈ (φ σ).support, w' (σ 0) ≤ w (τ 0))
    (m : ℤ) (y : (F.reindex w).Column q m) (σ : Chain L (p+1)) :
    (F.reindex w').horizontal p m (pull F w w' φ m y) σ =
      ev F w q m (w' (σ 0)) y (Finsupp.linearCombination R φ (bd p (Finsupp.single σ 1))) := by
  rw [bd_single, map_sum, map_sum]
  simp only [InverseComplex.horizontal, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, Finsupp.linearCombination_single, one_smul]
  exact congrArg (fun z => (-1 : R)^k.val • z)
    (ev_step F w (w'.mono (first_le_face σ k)) y (φ (faceChain σ k)) (hφ (faceChain σ k)))

/-! ## Assembly on the product totalization -/

section Assembly

variable {X Y : Type} [Preorder X] [Preorder Y]

/-- A chain map of totalizations from column maps commuting with both differentials. -/
def colHom (E : InverseComplex R X) (E' : InverseComplex R Y)
    (c : ∀ (q : ℕ) (a : ℤ), E.Column q a →ₗ[R] E'.Column q a)
    (hh : ∀ q a y, c (q+1) a (E.horizontal q a y) = E'.horizontal q a (c q a y))
    (hv : ∀ q i j y, c q j (E.vertical q i j y) = E'.vertical q i j (c q i y)) :
    derivedLimit E ⟶ derivedLimit E' := by
  let tm : ∀ n : ℤ, E.Total n →ₗ[R] E'.Total n := fun n =>
    { toFun := fun x q => c q (n - (q : ℤ)) (x q)
      map_add' := fun x y => by funext q; exact map_add (c q (n - (q : ℤ))) (x q) (y q)
      map_smul' := fun r x => by funext q; exact map_smul (c q (n - (q : ℤ))) r (x q) }
  have hStep' : ∀ (q : ℕ) (i j : ℤ) (h : i = j) (x : E.Column q i),
      c (q+1) j (E.hStep q h x) = E'.hStep q h (c q i x) := by
    intro q i j h x
    subst j
    exact hh q i x
  have comm : ∀ (n : ℤ) (x : E.Total n), tm (n+1) (E.totalD n x) = E'.totalD n (tm n x) := by
    intro n x
    funext q
    show c q _ (E.internal n x q + E.nerve n x q) =
      E'.internal n (tm n x) q + E'.nerve n (tm n x) q
    rw [map_add, InverseComplex.internal_apply, InverseComplex.internal_apply, hv]
    cases q with
    | zero =>
      rw [InverseComplex.nerve_zero, InverseComplex.nerve_zero, map_zero]
      rfl
    | succ q =>
      rw [InverseComplex.nerve_succ, InverseComplex.nerve_succ, hStep']
      rfl
  refine
    { f := fun n => ModuleCat.ofHom (tm n)
      comm' := fun i j h => ?_ }
  change i + 1 = j at h
  subst j
  rw [derivedLimit_d, derivedLimit_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (comm i x).symm)

variable (E : InverseComplex R X)

/-- Change of the internal degree of a column along an equality. -/
def castC {q : ℕ} {a b : ℤ} (h : a = b) : E.Column q a →ₗ[R] E.Column q b := by
  subst h
  exact LinearMap.id

variable (p : ∀ (q : ℕ) (a : ℤ), E.Column q a →ₗ[R] E.Column q a)
  (S : ∀ (q : ℕ) (a : ℤ), E.Column (q+1) a →ₗ[R] E.Column q a)
  (hv : ∀ q i j z, S q j (E.vertical (q+1) i j z) = -(E.vertical q i j (S q i z)))
  (h0 : ∀ a z, S 0 a (E.horizontal 0 a z) = p 0 a z - z)
  (hs : ∀ q a z, S (q+1) a (E.horizontal (q+1) a z) + E.horizontal q a (S q a z) =
    p (q+1) a z - z)

include hv h0 in
theorem key_zero (a b c d : ℤ) (h1 : c = a) (e : a = c) (h2 : b = d)
    (z : E.Column 0 a) (y : E.Column 1 b) :
    p 0 a z = castC E h1 (S 0 c (E.vertical 1 b c y + E.hStep 0 e z)) +
      (E.vertical 0 d a (castC E h2 (S 0 b y)) + 0) + z := by
  obtain rfl : c = a := h1
  obtain rfl : d = b := h2.symm
  change p 0 c z = S 0 c (E.vertical 1 d c y + E.horizontal 0 c z) +
    (E.vertical 0 d c (S 0 d y) + 0) + z
  rw [map_add, hv, h0]
  abel

include hv hs in
theorem key_succ (q : ℕ) (a b c d a' : ℤ) (h1 : c = a) (e : a = c) (h2 : b = d) (h3 : a = a')
    (e' : a' = a) (z : E.Column (q+1) a) (y : E.Column (q+2) b) :
    p (q+1) a z = castC E h1 (S (q+1) c (E.vertical (q+2) b c y + E.hStep (q+1) e z)) +
      (E.vertical (q+1) d a (castC E h2 (S (q+1) b y)) +
        E.hStep q e' (castC E h3 (S q a z))) + z := by
  obtain rfl : c = a := h1
  obtain rfl : d = b := h2.symm
  obtain rfl : a' = c := h3.symm
  change p (q+1) a' z = S (q+1) a' (E.vertical (q+2) d a' y + E.horizontal (q+1) a' z) +
    (E.vertical (q+1) d a' (S (q+1) d y) + E.horizontal q a' (S q a' z)) + z
  rw [map_add, hv, eq_sub_of_add_eq (hs q a' z)]
  abel

include hv h0 hs in
/-- Column homotopies assemble to a homotopy of the product totalizations. -/
theorem htpy (P : derivedLimit E ⟶ derivedLimit E)
    (hP : ∀ (n : ℤ) (x : E.Total n) (q : ℕ),
      (show E.Total n from P.f n x) q = p q (n - (q : ℤ)) (x q)) :
    Nonempty (Homotopy P (𝟙 (derivedLimit E))) := by
  let hT : ∀ (n m : ℤ), m + 1 = n → (E.Total n →ₗ[R] E.Total m) := fun n m h =>
    { toFun := fun x q => castC E
        (show n - ((q+1 : ℕ) : ℤ) = m - (q : ℤ) by omega) (S q _ (x (q+1)))
      map_add' := fun x y => by
        funext q
        simp only [Pi.add_apply, map_add]
      map_smul' := fun r x => by
        funext q
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul] }
  refine ⟨{
    hom := fun i j => if h : j + 1 = i then ModuleCat.ofHom (hT i j h) else 0
    zero := fun i j hij => dif_neg hij
    comm := fun n => ?_ }⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (m+1) (m+1+1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m (m+1) from rfl), derivedLimit_d, derivedLimit_d,
    dif_pos rfl, dif_pos rfl]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change E.Total (m+1) at x
  change (show E.Total (m+1) from P.f (m+1) x) =
    hT (m+1+1) (m+1) rfl (E.totalD (m+1) x) + E.totalD m (hT (m+1) m rfl x) + x
  funext q
  rw [hP]
  cases q with
  | zero =>
    exact key_zero E p S hv h0 _ _ _ _ _ _ _ (x 0) (x 1)
  | succ q =>
    exact key_succ E p S hv hs q _ _ _ _ _ _ _ _ _ _ (x (q+1)) (x (q+2))

end Assembly

/-! ## Homotopy for a chain endomorphism -/

section EndoHomotopy

variable {w : K →o I} (A : Endo (K := K) R w) (hK : DirectedIndices K)

include hK in
theorem endo_htpy (P : derivedLimit (F.reindex w) ⟶ derivedLimit (F.reindex w))
    (hP : ∀ (n : ℤ) (x : (F.reindex w).Total n) (q : ℕ),
      (show (F.reindex w).Total n from P.f n x) q =
        pull F w w (fun σ : Chain K q => A.map q (Finsupp.single σ 1)) (n - (q : ℤ)) (x q)) :
    Nonempty (Homotopy P (𝟙 (derivedLimit (F.reindex w)))) := by
  refine htpy (F.reindex w)
    (fun q a => pull F w w (fun σ : Chain K q => A.map q (Finsupp.single σ 1)) a)
    (fun q a => pull F w w (psi A q) a) ?_ ?_ ?_ P hP
  · intro q i j z
    exact pull_vertical_lower F w w (psi A q) i j z
  · intro a z
    funext σ
    have hsupp := psi_supp A hK 0 σ
    have hbd : bd 0 (psi A 0 σ) = A.map 0 (Finsupp.single σ 1) - Finsupp.single σ 1 := by
      rw [← Psi_single]
      exact (psi_zero_spec A hK).2 _
    rw [pull_apply, ev_horizontal F w z _ hsupp, hbd, map_sub, ev_self, Pi.sub_apply,
      pull_apply]
  · intro q a z
    funext σ
    have hsupp := psi_supp A hK (q+1) σ
    have hbd : bd (q+1) (psi A (q+1) σ) = A.map (q+1) (Finsupp.single σ 1) - Finsupp.single σ 1 -
        Psi A q (bd q (Finsupp.single σ 1)) := by
      rw [← Psi_single]
      exact (psi_spec A hK q).2 _
    rw [Pi.add_apply, Pi.sub_apply,
      pull_horizontal F w w (psi A q) (psi_supp A hK q) a z σ, pull_apply,
      ev_horizontal F w z _ hsupp, hbd, map_sub, map_sub, ev_self, pull_apply]
    exact sub_add_cancel _ _

end EndoHomotopy

/-! ## The comparison -/

section Comparison

variable (u : J →o I) (hu : CofinalIndices u) (hJ : DirectedIndices J)

theorem ev_push {q : ℕ} {m : ℤ} {s : I} (z : F.Column q m) (c : Comb R J q) :
    ev F u q m s (fun τ => z (u.comp τ)) c =
      ev F (OrderHom.id : I →o I) q m s z (push u q c) := by
  have e := eq_on_support c (ev F u q m s (fun τ => z (u.comp τ)))
    (ev F (OrderHom.id : I →o I) q m s z ∘ₗ push u q)
    (fun τ _ => by
      rw [LinearMap.comp_apply, push_single]
      by_cases hs : s ≤ u (τ 0)
      · rw [ev_single_of_le F u _ τ hs,
          ev_single_of_le F (OrderHom.id : I →o I) z (u.comp τ) hs]
        rfl
      · rw [ev_single_of_not_le F u _ τ hs,
          ev_single_of_not_le F (OrderHom.id : I →o I) z (u.comp τ) hs])
  exact e

/-- The comparison map in the direction opposite to restriction. -/
def back : derivedLimit (F.reindex u) ⟶ derivedLimit F :=
  colHom (F.reindex u) F
    (fun q a => pull F u (OrderHom.id : I →o I) (phi u hu q) a)
    (fun q a y => by
      funext σ
      refine Eq.trans ?_ (pull_horizontal F u (OrderHom.id : I →o I) (phi u hu q)
        ((phi_spec u hu hJ q).1) a y σ).symm
      show ev F u (q+1) a (σ 0) ((F.reindex u).horizontal q a y) (phi u hu (q+1) σ) =
        ev F u q a (σ 0) y (Phi u hu q (bd q (Finsupp.single σ 1)))
      rw [ev_horizontal F u y _ (((phi_spec u hu hJ q).2 σ).2), ((phi_spec u hu hJ q).2 σ).1])
    (fun q i j y => pull_vertical_same F u (OrderHom.id : I →o I) (phi u hu q) i j y)

include hu hJ in
theorem quasiIso_restriction (hI : DirectedIndices I) : QuasiIso (limitRestriction F u) := by
  have h1 : Nonempty (Homotopy (limitRestriction F u ≫ back F u hu hJ)
      (𝟙 (derivedLimit F))) := by
    refine endo_htpy F (endoI u hu hJ) hI (limitRestriction F u ≫ back F u hu hJ)
      (fun n x q => ?_)
    funext σ
    show ev F u q (n - (q : ℤ)) (σ 0) (fun τ => x q (u.comp τ)) (phi u hu q σ) =
      ev F (OrderHom.id : I →o I) q (n - (q : ℤ)) (σ 0) (x q)
        (push u q (Phi u hu q (Finsupp.single σ 1)))
    rw [Phi_single]
    exact ev_push F u (x q) (phi u hu q σ)
  have h2 : Nonempty (Homotopy (back F u hu hJ ≫ limitRestriction F u)
      (𝟙 (derivedLimit (F.reindex u)))) := by
    refine endo_htpy F (endoJ u hu hJ) hJ (back F u hu hJ ≫ limitRestriction F u)
      (fun n x q => ?_)
    funext σ
    show ev F u q (n - (q : ℤ)) (u (σ 0)) (x q) (phi u hu q (u.comp σ)) =
      ev F u q (n - (q : ℤ)) (u (σ 0)) (x q) (Phi u hu q (push u q (Finsupp.single σ 1)))
    rw [push_single, Phi_single]
  obtain ⟨h1⟩ := h1
  obtain ⟨h2⟩ := h2
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨HomologicalComplex.homologyMap (back F u hu hJ) n, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp, h1.homologyMap_eq,
      HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, h2.homologyMap_eq,
      HomologicalComplex.homologyMap_id]

end Comparison

/-- Pardon A.9.7, equation (A.9.6): restriction along a monotone cofinal map of directed
preorders is a quasi-isomorphism of derived limits. -/
theorem proved (R I J : Type) [CommRing R] [Preorder I] [Preorder J] :
    DerivedLimitCofinality R I J :=
  fun hI hJ u hu F => quasiIso_restriction F u hu hJ hI

end ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality
