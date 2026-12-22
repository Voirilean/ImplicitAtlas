import ImplicitAtlas.Specs.Full.SA.NerveOperators

/-!
Pardon, Definitions A.9.9–11, formula (A.9.9).
The oriented chains of one closed-cover nerve, in nonpositive cochain degrees.
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA
namespace NerveChains

variable {I : Type} [LinearOrder I]

-- Use the same deletion involution as in FaceHorizontal, now on generators.
private theorem faceSign_lt (R : Type) [CommRing R] {T : Finset I} {a b : I} (ha : a ∈ T) (h : a < b) :
    faceSign R T a * faceSign R (T.erase a) b + faceSign R T b * faceSign R (T.erase b) a = 0 := by
  have e := Finset.card_erase_add_one
    (show a ∈ T.filter (fun c => c < b) from Finset.mem_filter.mpr ⟨ha, h⟩)
  have h' : b ∉ T.filter (fun c => c < a) :=
    fun hb => (not_lt_of_gt h) (Finset.mem_filter.mp hb).2
  unfold faceSign
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_not_mem h', ← e, pow_succ]
  ring

private theorem faceSign_cancel (R : Type) [CommRing R] {T : Finset I} {a b : I} (ha : a ∈ T)
    (hb : b ∈ T.erase a) :
    faceSign R T a * faceSign R (T.erase a) b + faceSign R T b * faceSign R (T.erase b) a = 0 := by
  obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
  rcases lt_or_gt_of_ne hne with h | h
  · rw [add_comm]
    exact faceSign_lt R hb' h
  · exact faceSign_lt R ha h

private abbrev PairOfFaces (T : Finset I) := (a : ↥T) × ↥(T.erase a.val)

private def swapFaces {T : Finset I} (ab : PairOfFaces T) : PairOfFaces T :=
  ⟨⟨ab.2.val, (Finset.mem_erase.mp ab.2.property).2⟩,
   ⟨ab.1.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ab.2.property).1.symm,
    ab.1.property⟩⟩⟩

private theorem pair_cancel {T : Finset I} {M : Type} [AddCommMonoid M]
    (f : (a : ↥T) → ↥(T.erase a.val) → M)
    (cancel : ∀ ab : PairOfFaces T, f ab.1 ab.2 + f (swapFaces ab).1 (swapFaces ab).2 = 0) :
    ∑ a : ↥T, ∑ b : ↥(T.erase a.val), f a b = 0 := by
  rw [Finset.sum_sigma' Finset.univ (fun a : ↥T => (Finset.univ : Finset ↥(T.erase a.val))) f]
  apply Finset.sum_involution (fun ab _ => swapFaces ab)
  · exact fun ab _ => cancel ab
  · intro ab _ _ he
    exact (Finset.mem_erase.mp ab.2.property).1
      (congrArg (fun u : PairOfFaces T => u.1.val) he)
  · intro ab _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intros
    rfl

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (P : Pieces X)

private theorem on_generator (p : ℕ) (S : nerveFaces P (p+2)) (r : R) :
    nerveBoundary R P p (nerveBoundary R P (p+1) (Finsupp.single S r)) = 0 := by
  letI := nerveOrder P
  simp only [nerveBoundary, Finsupp.linearCombination_single, map_smul, map_sum,
    Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  apply pair_cancel (T := S.val)
  intro ab
  have e : nerveDelete (nerveDelete S ab.1) ab.2 =
      nerveDelete (nerveDelete S (swapFaces ab).1) (swapFaces ab).2 :=
    Subtype.ext Finset.erase_right_comm
  rw [e, ← Finsupp.single_add]
  simp only [mul_assoc, ← mul_add, show (nerveDelete S ab.1).val = S.val.erase ab.1.val from rfl,
    show (nerveDelete S (swapFaces ab).1).val = S.val.erase ab.2.val from rfl]
  dsimp only [swapFaces]
  rw [faceSign_cancel R ab.1.property ab.2.property, mul_zero, Finsupp.single_zero]

end NerveChains
variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (P : Pieces X)

/-- Pair the two orders of deletion on each basis simplex. -/
theorem nerveBoundary_sq (p : ℕ) (x : NerveGroup R P (p+2)) :
    nerveBoundary R P p (nerveBoundary R P (p+1) x) = 0 := by
  have h : (nerveBoundary R P p).comp (nerveBoundary R P (p+1)) = 0 :=
    Finsupp.lhom_ext (NerveChains.on_generator R P p)
  exact DFunLike.congr_fun h x

namespace NerveChains

def obj : ℤ → ModuleCat.{0} R
  | .ofNat 0 => ModuleCat.of R (NerveGroup R P 0)
  | .ofNat (_+1) => ModuleCat.of R (Fin 0 → R)
  | .negSucc p => ModuleCat.of R (NerveGroup R P (p+1))

def step : (n : ℤ) → obj R P n ⟶ obj R P (n+1)
  | .ofNat _ => 0
  | .negSucc 0 => ModuleCat.ofHom (nerveBoundary R P 0)
  | .negSucc (p+1) => ModuleCat.ofHom (nerveBoundary R P (p+1))

theorem step_sq : ∀ n : ℤ, step R P n ≫ step R P (n+1) = 0
  | .ofNat n => by rw [step, Limits.zero_comp]
  | .negSucc 0 => by
    change _ ≫ (0 : obj R P 0 ⟶ obj R P 1) = 0
    rw [Limits.comp_zero]
  | .negSucc (p+1) => by
    ext x
    cases p with
    | zero => exact nerveBoundary_sq R P 0 x
    | succ p => exact nerveBoundary_sq R P (p+1) x
end NerveChains

def nerveComplex : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (NerveChains.obj R P) (NerveChains.step R P) (NerveChains.step_sq R P)

def nerveCoordinates : (p : ℕ) → (nerveComplex R P).X (-(p : ℤ)) ≃ₗ[R] NerveGroup R P p
  | 0 => LinearEquiv.refl _ _
  | _+1 => LinearEquiv.refl _ _

theorem nerveComplex_positive (n : ℤ) (h : 0 < n) :
    Subsingleton ((nerveComplex R P).X n) := by
  match n with
  | .ofNat (k+1) => exact inferInstanceAs (Subsingleton (Fin 0 → R))
  | .ofNat 0 => exact (lt_irrefl (0 : ℤ) h).elim
  | .negSucc k => exact (not_lt_of_ge (Int.negSucc_le_zero k) h).elim

theorem nerveCoordinates_d (p : ℕ) (x : (nerveComplex R P).X (-((p+1 : ℕ) : ℤ))) :
    nerveCoordinates R P p ((nerveComplex R P).d (-((p+1 : ℕ) : ℤ)) (-(p : ℤ)) x) =
      nerveBoundary R P p (nerveCoordinates R P (p+1) x) := by
  have hd (n : ℤ) : (nerveComplex R P).d n (n+1) = NerveChains.step R P n :=
    CochainComplex.of_d _ _ _ _
  cases p with
  | zero => rfl
  | succ p =>
    have e : (nerveComplex R P).d (-((p+1+1 : ℕ) : ℤ)) (-((p+1 : ℕ) : ℤ)) =
        NerveChains.step R P (-((p+1+1 : ℕ) : ℤ)) := hd _
    rw [e]
    rfl

end ImplicitAtlas.Full.SA
end
