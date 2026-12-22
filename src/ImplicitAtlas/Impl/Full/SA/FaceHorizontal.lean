import ImplicitAtlas.Specs.Full.SA.FaceColumns

/-!
# The square of the horizontal Čech differential

Pardon, Definitions A.9.2–3, formulas (A.9.1)–(A.9.2), for a fixed rigid cover.
Generalizes the argument of ImplicitAtlas.Specs.CechHorizontal to arbitrary
linearly ordered labels and coefficients in a commutative ring.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA.FaceSystem

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I]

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

variable (A : FaceSystem R I) (p : ℕ) (i : ℤ)

omit [LinearOrder I] in
private theorem restrict_twice (S U T : Finset I) (h : S ⊆ U)
    (k : U ⊆ T) (z : (A.obj S).X i) :
    (A.map U T k).f i ((A.map S U h).f i z) =
      (A.map S T (h.trans k)).f i z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
  rw [A.map_comp]

omit [LinearOrder I] in
private theorem restrict_congr (x : A.Column p i) (S U T : Finset I)
    (h : S ⊆ T) (k : U ⊆ T) (hs : S.card = p + 1) (hu : U.card = p + 1)
    (e : S = U) :
    (A.map S T h).f i (x ⟨S, hs⟩) = (A.map U T k).f i (x ⟨U, hu⟩) := by
  subst U
  rfl

/-- Each codimension-two face occurs with the two opposite incidence signs. -/
theorem horizontal_sq (x : A.Column p i) :
    A.horizontal (p+1) i (A.horizontal p i x) = 0 := by
  funext T
  simp only [horizontal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_sum,
    Finset.smul_sum, map_smul, smul_smul, restrict_twice]
  apply pair_cancel
  intro ab
  dsimp only [swapFaces]
  rw [restrict_congr A p i x _ _ T.val _ _ _ _ Finset.erase_right_comm,
    ← add_smul, faceSign_cancel R ab.1.property ab.2.property, zero_smul]

end ImplicitAtlas.Full.SA.FaceSystem
end

