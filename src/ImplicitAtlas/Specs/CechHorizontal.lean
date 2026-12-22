import ImplicitAtlas.Specs.CompactCover

/-!
# Horizontal Čech differential

Pardon, Definition A.4.10, (A.4.6). We order the indices by their order in
`Fin n`. The internal degree is held fixed throughout.
-/
open CategoryTheory

noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KPresheaf X) (p : ℕ) (i : ℤ)

/-- The finite product model of the direct sum in bidegree (p,i). -/
abbrev CechColumn :=
  (S : {S : Finset (Fin n) // S.card = p + 1}) → (F.obj (C.overlap S.val)).X i

private def faceSign (T : Finset (Fin n)) (a : Fin n) : ℚ :=
  (-1 : ℚ) ^ (T.filter (fun b => b < a)).card

/-- The alternating sum of restrictions to the intersection indexed by T. -/
def cechHorizontal : CechColumn C F p i →ₗ[ℚ] CechColumn C F (p+1) i where
  toFun x T := ∑ a : ↥T.val, faceSign T.val a.val •
    (C.faceRes F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
      (x ⟨T.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩)
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem faceSign_lt {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (h : a < b) :
    faceSign T a * faceSign (T.erase a) b + faceSign T b * faceSign (T.erase b) a = 0 := by
  have e := Finset.card_erase_add_one
    (show a ∈ T.filter (fun c => c < b) from Finset.mem_filter.mpr ⟨ha, h⟩)
  have h' : b ∉ T.filter (fun c => c < a) :=
    fun hb => (not_lt_of_gt h) (Finset.mem_filter.mp hb).2
  unfold faceSign
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_not_mem h', ← e, pow_succ]
  ring

private theorem faceSign_cancel {T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T)
    (hb : b ∈ T.erase a) :
    faceSign T a * faceSign (T.erase a) b + faceSign T b * faceSign (T.erase b) a = 0 := by
  obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
  rcases lt_or_gt_of_ne hne with h | h
  · rw [add_comm]
    exact faceSign_lt hb' h
  · exact faceSign_lt ha h

private abbrev PairOfFaces (T : Finset (Fin n)) := (a : ↥T) × ↥(T.erase a.val)

private def swapFaces {T : Finset (Fin n)} (ab : PairOfFaces T) : PairOfFaces T :=
  ⟨⟨ab.2.val, (Finset.mem_erase.mp ab.2.property).2⟩,
   ⟨ab.1.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ab.2.property).1.symm,
    ab.1.property⟩⟩⟩

private theorem pair_cancel {T : Finset (Fin n)} {M : Type} [AddCommMonoid M]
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

private theorem restrict_twice (S U T : Finset (Fin n)) (h : S ⊆ U)
    (k : U ⊆ T) (z : (F.obj (C.overlap S)).X i) :
    (C.faceRes F U T k).f i ((C.faceRes F S U h).f i z) =
      (C.faceRes F S T (h.trans k)).f i z := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
  unfold CompactCover.faceRes
  rw [F.res_comp]

private theorem restrict_congr (x : CechColumn C F p i) (S U T : Finset (Fin n))
    (h : S ⊆ T) (k : U ⊆ T) (hs : S.card = p + 1) (hu : U.card = p + 1)
    (e : S = U) :
    (C.faceRes F S T h).f i (x ⟨S, hs⟩) = (C.faceRes F U T k).f i (x ⟨U, hu⟩) := by
  subst U
  rfl

/-- Each codimension-two face occurs with the two opposite incidence signs. -/
theorem cechHorizontal_sq (x : CechColumn C F p i) :
    cechHorizontal C F (p+1) i (cechHorizontal C F p i x) = 0 := by
  funext T
  simp only [cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_sum,
    Finset.smul_sum, map_smul, smul_smul, restrict_twice]
  apply pair_cancel
  intro ab
  dsimp only [swapFaces]
  rw [restrict_congr C F p i x _ _ T.val _ _ _ _ Finset.erase_right_comm,
    ← add_smul, faceSign_cancel ab.1.property ab.2.property, zero_smul]

end ImplicitAtlas
end
