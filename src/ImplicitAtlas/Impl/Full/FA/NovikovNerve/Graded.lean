import Mathlib
import ImplicitAtlas.Specs.Full.FA.NovikovNerve

noncomputable section
namespace ImplicitAtlas.Full.FA

section Graded

variable {R : Type*} [Semiring R] {T : Type*} (gr : T → ℤ) (a : T → ℝ)

/-- The degree-`n` truncation of a formal sum. -/
def novikovTrunc (c : T → R) (n : ℤ) : T → R := by
  classical exact fun t => if gr t = n then c t else 0

theorem novikovTrunc_apply [DecidableEq ℤ] (c : T → R) (n : ℤ) (t : T) :
    novikovTrunc gr c n t = if gr t = n then c t else 0 := by
  unfold novikovTrunc
  congr

theorem novikovTrunc_mem {c : T → R} (hc : c ∈ novikovSeries gr a) (n : ℤ) :
    novikovTrunc gr c n ∈ novikovPiece R gr a n := by
  classical
  refine ⟨⟨(Set.finite_singleton n).subset ?_, fun M => (hc.2 M).subset ?_⟩, fun t ht => ?_⟩
  · rintro m ⟨t, ht, rfl⟩
    by_contra h
    exact ht (by simp [novikovTrunc_apply, show gr t ≠ n from fun h' => h h'])
  · rintro t ⟨ht, hM⟩
    refine ⟨fun h => ht ?_, hM⟩
    simp [novikovTrunc_apply, h]
  · simp [novikovTrunc_apply, ht]

variable (R) in
/-- degree-n piece inside the submodule `R[[T]]``. -/
def novikovPieceSub (n : ℤ) : Submodule R ↥(novikovSubmodule R gr a) :=
  (novikovPiece R gr a n).comap (novikovSubmodule R gr a).subtype

theorem novikovPieceSub_apply {n : ℤ} (x : novikovPieceSub R gr a n) {t : T} (h : gr t ≠ n) :
    (x : ↥(novikovSubmodule R gr a)).1 t = 0 :=
  (show (x : ↥(novikovSubmodule R gr a)).1 ∈ novikovPiece R gr a n from x.2).2 t h

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **Def. 7.7.2**: `R[[T]]` is the internal direct sum of its degree pieces. -/
theorem novikovGraded : NovikovGraded R gr a := by
  classical
  show DirectSum.IsInternal (novikovPieceSub R gr a)
  unfold DirectSum.IsInternal
  constructor
  · have hev : ∀ (d : DirectSum ℤ fun n => novikovPieceSub R gr a n) (t : T),
        ((DirectSum.coeAddMonoidHom (novikovPieceSub R gr a) d : ↥(novikovSubmodule R gr a)) :
          T → R) t = (((d (gr t) : novikovPieceSub R gr a (gr t)) :
            ↥(novikovSubmodule R gr a)) : T → R) t := by
      intro d t
      refine DirectSum.induction_on d ?_ ?_ ?_
      · rw [AddMonoidHom.map_zero]; simp
      · intro i x
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases h : gr t = i
        · subst h
          rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
          have := novikovPieceSub_apply gr a x h
          simp [this]
      · intro x y hx hy
        rw [AddMonoidHom.map_add, DirectSum.add_apply]
        simp only [Submodule.coe_add, Pi.add_apply, hx, hy]
    intro d₁ d₂ h
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    apply Subtype.ext
    funext t
    by_cases hn : gr t = n
    · subst hn
      have := congrArg (fun m : ↥(novikovSubmodule R gr a) => (m : T → R) t) h
      simp only [hev] at this
      exact this
    · rw [novikovPieceSub_apply gr a (d₁ n) hn, novikovPieceSub_apply gr a (d₂ n) hn]
  · intro c
    obtain ⟨hdeg, -⟩ := c.2
    have hmem : ∀ n, novikovTrunc gr (c : T → R) n ∈ novikovSubmodule R gr a :=
      fun n => (novikovTrunc_mem gr a c.2 n).1
    let part : ∀ n, novikovPieceSub R gr a n := fun n =>
      ⟨⟨novikovTrunc gr (c : T → R) n, hmem n⟩, novikovTrunc_mem gr a c.2 n⟩
    refine ⟨∑ n ∈ hdeg.toFinset, DirectSum.of (fun n => novikovPieceSub R gr a n) n (part n), ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    apply Subtype.ext
    funext t
    simp only [Submodule.coe_sum, Finset.sum_apply]
    show ∑ n ∈ hdeg.toFinset, novikovTrunc gr (c : T → R) n t = (c : T → R) t
    simp only [novikovTrunc_apply]
    rw [Finset.sum_ite_eq]
    by_cases h : gr t ∈ hdeg.toFinset
    · simp [h]
    · have hc0 : (c : T → R) t = 0 := by
        by_contra hne
        exact h (by simpa using ⟨t, hne, rfl⟩)
      simp [h, hc0]

end Graded

end ImplicitAtlas.Full.FA
end
