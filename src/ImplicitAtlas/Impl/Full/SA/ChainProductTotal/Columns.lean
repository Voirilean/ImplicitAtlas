import ImplicitAtlas.Specs.Full.SA.InverseSystem
import ImplicitAtlas.Specs.BarHorizontal

/-! # Nerve cochains with inverse coefficients
Pardon, Appendix A.9.2, (A.9.3). All weak chains, including degenerate ones,
contribute to the product. The horizontal sign uses the position, not the label.
-/
noncomputable section
namespace ImplicitAtlas.Full.SA
open CategoryTheory

variable {R I : Type} [CommRing R] [Preorder I]

theorem mono_succAbove {n : ℕ} (a : Fin (n+1)) : Monotone a.succAbove := by
  intro b c h
  rw [Fin.le_def, val_succAbove', val_succAbove']
  split_ifs <;> omega

/-- Omit a position from a simplex of the nerve. -/
def faceChain {q : ℕ} (σ : Fin (q+2) →o I) (k : Fin (q+2)) : Fin (q+1) →o I :=
  ⟨σ ∘ k.succAbove, σ.mono.comp (mono_succAbove k)⟩

theorem first_le_face {q : ℕ} (σ : Fin (q+2) →o I) (k : Fin (q+2)) :
    σ 0 ≤ faceChain σ k 0 := σ.mono (Fin.zero_le (k.succAbove 0))

theorem faceChain_pair {q : ℕ} (σ : Fin (q+3) →o I)
    (a : Fin (q+3)) (b : Fin (q+2)) (c : Fin (q+3)) (e : Fin (q+2))
    (h : b.val < a.val) (hc : c.val = b.val) (he : e.val+1 = a.val) :
    faceChain (faceChain σ a) b = faceChain (faceChain σ c) e := by
  refine DFunLike.ext _ _ fun k => ?_
  exact congrArg σ (fin_succAbove_succAbove_of_lt a b c e k h hc he)

namespace InverseComplex
variable (F : InverseComplex R I)

/-- Product over the weak q-simplices, at fixed internal degree. -/
abbrev Column (q : ℕ) (i : ℤ) : Type :=
  (σ : Fin (q+1) →o I) → (F.obj (σ 0)).X i

/-- The first face changes the first vertex. All other faces use the identity
by the unit law of the inverse system. -/
def horizontal (q : ℕ) (i : ℤ) : F.Column q i →ₗ[R] F.Column (q+1) i where
  toFun x σ := ∑ k : Fin (q+2), (-1 : R)^k.val •
    (F.step (first_le_face σ k)).f i (x (faceChain σ k))
  map_add' x y := by
    funext σ
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext σ
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem step_twice {i j k : I} (h : i ≤ j) (g : j ≤ k) (n : ℤ) (x : (F.obj k).X n) :
    (F.step h).f n ((F.step g).f n x) = (F.step (h.trans g)).f n x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, F.step_comp]

private theorem step_congr {q : ℕ} {n : ℤ} (x : F.Column q n) {i : I}
    (σ τ : Fin (q+1) →o I) (h : i ≤ σ 0) (g : i ≤ τ 0) (e : σ = τ) :
    (F.step h).f n (x σ) = (F.step g).f n (x τ) := by
  subst τ
  rfl

private theorem cancel_pair {q : ℕ} {n : ℤ} (x : F.Column q n)
    (σ : Fin (q+3) →o I) (a : Fin (q+3)) (b : Fin (q+2))
    (c : Fin (q+3)) (e : Fin (q+2)) (h : b.val < a.val)
    (hc : c.val = b.val) (he : e.val+1 = a.val) :
    ((-1 : R)^a.val * (-1)^b.val) •
      (F.step ((first_le_face σ a).trans (first_le_face (faceChain σ a) b))).f n
        (x (faceChain (faceChain σ a) b)) +
    ((-1 : R)^c.val * (-1)^e.val) •
      (F.step ((first_le_face σ c).trans (first_le_face (faceChain σ c) e))).f n
        (x (faceChain (faceChain σ c) e)) = 0 := by
  have eq := F.step_congr x _ _ ((first_le_face σ a).trans (first_le_face (faceChain σ a) b))
    ((first_le_face σ c).trans (first_le_face (faceChain σ c) e)) (faceChain_pair σ a b c e h hc he)
  rw [eq, ← add_smul]
  have hs : (-1 : R)^a.val * (-1)^b.val + (-1)^c.val * (-1)^e.val = 0 := by
    rw [← he, hc]
    ring
  rw [hs, zero_smul]

/-- Cancel each pair of omitted positions using the bar involution. -/
theorem horizontal_sq (q : ℕ) (n : ℤ) (x : F.Column q n) :
    F.horizontal (q+1) n (F.horizontal q n x) = 0 := by
  funext σ
  simp only [horizontal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    map_sum, Finset.smul_sum, map_smul, smul_smul, step_twice]
  refine (Fintype.sum_prod_type (fun z : Fin (q+3) × Fin (q+2) =>
    ((-1 : R)^z.1.val * (-1)^z.2.val) •
      (F.step ((first_le_face σ z.1).trans (first_le_face (faceChain σ z.1) z.2))).f n
        (x (faceChain (faceChain σ z.1) z.2)))).symm.trans ?_
  refine Finset.sum_involution (fun a _ => barPairInv q a) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    by_cases hij : j.val < i.val
    · have e1 := barPairInv_fst_of_lt q (a := (i, j)) hij
      have e2 := barPairInv_snd_of_lt q (a := (i, j)) hij
      exact F.cancel_pair x σ i j (barPairInv q (i, j)).1 (barPairInv q (i, j)).2
        hij e1 (by simp only at e2; omega)
    · have e1 := barPairInv_fst_of_ge q (a := (i, j)) hij
      have e2 := barPairInv_snd_of_ge q (a := (i, j)) hij
      refine (add_comm _ _).trans ?_
      exact F.cancel_pair x σ (barPairInv q (i, j)).1 (barPairInv q (i, j)).2 i j
        (by simp only at e1 e2 hij ⊢; omega) (by simp only at e2 ⊢; omega)
        (by simp only at e1 ⊢; omega)
  · exact fun a _ _ => barPairInv_ne q a
  · exact fun _ _ => Finset.mem_univ _
  · exact fun a _ => barPairInv_barPairInv q a

/-- Internal differential with the sign of the nerve degree. -/
def vertical (q : ℕ) (i j : ℤ) : F.Column q i →ₗ[R] F.Column q j where
  toFun x σ := (-1 : R)^q • (F.obj (σ 0)).d i j (x σ)
  map_add' x y := by
    funext σ
    simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c x := by
    funext σ
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]
    exact smul_comm _ _ _

theorem vertical_sq (q : ℕ) (i j k : ℤ) (x : F.Column q i) :
    F.vertical q j k (F.vertical q i j x) = 0 := by
  funext σ
  simp only [vertical, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_smul,
    ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  change ((-1 : R)^q) • (((-1 : R)^q) • (0 : (F.obj (σ 0)).X k)) = 0
  rw [smul_zero, smul_zero]

theorem step_d {a b : I} (h : a ≤ b) (i j : ℤ) (x : (F.obj b).X i) :
    (F.obj a).d i j ((F.step h).f i x) = (F.step h).f j ((F.obj b).d i j x) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

theorem mixed (q : ℕ) (i j : ℤ) (x : F.Column q i) :
    F.vertical (q+1) i j (F.horizontal q i x) + F.horizontal q j (F.vertical q i j x) = 0 := by
  funext σ
  simp only [Pi.add_apply, Pi.zero_apply, vertical, horizontal, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, step_d, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  rw [smul_smul, smul_smul, ← add_smul, pow_succ]
  ring_nf
  simp

end InverseComplex
end ImplicitAtlas.Full.SA
end
