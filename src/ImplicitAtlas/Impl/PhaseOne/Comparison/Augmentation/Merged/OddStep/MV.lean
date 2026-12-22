import ImplicitAtlas.Specs.KPresheaf

/-!
# Odd step: the Mayer–Vietoris block

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122) and A.2.5 (hShK2).  The graded step of the
filtered cone at an odd level `2m + 1` is a Mayer–Vietoris problem for each block, in the three
column total complex with signs `+, -, +` (`F.mvDescent`).  `mv_block` solves it in the form
adapted to the signs `σ = (-1)^m` and `τ = (-1)^(m+1)` of the Čech total differential.  All
internal degrees are abstract integers, linked by the identifications `e0`–`e3`, so that the
statement applies verbatim at the degrees of the Čech total complexes.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X]

theorem aux_alg {M : Type*} [AddCommGroup M] [Module ℚ M] (σ : ℚ) (hσ : σ * σ = 1) (r0 r1 d : M)
    (h : (r1 - r0) + (-σ) • d = 0) : σ • r0 - σ • r1 + d = 0 := by
  have key := congrArg (fun r => σ • r) h
  simp only [smul_add, smul_sub, smul_smul, smul_zero, smul_neg, mul_neg, hσ, neg_smul, one_smul] at key
  have : σ • r0 - σ • r1 + d = -(σ • r1 - σ • r0 + -d) := by abel
  rw [this, key, neg_zero]

theorem mv_block (F : KPresheaf X) (h₂ : F.mvDescent) (A B U I : KSet X)
    (hU : U.1 = A.1 ∪ B.1) (hI : I.1 = A.1 ∩ B.1)
    (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1)
    (n0 n0' n1 n1' n2 n2' n3 : ℤ) (e0 : n0' = n0 + 1) (e1 : n1 = n0 - 1) (e1' : n1 = n1')
    (e2 : n2 = n0 - 2) (e2' : n2 = n2') (e3 : n3 = n0 - 3)
    (σ τ : ℚ) (hσ : σ * σ = 1) (hτ : τ = -σ)
    (z : (F.obj U).X n0) (x0 : (F.obj A).X n1) (x1 : (F.obj B).X n1) (x01 : (F.obj I).X n2')
    (H1 : σ • (F.obj U).d n0 n0' z = 0)
    (H2 : σ • (F.obj A).d n1 n0 x0 = (F.res U A ha).f n0 z)
    (H3 : σ • (F.obj B).d n1 n0 x1 = (F.res U B hb).f n0 z)
    (H4 : cast (congrArg (fun k : ℤ => ((F.obj I).X k : Type)) e1')
        ((F.res B I ib).f n1 x1 - (F.res A I ia).f n1 x0) + τ • (F.obj I).d n2' n1' x01 = 0) :
    ∃ (Y : (F.obj U).X n1) (Wu : (F.obj A).X n2) (Wv : (F.obj B).X n2) (Ww : (F.obj I).X n3),
      σ • (F.obj U).d n1 n0 Y = z ∧
      (F.res U A ha).f n1 Y + σ • (F.obj A).d n2 n1 Wu = x0 ∧
      (F.res U B hb).f n1 Y + σ • (F.obj B).d n2 n1 Wv = x1 ∧
      cast (congrArg (fun k : ℤ => ((F.obj I).X k : Type)) e2')
        ((F.res B I ib).f n2 Wv - (F.res A I ia).f n2 Wu) + τ • (F.obj I).d n3 n2' Ww = x01 := by
  subst e0 e1 e1' e2 e2' e3
  simp only [cast_eq] at H4 ⊢
  have hz : (F.obj U).d n0 (n0 + 1) z = 0 := by
    have := congrArg (fun r => σ • r) H1
    simpa only [smul_smul, hσ, one_smul, smul_zero] using this
  have hττ : τ * (-σ) = 1 := by rw [hτ, neg_mul_neg, hσ]
  obtain ⟨y, u, v, w, hy, hu, hv, hw⟩ := h₂ A B U I hU hI ha hb ia ib n0 z (σ • x0) (σ • x1) x01
    hz (by rw [map_smul]; exact H2.symm) (by rw [map_smul]; exact H3.symm)
    (by
      rw [map_smul, map_smul]
      exact aux_alg σ hσ _ _ _ (by rw [← hτ]; exact H4))
  have hu' : (F.res U A ha).f (n0 - 1) y - (F.obj A).d (n0 - 2) (n0 - 1) u = σ • x0 := by
    rw [hu]
  have hv' : (F.res U B hb).f (n0 - 1) y - (F.obj B).d (n0 - 2) (n0 - 1) v = σ • x1 := by
    rw [hv]
  refine ⟨σ • y, -u, -v, (-σ) • w, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, smul_smul, hσ, one_smul, hy]
  · rw [map_smul, map_neg, smul_neg]
    calc σ • (F.res U A ha).f (n0 - 1) y + -(σ • (F.obj A).d (n0 - 2) (n0 - 1) u)
        = σ • ((F.res U A ha).f (n0 - 1) y - (F.obj A).d (n0 - 2) (n0 - 1) u) := by
          rw [smul_sub, ← sub_eq_add_neg]
      _ = σ • σ • x0 := by rw [hu']
      _ = x0 := by rw [smul_smul, hσ, one_smul]
  · rw [map_smul, map_neg, smul_neg]
    calc σ • (F.res U B hb).f (n0 - 1) y + -(σ • (F.obj B).d (n0 - 2) (n0 - 1) v)
        = σ • ((F.res U B hb).f (n0 - 1) y - (F.obj B).d (n0 - 2) (n0 - 1) v) := by
          rw [smul_sub, ← sub_eq_add_neg]
      _ = σ • σ • x1 := by rw [hv']
      _ = x1 := by rw [smul_smul, hσ, one_smul]
  · rw [map_neg, map_neg, map_smul, smul_smul, hττ, one_smul, ← hw]
    abel

end ImplicitAtlas.PhaseOne
end
