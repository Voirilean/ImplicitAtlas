import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof

noncomputable section
open CategoryTheory HomologicalComplex
namespace ImplicitAtlas.Full.HA.CompactCech.NormalizedQuasiIso

variable {R : Type} [CommRing R]

theorem sign_sq (p : ℕ) : ((-1 : R)^p) * ((-1 : R)^p) = 1 := by
  rw [← mul_pow]
  simp

/-- Objectwise cone acyclicity with the sign of a given Čech column.
The shifted source is in degree k and target in degree j. -/
theorem signedColumnLift {A B : ComplexOf R} (u : A ⟶ B) (hu : isQuasiIso u)
    (s : R) (hs : s*s = 1) (i j k l : ℤ)
    (hij : i+1 = j) (hjk : j+1 = k) (hkl : k+1 = l)
    (a : A.X k) (b : B.X j)
    (ha : s • A.d k l a = 0)
    (hb : u.f k a + s • B.d j k b = 0) :
    ∃ c : A.X j, ∃ d : B.X i,
      -(s • A.d j k c) = a ∧ u.f j c + s • B.d i j d = b := by
  subst j
  subst k
  subst l
  have ha' : A.d (i+1+1) (i+1+1+1) a = 0 := by
    calc _ = s • (s • A.d (i+1+1) (i+1+1+1) a) := by rw [smul_smul,hs,one_smul]
         _ = 0 := by rw [ha, smul_zero]
  have hz : (cone u).d (i+1) (i+1+1) (a,s • b) = 0 := by
    rw [cone_d_pair,ha',map_smul,hb]
    simp
  have hc := (acyclic_step_iff (cone u)).mp ((cone_acyclic_proof u).mp hu)
  obtain ⟨⟨c,d⟩,hcd⟩ := hc i (a,s • b) hz
  rw [cone_d_pair] at hcd
  have hca : -A.d (i+1) (i+1+1) c = a := congrArg Prod.fst hcd
  have hcb : u.f (i+1) c + B.d i (i+1) d = s • b := congrArg Prod.snd hcd
  refine ⟨s • c,d,?_,?_⟩
  · rw [map_smul,smul_smul,hs,one_smul]
    exact hca
  · rw [map_smul,← smul_add,hcb,smul_smul,hs,one_smul]

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KComplex R X)

private theorem cast_col_zero (p : ℕ) {i j : ℤ} (e : i = j) :
    cast (congrArg (CechColumn C F p) e) (0 : CechColumn C F p i) = 0 := by
  subst j
  rfl

/-- At the first remaining column the Čech differential is exactly
the signed internal differential. -/
theorem vertical_at (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (h : ∀ k < p, x k = 0)
    (T : {T : Finset (Fin n) // T.card = p+1}) :
    cechD C F q x p T = ((-1 : R)^p) •
      (F.obj (C.overlap T.val)).d (q-p) (q+1-p) (x p T) := by
  cases p with
  | zero =>
      rw [cechD_zero,pow_zero,one_smul]
  | succ p =>
      rw [cechD_succ, h p (Nat.lt_succ_self p), map_zero]
      have hzero : cast (congrArg (CechColumn C F (p+1))
          (show q-(p:ℤ) = q+1-((p+1:ℕ):ℤ) by omega))
          (0 : CechColumn C F (p+1) (q-p)) = 0 :=
        cast_col_zero C F (p+1) (by omega)
      rw [hzero,zero_add]

theorem d_lowZero (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (h : ∀ k < p, x k = 0) :
    ∀ k < p, cechD C F q x k = 0 := by
  intro k hk
  funext T
  rw [vertical_at C F q x k (fun j hj => h j (hj.trans hk)) T, h k hk]
  simp

end

end ImplicitAtlas.Full.HA.CompactCech.NormalizedQuasiIso
