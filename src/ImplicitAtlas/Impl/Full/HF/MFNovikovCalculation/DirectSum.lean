import ImplicitAtlas.Specs.Full.HF.MFVertexHomology

noncomputable section
open scoped Classical TensorProduct DirectSum
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

section Window
variable {R : Type} [Ring R] (V : ℕ → Type) [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)] (N : ℕ)

def hfWindowRestrict : (⨁ k, V k) →ₗ[R] ((i : Fin (N+1)) → V i.val) :=
  LinearMap.pi (fun i => DirectSum.component R ℕ V i.val)

def hfWindowExtend : ((i : Fin (N+1)) → V i.val) →ₗ[R] (⨁ k, V k) where
  toFun f := ∑ i : Fin (N+1), DirectSum.lof R ℕ V i.val (f i)
  map_add' f g := by simp [map_add, Finset.sum_add_distrib]
  map_smul' a f := by simp [map_smul, Finset.smul_sum]

theorem hfWindowExtend_in (f : (i : Fin (N+1)) → V i.val)
    (i : Fin (N+1)) : hfWindowExtend (R := R) V N f i.val = f i := by
  change (∑ j : Fin (N+1), DirectSum.lof R ℕ V j.val (f j)) i.val = f i
  rw [← show DirectSum.component R ℕ V i.val (∑ j : Fin (N+1),
    DirectSum.lof R ℕ V j.val (f j)) =
      (∑ j : Fin (N+1), DirectSum.lof R ℕ V j.val (f j)) i.val from rfl]
  rw [map_sum, Finset.sum_eq_single i]
  · exact DirectSum.lof_apply R i.val (f i)
  · intro j _ hj
    change (DirectSum.lof R ℕ V j.val (f j)) i.val = 0
    rw [DirectSum.lof_eq_of]
    exact DFinsupp.single_eq_of_ne (fun h => hj (Fin.ext h))
  · simp

theorem hfWindowExtend_out (f : (i : Fin (N+1)) → V i.val)
    {i : ℕ} (hi : N < i) : hfWindowExtend (R := R) V N f i = 0 := by
  change (∑ j : Fin (N+1), DirectSum.lof R ℕ V j.val (f j)) i = 0
  change DirectSum.component R ℕ V i (∑ j : Fin (N+1), DirectSum.lof R ℕ V j.val (f j)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  change (DirectSum.lof R ℕ V j.val (f j)) i = 0
  rw [DirectSum.lof_eq_of]
  exact DFinsupp.single_eq_of_ne (by have := j.isLt; omega)

def hfWindowIso (h : ∀ k, N < k → Subsingleton (V k)) :
    ((i : Fin (N+1)) → V i.val) ≃ₗ[R] (⨁ k, V k) :=
  LinearEquiv.ofLinear (hfWindowExtend (R := R) V N) (hfWindowRestrict (R := R) V N)
    (by
      apply LinearMap.ext
      intro x
      apply DirectSum.ext V
      intro i
      by_cases hi : i ≤ N
      · exact hfWindowExtend_in (R := R) V N (hfWindowRestrict (R := R) V N x) ⟨i, by omega⟩
      · exact (h i (by omega)).elim _ _)
    (by
      apply LinearMap.ext
      intro f
      funext i
      exact hfWindowExtend_in (R := R) V N f i)
end Window

section Rational
variable {L A : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup A]

/-- Tensoring a rational module with a group whose rationalization
vanishes gives zero, without assuming the integral group itself vanishes. -/
theorem hfTensorZero (h : Subsingleton (ℚ ⊗[ℤ] A)) :
    Subsingleton (L ⊗[ℤ] A) := by
  have hz : ∀ t : L ⊗[ℤ] A, t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul l a =>
      let f : ℚ →ₗ[ℤ] L := (LinearMap.toSpanSingleton ℚ L l).restrictScalars ℤ
      have h' : (1 : ℚ) ⊗ₜ[ℤ] a = 0 := h.elim _ _
      have hf := congrArg (TensorProduct.map f (LinearMap.id : A →ₗ[ℤ] A)) h'
      simpa [f] using hf
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
end Rational

section Sphere
variable {X : Type} [TopologicalSpace X] (D : DiskChain) (x : X)
  (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)

theorem hfSingularTail (N : ℕ) (h : BettiConditions X N) (hr : Rationalization) :
    ∀ k, N < k → Subsingleton (hfSingularTerm D x c a k) := by
  intro k hk
  obtain ⟨e,_⟩ := hr k
  have hq : Subsingleton (ℚ ⊗[ℤ] ↥(HZ X k)) :=
    ⟨fun u v => (e X).injective ((h.2 k hk).elim _ _)⟩
  exact hfTensorZero hq

def hfSingularWindowIso (N : ℕ) (h : BettiConditions X N) (hr : Rationalization) :
    Extended (HF08SphereGrading D x c a) X N ≃ₗ[HF08Novikov D x c a]
      HF08SingularSum D x c a :=
  hfWindowIso (hfSingularTerm D x c a) N (hfSingularTail D x c a N h hr)

theorem hfSingularWindowIso_degree (N : ℕ) (h : BettiConditions X N) (hr : Rationalization)
    (n : ℤ) (z : Extended (HF08SphereGrading D x c a) X N) :
    (∀ k : Fin (N+1), z k ∈ TensorDegree (HF08SphereGrading D x c a) ↥(HZ X k.val) (n-(k.val : ℤ))) ↔
      hfSingularDegree D x c a n (hfSingularWindowIso D x c a N h hr z) := by
  constructor
  · intro hz k
    by_cases hk : k ≤ N
    · let i : Fin (N+1) := ⟨k,by omega⟩
      change (hfWindowExtend (R := HF08Novikov D x c a) (hfSingularTerm D x c a) N z) i.val ∈ _
      rw [hfWindowExtend_in]
      exact hz i
    · change (hfWindowExtend (R := HF08Novikov D x c a) (hfSingularTerm D x c a) N z) k ∈ _
      rw [hfWindowExtend_out _ _ _ (by omega)]
      exact Submodule.zero_mem _
  · intro hz k
    have hk := hz k.val
    change (hfWindowExtend (R := HF08Novikov D x c a) (hfSingularTerm D x c a) N z) k.val ∈ _ at hk
    rw [hfWindowExtend_in] at hk
    exact hk
end Sphere
end ImplicitAtlas.Full.HF
end

