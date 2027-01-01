import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame

/-!
# Operator Conjugation and Square-Zero Splitting Shear for `GeometryAlign` (Pardon B.13 Steps 6–7)
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SplittingShear
set_option maxHeartbeats 800000

section CanonicalC

variable {m d : ℕ}

theorem conj_C_of_canonical {a b : ModelAt m d}
    (P : a.W ≃L[ℝ] b.W) (R : a.Y ≃L[ℝ] b.Y)
    (hJ : ∀ w, P (a.J.J w) = b.J.J (P w))
    (hK : ∀ y, R (a.K.J y) = b.K.J (R y))
    (hD : ∀ w, R (a.M.D w) = b.M.D (P w))
    (hCa : ∀ w, (2 : ℝ) • a.M.C w = a.M.D w - a.K.J (a.M.D (a.J.J w)))
    (hCb : ∀ w, (2 : ℝ) • b.M.C w = b.M.D w - b.K.J (b.M.D (b.J.J w)))
    (w : a.W) : R (a.M.C w) = b.M.C (P w) := by
  have h2 : (2 : ℝ) • R (a.M.C w) = (2 : ℝ) • b.M.C (P w) := by
    rw [← R.map_smul, hCa w, map_sub, hD w, hK, hD, hJ, ← hCb (P w)]
  exact smul_right_injective b.Y (two_ne_zero : (2 : ℝ) ≠ 0) h2

end CanonicalC

section ShearAssembly

variable {m d : ℕ}

def kerEquiv {a b : ModelAt m d}
    (P : a.W ≃L[ℝ] b.W) (R : a.Y ≃L[ℝ] b.Y)
    (hD : ∀ w, R (a.M.D w) = b.M.D (P w)) :
    operatorKernel a.M.D ≃ₗ[ℝ] operatorKernel b.M.D where
  toFun v := ⟨P v.1, by
    change b.M.D (P v.1) = 0
    rw [← hD v.1, show a.M.D v.1 = 0 from v.2, map_zero]⟩
  invFun v := ⟨P.symm v.1, by
    change a.M.D (P.symm v.1) = 0
    apply R.injective
    rw [hD, P.apply_symm_apply, map_zero]
    exact v.2⟩
  left_inv v := Subtype.ext (P.symm_apply_apply v.1)
  right_inv v := Subtype.ext (P.apply_symm_apply v.1)
  map_add' u v := Subtype.ext (P.map_add u.1 v.1)
  map_smul' c v := Subtype.ext (P.map_smul c v.1)

theorem aligned_of_splitting_diff {a b : ModelAt m d}
    {B_sp : Type*} [AddCommGroup B_sp] [Module ℝ B_sp]
    (P : a.W ≃L[ℝ] b.W) (R : a.Y ≃L[ℝ] b.Y)
    (hJ : ∀ w, P (a.J.J w) = b.J.J (P w))
    (hK : ∀ y, R (a.K.J y) = b.K.J (R y))
    (hD : ∀ w, R (a.M.D w) = b.M.D (P w))
    (hC : ∀ w, R (a.M.C w) = b.M.C (P w))
    (A : Marks ≃ₗ[ℂ] Marks) (B : Par m →ₗ[ℝ] Marks)
    (πB : Q m d →ₗ[ℝ] B_sp)
    (hExtra_T : ∀ q : Q m d,
      ((a.M.frame.trans (kerEquiv P R hD)).trans b.M.frame.symm q).2.2 = q.2.2)
    (hExtra_0 : ∀ t : Par d,
      P (a.M.frame (0, 0, t)).val = (b.M.frame (0, 0, t)).val)
    (hBase : ∀ q : Q m d,
      πB ((a.M.frame.trans (kerEquiv P R hD)).trans b.M.frame.symm q) =
        πB (shear (markLift d B) (markLift_sq d B) 1 (adjust m d A q)))
    (hKer : ∀ q : Q m d,
      πB (shear (markLift d B) (markLift_sq d B) 1 (adjust m d A q)) = 0 →
        P (a.M.frame q).val =
          (b.M.frame (shear (markLift d B) (markLift_sq d B) 1 (adjust m d A q))).val) :
    Aligned a b := by
  let T : Q m d ≃ₗ[ℝ] Q m d := (a.M.frame.trans (kerEquiv P R hD)).trans b.M.frame.symm
  let M : Q m d ≃ₗ[ℝ] Q m d :=
    (adjust m d A).trans (shear (markLift d B) (markLift_sq d B) 1)
  have hM_app : ∀ q : Q m d,
      M q = shear (markLift d B) (markLift_sq d B) 1 (adjust m d A q) := fun _ => rfl
  have hTval : ∀ q : Q m d, (b.M.frame (T q)).val = P (a.M.frame q).val := by
    intro q
    change (b.M.frame (b.M.frame.symm (kerEquiv P R hD (a.M.frame q)))).val = _
    rw [b.M.frame.apply_symm_apply]
    rfl
  have hM_extra : ∀ q : Q m d, (M q).2.2 = q.2.2 := by
    intro ⟨x, p, t⟩
    change (t + (1 : ℝ) • (0 : Par d)) = t
    simp
  have hM_0 : ∀ t : Par d, M (0, 0, t) = (0, 0, t) := by
    intro t
    change ((0, A 0, t) : Q m d) + (1 : ℝ) • ((0, B 0, 0) : Q m d) = (0, 0, t)
    simp
  have hT_0 : ∀ t : Par d, T (0, 0, t) = (0, 0, t) := by
    intro t
    apply b.M.frame.injective
    apply Subtype.ext
    rw [hTval]
    exact hExtra_0 t
  have hTM_ker : ∀ v : Q m d, πB v = 0 → T (M.symm v) = v := by
    intro v hv
    have hv' : πB (M (M.symm v)) = 0 := by rwa [M.apply_symm_apply]
    have hP := hKer (M.symm v) hv'
    apply b.M.frame.injective
    apply Subtype.ext
    rw [hTval, hP, ← hM_app, M.apply_symm_apply]
  let S : Q m d →ₗ[ℝ] Q m d := (M.symm.trans T).toLinearMap - LinearMap.id
  have hS_πB : ∀ v : Q m d, πB (S v) = 0 := by
    intro v
    change πB (T (M.symm v) - v) = 0
    rw [map_sub, hBase (M.symm v), ← hM_app, M.apply_symm_apply, sub_self]
  have hS_sq : ∀ v : Q m d, S (S v) = 0 := by
    intro v
    change T (M.symm (S v)) - S v = 0
    rw [hTM_ker (S v) (hS_πB v), sub_self]
  have hS_0 : ∀ t : Par d, S (0, 0, t) = 0 := by
    intro t
    change T (M.symm (0, 0, t)) - (0, 0, t) = 0
    have hMs : M.symm (0, 0, t) = (0, 0, t) := by
      apply M.injective; rw [M.apply_symm_apply, hM_0]
    rw [hMs, hT_0 t, sub_self]
  have hS_2 : ∀ v : Q m d, (S v).2.2 = 0 := by
    intro v
    change (T (M.symm v)).2.2 - v.2.2 = 0
    have h1 : (T (M.symm v)).2.2 = (M.symm v).2.2 := hExtra_T (M.symm v)
    have h2 : (M (M.symm v)).2.2 = (M.symm v).2.2 := hM_extra (M.symm v)
    rw [M.apply_symm_apply] at h2
    rw [h1, ← h2, sub_self]
  dsimp only [Aligned, Identified, ModelAt.rebase]
  refine ⟨A, B, S, hS_sq, hS_0, hS_2, P, R, hJ, hK, hD, hC, ?_⟩
  intro q
  have hshear : shear S hS_sq 1 (M q) = T q := by
    change M q + (1 : ℝ) • (T (M.symm (M q)) - M q) = T q
    rw [M.symm_apply_apply, one_smul]
    abel
  have hEq : (b.M.frame (shear S hS_sq 1 (M q))).val = (b.M.frame (T q)).val := by
    rw [hshear]
  have hTval : (b.M.frame (T q)).val = P (a.M.frame q).val := by
    change (b.M.frame (b.M.frame.symm (kerEquiv P R hD (a.M.frame q)))).val = _
    rw [b.M.frame.apply_symm_apply]
    rfl
  simpa only [LinearEquiv.trans_apply, hM_app] using (hEq.trans hTval).symm

end ShearAssembly

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.SplittingShear
