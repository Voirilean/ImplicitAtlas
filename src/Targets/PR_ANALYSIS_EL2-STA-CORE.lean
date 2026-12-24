import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic

open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

open ImplicitAtlas.Full.EL DetFrame

theorem verify_PR_ANALYSIS_EL2_STA_CORE_coord_symm_apply {K F : Type} [AddCommGroup K] [Module ℝ K]
    [AddCommGroup F] [Module ℝ F] (P : DetFrame.Frame K) (Q : DetFrame.Frame F) (t : ℝ)
    (ω : topRealForms K) : (DetFrame.coord P Q).symm t ω = (t * ω P) • Q.det :=
  coord_symm_apply P Q t ω

theorem verify_PR_ANALYSIS_EL2_STA_CORE_coord_frameChange {A C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ A] [FiniteDimensional ℝ C]
    (a a' : DetFrame.Frame A) (c c' : DetFrame.Frame C) (y : topRealForms A →ₗ[ℝ] topRealForms C) :
    DetFrame.coord a' c' y = (a'.det a * c.det c') • DetFrame.coord a c y :=
  coord_frameChange a a' c c' y

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_frame_swap {A : Type} [AddCommGroup A] [Module ℝ A]
    (p q : DetFrame.Frame A) : p.det q * q.det p = 1 := det_frame_swap p q

theorem verify_PR_ANALYSIS_EL2_STA_CORE_append_apply_inl {A B K : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ A]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ K] (a : DetFrame.Frame A) (b : DetFrame.Frame B)
    (e : (A × B) ≃ₗ[ℝ] K) (j : Fin (Module.finrank ℝ A)) :
    DetFrame.append a b e (appendIndex e (Sum.inl j)) = e (a j, 0) := append_apply_inl a b e j

theorem verify_PR_ANALYSIS_EL2_STA_CORE_append_apply_inr {A B K : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ A]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ K] (a : DetFrame.Frame A) (b : DetFrame.Frame B)
    (e : (A × B) ≃ₗ[ℝ] K) (k : Fin (Module.finrank ℝ B)) :
    DetFrame.append a b e (appendIndex e (Sum.inr k)) = e (0, b k) := append_apply_inr a b e k

theorem verify_PR_ANALYSIS_EL2_STA_CORE_append_congr {A B K : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ A]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ K] (a : DetFrame.Frame A) (b : DetFrame.Frame B)
    (e e' : (A × B) ≃ₗ[ℝ] K) (h : ∀ p, e p = e' p) : DetFrame.append a b e = DetFrame.append a b e' :=
  append_congr a b e e' h

theorem verify_PR_ANALYSIS_EL2_STA_CORE_append_assoc {A B C K : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C] [FiniteDimensional ℝ K]
    (a : DetFrame.Frame A) (b : DetFrame.Frame B) (c : DetFrame.Frame C)
    (e : ((A × B) × C) ≃ₗ[ℝ] K) :
    DetFrame.append (DetFrame.append a b (LinearEquiv.refl ℝ (A × B))) c e =
      DetFrame.append a (DetFrame.append b c (LinearEquiv.refl ℝ (B × C)))
        ((LinearEquiv.prodAssoc ℝ A B C).symm.trans e) := append_assoc a b c e

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_append_block {X Y K : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ K] (π : K →ₗ[ℝ] X) (e e' : (X × Y) ≃ₗ[ℝ] K)
    (hπ : ∀ p, π (e p) = p.1) (hπ' : ∀ p, π (e' p) = p.1) (hY : ∀ η, e (0, η) = e' (0, η))
    (x x' : DetFrame.Frame X) (y y' : DetFrame.Frame Y) :
    (DetFrame.append x' y' e').det (DetFrame.append x y e) = x'.det x * y'.det y :=
  det_append_block π e e' hπ hπ' hY x x' y y'

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_append_block_upper {X Y K : Type} [AddCommGroup X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ K] (θ : K →ₗ[ℝ] Y) (e e' : (X × Y) ≃ₗ[ℝ] K)
    (hθ : ∀ p, θ (e p) = p.2) (hθ' : ∀ p, θ (e' p) = p.2) (hX : ∀ ξ, e (ξ, 0) = e' (ξ, 0))
    (x x' : DetFrame.Frame X) (y y' : DetFrame.Frame Y) :
    (DetFrame.append x' y' e').det (DetFrame.append x y e) = x'.det x * y'.det y :=
  det_append_block_upper θ e e' hθ hθ' hX x x' y y'

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_append_self {X Y K : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ K] (x : DetFrame.Frame X) (y : DetFrame.Frame Y)
    (e : (X × Y) ≃ₗ[ℝ] K) : (DetFrame.append x y e).det (DetFrame.append x y e) = 1 :=
  det_append_self x y e

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_push {A A' : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup A'] [Module ℝ A'] [FiniteDimensional ℝ A] [FiniteDimensional ℝ A']
    (a a' : DetFrame.Frame A) (u : A ≃ₗ[ℝ] A') : (DetFrame.push a u).det (DetFrame.push a' u) = a.det a' :=
  det_push a a' u

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_append_swap {X Y K : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ K] (x : DetFrame.Frame X) (y : DetFrame.Frame Y)
    (e : (X × Y) ≃ₗ[ℝ] K) :
    (DetFrame.append y x ((LinearEquiv.prodComm ℝ Y X).trans e)).det (DetFrame.append x y e)
      = (-1) ^ (Module.finrank ℝ X * Module.finrank ℝ Y) := det_append_swap x y e

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_append_trans {X Y X' Y' X'' Y'' K : Type} [AddCommGroup X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y']
    [Module ℝ Y'] [AddCommGroup X''] [Module ℝ X''] [AddCommGroup Y''] [Module ℝ Y''] [AddCommGroup K]
    [Module ℝ K] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X']
    [FiniteDimensional ℝ Y'] [FiniteDimensional ℝ X''] [FiniteDimensional ℝ Y''] [FiniteDimensional ℝ K]
    (e : (X × Y) ≃ₗ[ℝ] K) (e' : (X' × Y') ≃ₗ[ℝ] K) (e'' : (X'' × Y'') ≃ₗ[ℝ] K) (x : DetFrame.Frame X)
    (y : DetFrame.Frame Y) (x' : DetFrame.Frame X') (y' : DetFrame.Frame Y') (x'' : DetFrame.Frame X'')
    (y'' : DetFrame.Frame Y'') :
    (DetFrame.append x'' y'' e'').det (DetFrame.append x y e)
      = (DetFrame.append x'' y'' e'').det (DetFrame.append x' y' e')
          * (DetFrame.append x' y' e').det (DetFrame.append x y e) :=
  det_append_trans e e' e'' x y x' y' x'' y''

theorem verify_PR_ANALYSIS_EL2_STA_CORE_det_append_middle_swap {X₁ X₂ X₃ X₄ K : Type} [AddCommGroup X₁]
    [Module ℝ X₁] [AddCommGroup X₂] [Module ℝ X₂] [AddCommGroup X₃] [Module ℝ X₃] [AddCommGroup X₄]
    [Module ℝ X₄] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [FiniteDimensional ℝ X₃] [FiniteDimensional ℝ X₄] [FiniteDimensional ℝ K] (a₁ : DetFrame.Frame X₁)
    (a₂ : DetFrame.Frame X₂) (a₃ : DetFrame.Frame X₃) (a₄ : DetFrame.Frame X₄)
    (e : ((X₁ × X₂) × (X₃ × X₄)) ≃ₗ[ℝ] K) :
    (DetFrame.append (DetFrame.append a₁ a₃ (LinearEquiv.refl ℝ (X₁ × X₃)))
        (DetFrame.append a₂ a₄ (LinearEquiv.refl ℝ (X₂ × X₄))) ((middleSwap X₁ X₂ X₃ X₄).trans e)).det
        (DetFrame.append (DetFrame.append a₁ a₂ (LinearEquiv.refl ℝ (X₁ × X₂)))
          (DetFrame.append a₃ a₄ (LinearEquiv.refl ℝ (X₃ × X₄))) e)
      = (-1) ^ (Module.finrank ℝ X₂ * Module.finrank ℝ X₃) :=
  det_append_middle_swap a₁ a₂ a₃ a₄ e

theorem verify_PR_ANALYSIS_EL2_STA_CORE_push_append_compat {X Y X' Y' K K' : Type} [AddCommGroup X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y']
    [Module ℝ Y'] [AddCommGroup K] [Module ℝ K] [AddCommGroup K'] [Module ℝ K'] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X'] [FiniteDimensional ℝ Y'] [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ K'] (e : (X × Y) ≃ₗ[ℝ] K) (e' : (X' × Y') ≃ₗ[ℝ] K') (ξ : X ≃ₗ[ℝ] X')
    (η : Y ≃ₗ[ℝ] Y') (ζ : K ≃ₗ[ℝ] K') (x : DetFrame.Frame X) (y : DetFrame.Frame Y)
    (h : ∀ p, ζ (e p) = e' (ξ p.1, η p.2)) :
    DetFrame.push (DetFrame.append x y e) ζ = DetFrame.append (DetFrame.push x ξ) (DetFrame.push y η) e' :=
  push_append_compat e e' ξ η ζ x y h

theorem verify_PR_ANALYSIS_EL2_STA_CORE_transport_frameIndependent {A A' C C' : Type} [AddCommGroup A]
    [Module ℝ A] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup C] [Module ℝ C] [AddCommGroup C']
    [Module ℝ C'] [FiniteDimensional ℝ A] [FiniteDimensional ℝ A'] [FiniteDimensional ℝ C]
    [FiniteDimensional ℝ C'] (a a'' : DetFrame.Frame A) (c c'' : DetFrame.Frame C) (u : A ≃ₗ[ℝ] A')
    (v : C ≃ₗ[ℝ] C') (x : topRealForms A →ₗ[ℝ] topRealForms C) :
    DetFrame.transport a'' c'' u v x = DetFrame.transport a c u v x :=
  transport_frameIndependent a a'' c c'' u v x

theorem verify_PR_ANALYSIS_EL2_STA_CORE_pair_frameIndependent {A A' A'' C C' C'' : Type} [AddCommGroup A]
    [Module ℝ A] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup A''] [Module ℝ A''] [AddCommGroup C]
    [Module ℝ C] [AddCommGroup C'] [Module ℝ C'] [AddCommGroup C''] [Module ℝ C''] [FiniteDimensional ℝ A]
    [FiniteDimensional ℝ A'] [FiniteDimensional ℝ A''] [FiniteDimensional ℝ C] [FiniteDimensional ℝ C']
    [FiniteDimensional ℝ C''] (a a'' : DetFrame.Frame A) (c c'' : DetFrame.Frame C)
    (a' a''' : DetFrame.Frame A') (c' c''' : DetFrame.Frame C') (u : (A × A') ≃ₗ[ℝ] A'')
    (v : (C × C') ≃ₗ[ℝ] C'') (x : topRealForms A →ₗ[ℝ] topRealForms C)
    (y : topRealForms A' →ₗ[ℝ] topRealForms C') :
    DetFrame.pair a'' c'' a''' c''' u v x y = DetFrame.pair a c a' c' u v x y :=
  pair_frameIndependent a a'' c c'' a' a''' c' c''' u v x y

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
