import ImplicitAtlas.Impl.Full.GW.TamePath.Fiber
open ImplicitAtlas.Impl.Full.GW.TamePath.Fiber

theorem verify_GW_TAME_PATH_FIBER {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (∀ (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {A B : E →L[ℝ] E}, (∀ v, v ≠ 0 → 0 < ω v (A v)) →
        (∀ v, v ≠ 0 → 0 < ω v (B v)) → IsUnit (A + B)) ∧
    (∀ {A B : E →L[ℝ] E}, (∀ v, A (A v) = -v) → (∀ v, B (B v) = -v) → IsUnit (A + B) →
        ∀ v, ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.S A B (A v) = -A (ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.S A B v)) ∧
    (∀ (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {A B : E →L[ℝ] E}, (∀ v, A (A v) = -v) → (∀ v, B (B v) = -v) →
        (∀ v, v ≠ 0 → 0 < ω v (A v)) → (∀ v, v ≠ 0 → 0 < ω v (B v)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 + t • ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.S A B)) ∧
    (∀ (A B : E →L[ℝ] E), (∀ v, A (A v) = -v) → ∀ t : ℝ, IsUnit (1 + t • ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.S A B) →
        ∀ v, ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.Jt A B t (ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.Jt A B t v) = -v) ∧
    (∀ (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {A B : E →L[ℝ] E}, (∀ v, A (A v) = -v) → (∀ v, B (B v) = -v) →
        (∀ v, v ≠ 0 → 0 < ω v (A v)) → (∀ v, v ≠ 0 → 0 < ω v (B v)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ {v : E}, v ≠ 0 → 0 < ω v (ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.Jt A B t v)) ∧
    (∀ (A B : E →L[ℝ] E) (v : E), ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.Jt A B 0 v = A v) ∧
    (∀ (A B : E →L[ℝ] E), (∀ v, A (A v) = -v) → (∀ v, B (B v) = -v) → IsUnit (A + B) →
        ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.Jt A B 1 = B) ∧
    (∀ (C : E ≃L[ℝ] E) (A B : E →L[ℝ] E),
        ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.S ((C.symm : E →L[ℝ] E) ∘L A ∘L (C : E →L[ℝ] E))
          ((C.symm : E →L[ℝ] E) ∘L B ∘L (C : E →L[ℝ] E)) =
        (C.symm : E →L[ℝ] E) ∘L ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.S A B ∘L (C : E →L[ℝ] E)) ∧
    (∀ (C : E ≃L[ℝ] E) (A B : E →L[ℝ] E) (t : ℝ),
        ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.Jt ((C.symm : E →L[ℝ] E) ∘L A ∘L (C : E →L[ℝ] E))
          ((C.symm : E →L[ℝ] E) ∘L B ∘L (C : E →L[ℝ] E)) t =
        (C.symm : E →L[ℝ] E) ∘L ImplicitAtlas.Impl.Full.GW.TamePath.Fiber.Jt A B t ∘L (C : E →L[ℝ] E)) :=
  ⟨isUnit_add, S_anti,
    fun ω A B hA2 hB2 htA htB t ht => isUnit_one_add ω hA2 hB2 htA htB ht,
    Jt_sq,
    fun ω A B hA2 hB2 htA htB t ht v hv => Jt_tame ω hA2 hB2 htA htB ht hv,
    Jt_zero, Jt_one, S_conj, Jt_conj⟩
