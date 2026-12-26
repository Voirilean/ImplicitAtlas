import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Sign.Basic

noncomputable section
open ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_WELLPOSED_SIGN :
    ∀ (n : ℕ) (U : Set (Euc n)), IsOpen U → IsPreconnected U →
      ∀ (p : Euc (n + 1)) (f : Euc n → Euc (n + 1)),
        IsPLMap (Subtype.val : U → Euc n) (fun y : U => f y.1) →
        (∀ y ∈ U, f y ≠ p) →
        (∀ y ∈ U, ∀ y' ∈ U, ∀ t t' : ℝ, 0 < t → 0 < t' → t • (f y - p) = t' • (f y' - p) → y = y') →
        ∃ s : ℤˣ, ∀ (W : Set (Euc n)) (L : Euc n →ᵃ[ℝ] Euc (n + 1)), IsOpen W → W ⊆ U →
          Set.EqOn f L W → ∀ x ∈ W,
            LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight (L x - p) +
              L.linear.comp (LinearMap.funLeft ℝ ℝ Fin.succ)) ≠ 0 ∧
            signOf (LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight (L x - p) +
              L.linear.comp (LinearMap.funLeft ℝ ℝ Fin.succ))) = s :=
  @ImplicitAtlas.Full.EQ.MFWellPosed.Sign.proved

end
