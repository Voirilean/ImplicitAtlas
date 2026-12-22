import Mathlib
import ImplicitAtlas.Specs.Full.MC.BrokenMorseLines
import ImplicitAtlas.Specs.Full.MC.MorseOrientationSign

open ImplicitAtlas.Full.MC ImplicitAtlas.Full.MC.MorseOrientation

example {L : Type} [AddCommGroup L] [Module ℤ L] (ℓ : L →ₗ[ℤ] ℤ) (ω : L) :
    orientationSign ℓ ω = ℓ ω := rfl
example (z : ℤ) : paritySign z = if z % 2 = 0 then 1 else -1 := rfl
example (n : ℕ) : paritySign (n : ℤ) = (-1 : ℤ) ^ n := paritySign_ofNat n
example (φ : negativeLine) : φ = negativeTriv φ • standardNegative := negativeLine_eq_smul φ
example {L : Type} [AddCommGroup L] [Module ℤ L] (ℓ : L →ₗ[ℤ] ℤ) (ω : L)
    (h : IsOrientationGenerator ℓ ω) :
    (if orientationPositive ℓ ω then (1 : ℤ) else -1) = orientationSign ℓ ω :=
  orientationSign_eq_count ℓ ω h
example {P : Type} {F : FloerOrientationLines P} (τ : CoherentTrivialization F) (p q r : P) :
    F.glue p q r (TensorProduct.tmul ℤ (τ.generator p q) (τ.generator q r)) = τ.generator p r :=
  τ.glue_generator p q r
example {P : Type} (S : SimplexOrientationSystem) (F : FloerOrientationLines P) (n k : ℕ)
    (hk : 0 < k) (hkn : k < n) (p q : P) (τ : CoherentTrivialization F) :
    c139 S F n k hk hkn p q (TensorProduct.tmul ℤ (S.generator n) (τ.generator p q)) =
      (-1 : ℤ) ^ k • TensorProduct.tmul ℤ (S.generator (n - 1)) (τ.generator p q) :=
  c139_generator S F n k hk hkn p q τ