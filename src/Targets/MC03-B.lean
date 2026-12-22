import Mathlib
import ImplicitAtlas.Specs.Full.MC.BrokenMorseLines
import ImplicitAtlas.Specs.Full.MC.MorseOrientationSign
import ImplicitAtlas.Specs.Full.MC.SignedMorseCounts

open ImplicitAtlas.Full.MC

example {T : Type} [Fintype T] (positive : T → Bool) :
    orientedCount positive = ∑ t : T, if positive t then (1 : ℤ) else -1 := rfl
example {P : Type} (ind : P → ℤ) (c : P → P → ℤ) (p q : P) :
    morseEntry ind c p q = if ind q - ind p = 1 then c p q else 0 := rfl
example {P : Type} [Fintype P] (d : P → P → ℤ) (p r : P) :
    morseSquare d p r = ∑ q : P, d p q * d q r := rfl
example {P : Type} [Fintype P] {ind : P → ℤ} (D : RigidTrajectoryData P ind) (p q : P)
    (h : ind q - ind p = 1) :
    signedCount D p q h = orientedCount (fun x => decide (D.sign p q h x = 1)) :=
  signedCount_eq_orientedCount D p q h
example {P : Type} [Fintype P] {ind : P → ℤ} (D : RigidTrajectoryData P ind)
    (hcancel : CancellationStatement D) (p r : P) :
    morseSquare (fun p q => morseEntry ind (morseCoefficient D) p q) p r = 0 :=
  morseSquare_eq_zero D hcancel p r
example {P : Type} [Fintype P] {ind : P → ℤ} (D : RigidTrajectoryData P ind) (n : P → P → ℤ)
    (h : ∀ p q : P, ind q - ind p = 1 → n q p = morseEntry ind (morseCoefficient D) p q) :
    MorseDualStatement D n := morseDualStatement_of_transpose D n h
example {P : Type} [Fintype P] {ind : P → ℤ} (D : RigidTrajectoryData P ind) (i : ℤ)
    (p : {p : P // ind p = i}) (q : {q : P // ind q = i + 1}) :
    morseDifferential D i (Finsupp.single p (1 : ℤ)) q = morseEntry ind (morseCoefficient D) ↑p ↑q :=
  morseDifferential_single D i p q