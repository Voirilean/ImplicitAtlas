import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Pair
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

/-- Free product before the map of pairs. -/
def box (A B : Pair) : Pair where
  X := A.X × B.X
  Z := relativeShuffleSet A.Z B.Z
  E := A.E × B.E
  dim := A.dim + B.dim
  rank := by rw [Module.finrank_prod, A.rank, B.rank]

def unitPairing (A B : Pair) : Pairing A B (box A B) where
  f := ContinuousMap.id _
  hf := fun _ h => h
  obs := ContinuousLinearEquiv.refl ℝ _

namespace Pairing
variable {A B C D G T : Pair}

def flip (i : Pairing A B C) : Pairing B A C where
  f := i.f.comp (swapC _ _)
  hf := i.hf.comp (relativeShuffleSet_swap _ _)
  obs := (LinearEquiv.prodComm ℝ B.E A.E).toContinuousLinearEquiv.trans i.obs

/-- Reassociate the source, leaving the final image fixed. -/
def right (i : Pairing A B D) (j : Pairing D C T) : Pairing A (box B C) T where
  f := ⟨fun z => j.f (i.f (z.1,z.2.1),z.2.2), by
    exact j.f.continuous.comp ((i.f.continuous.comp
      (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).prod_mk
      (continuous_snd.comp continuous_snd))⟩
  hf := by
    rintro ⟨x,y,z⟩ (⟨hx,_⟩|⟨_,⟨hy,_⟩|⟨_,hz⟩⟩)
    · exact j.hf (Or.inl ⟨i.hf (Or.inl ⟨hx,trivial⟩),trivial⟩)
    · exact j.hf (Or.inl ⟨i.hf (Or.inr ⟨trivial,hy⟩),trivial⟩)
    · exact j.hf (Or.inr ⟨trivial,hz⟩)
  obs := (LinearEquiv.prodAssoc ℝ A.E B.E C.E).symm.toContinuousLinearEquiv.trans
    ((prodEq i.obs (ContinuousLinearEquiv.refl ℝ C.E)).trans j.obs)

def left (i : Pairing B C D) (j : Pairing A D T) : Pairing (box A B) C T where
  f := ⟨fun z => j.f (z.1.1,i.f (z.1.2,z.2)), by
    exact j.f.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk
      (i.f.continuous.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))⟩
  hf := by
    rintro ⟨⟨x,y⟩,z⟩ (⟨⟨hx,_⟩|⟨_,hy⟩,_⟩|⟨_,hz⟩)
    · exact j.hf (Or.inl ⟨hx,trivial⟩)
    · exact j.hf (Or.inr ⟨trivial,i.hf (Or.inl ⟨hy,trivial⟩)⟩)
    · exact j.hf (Or.inr ⟨trivial,i.hf (Or.inr ⟨trivial,hz⟩)⟩)
  obs := (LinearEquiv.prodAssoc ℝ A.E B.E C.E).toContinuousLinearEquiv.trans
    ((prodEq (ContinuousLinearEquiv.refl ℝ A.E) i.obs).trans j.obs)

/-- Move an added fundamental chain past the second input. -/
theorem middle (i : Pairing A B D) (j : Pairing D C T)
    (k : Pairing A C G) (l : Pairing G B T)
    (hf : ∀ x y z, j.f (i.f (x,y),z) = l.f (k.f (x,z),y))
    (ho : ∀ x y z, j.obs (i.obs (x,y),z) = l.obs (k.obs (x,z),y))
    {p q r s t n : ℕ} (h₁ : p + q = s) (h₂ : s + r = n) (h₃ : p + r = t)
    (h₄ : t + q = n) (x : Chains R A p) (y : Chains R B q) (z : Chains R C r) :
    j.mul R h₂ (i.mul R h₁ x y) z =
      (-1 : R) ^ (r*q + C.dim*B.dim) • l.mul R h₄ (k.mul R h₃ x z) y := by
  let w := unitPairing C B
  rw [assoc R i j w.flip (right k l) hf ho h₁ h₂ (Nat.add_comm q r) (by omega),
    swap R w w.flip (fun _ _ => rfl) (fun _ _ => rfl) rfl (Nat.add_comm q r),
    map_smul, assoc R k l w (right k l) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      h₃ h₄ rfl (by omega)]

variable {F H : Pair}

/-- The first multiplication followed by the second input, with the middle two
positions exchanged. -/
def middleMap (i : Pairing A F D) (j : Pairing D B T) : Pairing (box A B) F T :=
  left (unitPairing F B).flip (right i j)

def exchange (i : Pairing A F D) (j : Pairing B H G) (k : Pairing D G T) :
    Pairing (box A B) (box F H) T :=
  right (middleMap i (unitPairing D B)) (left j k)

theorem interchange (i : Pairing A F D) (j : Pairing B H G) (k : Pairing D G T)
    {p q r s t u n : ℕ} (h₁ : p + r = t) (h₂ : q + s = u) (h₃ : t + u = n)
    (x : Chains R A p) (a : Chains R F r) (y : Chains R B q) (b : Chains R H s) :
    k.mul R h₃ (i.mul R h₁ x a) (j.mul R h₂ y b) =
      (-1 : R) ^ (q*r + B.dim*F.dim) •
        (exchange i j k).mul R (show (p+q)+(r+s) = n by omega)
          ((unitPairing A B).mul R rfl x y) ((unitPairing F H).mul R rfl a b) := by
  let l := unitPairing D B
  let m := middleMap i l
  rw [← assoc R l (left j k) j k (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := t) (q := q) (r := s) (s := t+q) (t := u) (n := n)
        rfl (by omega) h₂ h₃,
    middle R i l (unitPairing A B) m (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (p := p) (q := r) (r := q) (s := t) (t := p+q) (n := t+q) h₁ rfl rfl (by omega),
    map_smul, LinearMap.smul_apply,
    assoc R m (left j k) (unitPairing F H) (exchange i j k)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := p+q) (q := r) (r := s) (s := t+q) (t := r+s) (n := n) (by omega) (by omega) rfl (by omega)]

end Pairing
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
