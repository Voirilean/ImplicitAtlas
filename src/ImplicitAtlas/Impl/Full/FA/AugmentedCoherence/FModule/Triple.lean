import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Obs
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open HA VA VA.ExteriorDual CycleProduct AugmentedFlow Enlarge FaceObs ProdNatural
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

open ProdNatural.Pairing
variable {A B C P Q U W D T Y : Pair}
  {E F G H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {e f g h m : ℕ}
  (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f)
  (hg : Module.finrank ℝ G = g) (hh : Module.finrank ℝ H = h)
  (hm : Module.finrank ℝ M = m)
  (u : (E × F) ≃L[ℝ] M) (v : (G × H) ≃L[ℝ] M)
  (ef : e + f = m) (gh : g + h = m)
  (ae : Top R E e) (bf : Top R F f) (cg : Top R G g) (dh : Top R H h)
  (hc : tprod R u ef ef he hf ae bf = tprod R v gh gh hg hh cg dh)

include hm hc in
theorem extraTwo
    (a : Pairing A (vec E he) P) (b : Pairing P (vec F hf) T)
    (c : Pairing A (vec G hg) Q) (d : Pairing Q (vec H hh) T)
    (hX : ∀ x e₁ f₁ g₁ h₁, u (e₁,f₁) = v (g₁,h₁) →
      b.f (a.f (x,e₁),f₁) = d.f (c.f (x,g₁),h₁))
    (hE : ∀ x e₁ f₁ g₁ h₁, u (e₁,f₁) = v (g₁,h₁) →
      b.obs (a.obs (x,e₁),f₁) = d.obs (c.obs (x,g₁),h₁))
    {p s t n : ℕ} (hs : p+e=s) (ht : p+g=t) (hn : s+f=n) (hn' : t+h=n) (x : Chains R A p) :
    b.mul R hn (a.mul R hs x ae) bf = d.mul R hn' (c.mul R ht x cg) dh := by
  subst s t
  let k := merge hg hh hm v c d
  have eq := Pairing.assoc R a b (ProdNatural.join he hf hm u) k
    (fun z i j => hX z i j (v.symm (u (i,j))).1 (v.symm (u (i,j))).2 (v.apply_symm_apply _).symm)
    (fun z i j => hE z i j (v.symm (u (i,j))).1 (v.symm (u (i,j))).2 (v.apply_symm_apply _).symm)
    (s := p+e) rfl hn ef (by omega) x ae bf
  have eq' := Pairing.assoc R c d (ProdNatural.join hg hh hm v) k
    (fun z i j => by
      change _ = d.f (c.f (z,(v.symm (v (i,j))).1),(v.symm (v (i,j))).2)
      rw [v.symm_apply_apply])
    (fun z i j => by
      change _ = d.obs (c.obs (z,(v.symm (v (i,j))).1),(v.symm (v (i,j))).2)
      rw [v.symm_apply_apply])
    (s := p+g) rfl hn' gh (by omega) x cg dh
  rw [eq, eq', join_mul R he hf hm u ef ef ae bf, join_mul R hg hh hm v gh gh cg dh, hc]

/- Regroup both triple products, collecting all added factors on the right. -/
include hm hc in
theorem extraThree
    (a : Pairing A B U) (a' : Pairing U (vec E he) P)
    (b : Pairing P C D) (b' : Pairing D (vec F hf) T)
    (c : Pairing B C W) (c' : Pairing W (vec G hg) Q)
    (d : Pairing A Q Y) (d' : Pairing Y (vec H hh) T)
    (hX : ∀ x y z e₁ f₁ g₁ h₁, u (e₁,f₁) = v (g₁,h₁) →
      b'.f (b.f (a'.f (a.f (x,y),e₁),z),f₁) = d'.f (d.f (x,c'.f (c.f (y,z),g₁)),h₁))
    (hE : ∀ x y z e₁ f₁ g₁ h₁, u (e₁,f₁) = v (g₁,h₁) →
      b'.obs (b.obs (a'.obs (a.obs (x,y),e₁),z),f₁) =
        d'.obs (d.obs (x,c'.obs (c.obs (y,z),g₁)),h₁))
    {p q r n : ℕ} (hn : p+q+e+r+f=n) (hn' : p+(q+r+g)+h=n)
    (x : Chains R A p) (y : Chains R B q) (z : Chains R C r) :
    b'.mul R hn (b.mul R rfl (a'.mul R rfl (a.mul R rfl x y) ae) z) bf =
      (-1 : R) ^ (r*e+C.dim*e) •
        d'.mul R hn' (d.mul R rfl x (c'.mul R rfl (c.mul R rfl y z) cg)) dh := by
  let l := middleMap (pre a a') b
  let k := Pairing.left (unitPairing B C) (unitPairing A (box B C))
  let j := Pairing.left (pre c c') d
  have eqL := middle R (pre a a') b (unitPairing (box A B) C) l
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (s := p+q+e) (t := p+q+r) (n := p+q+e+r) rfl rfl rfl (by omega)
    ((unitPairing A B).mul R rfl x y) ae z
  have eqR := Pairing.assoc R (unitPairing A (box B C)) j (pre c c') d
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (s := p+q+r) (t := q+r+g) (n := p+(q+r+g)) (by omega) (by omega) rfl rfl
    x ((unitPairing B C).mul R rfl y z) cg
  have eqK := Pairing.assoc R (unitPairing A B) k (unitPairing B C) (unitPairing A (box B C))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (s := p+q) (t := q+r) (n := p+q+r)
    rfl rfl rfl (by omega) x y z
  have eq := extraTwo R he hf hg hh hm u v ef gh ae bf cg dh hc l b' (pre k j) d'
    (fun s => hX s.1.1 s.1.2 s.2) (fun s => hE s.1.1 s.1.2 s.2)
    (p := p+q+r) (s := p+q+e+r) (t := p+(q+r+g)) (n := n) (by omega) (by omega) hn hn'
    ((unitPairing (box A B) C).mul R rfl ((unitPairing A B).mul R rfl x y) z)
  rw [pre_mul R a a' rfl x y ae, eqL, map_smul, LinearMap.smul_apply,
    pre_mul R c c' rfl y z cg, ← eqR, ← eqK,
    pre_mul R k j (show p+q+r+g=p+(q+r+g) by omega) _ z cg, eq]
  rfl

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
