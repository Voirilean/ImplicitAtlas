import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Tree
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

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {e f h : ℕ}

def vec (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hd : Module.finrank ℝ E = d) : Pair where
  X := E
  Z := {0}ᶜ
  E := E
  dim := d
  rank := hd

def join (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f)
    (hh : Module.finrank ℝ H = h) (u : (E × F) ≃L[ℝ] H) :
    Pairing (vec E he) (vec F hf) (vec H hh) :=
  ⟨(prodMapC u : C(E × F, H)), ExteriorDual.prod_mapsTo u, u⟩

namespace Pairing
variable {A B C D G T : Pair}

def pre (i : Pairing A B D) (j : Pairing D C T) : Pairing (box A B) C T where
  f := j.f.comp (i.f.prodMap (ContinuousMap.id _))
  hf := by
    rintro ⟨⟨x,y⟩,z⟩ (⟨hx,_⟩|⟨_,hz⟩)
    · exact j.hf (Or.inl ⟨i.hf hx,trivial⟩)
    · exact j.hf (Or.inr ⟨trivial,hz⟩)
  obs := (prodEq i.obs (ContinuousLinearEquiv.refl ℝ _)).trans j.obs

theorem pre_mul (i : Pairing A B D) (j : Pairing D C T) {p q r n : ℕ}
    (hn : p+q+r = n) (x : Chains R A p) (y : Chains R B q) (z : Chains R C r) :
    j.mul R hn (i.mul R rfl x y) z =
      (pre i j).mul R hn ((unitPairing A B).mul R rfl x y) z := by
  rw [assoc R i j (unitPairing B C) (right i j) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      rfl hn rfl (by omega),
    assoc R (unitPairing A B) (pre i j) (unitPairing B C) (right i j)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl hn rfl (by omega)]

def merge (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f)
    (hh : Module.finrank ℝ H = h) (u : (E × F) ≃L[ℝ] H)
    (i : Pairing A (vec E he) D) (j : Pairing D (vec F hf) T) :
    Pairing A (vec H hh) T where
  f := (right i j).f.comp ((ContinuousMap.id _).prodMap (⟨u.symm, u.symm.continuous⟩ : C(H, E × F)))
  hf := by
    rintro ⟨x,z⟩ (⟨hx,_⟩|⟨_,hz⟩)
    · exact (right i j).hf (Or.inl ⟨hx,trivial⟩)
    · apply (right i j).hf
      refine Or.inr ⟨trivial,?_⟩
      by_cases hc : (u.symm z).1 = 0
      · refine Or.inr ⟨trivial,fun h0 => hz ?_⟩
        have eq : u.symm z = 0 := Prod.ext hc h0
        exact u.symm.injective (eq.trans (map_zero _).symm)
      · exact Or.inl ⟨hc,trivial⟩
  obs := (prodEq (ContinuousLinearEquiv.refl ℝ _) u.symm).trans (right i j).obs

theorem join_mul (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f)
    (hh : Module.finrank ℝ H = h) (u : (E × F) ≃L[ℝ] H) {p q n : ℕ}
    (h₁ : p+q=n) (h₂ : e+f=h) (x : Tw R E p e) (y : Tw R F q f) :
    (join he hf hh u).mul R h₁ x y = tprod R u h₁ h₂ he hf x y := by
  subst n
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha,hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul c d =>
      rw [mul_tmul, tprod_tmul]
      rfl

section Comparison
variable {I J K M : Type}
  [NormedAddCommGroup I] [NormedSpace ℝ I] [FiniteDimensional ℝ I]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {i j k m : ℕ} {P Q S : Pair}

/-- Compare an exterior product of two enlargements with an enlargement
of an exterior product. The two maps must agree in the deformation and
obstruction coordinates after regrouping the added factors. -/
theorem compare
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f)
    (hh : Module.finrank ℝ H = h) (hi : Module.finrank ℝ I = i)
    (hj : Module.finrank ℝ J = j) (hk : Module.finrank ℝ K = k)
    (hm : Module.finrank ℝ M = m)
    (a : Pairing A (vec E he) C) (b : Pairing B (vec F hf) D)
    (c : Pairing C D P) (d : Pairing P (vec H hh) T)
    (l : Pairing A B Q) (r : Pairing Q (vec I hi) S) (s : Pairing S (vec J hj) T)
    (u : (E × F) ≃L[ℝ] K) (v : (K × H) ≃L[ℝ] M) (w : (I × J) ≃L[ℝ] M)
    (ef : e + f = k) (kh : k + h = m) (ij : i + j = m)
    (ae : Top R E e) (bf : Top R F f) (ch : Top R H h)
    (li : Top R I i) (rj : Top R J j)
    (hc : tprod R v kh kh hk hh (tprod R u ef ef he hf ae bf) ch =
          tprod R w ij ij hi hj li rj)
    (hX : ∀ x y e₁ f₁ h₁ i₁ j₁, v (u (e₁,f₁),h₁) = w (i₁,j₁) →
      d.f (c.f (a.f (x,e₁),b.f (y,f₁)),h₁) = s.f (r.f (l.f (x,y),i₁),j₁))
    (hE : ∀ x y e₁ f₁ h₁ i₁ j₁, v (u (e₁,f₁),h₁) = w (i₁,j₁) →
      d.obs (c.obs (a.obs (x,e₁),b.obs (y,f₁)),h₁) =
        s.obs (r.obs (l.obs (x,y),i₁),j₁))
    {p q n : ℕ} (hn : (p+e)+(q+f)+h=n) (hn' : p+q+i+j=n)
    (x : Chains R A p) (y : Chains R B q) :
    d.mul R hn (c.mul R rfl (a.mul R rfl x ae) (b.mul R rfl y bf)) ch =
      (-1 : R) ^ (q*e+B.dim*e) •
        s.mul R hn' (r.mul R rfl (l.mul R rfl x y) li) rj := by
  let g := merge hi hj hm w (pre l r) s
  let t := pre (join he hf hk u) (join hk hh hm v)
  have ht : t.mul R (show e+f+h=m by omega)
      ((unitPairing (vec E he) (vec F hf)).mul R rfl ae bf) ch =
      (join hi hj hm w).mul R ij li rj := by
    unfold t
    rw [← pre_mul]
    subst ef
    rw [join_mul R he hf hk u rfl rfl ae bf,
      join_mul R hk hh hm v kh kh _ ch, join_mul R hi hj hm w ij ij li rj]
    exact hc
  have eq := assoc R (exchange a b c) d t g
    (fun z g₁ h₁ => hX z.1 z.2 g₁.1 g₁.2 h₁
      (w.symm (v (u g₁,h₁))).1 (w.symm (v (u g₁,h₁))).2 (w.apply_symm_apply _).symm)
    (fun z g₁ h₁ => hE z.1 z.2 g₁.1 g₁.2 h₁
      (w.symm (v (u g₁,h₁))).1 (w.symm (v (u g₁,h₁))).2 (w.apply_symm_apply _).symm)
    (p := p+q) (q := e+f) (r := h) (s := (p+e)+(q+f)) (t := m) (n := n)
    (by omega) hn (by omega) (by omega)
    ((unitPairing A B).mul R rfl x y)
    ((unitPairing (vec E he) (vec F hf)).mul R rfl ae bf) ch
  have eq' := assoc R (pre l r) s (join hi hj hm w) g
    (fun z i₁ j₁ => by
      change _ = s.f ((pre l r).f (z,(w.symm (w (i₁,j₁))).1),(w.symm (w (i₁,j₁))).2)
      rw [w.symm_apply_apply])
    (fun z i₁ j₁ => by
      change _ = s.obs ((pre l r).obs (z,(w.symm (w (i₁,j₁))).1),(w.symm (w (i₁,j₁))).2)
      rw [w.symm_apply_apply])
    (p := p+q) (q := i) (r := j) (s := p+q+i) (t := m) (n := n)
    rfl hn' ij (by omega) ((unitPairing A B).mul R rfl x y) li rj
  rw [interchange R a b c rfl rfl rfl x ae y bf, map_smul, LinearMap.smul_apply,
    pre_mul R l r rfl x y li, eq, ht, eq']
  rfl

end Comparison

end Pairing
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
