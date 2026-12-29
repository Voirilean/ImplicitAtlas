import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.ObsQ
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
theorem shift_add (i j : ℤ) :
    HA.shiftSign R (i+j) = HA.shiftSign R i * HA.shiftSign R j := by
  unfold HA.shiftSign HA.parityOf
  rw [Int.cast_add]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (i : ZMod 2) with h | h <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (j : ZMod 2) with h' | h' <;>
    rw [h, h'] <;> simp [show (1 : ZMod 2) + 1 = 0 from by decide]

theorem shift_double (i j : ℤ) : HA.shiftSign R (i+2*j) = HA.shiftSign R i := by
  unfold HA.shiftSign HA.parityOf
  rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, add_zero]

theorem shift_pow (n : ℕ) : HA.shiftSign R (n : ℤ) = (-1 : R) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, pow_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, shift_add, ih, pow_succ]
    rfl

theorem cancel_sign (a a' b e q : ℕ) (d g j : ℤ)
    (ha : a+e=a') (hj : g+(b:ℤ)-q=j) :
    HA.shiftSign R ((d+(a':ℤ))*j+(a':ℤ)*g) * (-1 : R) ^ (q*e+b*e) =
      HA.shiftSign R ((d+(a:ℤ))*j+(a:ℤ)*g) := by
  rw [← shift_pow, ← shift_add, ← ha, ← hj]
  push_cast
  convert shift_double R ((d+(a:ℤ))*(g+b-q)+(a:ℤ)*g) ((e:ℤ)*(g+b)) using 2
  ring
variable {α β γ ι κ μ : Type}
  [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]

variable {r : α → ι} {s : β → κ} {i : ι ⊕ κ → μ} {j : α ⊕ β → γ} {t : γ → μ}
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
  {L' : GA.Labels.{0,0} ι} {M' : GA.Labels.{0,0} κ} {N' : GA.Labels.{0,0} μ}
  {Q : GA.Labels.{0,0} (α ⊕ β)} {Q' : GA.Labels.{0,0} (ι ⊕ κ)}

abbrev vectorBase (L : GA.Labels.{0,0} α) : Base where
  X := V L
  Z := {0}ᶜ

theorem blockSquare
    (sl : Seeds R L') (sm : Seeds R M') (sn : Seeds R N) (su : Seeds R N')
    (hl : Preserves R L' N' sl su (i ∘ Sum.inl)) (hr : Preserves R M' N' sm su (i ∘ Sum.inr))
    (ht : Preserves R N N' sn su t) (hi : Function.Injective i)
    (eq : ∀ a, i (Sum.map r s a) = t (j a))
    {a : complex R L ⟶ complex R L'} {b : complex R M ⟶ complex R M'}
    {c : HA.tensorCx (complex R L') (complex R M') ⟶ complex R Q'}
    {d : complex R Q' ⟶ complex R N'}
    {u : HA.tensorCx (complex R L) (complex R M) ⟶ complex R Q}
    {v : complex R Q ⟶ complex R N} {w : complex R N ⟶ complex R N'}
    (ha : IsAdded R L L' sl r a) (hb : IsAdded R M M' sm s b)
    (hc : RepresentsCross R L' M' Q' c) (hd : IsAdded R Q' N' su i d)
    (hu : RepresentsCross R L M Q u) (hv : IsAdded R Q N sn j v) (hw : IsAdded R N N' su t w) :
    HA.tensorMap a b ≫ c ≫ d = u ≫ v ≫ w := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hb
  obtain ⟨c₁,dc,hc,c₄⟩ := hc
  obtain ⟨d₁,d₂,d₃,d₄⟩ := hd
  obtain ⟨u₁,du,hu,u₄⟩ := hu
  obtain ⟨v₁,v₂,v₃,v₄⟩ := hv
  obtain ⟨w₁,w₂,w₃,w₄⟩ := hw
  have da : rank L + added L' r = rank L' := dim_of_coords a₁ (finrank_obstruction _ _)
  have db : rank M + added M' s = rank M' := dim_of_coords b₁ (finrank_obstruction _ _)
  have dd : rank Q' + added N' i = rank N' := dim_of_coords d₁ (finrank_obstruction _ _)
  have dv : rank Q + added N j = rank N := dim_of_coords v₁ (finrank_obstruction _ _)
  have dw : rank N + added N' t = rank N' := dim_of_coords w₁ (finrank_obstruction _ _)
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ⟨⟨m,k⟩,hmk⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  change (d.f n).hom ((c.f n).hom (HA.tensorMapAux a b n
      (HA.tensorIn _ _ n m k hmk (x ⊗ₜ[R] y)))) =
    (w.f n).hom ((v.f n).hom ((u.f n).hom (HA.tensorIn _ _ n m k hmk (x ⊗ₜ[R] y))))
  rw [HA.tensorMapAux_in]
  by_cases hx : (rank L : ℤ) - m < 0
  · have hx' : x = 0 := ConcreteCategory.congr_hom
      ((vectorMinus_zero R L Finset.univ m hx).eq_of_src (𝟙 _) 0) x
    simp only [hx', map_zero, TensorProduct.zero_tmul]
  by_cases hy : (rank M : ℤ) - k < 0
  · have hy' : y = 0 := ConcreteCategory.congr_hom
      ((vectorMinus_zero R M Finset.univ k hy).eq_of_src (𝟙 _) 0) y
    simp only [hy', map_zero, TensorProduct.tmul_zero]
  obtain ⟨p,hp⟩ : ∃ p : ℕ, (rank L : ℤ) - p = m := ⟨((rank L : ℤ) - m).toNat, by omega⟩
  obtain ⟨q,hq⟩ : ∃ q : ℕ, (rank M : ℤ) - q = k := ⟨((rank M : ℤ) - k).toNat, by omega⟩
  have hm : m+k=n := hmk
  let z := p+q+added N j+added N' t
  have ez : (p+added L' r)+(q+added M' s)+added N' i=z := by unfold z; omega
  have hz : (rank N' : ℤ) - z = n := by unfold z; omega
  have hp' : (rank L' : ℤ) - (p+added L' r : ℕ) = m := by omega
  have hq' : (rank M' : ℤ) - (q+added M' s : ℕ) = k := by omega
  have hc' : (rank Q' : ℤ) - ((p+added L' r)+(q+added M' s) : ℕ) = n := by omega
  have hu' : (rank Q : ℤ) - (p+q : ℕ) = n := by omega
  have hv' : (rank N : ℤ) - (p+q+added N j : ℕ) = n := by omega
  apply cv_injective R N' Finset.univ n z hz
  rw [d₄ n _ z hc' hz ez dd, c₄ m k n hm _ _ hp' hq' hc', a₄ m _ _ hp hp' rfl da,
    b₄ k _ _ hq hq' rfl db, w₄ n _ z hv' hz rfl dw, v₄ n _ _ hu' hv' rfl dv,
    u₄ m k n hm _ _ hp hq hu']
  simp only [map_smul, LinearMap.smul_apply]
  have key := compareBlocks R (L := L) (M := M) (Q := Q) (Q' := Q')
    (X := vectorBase L) (Y := vectorBase M) (X' := vectorBase L') (Y' := vectorBase M')
    (W := vectorBase N) (W' := vectorBase N') (P := vectorBase Q) (P' := vectorBase Q')
    (i := i) (j := j) (r := r) (s := s) (t := t)
    sl sm sn su hl hr ht hi eq
    (join (finrank_obstruction L Finset.univ) (finrank_obstruction L' (extra r))
      (finrank_obstruction L' Finset.univ) a₁)
    (join (finrank_obstruction M Finset.univ) (finrank_obstruction M' (extra s))
      (finrank_obstruction M' Finset.univ) b₁)
    (join (finrank_obstruction L' Finset.univ) (finrank_obstruction M' Finset.univ)
      (finrank_obstruction Q' Finset.univ) c₁)
    (join (finrank_obstruction Q' Finset.univ) (finrank_obstruction N' (extra i))
      (finrank_obstruction N' Finset.univ) d₁)
    (join (finrank_obstruction L Finset.univ) (finrank_obstruction M Finset.univ)
      (finrank_obstruction Q Finset.univ) u₁)
    (join (finrank_obstruction Q Finset.univ) (finrank_obstruction N (extra j))
      (finrank_obstruction N Finset.univ) v₁)
    (join (finrank_obstruction N Finset.univ) (finrank_obstruction N' (extra t))
      (finrank_obstruction N' Finset.univ) w₁)
    ⟨a₂,a₃⟩ ⟨b₂,b₃⟩ hc ⟨d₂,d₃⟩ hu ⟨v₂,v₃⟩ ⟨w₂,w₃⟩
    (same_value eq ⟨a₂,a₃⟩ ⟨b₂,b₃⟩ hc ⟨d₂,d₃⟩ hu ⟨v₂,v₃⟩ ⟨w₂,w₃⟩)
    (p := p) (q := q) (n := z) ez rfl (cv R L Finset.univ m p hp x)
    (cv R M Finset.univ k q hq y)
  rw [← Pairing.join_mul R (finrank_obstruction L Finset.univ) (finrank_obstruction L' (extra r))
      (finrank_obstruction L' Finset.univ) a₁ _ da, ← Pairing.join_mul R (finrank_obstruction M Finset.univ) (finrank_obstruction M' (extra s))
      (finrank_obstruction M' Finset.univ) b₁ _ db,
    ← Pairing.join_mul R (finrank_obstruction L' Finset.univ) (finrank_obstruction M' Finset.univ)
      (finrank_obstruction Q' Finset.univ) c₁ _ dc, ← Pairing.join_mul R (finrank_obstruction Q' Finset.univ) (finrank_obstruction N' (extra i))
      (finrank_obstruction N' Finset.univ) d₁ _ dd,
    ← Pairing.join_mul R (finrank_obstruction L Finset.univ) (finrank_obstruction M Finset.univ)
      (finrank_obstruction Q Finset.univ) u₁ _ du, ← Pairing.join_mul R (finrank_obstruction Q Finset.univ) (finrank_obstruction N (extra j))
      (finrank_obstruction N Finset.univ) v₁ _ dv,
    ← Pairing.join_mul R (finrank_obstruction N Finset.univ) (finrank_obstruction N' (extra t))
      (finrank_obstruction N' Finset.univ) w₁ _ dw]
  have hs := cancel_sign R _ _ (rank M) _ q 0 0 k da (by simpa only [zero_add] using hq)
  simp only [zero_add,mul_zero,add_zero] at hs
  rw [← hs, ← smul_smul]
  exact congrArg (fun z => HA.shiftSign R ((rank L' : ℤ)*k) • z) key
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
