import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Eval
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Coeff
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {α β γ ι κ μ : Type}
  [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]

variable {r : α → ι} {s : β → κ} {i : ι ⊕ κ → μ} {j : α ⊕ β → γ} {t : γ → μ}
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
  {L' : GA.Labels.{0,0} ι} {M' : GA.Labels.{0,0} κ} {N' : GA.Labels.{0,0} μ}
  {Q : GA.Labels.{0,0} (α ⊕ β)} {Q' : GA.Labels.{0,0} (ι ⊕ κ)}


theorem scalar_eq {Z : Type} [AddCommGroup Z] [Module R Z] (x y : Z) (u v w : R)
    (h : x = w • y) (h' : u * w = v) : u • x = v • y := by
  rw [h,smul_smul,h']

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
  obtain ⟨a₁,a₂,a₃,a₄⟩ := evalExtra R sl ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := evalExtra R sm hb
  obtain ⟨c₁,c₂,c₃,c₄⟩ := evalPair R hc
  obtain ⟨d₁,d₂,d₃,d₄⟩ := evalExtra R su hd
  obtain ⟨u₁,u₂,u₃,u₄⟩ := evalPair R hu
  obtain ⟨v₁,v₂,v₃,v₄⟩ := evalExtra R sn hv
  obtain ⟨w₁,w₂,w₃,w₄⟩ := evalExtra R su hw
  have da : rank L + added L' r = rank L' := a₁.dim
  have db : rank M + added M' s = rank M' := b₁.dim
  have dc : rank L' + rank M' = rank Q' := c₁.dim
  have dd : rank Q' + added N' i = rank N' := d₁.dim
  have du : rank L + rank M = rank Q := u₁.dim
  have dv : rank Q + added N j = rank N := v₁.dim
  have dw : rank N + added N' t = rank N' := w₁.dim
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
  rw [d₄ n _ z hc' hz ez, c₄ m k n hm _ _ hp' hq' hc', a₄ m _ _ hp hp' rfl,
    b₄ k _ _ hq hq' rfl, w₄ n _ z hv' hz rfl, v₄ n _ _ hu' hv' rfl,
    u₄ m k n hm _ _ hp hq hu']
  simp only [map_smul, LinearMap.smul_apply]
  have hs := cancel_sign R _ _ (rank M) _ q 0 0 k da (by simpa only [zero_add] using hq)
  simp only [zero_add,mul_zero,add_zero] at hs
  refine scalar_eq R (Z := Tw R (V N') z (rank N')) _ _ _ _ _ ?_ hs
  refine compareBlocks R (L := L) (M := M) (Q := Q) (Q' := Q') (p := p) (q := q) (n := z) (r := r) (s := s) (t := t) (i := i) (j := j)
    sl sm sn su hl hr ht hi eq a₁ b₁ c₁ d₁ u₁ v₁ w₁ a₂ b₂ c₂ d₂ u₂ v₂ w₂
    ?_ ez rfl (cv R L Finset.univ m p hp x) (cv R M Finset.univ k q hq y)
  intro x y e f g k l same
  rw [a₃,b₃,c₃,d₃,u₃,v₃,w₃]
  exact same_value eq a₂ b₂ c₂ d₂ u₂ v₂ w₂ x y e f g k l same
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
