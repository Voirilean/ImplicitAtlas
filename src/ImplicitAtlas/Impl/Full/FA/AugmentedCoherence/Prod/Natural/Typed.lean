import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Assembly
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
variable {α β γ ι κ μ : Type}
  [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]

variable {r : α → ι} {s : β → κ} {i : ι ⊕ κ → μ} {j : α ⊕ β → γ} {t : γ → μ}
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
  {L' : GA.Labels.{0,0} ι} {M' : GA.Labels.{0,0} κ} {N' : GA.Labels.{0,0} μ}
  {Q : GA.Labels.{0,0} (α ⊕ β)} {Q' : GA.Labels.{0,0} (ι ⊕ κ)}

omit [DecidableEq α] [DecidableEq β] in
theorem compareTyped
    (sl : Seeds R L') (sm : Seeds R M') (sn : Seeds R N) (su : Seeds R N')
    (hl : Preserves R L' N' sl su (i ∘ Sum.inl)) (hr : Preserves R M' N' sm su (i ∘ Sum.inr))
    (ht : Preserves R N N' sn su t) (hi : Function.Injective i)
    (eq : ∀ a, i (Sum.map r s a) = t (j a))
    {X Y W X' Y' W' Z P P' : Base} (hz : W' = Z)
    (a : Pairing (based L X) (newPair L' r) (based L' X'))
    (b : Pairing (based M Y) (newPair M' s) (based M' Y'))
    (c : Pairing (based L' X') (based M' Y') (based Q' P'))
    (d : Pairing (based Q' P') (newPair N' i) (based N' W'))
    (u : Pairing (based L X) (based M Y) (based Q P))
    (v : Pairing (based Q P) (newPair N j) (based N W))
    (w : Pairing (based N W) (newPair N' t) (based N' Z))
    (ha : Extends r L L' a.obs) (hb : Extends s M M' b.obs) (hc : Combines L' M' Q' c.obs)
    (hd : Extends i Q' N' d.obs) (hu : Combines L M Q u.obs) (hv : Extends j Q N v.obs)
    (hw : Extends t N N' w.obs)
    (hX : ∀ x y e f g k l, Same (L' := L') (M' := M') (N := N) (N' := N') r s i j t e f g k l →
      HEq (d.f (c.f (a.f (x,e),b.f (y,f)),g)) (w.f (v.f (u.f (x,y),k),l)))
    {p q n : ℕ} (hn : (p+added L' r)+(q+added M' s)+added N' i=n)
    (hn' : p+q+added N j+added N' t=n)
    (σ τ : R) (hs : σ * (-1 : R) ^ (q*added L' r+rank M*added L' r) = τ)
    (x : Chains R (based L X) p) (y : Chains R (based M Y) q) :
    HEq (σ • d.mul R hn (c.mul R rfl (a.mul R rfl x (seedTop R L' sl (extra r)))
      (b.mul R rfl y (seedTop R M' sm (extra s)))) (seedTop R N' su (extra i))) (τ •
        w.mul R hn' (v.mul R rfl (u.mul R rfl x y) (seedTop R N sn (extra j)))
          (seedTop R N' su (extra t))) := by
  subst Z
  apply heq_of_eq
  rw [compareBlocks R sl sm sn su hl hr ht hi eq a b c d u v w ha hb hc hd hu hv hw
    (fun x y e f g k l sh => eq_of_heq (hX x y e f g k l sh)) hn hn' x y,smul_smul,hs]
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
