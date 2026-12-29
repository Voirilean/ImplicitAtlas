import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Match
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

structure Base where
  X : Type
  [top : TopologicalSpace X]
  Z : Set X

attribute [instance] Base.top

abbrev based (L : GA.Labels.{0,0} α) (Y : Base) : Pair where
  X := Y.X
  Z := Y.Z
  E := V L
  dim := GA.dimE L Finset.univ
  rank := finrank_obstruction _ _

abbrev newPair (L : GA.Labels.{0,0} ι) (r : α → ι) :=
  vec (GA.E L (extra r)) (finrank_obstruction _ _)

abbrev rank (L : GA.Labels.{0,0} α) := GA.dimE L Finset.univ
abbrev added (L : GA.Labels.{0,0} ι) (r : α → ι) := GA.dimE L (extra r)

omit [DecidableEq α] [DecidableEq β] in
theorem compareBlocks
    (sl : Seeds R L') (sm : Seeds R M') (sn : Seeds R N) (su : Seeds R N')
    (hl : Preserves R L' N' sl su (i ∘ Sum.inl)) (hr : Preserves R M' N' sm su (i ∘ Sum.inr))
    (ht : Preserves R N N' sn su t) (hi : Function.Injective i)
    (eq : ∀ a, i (Sum.map r s a) = t (j a))
    {X Y W X' Y' W' P P' : Base}
    (a : Pairing (based L X) (newPair L' r) (based L' X'))
    (b : Pairing (based M Y) (newPair M' s) (based M' Y'))
    (c : Pairing (based L' X') (based M' Y') (based Q' P'))
    (d : Pairing (based Q' P') (newPair N' i) (based N' W'))
    (u : Pairing (based L X) (based M Y) (based Q P))
    (v : Pairing (based Q P) (newPair N j) (based N W))
    (w : Pairing (based N W) (newPair N' t) (based N' W'))
    (ha : Extends r L L' a.obs) (hb : Extends s M M' b.obs) (hc : Combines L' M' Q' c.obs)
    (hd : Extends i Q' N' d.obs) (hu : Combines L M Q u.obs) (hv : Extends j Q N v.obs)
    (hw : Extends t N N' w.obs)
    (hX : ∀ x y e f g k l, Same (L' := L') (M' := M') (N := N) (N' := N') r s i j t e f g k l →
      d.f (c.f (a.f (x,e),b.f (y,f)),g) = w.f (v.f (u.f (x,y),k),l))
    {p q n : ℕ} (hn : (p+added L' r)+(q+added M' s)+added N' i=n)
    (hn' : p+q+added N j+added N' t=n)
    (x : Chains R (based L X) p) (y : Chains R (based M Y) q) :
    d.mul R hn (c.mul R rfl (a.mul R rfl x (seedTop R L' sl (extra r)))
      (b.mul R rfl y (seedTop R M' sm (extra s)))) (seedTop R N' su (extra i)) =
      (-1 : R) ^ (q*added L' r+rank M*added L' r) •
        w.mul R hn' (v.mul R rfl (u.mul R rfl x y) (seedTop R N sn (extra j)))
          (seedTop R N' su (extra t)) := by
  let K := (extra r).image (i ∘ Sum.inl) ∪ (extra s).image (i ∘ Sum.inr)
  obtain ⟨h₁,h₂,h₃⟩ := sum_parts (r := r) (s := s) (t := t ∘ j) hi eq
  obtain ⟨h₄,h₅⟩ := parts (r := j) (t := t ∘ j) ht.1 (fun _ => rfl)
  obtain ⟨α₁,e₁,a₁,b₁,c₁⟩ := splitTop R hl hr (rfl : K = _) h₁
  obtain ⟨α₂,e₂,a₂,b₂,c₂⟩ := splitTop R (id_preserves R su) (id_preserves R su) h₂ h₃
  obtain ⟨α₃,e₃,a₃,b₃,c₃⟩ := splitTop R ht (id_preserves R su) h₄ h₅
  have matching : ∀ e f g k l, α₂ (α₁ (e,f),g) = α₃ (k,l) →
      Same (L' := L') (M' := M') (N := N) (N' := N') r s i j t e f g k l := by
    intro e f g k l hh
    refine ⟨α₂ (α₁ (e,f),g), ?_, ?_, b₂ _ _, ?_, ?_⟩
    · intro m hm hm'
      have h : i (.inl m) ∈ K := Finset.mem_union_left _ (Finset.mem_image_of_mem (i ∘ Sum.inl) hm)
      exact (a₂ _ _ _ h hm').trans (a₁ _ _ _ hm h)
    · intro m hm hm'
      have h : i (.inr m) ∈ K := Finset.mem_union_right _ (Finset.mem_image_of_mem (i ∘ Sum.inr) hm)
      exact (a₂ _ _ _ h hm').trans (b₁ _ _ _ hm h)
    · rw [hh]; exact a₃ _ _
    · rw [hh]; exact b₃ _ _
  refine Pairing.compare R (finrank_obstruction L' (extra r)) (finrank_obstruction M' (extra s))
    (finrank_obstruction N' (extra i)) (finrank_obstruction N (extra j))
    (finrank_obstruction N' (extra t)) (finrank_obstruction N' K)
    (finrank_obstruction N' (extra (t ∘ j))) a b c d u v w α₁ α₂ α₃ e₁ e₂ e₃
    _ _ _ _ _ ?_ ?_ ?_ hn hn' x y
  · rw [c₁,c₂,c₃]
  · exact fun x y e f g k l h => hX x y e f g k l (matching _ _ _ _ _ h)
  · exact fun x y e f g k l h =>
      same_value eq ha hb hc hd hu hv hw x y e f g k l (matching _ _ _ _ _ h)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
