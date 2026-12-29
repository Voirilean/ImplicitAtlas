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
variable {α β γ ι κ μ W : Type}
  {r : α → ι} {s : β → κ} {i : ι ⊕ κ → μ} {j : α ⊕ β → γ} {t : γ → μ}

def ZeroExtend [Zero W] (r : α → ι) (x : α → W) (y : ι → W) : Prop :=
  (∀ a, y (r a) = x a) ∧ (∀ b, b ∉ Set.range r → y b = 0)

theorem ZeroExtend.trans [Zero W] {f : α → β} {g : β → γ} {x : α → W} {y : β → W}
    {z : γ → W} (h : ZeroExtend f x y) (k : ZeroExtend g y z) : ZeroExtend (g ∘ f) x z := by
  refine ⟨fun a => (k.1 (f a)).trans (h.1 a), ?_⟩
  intro b hb
  by_cases h' : b ∈ Set.range g
  · obtain ⟨a,rfl⟩ := h'
    exact (k.1 a).trans (h.2 a (fun ⟨c,hc⟩ => hb ⟨c,congrArg g hc⟩))
  · exact k.2 b h'

theorem time_square [Zero W] (eq : ∀ a, i (Sum.map r s a) = t (j a))
    {x : α → W} {y : β → W} {x' : ι → W} {y' : κ → W} {z : γ → W}
    {g : ι ⊕ κ → W} {f : α ⊕ β → W} {m n : μ → W}
    (a : ZeroExtend r x x') (b : ZeroExtend s y y')
    (c : (∀ u, g (.inl u) = x' u) ∧ (∀ u, g (.inr u) = y' u))
    (d : ZeroExtend i g m) (u : (∀ v, f (.inl v) = x v) ∧ (∀ v, f (.inr v) = y v))
    (v : ZeroExtend j f z) (w : ZeroExtend t z n) : m = n := by
  have k : ZeroExtend (Sum.map r s) f g := by
    constructor
    · rintro (l|l)
      · exact (c.1 _).trans ((a.1 l).trans (u.1 l).symm)
      · exact (c.2 _).trans ((b.1 l).trans (u.2 l).symm)
    · rintro (l|l) hl
      · refine (c.1 _).trans (a.2 _ ?_)
        rintro ⟨j,rfl⟩
        exact hl ⟨.inl j,rfl⟩
      · refine (c.2 _).trans (b.2 _ ?_)
        rintro ⟨j,rfl⟩
        exact hl ⟨.inr j,rfl⟩
  have l := k.trans d
  rw [show i ∘ Sum.map r s = t ∘ j from funext eq] at l
  funext p
  by_cases h : p ∈ Set.range (t ∘ j)
  · obtain ⟨q,rfl⟩ := h
    exact (l.1 q).trans ((v.trans w).1 q).symm
  · exact (l.2 p h).trans ((v.trans w).2 p h).symm

theorem index_square [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (eq : ∀ a, i (Sum.map r s a) = t (j a)) (I : Finset α) (J : Finset β) :
    (productIndex (I.image r) (J.image s)).image i =
      ((productIndex I J).image j).image t := by
  unfold productIndex
  simp only [Finset.image_union, Finset.image_image]
  have hl : i ∘ Sum.inl ∘ r = t ∘ j ∘ Sum.inl := funext fun c => eq (.inl c)
  have hr : i ∘ Sum.inr ∘ s = t ∘ j ∘ Sum.inr := funext fun c => eq (.inr c)
  exact congrArg₂ (· ∪ ·) (congrArg (fun f => I.image f) hl) (congrArg (fun f => J.image f) hr)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
