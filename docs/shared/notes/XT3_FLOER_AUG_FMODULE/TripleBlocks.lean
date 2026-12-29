import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.TripleSeeds
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open HA VA VA.ExteriorDual CycleProduct AugmentedFlow Enlarge FaceObs ProdNatural
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

variable {α β γ ι κ μ : Type}
  [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
  {i : α ⊕ β → ι} {j : ι ⊕ γ → μ} {k : β ⊕ γ → κ} {l : α ⊕ κ → μ}
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
  {U : GA.Labels.{0,0} ι} {W : GA.Labels.{0,0} κ} {T : GA.Labels.{0,0} μ}
  {Q₁ : GA.Labels.{0,0} (α ⊕ β)} {Q₂ : GA.Labels.{0,0} (ι ⊕ γ)}
  {Q₃ : GA.Labels.{0,0} (β ⊕ γ)} {Q₄ : GA.Labels.{0,0} (α ⊕ κ)}
  (hA : ∀ a, j (.inl (i (.inl a))) = l (.inl a))
  (hB : ∀ b, j (.inl (i (.inr b))) = l (.inr (k (.inl b))))
  (hC : ∀ c, j (.inr c) = l (.inr (k (.inr c))))

def SameTriple (i : α ⊕ β → ι) (j : ι ⊕ γ → μ) (k : β ⊕ γ → κ) (l : α ⊕ κ → μ)
    (e : GA.E U (extra i)) (f : GA.E T (extra j))
    (g : GA.E W (extra k)) (h : GA.E T (extra l)) : Prop :=
  ∃ p : GA.E T (extra (j ∘ Sum.map i id)),
    (∀ a (ha : a ∈ extra i) (hb : j (.inl a) ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨j (.inl a),hb⟩) (e ⟨a,ha⟩)) ∧
    (∀ a (ha : a ∈ extra j) (hb : a ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨a,hb⟩) (f ⟨a,ha⟩)) ∧
    (∀ a (ha : a ∈ extra k) (hb : l (.inr a) ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨l (.inr a),hb⟩) (g ⟨a,ha⟩)) ∧
    (∀ a (ha : a ∈ extra l) (hb : a ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨a,hb⟩) (h ⟨a,ha⟩))

include hA hB hC in
omit [DecidableEq β] in
theorem tripleBlocks
    (su : Seeds R U) (sw : Seeds R W) (st : Seeds R T)
    (hu : Preserves R U T su st (j ∘ Sum.inl))
    (hw : Preserves R W T sw st (l ∘ Sum.inr))
    (hj : Function.Injective j) (hl : Function.Injective l)
    {X Y Z X₁ X₂ X₃ X₄ I J K : Base}
    (a : Pairing (based L X) (based M Y) (based Q₁ X₁))
    (a' : Pairing (based Q₁ X₁) (newPair U i) (based U I))
    (b : Pairing (based U I) (based N Z) (based Q₂ X₂))
    (b' : Pairing (based Q₂ X₂) (newPair T j) (based T K))
    (c : Pairing (based M Y) (based N Z) (based Q₃ X₃))
    (c' : Pairing (based Q₃ X₃) (newPair W k) (based W J))
    (d : Pairing (based L X) (based W J) (based Q₄ X₄))
    (d' : Pairing (based Q₄ X₄) (newPair T l) (based T K))
    (ha : Combines L M Q₁ a.obs) (ha' : Extends i Q₁ U a'.obs)
    (hb : Combines U N Q₂ b.obs) (hb' : Extends j Q₂ T b'.obs)
    (hc : Combines M N Q₃ c.obs) (hc' : Extends k Q₃ W c'.obs)
    (hd : Combines L W Q₄ d.obs) (hd' : Extends l Q₄ T d'.obs)
    (hX : ∀ x y z e f g h, SameTriple (U := U) (T := T) (W := W) i j k l e f g h →
      b'.f (b.f (a'.f (a.f (x,y),e),z),f) = d'.f (d.f (x,c'.f (c.f (y,z),g)),h))
    {p q r n : ℕ} (hn : p+q+added U i+r+added T j=n)
    (hn' : p+(q+r+added W k)+added T l=n)
    (x : Chains R (based L X) p) (y : Chains R (based M Y) q)
    (z : Chains R (based N Z) r) :
    b'.mul R hn (b.mul R rfl (a'.mul R rfl (a.mul R rfl x y) (seedTop R U su (extra i))) z)
        (seedTop R T st (extra j)) =
      (-1 : R) ^ (r*added U i+rank N*added U i) •
        d'.mul R hn' (d.mul R rfl x (c'.mul R rfl (c.mul R rfl y z) (seedTop R W sw (extra k))))
          (seedTop R T st (extra l)) := by
  obtain ⟨⟨ha₁,ha₂⟩,hb₁,hb₂⟩ := tripleParts hA hB hC hj hl
  obtain ⟨u,eu,u₁,u₂,ut⟩ := splitTop R hu (id_preserves R st) ha₁ ha₂
  obtain ⟨v,ev,v₁,v₂,vt⟩ := splitTop R hw (id_preserves R st) hb₁ hb₂
  have matching : ∀ e f g h, u (e,f) = v (g,h) →
      SameTriple (U := U) (T := T) (W := W) i j k l e f g h := by
    intro e f g h eq
    refine ⟨u (e,f), u₁ _ _, u₂ _ _, ?_, ?_⟩
    · rw [eq]
      exact v₁ _ _
    · rw [eq]
      exact v₂ _ _
  refine extraThree R (finrank_obstruction U (extra i)) (finrank_obstruction T (extra j))
    (finrank_obstruction W (extra k)) (finrank_obstruction T (extra l))
    (finrank_obstruction T (extra (j ∘ Sum.map i id))) u v eu ev _ _ _ _ (ut.trans vt.symm)
    a a' b b' c c' d d' (fun x y z e f g h eq => hX x y z e f g h (matching _ _ _ _ eq))
    ?_ hn hn' x y z
  intro x y z e f g h eq
  obtain ⟨m,me,mf,mg,mh⟩ := matching _ _ _ _ eq
  exact tripleValue hA hB hC ha ha' hb hb' hc hc' hd hd' x y z e f g h m me mf mg mh

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
