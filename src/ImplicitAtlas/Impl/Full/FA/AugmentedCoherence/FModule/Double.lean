import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.TripleBlocks
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open HA VA VA.ExteriorDual CycleProduct AugmentedFlow Enlarge FaceObs ProdNatural
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

variable {α β γ μ : Type}
  [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq μ] [Fintype μ]
  {r : α → β} {s : β → μ} {t : α → γ} {u : γ → μ}
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
  {T : GA.Labels.{0,0} μ}

def SameDouble (r : α → β) (s : β → μ) (t : α → γ) (u : γ → μ)
    (e : GA.E M (extra r)) (f : GA.E T (extra s))
    (g : GA.E N (extra t)) (h : GA.E T (extra u)) : Prop :=
  ∃ p : GA.E T (extra (s ∘ r)),
    (∀ a (ha : a ∈ extra r) (hb : s a ∈ extra (s ∘ r)), HEq (p ⟨s a,hb⟩) (e ⟨a,ha⟩)) ∧
    (∀ a (ha : a ∈ extra s) (hb : a ∈ extra (s ∘ r)), HEq (p ⟨a,hb⟩) (f ⟨a,ha⟩)) ∧
    (∀ a (ha : a ∈ extra t) (hb : u a ∈ extra (s ∘ r)), HEq (p ⟨u a,hb⟩) (g ⟨a,ha⟩)) ∧
    (∀ a (ha : a ∈ extra u) (hb : a ∈ extra (s ∘ r)), HEq (p ⟨a,hb⟩) (h ⟨a,ha⟩))

omit [DecidableEq α] in
theorem doubleValue (he : ∀ x, s (r x) = u (t x))
    {a : V L × GA.E M (extra r) → V M} {b : V M × GA.E T (extra s) → V T}
    {c : V L × GA.E N (extra t) → V N} {d : V N × GA.E T (extra u) → V T}
    (ha : Extends r L M a) (hb : Extends s M T b)
    (hc : Extends t L N c) (hd : Extends u N T d)
    (x : V L) (e : GA.E M (extra r)) (f : GA.E T (extra s))
    (g : GA.E N (extra t)) (h : GA.E T (extra u))
    (hs : SameDouble (M := M) (N := N) (T := T) r s t u e f g h) :
    b (a (x,e),f) = d (c (x,g),h) := by
  obtain ⟨p,pe,pf,pg,ph⟩ := hs
  funext m
  obtain ⟨m,hm⟩ := m
  by_cases old : m ∈ Set.range (s ∘ r)
  · obtain ⟨i,rfl⟩ := old
    have h₁ := (hb.1 (a (x,e)) f (r i)).trans (ha.1 x e i)
    have h₂ : HEq (d (c (x,g),h) ⟨s (r i),Finset.mem_univ _⟩)
        (d (c (x,g),h) ⟨u (t i),Finset.mem_univ _⟩) := by rw [he]
    exact eq_of_heq (h₁.trans (h₂.trans ((hd.1 (c (x,g)) h (t i)).trans (hc.1 x g i))).symm)
  have hp := (extra_mem _ _).2 old
  have left : HEq (b (a (x,e),f) ⟨m,hm⟩) (p ⟨m,hp⟩) := by
    by_cases hms : m ∈ Set.range s
    · obtain ⟨i,rfl⟩ := hms
      have hi : i ∈ extra r := (extra_mem _ _).2 (by
        rintro ⟨i,rfl⟩
        exact old ⟨i,rfl⟩)
      exact (hb.1 _ _ i).trans ((heq_of_eq (ha.2 _ e i hi)).trans (pe i hi hp).symm)
    · have h' := (extra_mem _ _).2 hms
      exact (heq_of_eq (hb.2 _ f m h')).trans (pf m h' hp).symm
  refine eq_of_heq (left.trans (HEq.symm ?_))
  by_cases hmu : m ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hmu
    have hi : i ∈ extra t := (extra_mem _ _).2 (by
      rintro ⟨i,rfl⟩
      exact old ⟨i,he i⟩)
    exact (hd.1 _ _ i).trans ((heq_of_eq (hc.2 _ g i hi)).trans (pg i hi hp).symm)
  · have h' := (extra_mem _ _).2 hmu
    exact (heq_of_eq (hd.2 _ h m h')).trans (ph m h' hp).symm

omit [DecidableEq α] in
theorem doubleBlocks (he : ∀ x, s (r x) = u (t x))
    (sm : Seeds R M) (sn : Seeds R N) (st : Seeds R T)
    (hs : Preserves R M T sm st s) (hu : Preserves R N T sn st u)
    {X Y Z W : Base}
    (a : Pairing (based L X) (newPair M r) (based M Y))
    (b : Pairing (based M Y) (newPair T s) (based T W))
    (c : Pairing (based L X) (newPair N t) (based N Z))
    (d : Pairing (based N Z) (newPair T u) (based T W))
    (ha : Extends r L M a.obs) (hb : Extends s M T b.obs)
    (hc : Extends t L N c.obs) (hd : Extends u N T d.obs)
    (hX : ∀ x e f g h, SameDouble (M := M) (N := N) (T := T) r s t u e f g h →
      b.f (a.f (x,e),f) = d.f (c.f (x,g),h))
    {p n : ℕ} (hn : p+added M r+added T s=n) (hn' : p+added N t+added T u=n)
    (x : Chains R (based L X) p) :
    b.mul R hn (a.mul R rfl x (seedTop R M sm (extra r))) (seedTop R T st (extra s)) =
      d.mul R hn' (c.mul R rfl x (seedTop R N sn (extra t))) (seedTop R T st (extra u)) := by
  obtain ⟨h₁,h₂⟩ := parts (r := r) (t := s ∘ r) hs.1 (fun _ => rfl)
  obtain ⟨h₃,h₄⟩ := parts (r := t) (t := s ∘ r) hu.1 (fun i => (he i).symm)
  obtain ⟨v,ev,v₁,v₂,vt⟩ := splitTop R hs (id_preserves R st) h₁ h₂
  obtain ⟨w,ew,w₁,w₂,wt⟩ := splitTop R hu (id_preserves R st) h₃ h₄
  have matching : ∀ e f g h, v (e,f) = w (g,h) →
      SameDouble (M := M) (N := N) (T := T) r s t u e f g h := by
    intro e f g h eq
    refine ⟨v (e,f),v₁ _ _,v₂ _ _,?_,?_⟩
    · rw [eq]
      exact w₁ _ _
    · rw [eq]
      exact w₂ _ _
  exact extraTwo R (finrank_obstruction M (extra r)) (finrank_obstruction T (extra s))
    (finrank_obstruction N (extra t)) (finrank_obstruction T (extra u))
    (finrank_obstruction T (extra (s ∘ r))) v w ev ew _ _ _ _ (vt.trans wt.symm) a b c d
    (fun x e f g h eq => hX x e f g h (matching _ _ _ _ eq))
    (fun x e f g h eq => doubleValue he ha hb hc hd x e f g h (matching _ _ _ _ eq))
    rfl rfl hn hn' x

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
