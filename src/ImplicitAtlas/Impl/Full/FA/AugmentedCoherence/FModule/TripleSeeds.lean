import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Triple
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

theorem emptyExtra : extra (@id μ) = ∅ := by
  ext x
  rw [extra_mem]
  simp

include hA hB hC in
omit [DecidableEq β] in
theorem tripleParts (hj : Function.Injective j) (hl : Function.Injective l) :
    let K := extra (j ∘ Sum.map i id)
    (K = (extra i).image (j ∘ Sum.inl) ∪ (extra j).image id ∧
      Disjoint ((extra i).image (j ∘ Sum.inl)) ((extra j).image id)) ∧
    (K = (extra k).image (l ∘ Sum.inr) ∪ (extra l).image id ∧
      Disjoint ((extra k).image (l ∘ Sum.inr)) ((extra l).image id)) := by
  have ha := (sum_parts (r := i) (s := id) (t := j ∘ Sum.map i id) hj (fun _ => rfl)).2
  have hb := (sum_parts (r := id) (s := k) (t := l ∘ Sum.map id k) hl (fun _ => rfl)).2
  have he : extra (j ∘ Sum.map i id) = extra (l ∘ Sum.map id k) := by
    ext y
    rw [extra_mem, extra_mem]
    apply not_congr
    constructor
    · rintro ⟨((x|x)|x),rfl⟩
      · exact ⟨.inl x,(hA x).symm⟩
      · exact ⟨.inr (.inl x),(hB x).symm⟩
      · exact ⟨.inr (.inr x),(hC x).symm⟩
    · rintro ⟨(x|x|x),rfl⟩
      · exact ⟨.inl (.inl x),hA x⟩
      · exact ⟨.inl (.inr x),hB x⟩
      · exact ⟨.inr x,hC x⟩
  constructor
  · simpa only [emptyExtra, Finset.image_empty, Finset.union_empty, Finset.image_id] using ha
  · dsimp only
    rw [he]
    simpa only [emptyExtra, Finset.image_empty, Finset.empty_union, Finset.image_id] using hb

include hA hB hC in
omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem tripleValue
    {a : V L × V M → V Q₁} {b : V U × V N → V Q₂}
    {c : V M × V N → V Q₃} {d : V L × V W → V Q₄}
    {a' : V Q₁ × GA.E U (extra i) → V U} {b' : V Q₂ × GA.E T (extra j) → V T}
    {c' : V Q₃ × GA.E W (extra k) → V W} {d' : V Q₄ × GA.E T (extra l) → V T}
    (ha : Combines L M Q₁ a) (ha' : Extends i Q₁ U a')
    (hb : Combines U N Q₂ b) (hb' : Extends j Q₂ T b')
    (hc : Combines M N Q₃ c) (hc' : Extends k Q₃ W c')
    (hd : Combines L W Q₄ d) (hd' : Extends l Q₄ T d')
    (x : V L) (y : V M) (z : V N)
    (e : GA.E U (extra i)) (f : GA.E T (extra j))
    (g : GA.E W (extra k)) (h : GA.E T (extra l))
    (p : GA.E T (extra (j ∘ Sum.map i id)))
    (pe : ∀ a (ha : a ∈ extra i) (hb : j (.inl a) ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨j (.inl a),hb⟩) (e ⟨a,ha⟩))
    (pf : ∀ a (ha : a ∈ extra j) (hb : a ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨a,hb⟩) (f ⟨a,ha⟩))
    (pg : ∀ a (ha : a ∈ extra k) (hb : l (.inr a) ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨l (.inr a),hb⟩) (g ⟨a,ha⟩))
    (ph : ∀ a (ha : a ∈ extra l) (hb : a ∈ extra (j ∘ Sum.map i id)),
      HEq (p ⟨a,hb⟩) (h ⟨a,ha⟩)) :
    b' (b (a' (a (x,y),e),z),f) = d' (d (x,c' (c (y,z),g)),h) := by
  let X := a' (a (x,y),e)
  let Y := c' (c (y,z),g)
  let Rhs := d' (d (x,Y),h)
  funext m
  obtain ⟨m,hm⟩ := m
  by_cases old : m ∈ Set.range (j ∘ Sum.map i id)
  · obtain ⟨((r|r)|r),rfl⟩ := old
    · have h₁ := (hb'.1 (b (X,z)) f (.inl (i (.inl r)))).trans ((hb.1 X z _).trans
        ((ha'.1 (a (x,y)) e (.inl r)).trans (ha.1 x y r)))
      have h₂ : HEq (Rhs ⟨j (.inl (i (.inl r))), Finset.mem_univ _⟩)
          (Rhs ⟨l (.inl r), Finset.mem_univ _⟩) := by rw [hA]
      exact eq_of_heq (h₁.trans (h₂.trans ((hd'.1 (d (x,Y)) h (.inl r)).trans (hd.1 x Y r))).symm)
    · have h₁ := (hb'.1 (b (X,z)) f (.inl (i (.inr r)))).trans ((hb.1 X z _).trans
        ((ha'.1 (a (x,y)) e (.inr r)).trans (ha.2 x y r)))
      have h₂ : HEq (Rhs ⟨j (.inl (i (.inr r))), Finset.mem_univ _⟩)
          (Rhs ⟨l (.inr (k (.inl r))), Finset.mem_univ _⟩) := by rw [hB]
      exact eq_of_heq (h₁.trans (h₂.trans ((hd'.1 (d (x,Y)) h (.inr _)).trans
        ((hd.2 x Y _).trans ((hc'.1 (c (y,z)) g (.inl r)).trans (hc.1 y z r))))).symm)
    · have h₁ := (hb'.1 (b (X,z)) f (.inr r)).trans (hb.2 X z r)
      have h₂ : HEq (Rhs ⟨j (.inr r), Finset.mem_univ _⟩)
          (Rhs ⟨l (.inr (k (.inr r))), Finset.mem_univ _⟩) := by rw [hC]
      exact eq_of_heq (h₁.trans (h₂.trans ((hd'.1 (d (x,Y)) h (.inr _)).trans
        ((hd.2 x Y _).trans ((hc'.1 (c (y,z)) g (.inr r)).trans (hc.2 y z r))))).symm)
  have hp := (extra_mem _ _).2 old
  have left : HEq (b' (b (X,z),f) ⟨m,hm⟩) (p ⟨m,hp⟩) := by
    by_cases hj : m ∈ Set.range j
    · obtain ⟨r|r,rfl⟩ := hj
      · have hr : r ∈ extra i := (extra_mem _ _).2 (by
          rintro ⟨s,rfl⟩
          exact old ⟨.inl s,rfl⟩)
        exact (hb'.1 (b (X,z)) f (.inl r)).trans ((hb.1 X z r).trans
          ((heq_of_eq (ha'.2 _ e r hr)).trans (pe r hr hp).symm))
      · exact (old ⟨.inr r,rfl⟩).elim
    · have h' := (extra_mem _ _).2 hj
      exact (heq_of_eq (hb'.2 _ f m h')).trans (pf m h' hp).symm
  refine eq_of_heq (left.trans (HEq.symm ?_))
  by_cases hl : m ∈ Set.range l
  · obtain ⟨r|r,rfl⟩ := hl
    · exact (old ⟨.inl (.inl r),hA r⟩).elim
    · have hr : r ∈ extra k := (extra_mem _ _).2 (by
        rintro ⟨s|s,rfl⟩
        · exact old ⟨.inl (.inr s),hB s⟩
        · exact old ⟨.inr s,hC s⟩)
      exact (hd'.1 (d (x,Y)) h (.inr r)).trans ((hd.2 x Y r).trans
        ((heq_of_eq (hc'.2 _ g r hr)).trans (pg r hr hp).symm))
  · have h' := (extra_mem _ _).2 hl
    exact (heq_of_eq (hd'.2 _ h m h')).trans (ph m h' hp).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
