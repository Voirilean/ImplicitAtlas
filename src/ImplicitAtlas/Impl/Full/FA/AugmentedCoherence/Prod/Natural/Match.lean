import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Indices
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

abbrev V (L : GA.Labels.{0,0} α) := GA.E L Finset.univ

def Extends (r : α → ι) (L : GA.Labels.{0,0} α) (M : GA.Labels.{0,0} ι)
    (f : V L × GA.E M (extra r) → V M) : Prop :=
  (∀ x z a, HEq (f (x,z) ⟨r a, Finset.mem_univ _⟩) (x ⟨a, Finset.mem_univ _⟩)) ∧
    (∀ x z b (hb : b ∈ extra r), f (x,z) ⟨b,Finset.mem_univ _⟩ = z ⟨b,hb⟩)

def Combines (L : GA.Labels.{0,0} α) (M : GA.Labels.{0,0} β) (N : GA.Labels.{0,0} (α ⊕ β))
    (f : V L × V M → V N) : Prop :=
  (∀ x y a, HEq (f (x,y) ⟨Sum.inl a,Finset.mem_univ _⟩) (x ⟨a,Finset.mem_univ _⟩)) ∧
  (∀ x y b, HEq (f (x,y) ⟨Sum.inr b,Finset.mem_univ _⟩) (y ⟨b,Finset.mem_univ _⟩))

variable {r : α → ι} {s : β → κ} {i : ι ⊕ κ → μ} {j : α ⊕ β → γ} {t : γ → μ}
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
  {L' : GA.Labels.{0,0} ι} {M' : GA.Labels.{0,0} κ} {N' : GA.Labels.{0,0} μ}
  {Q : GA.Labels.{0,0} (α ⊕ β)} {Q' : GA.Labels.{0,0} (ι ⊕ κ)}

def Reads (z : GA.E N' (extra (t ∘ j))) {I : Finset ι} (x : GA.E L' I) (inc : ι → μ) : Prop :=
  ∀ a (ha : a ∈ I) (hb : inc a ∈ extra (t ∘ j)), HEq (z ⟨inc a,hb⟩) (x ⟨a,ha⟩)

def Same (r : α → ι) (s : β → κ) (i : ι ⊕ κ → μ) (j : α ⊕ β → γ) (t : γ → μ)
    (x : GA.E L' (extra r)) (y : GA.E M' (extra s)) (h : GA.E N' (extra i))
    (k : GA.E N (extra j)) (l : GA.E N' (extra t)) : Prop :=
  ∃ z : GA.E N' (extra (t ∘ j)), Reads z x (i ∘ Sum.inl) ∧ Reads z y (i ∘ Sum.inr) ∧
    Reads z h id ∧ Reads z k t ∧ Reads z l id

omit [DecidableEq α] [DecidableEq β] in
theorem same_value
    (eq : ∀ a, i (Sum.map r s a) = t (j a))
    {a : V L × GA.E L' (extra r) → V L'} {b : V M × GA.E M' (extra s) → V M'}
    {c : V L' × V M' → V Q'} {d : V Q' × GA.E N' (extra i) → V N'}
    {p : V L × V M → V Q} {q : V Q × GA.E N (extra j) → V N} {w : V N × GA.E N' (extra t) → V N'}
    (ha : Extends r L L' a) (hb : Extends s M M' b) (hc : Combines L' M' Q' c)
    (hd : Extends i Q' N' d) (hp : Combines L M Q p) (hq : Extends j Q N q)
    (hw : Extends t N N' w)
    (u : V L) (v : V M)
    (x : GA.E L' (extra r)) (y : GA.E M' (extra s)) (h : GA.E N' (extra i))
    (k : GA.E N (extra j)) (l : GA.E N' (extra t)) (hs : Same r s i j t x y h k l) :
    d (c (a (u,x),b (v,y)),h) = w (q (p (u,v),k),l) := by
  obtain ⟨z,hx,hy,hh,hk,hl⟩ := hs
  let X := d (c (a (u,x),b (v,y)),h)
  funext m
  obtain ⟨m,hm⟩ := m
  by_cases old : m ∈ Set.range (t ∘ j)
  · obtain ⟨g,rfl⟩ := old
    have hr := (hw.1 (q (p (u,v),k)) l (j g)).trans (hq.1 (p (u,v)) k g)
    have hcoord : HEq (X ⟨t (j g),Finset.mem_univ _⟩)
        (X ⟨i (Sum.map r s g),Finset.mem_univ _⟩) := by rw [eq]
    have hleft := hcoord.trans (hd.1 (c (a (u,x),b (v,y))) h (Sum.map r s g))
    cases g with
    | inl g => exact eq_of_heq ((hleft.trans ((hc.1 (a (u,x)) (b (v,y)) (r g)).trans (ha.1 u x g))).trans
        (hr.trans (hp.1 u v g)).symm)
    | inr g => exact eq_of_heq ((hleft.trans ((hc.2 (a (u,x)) (b (v,y)) (s g)).trans (hb.1 v y g))).trans
        (hr.trans (hp.2 u v g)).symm)
  have hz := (extra_mem _ _).2 old
  have left : HEq (X ⟨m,hm⟩) (z ⟨m,hz⟩) := by
    by_cases hmi : m ∈ Set.range i
    · obtain ⟨g,rfl⟩ := hmi
      have hg : g ∉ Set.range (Sum.map r s) := by
        rintro ⟨g,rfl⟩
        exact old ⟨g,(eq g).symm⟩
      refine (hd.1 (c (a (u,x),b (v,y))) h g).trans ?_
      cases g with
      | inl g =>
        have hr : g ∈ extra r := (extra_mem _ _).2 (by
          rintro ⟨v,rfl⟩; exact hg ⟨.inl v,rfl⟩)
        exact (hc.1 (a (u,x)) (b (v,y)) g).trans ((heq_of_eq (ha.2 u x g hr)).trans (hx g hr hz).symm)
      | inr g =>
        have hr : g ∈ extra s := (extra_mem _ _).2 (by
          rintro ⟨v,rfl⟩; exact hg ⟨.inr v,rfl⟩)
        exact (hc.2 (a (u,x)) (b (v,y)) g).trans ((heq_of_eq (hb.2 v y g hr)).trans (hy g hr hz).symm)
    · have h' := (extra_mem _ _).2 hmi
      exact (heq_of_eq (hd.2 _ h m h')).trans (hh m h' hz).symm
  refine eq_of_heq (left.trans (HEq.symm ?_))
  by_cases hmt : m ∈ Set.range t
  · obtain ⟨g,rfl⟩ := hmt
    have hg : g ∈ extra j := (extra_mem _ _).2 (by
      rintro ⟨v,rfl⟩; exact old ⟨v,rfl⟩)
    exact (hw.1 (q (p (u,v),k)) l g).trans ((heq_of_eq (hq.2 _ k g hg)).trans (hk g hg hz).symm)
  · have h' := (extra_mem _ _).2 hmt
    exact (heq_of_eq (hw.2 _ l m h')).trans (hl m h' hz).symm
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
