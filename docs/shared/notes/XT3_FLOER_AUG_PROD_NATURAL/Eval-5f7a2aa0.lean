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


abbrev withExtra (Φ : (V L × GA.E L' (extra r)) ≃L[ℝ] V L') :
    Pairing (based L (vectorBase L)) (newPair L' r) (based L' (vectorBase L')) :=
  join (finrank_obstruction L Finset.univ) (finrank_obstruction L' (extra r))
    (finrank_obstruction L' Finset.univ) Φ

abbrev withPair (Φ : (V L × V M) ≃L[ℝ] V Q) :
    Pairing (based L (vectorBase L)) (based M (vectorBase M)) (based Q (vectorBase Q)) :=
  join (finrank_obstruction L Finset.univ) (finrank_obstruction M Finset.univ)
    (finrank_obstruction Q Finset.univ) Φ

theorem evalExtra (s : Seeds R L') {a : complex R L ⟶ complex R L'}
    (ha : IsAdded R L L' s r a) :
    ∃ g : Pairing (based L (vectorBase L)) (newPair L' r) (based L' (vectorBase L')),
      Extends r L L' g.obs ∧ (∀ x y, g.f (x,y) = g.obs (x,y)) ∧
      ∀ (n : ℤ) (p p' : ℕ) (h : (rank L : ℤ)-p=n) (h' : (rank L' : ℤ)-p'=n)
        (hp : p+added L' r=p') (x : (complex R L).X n),
        cv R L' Finset.univ n p' h' ((a.f n).hom x) =
          g.mul R hp (cv R L Finset.univ n p h x) (seedTop R L' s (extra r)) := by
  obtain ⟨Φ,ho,hn,h⟩ := ha
  let g := withExtra (L := L) (L' := L') (r := r) Φ
  refine ⟨g,⟨ho,hn⟩,fun _ _ => rfl,?_⟩
  intro n p p' h₁ h₂ hp x
  exact (h n p p' h₁ h₂ hp g.dim x).trans
    (Pairing.join_mul R (finrank_obstruction L Finset.univ) (finrank_obstruction L' (extra r))
      (finrank_obstruction L' Finset.univ) Φ hp g.dim _ _).symm

omit [DecidableEq α] [DecidableEq β] in
theorem evalPair {a : HA.tensorCx (complex R L) (complex R M) ⟶ complex R Q}
    (ha : RepresentsCross R L M Q a) :
    ∃ g : Pairing (based L (vectorBase L)) (based M (vectorBase M)) (based Q (vectorBase Q)),
      Combines L M Q g.obs ∧ (∀ x y, g.f (x,y) = g.obs (x,y)) ∧
      ∀ (i j n : ℤ) (hij : i+j=n) (p q : ℕ) (hi : (rank L : ℤ)-p=i) (hj : (rank M : ℤ)-q=j)
        (hn : (rank Q : ℤ)-(p+q : ℕ)=n) (x : (complex R L).X i) (y : (complex R M).X j),
        cv R Q Finset.univ n (p+q) hn ((a.f n).hom (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y))) =
          HA.shiftSign R ((rank L : ℤ)*j) • g.mul R rfl
            (cv R L Finset.univ i p hi x) (cv R M Finset.univ j q hj y) := by
  obtain ⟨Φ,hd,hc,h⟩ := ha
  let g := withPair (L := L) (M := M) (Q := Q) Φ
  refine ⟨g,hc,fun _ _ => rfl,?_⟩
  intro i j n hij p q hi hj hn x y
  exact (h i j n hij p q hi hj hn x y).trans
    (congrArg (fun z => HA.shiftSign R ((rank L : ℤ)*j) • z)
      (Pairing.join_mul R (finrank_obstruction L Finset.univ) (finrank_obstruction M Finset.univ)
        (finrank_obstruction Q Finset.univ) Φ rfl hd
        (cv R L Finset.univ i p hi x) (cv R M Finset.univ j q hj y)).symm)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
