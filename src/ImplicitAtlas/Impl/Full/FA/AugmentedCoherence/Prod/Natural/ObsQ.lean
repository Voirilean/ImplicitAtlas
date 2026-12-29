import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Assembly
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main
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
open ActObs
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
  {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} (α ⊕ β)}

abbrev complex (L : GA.Labels.{0,0} α) := vectorMinus R L Finset.univ

def RepresentsCross (L : GA.Labels.{0,0} α) (M : GA.Labels.{0,0} β)
    (N : GA.Labels.{0,0} (α ⊕ β)) (f : HA.tensorCx (complex R L) (complex R M) ⟶ complex R N) :
    Prop :=
  ∃ (Φ : (V L × V M) ≃L[ℝ] V N) (hd : rank L + rank M = rank N), Combines L M N Φ ∧
    ∀ (i j n : ℤ) (hij : i+j=n) (p q : ℕ) (hi : (rank L : ℤ)-p=i) (hj : (rank M : ℤ)-q=j)
      (hn : (rank N : ℤ)-(p+q : ℕ)=n) (x : (complex R L).X i) (y : (complex R M).X j),
      cv R N Finset.univ n (p+q) hn ((f.f n).hom (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y))) =
        HA.shiftSign R ((rank L : ℤ)*j) • tprod R Φ rfl hd (finrank_obstruction _ _)
          (finrank_obstruction _ _) (cv R L Finset.univ i p hi x) (cv R M Finset.univ j q hj y)

theorem representsCross
    (a : FinIso L Finset.univ (N.restrict (Set.range Sum.inl)) Finset.univ)
    (b : FinIso M Finset.univ N (extra (Sum.inl : α → α ⊕ β)))
    (ia : ∀ c, (a.idx c).val.val = Sum.inl c.val) (ib : ∀ c, (b.idx c).val = Sum.inr c.val)
    (oa : ∀ c v, HEq (a.obs c v) v) (ob : ∀ c v, HEq (b.obs c v) v) :
    RepresentsCross R L M N
      (HA.tensorMap (vectorTransport a R) (vectorTransport b R) ≫
       vectorProduct R N (Set.range Sum.inl)) := by
  let S := Set.range (Sum.inl : α → α ⊕ β)
  let Φ := (prodEq (obsEq a) (obsEq b)).trans (adjoinEquiv N S)
  have ha := dimE_eq a
  have hb := dimE_eq b
  have hd : rank L + rank M = rank N := by
    unfold rank
    rw [ha,hb]
    exact adjoin_dimE N S
  refine ⟨Φ,hd,⟨?_,?_⟩,?_⟩
  · intro x y c
    have hm : Sum.inl c ∈ S := ⟨c,rfl⟩
    have he : (⟨⟨Sum.inl c,hm⟩,Finset.mem_univ _⟩ : ↥(Finset.univ : Finset S)) =
        a.idx ⟨c,Finset.mem_univ _⟩ := Subtype.ext (Subtype.ext (ia ⟨c,Finset.mem_univ _⟩).symm)
    have he' : HEq (obsEq a x ⟨⟨Sum.inl c,hm⟩,Finset.mem_univ _⟩)
        (obsEq a x (a.idx ⟨c,Finset.mem_univ _⟩)) := by rw [he]
    exact (heq_of_eq (Adjoin.vec_in S N (obsEq a x) (obsEq b y) ⟨Sum.inl c,Finset.mem_univ _⟩ hm)).trans
      (he'.trans ((heq_of_eq (obsEq_apply a x _)).trans (oa _ _)))
  · intro x y c
    have hm : Sum.inr c ∉ S := by rintro ⟨a,ha⟩; cases ha
    have h : Sum.inr c ∈ extra (Sum.inl : α → α ⊕ β) := (extra_mem _ _).2 hm
    have he : (⟨Sum.inr c,h⟩ : ↥(extra (Sum.inl : α → α ⊕ β))) =
        b.idx ⟨c,Finset.mem_univ _⟩ := Subtype.ext (ib ⟨c,Finset.mem_univ _⟩).symm
    have he' : HEq (obsEq b y ⟨Sum.inr c,h⟩)
        (obsEq b y (b.idx ⟨c,Finset.mem_univ _⟩)) := by rw [he]
    exact (heq_of_eq (Adjoin.vec_out S N (obsEq a x) (obsEq b y) ⟨Sum.inr c,Finset.mem_univ _⟩ hm)).trans
      (he'.trans ((heq_of_eq (obsEq_apply b y _)).trans (ob _ _)))
  intro i j n hij p q hi hj hn x y
  change cv R N Finset.univ n (p+q) hn (((vectorProduct R N S).f n).hom
    (HA.tensorMapAux (vectorTransport a R) (vectorTransport b R) n
      (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y)))) = _
  have hp : (GA.dimE (N.restrict S) Finset.univ : ℤ) - p = i := by rw [← ha]; exact hi
  have hq : (GA.dimE N (extra (Sum.inl : α → α ⊕ β)) : ℤ) - q = j := by rw [← hb]; exact hj
  rw [HA.tensorMapAux_in, cv_vectorProduct R N S i j n hij p q hp hq hn,
    cv_vt' R a i p hi hp, cv_vt' R b j q hj hq]
  have htr := tprod_trwc R Φ (adjoinEquiv N S) (obsEq a) (obsEq b)
    (ContinuousLinearEquiv.refl ℝ (V N)) (fun _ _ => rfl) ha hb rfl (rfl : p+q=p+q) hd
    (adjoin_dimE N S) (finrank_obstruction _ _) (finrank_obstruction _ _)
    (finrank_obstruction _ _) (finrank_obstruction _ _) (cv R L Finset.univ i p hi x)
    (cv R M Finset.univ j q hj y)
  rw [trwc_rfl, trw_refl R _ (fun _ => rfl)] at htr
  rw [htr]
  exact congrArg (fun a : ℕ => HA.shiftSign R ((a : ℤ)*j) •
    tprod R Φ rfl hd (finrank_obstruction _ _) (finrank_obstruction _ _)
      (cv R L Finset.univ i p hi x) (cv R M Finset.univ j q hj y)) ha.symm
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
