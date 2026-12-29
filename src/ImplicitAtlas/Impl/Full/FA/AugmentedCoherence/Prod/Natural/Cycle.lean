import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Pair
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

/-! Fixed cycles of disjoint blocks of indices. -/

variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {L : GA.Labels.{0,0} ι} {M : GA.Labels.{0,0} κ} {N : GA.Labels.{0,0} μ}

abbrev Seeds (L : GA.Labels.{0,0} ι) :=
  (a : ι) → (vectorMinus R (unitLabels (labelAt L a)) (Finset.univ : Finset Unit)).X 0

def Preserves (L : GA.Labels.{0,0} ι) (M : GA.Labels.{0,0} κ) (s : Seeds R L) (t : Seeds R M)
    (i : ι → κ) : Prop :=
  Function.Injective i ∧ (∀ a, labelAt M (i a) = labelAt L a) ∧ (∀ a, HEq (t (i a)) (s a))

abbrev seedTop (L : GA.Labels.{0,0} ι) (s : Seeds R L) (I : Finset ι) :=
  topVal R L I (cycleProd R L s I)

theorem copyBlock {s : Seeds R L} {t : Seeds R M} {i : ι → κ}
    (h : Preserves R L M s t i) (I : Finset ι) :
    ∃ ψ : FinIso L I M (I.image i),
      (∀ (x : GA.E L I) (a : ι) (ha : a ∈ I) (hb : i a ∈ I.image i),
        HEq (obsEq ψ x ⟨i a,hb⟩) (x ⟨a,ha⟩)) ∧
      vt R ψ (cycleProd R L s I) = cycleProd R M t (I.image i) := by
  let e : I ≃ ↥(I.image i) := Equiv.ofBijective
    (fun a => ⟨i a.val, Finset.mem_image_of_mem _ a.2⟩)
    ⟨fun a b he => Subtype.ext (h.1 (congrArg Subtype.val he)), fun b => by
      obtain ⟨a,ha,hb⟩ := Finset.mem_image.1 b.2
      exact ⟨⟨a,ha⟩, Subtype.ext hb⟩⟩
  let ψ := finIsoOfLabels (L := L) (M := M) e (fun a => (h.2.1 a).symm)
  have ho : ∀ a v, HEq (ψ.obs a v) v := fun a v => heq_indexLabel_iso (h.2.1 a).symm v
  refine ⟨ψ, ?_, cycleProd_vt R L s M t _ _ ψ (fun a => h.2.1 a) ho (fun a => h.2.2 a)⟩
  intro x a ha hb
  exact (heq_of_eq (obsEq_apply ψ x ⟨a,ha⟩)).trans (ho ⟨a,ha⟩ _)

theorem splitTop {s : Seeds R L} {t : Seeds R M} {u : Seeds R N} {i : ι → μ} {j : κ → μ}
    (hi : Preserves R L N s u i) (hj : Preserves R M N t u j)
    {I : Finset ι} {J : Finset κ} {K : Finset μ}
    (hU : K = I.image i ∪ J.image j) (hd : Disjoint (I.image i) (J.image j)) :
    ∃ (Φ : (GA.E L I × GA.E M J) ≃L[ℝ] GA.E N K) (ed : GA.dimE L I + GA.dimE M J = GA.dimE N K),
      (∀ x y a (ha : a ∈ I) (hb : i a ∈ K), HEq (Φ (x,y) ⟨i a,hb⟩) (x ⟨a,ha⟩)) ∧
      (∀ x y b (hb : b ∈ J) (ha : j b ∈ K), HEq (Φ (x,y) ⟨j b,ha⟩) (y ⟨b,hb⟩)) ∧
      tprod R Φ ed ed (finrank_obstruction _ _) (finrank_obstruction _ _)
        (seedTop R L s I) (seedTop R M t J) = seedTop R N u K := by
  obtain ⟨α,ha,ca⟩ := copyBlock R hi I
  obtain ⟨β,hb,cb⟩ := copyBlock R hj J
  let Φ := (prodEq (obsEq α) (obsEq β)).trans (joinEq N _ _ _ hU hd)
  have e1 := dimE_eq α
  have e2 := dimE_eq β
  have e3 := dim_join N hU hd
  have ed : GA.dimE L I + GA.dimE M J = GA.dimE N K := by rw [e1,e2,e3]
  refine ⟨Φ,ed,?_,?_,?_⟩
  · intro x y a h m
    have hm := Finset.mem_image_of_mem i h
    exact (heq_of_eq (joinEq_left N (hU := hU) (hd := hd)
      (obsEq α x,obsEq β y) ⟨i a,m⟩ hm)).trans (ha x a h hm)
  · intro x y b h m
    have hm := Finset.mem_image_of_mem j h
    exact (heq_of_eq (joinEq_right N (hU := hU) (hd := hd)
      (obsEq α x,obsEq β y) ⟨j b,m⟩ (fun hc => Finset.disjoint_left.1 hd hc hm) hm)).trans
      (hb y b h hm)
  have hu : cycleProd R N u K =
      mulV R N (I.image i) (J.image j) K hU hd
        (vt R α (cycleProd R L s I)) (vt R β (cycleProd R M t J)) := by
    rw [ca,cb]
    exact cycleProd_union R N u _ _ K hU hd
  have hf : Module.finrank ℝ (GA.E N (I.image i)) = GA.dimE L I :=
    (finrank_obstruction _ _).trans e1.symm
  have hg : Module.finrank ℝ (GA.E N (J.image j)) = GA.dimE M J :=
    (finrank_obstruction _ _).trans e2.symm
  have ht := mul_tr R Φ (joinEq N _ _ _ hU hd) (obsEq α) (obsEq β)
    (ContinuousLinearEquiv.refl ℝ (GA.E N K)) (fun _ _ => rfl) _ _ _ ed
    (finrank_obstruction _ _) (finrank_obstruction _ _) hf hg (seedTop R L s I) (seedTop R M t J)
  rw [tr_refl R (ContinuousLinearEquiv.refl ℝ (GA.E N K)) (fun _ => rfl)] at ht
  change mul R Φ _ _ _ ed _ _ _ _ = _
  rw [← ht]
  unfold seedTop
  rw [hu, topVal_mulV, topVal_vt, topVal_vt]
  unfold mulTop
  exact (mul_castTop R (joinEq N _ _ _ hU hd) e1 e2 rfl ed e3 hf hg
    (finrank_obstruction _ _) (finrank_obstruction _ _) _ _).symm
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
