import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTurn
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDescent

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X F : Type*} {p : E → X}
  {A : Set ℂ} {s : F → ℂ → E} {f : ℂ → X}

theorem turn_images (P : Equiv.Perm F)
    (ht : ∀ (k : ℤ) i z, z ∈ Complex.exp ⁻¹' A → s i (shift k z) = s ((P ^ k) i) z)
    {i j : F} {k : ℤ} (hij : (P ^ k) i = j) :
    s i '' (Complex.exp ⁻¹' A) = s j '' (Complex.exp ⁻¹' A) := by
  subst j
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨_,shift_mem (-k) hz,?_⟩
    rw [← ht _ _ _ (shift_mem _ hz),← shift_add,add_neg_cancel,shift_zero]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,shift_mem k hz,ht k i z hz⟩

theorem turn_disjoint (P : Equiv.Perm F)
    (ht : ∀ (k : ℤ) i z, z ∈ Complex.exp ⁻¹' A → s i (shift k z) = s ((P ^ k) i) z)
    (hf : ∀ i z, z ∈ Complex.exp ⁻¹' A → p (s i z) = f (Complex.exp z))
    (hi : ∀ z ∈ Complex.exp ⁻¹' A, Function.Injective (fun i => s i z))
    (hinj : InjOn f A) (i j : F)
    (hne : s i '' (Complex.exp ⁻¹' A) ≠ s j '' (Complex.exp ⁻¹' A)) :
    Disjoint (s i '' (Complex.exp ⁻¹' A)) (s j '' (Complex.exp ⁻¹' A)) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have hp := congrArg p he.symm
  rw [hf _ _ hz,hf _ _ hw] at hp
  obtain ⟨k,rfl⟩ := shift_iff.mp (hinj hz hw hp)
  rw [ht k i w hw] at he
  exact hne (turn_images P ht (hi w hw he.symm))

theorem representatives [Finite F] (u : F → Set E) :
    ∃ t : Finset F, InjOn u (↑t : Set F) ∧ ∀ i, ∃ j ∈ t, u j = u i := by
  classical
  choose v hv using fun S : Set.range u => S.property
  have he : ∀ i, u (v ⟨u i,mem_range_self i⟩) = u i := fun i => hv _
  letI := Fintype.ofFinite (Set.range u)
  refine ⟨Finset.univ.image v,?_,fun i =>
    ⟨v ⟨u i,mem_range_self i⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),he i⟩⟩
  intro i hi j hj he'
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg v (Subtype.ext ((hv x).symm.trans (he'.trans (hv y))))

theorem descent_image {e : ℕ} (he : 0 < e) (s : ℂ → E)
    (hh : ∀ z ∈ Complex.exp ⁻¹' A, ∀ w ∈ Complex.exp ⁻¹' A,
      s z = s w ↔ rootExp e z = rootExp e w) :
    (s ∘ rootLog e) '' rootDomain e A = s '' (Complex.exp ⁻¹' A) := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,rootLog_mem hz,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,rootExp_mem he hz,descends he s hh hz⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
