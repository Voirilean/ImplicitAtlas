import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Impl.Full.HA.SmallChains.Chains
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Transport

/-! The obstruction orientation line `H_n(E_I, E_I ∖ 0)` is free of rank one. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full ImplicitAtlas.Full.HA.SmallChains

set_option maxHeartbeats 1000000

theorem ptNonempty (q : ℕ) : Nonempty (Pt q) := by
  classical
  let j : (forget SimplexCategory).obj (SimplexCategory.mk q) := (0 : Fin (q + 1))
  refine ⟨⟨Pi.single j 1, ?_⟩⟩
  show ∑ i, Pi.single j (1 : NNReal) i = 1
  rw [Finset.sum_pi_single']
  simp

theorem isIso_cokernel_π_of_eq_zero {C : Type*} [Category C] [Preadditive C] {A B : C}
    (f : A ⟶ B) [HasCokernel f] (hf : f = 0) : IsIso (cokernel.π f) := by
  refine ⟨cokernel.desc f (𝟙 B) (by rw [hf, zero_comp]), cokernel.π_desc _ _ _, ?_⟩
  apply (cancel_epi (cokernel.π f)).1
  rw [← Category.assoc, cokernel.π_desc, Category.id_comp, Category.comp_id]

/-- Degree zero local homology at the point of a one point space. -/
theorem pointH_zero_of_subsingleton (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    [Subsingleton X] (x : X) : Nonempty (HA.pointH R x 0 ≃ₗ[R] R) := by
  have hempty : ∀ (q : ℕ) (c : HA.singularChain R ↥({x}ᶜ : Set X) q), c = 0 := by
    intro q c
    refine chain_induction R q (P := fun c => c = 0) rfl ?_ ?_ c
    · intro a b ha hb
      rw [ha, hb, add_zero]
    · intro σ a
      obtain ⟨p⟩ := ptNonempty q
      exact ((σ p).2 (Subsingleton.elim _ _)).elim
  have h0 : HA.subspaceChain R ({x}ᶜ : Set X) = 0 := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rw [hempty q c, map_zero, map_zero]
  have hiso : IsIso (HA.singularPairProj R ({x}ᶜ : Set X)) :=
    isIso_cokernel_π_of_eq_zero _ h0
  let K : ChainComplex (ModuleCat.{0} R) ℕ := (HA.singularFunctor R).obj (TopCat.of X)
  have hbd : bd (X := X) R 0 = 0 := by
    apply LinearMap.ext
    intro c
    refine chain_induction R 1 (P := fun c => bd R 0 c = 0) (map_zero _) ?_ ?_ c
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
    · intro σ a
      have hf : ∀ i : Fin 2, σ.comp (coface 0 i) = ContinuousMap.const (Pt 0) x :=
        fun i => ContinuousMap.ext fun _ => Subsingleton.elim _ _
      rw [bd_single']
      rw [Fin.sum_univ_two, hf, hf, ← add_smul]
      simp
  have hd : K.d 1 0 = 0 := ModuleCat.hom_ext hbd
  haveI : IsIso (K.iCycles 0) := HomologicalComplex.isIso_iCycles K 0 0 (by simp) (K.shape 0 0 (by simp))
  haveI : IsIso (K.homologyπ 0) := HomologicalComplex.isIso_homologyπ K 1 0 (by simp) hd
  let e : K.homology 0 ≅ K.X 0 := (asIso (K.homologyπ 0)).symm ≪≫ asIso (K.iCycles 0)
  haveI : Unique C(Pt 0, X) :=
    ⟨⟨ContinuousMap.const (Pt 0) x⟩, fun f => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  let u : (C(Pt 0, X) →₀ R) ≃ₗ[R] R := Finsupp.LinearEquiv.finsuppUnique R R C(Pt 0, X)
  haveI := hiso
  let m := (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) 0).mapIso
    (asIso (HA.singularPairProj R ({x}ᶜ : Set X)))
  exact ⟨(m.symm ≪≫ e).toLinearEquiv.trans u⟩

/-- The obstruction line is free of rank one. -/
theorem obsLine_free {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (I : Finset ι)
    (R : Type) [CommRing R] : Nonempty (GA.ObsLine L I R ≃ₗ[R] R) := by
  have hfin : Module.finrank ℝ (GA.E L I) = GA.dimE L I := by
    rw [Module.finrank_pi_fintype ℝ]
    exact Finset.sum_coe_sort I (fun a => L.dim a)
  change Nonempty (HA.pointH R (0 : GA.E L I) (GA.dimE L I) ≃ₗ[R] R)
  by_cases hn : GA.dimE L I = 0
  · have : Subsingleton (GA.E L I) := Module.finrank_zero_iff.1 (hfin.trans hn)
    rw [hn]
    exact pointH_zero_of_subsingleton R _
  · haveI : NeZero (GA.dimE L I) := ⟨hn⟩
    let e : GA.E L I ≃L[ℝ] EuclideanSpace ℝ (Fin (GA.dimE L I)) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hfin, finrank_euclideanSpace_fin])
    obtain ⟨i⟩ := ImplicitAtlas.Full.XP.LocalModels.euclidean_point_iso R
      (n := GA.dimE L I) (e 0)
    exact ⟨(HA.pointHomeomorph R e.toHomeomorph (0 : GA.E L I) _).trans i.toLinearEquiv⟩

end ImplicitAtlas.Full.VA.PartialPurity
