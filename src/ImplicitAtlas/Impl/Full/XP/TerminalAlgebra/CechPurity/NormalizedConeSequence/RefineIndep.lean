import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.RefineHomotopy
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.DR.DerivedHom.Classes

/-!
# Independence of the refinement maps on cohomology

Two refinement maps between the same compact covers differ by the prism homotopy `htot`,
hence induce the same map on Čech cohomology (Pardon, Remark A.4.1 and footnote 42).
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m) (f g : Fin m → Fin n)
  (hf : C.Refines D f) (hg : C.Refines D g) (F : KComplex R X)

/-- Degreewise formula of a refinement map in terms of `refineCol`. -/
theorem cechRefine_f_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    (cechRefine C D f hf F).f q x p = refineCol C D f hf F p (q - (p : ℤ)) (x p) := rfl

include hf hg in
/-- The prism homotopy identity at an arbitrary total degree. -/
theorem cechRefine_sub_eq (i : ℤ) (x : (compactTotal C F).X i) :
    (cechRefine C D g hg F).f i x - (cechRefine C D f hf F).f i x =
      (compactTotal D F).d (i - 1) i (htot C D f g F i (i - 1) x) +
        (show ↑((compactTotal D F).X i) from
          (htot C D f g F (i + 1) i ((compactTotal C F).d i (i + 1) x))) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have hq : (a + 1) - 1 = a := by omega
  rw [hq]
  simp only [cechTotal_d]
  funext p
  rw [Pi.add_apply]
  exact htot_identity C D f g hf hg F a x p

include hf hg in
/-- Two refinement maps between the same covers are chain homotopic. -/
theorem cechRefine_homotopic :
    ImplicitAtlas.Full.DR.Homotopic (cechRefine C D g hg F) (cechRefine C D f hf F) := by
  refine ⟨fun i j => htot C D f g F i j, fun i x => ?_⟩
  exact cechRefine_sub_eq C D f g hf hg F i x

include hf hg in
/-- Any two refinement maps induce the same map on compact Čech cohomology. -/
theorem cechRefine_homologyMap_eq (q : ℤ) :
    HomologicalComplex.homologyMap (cechRefine C D f hf F) q =
      HomologicalComplex.homologyMap (cechRefine C D g hg F) q := by
  obtain ⟨s, hs⟩ := cechRefine_homotopic C D f g hf hg F
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((compactTotal C F).homologyπ q)) a
  have hfq : ∀ k : compactTotal C F ⟶ compactTotal D F,
      HomologicalComplex.homologyMap k q ((compactTotal C F).homologyπ q z) =
        (compactTotal D F).homologyπ q (HomologicalComplex.cyclesMap k q z) := fun k =>
    congrArg (fun φ : (compactTotal C F).cycles q ⟶ (compactTotal D F).homology q => φ z)
      (HomologicalComplex.homologyπ_naturality k q)
  change HomologicalComplex.homologyMap (cechRefine C D f hf F) q
      ((compactTotal C F).homologyπ q z) =
    HomologicalComplex.homologyMap (cechRefine C D g hg F) q
      ((compactTotal C F).homologyπ q z)
  rw [hfq, hfq, ← sub_eq_zero, ← map_sub]
  rw [ImplicitAtlas.Full.DR.HomProduct.kernel_iff]
  refine ⟨- s q (q - 1) ((compactTotal C F).iCycles q z), ?_⟩
  have hz : (compactTotal C F).d q (q + 1) ((compactTotal C F).iCycles q z) = 0 :=
    congrArg (fun φ : (compactTotal C F).cycles q ⟶ (compactTotal C F).X (q + 1) => φ z)
      ((compactTotal C F).iCycles_d q (q + 1))
  have t := hs q ((compactTotal C F).iCycles q z)
  rw [hz, map_zero, add_zero] at t
  have hcyc : ∀ k : compactTotal C F ⟶ compactTotal D F,
      (compactTotal D F).iCycles q (HomologicalComplex.cyclesMap k q z) =
        k.f q ((compactTotal C F).iCycles q z) := fun k =>
    congrArg (fun φ : (compactTotal C F).cycles q ⟶ (compactTotal D F).X q => φ z)
      (HomologicalComplex.cyclesMap_i k q)
  show (compactTotal D F).d (q - 1) q (- s q (q - 1) ((compactTotal C F).iCycles q z)) =
    (compactTotal D F).iCycles q
      (HomologicalComplex.cyclesMap (cechRefine C D f hf F) q z -
        HomologicalComplex.cyclesMap (cechRefine C D g hg F) q z)
  rw [map_sub, hcyc, hcyc]
  change (compactTotal D F).d (q - 1) q (- s q (q - 1) ((compactTotal C F).iCycles q z)) =
    (cechRefine C D f hf F).f q ((compactTotal C F).iCycles q z) -
      (cechRefine C D g hg F).f q ((compactTotal C F).iCycles q z)
  rw [map_neg]
  have t' : (cechRefine C D g hg F).f q ((compactTotal C F).iCycles q z) -
      (cechRefine C D f hf F).f q ((compactTotal C F).iCycles q z) =
      (compactTotal D F).d (q - 1) q (s q (q - 1) ((compactTotal C F).iCycles q z)) := by
    simpa using t
  rw [← t']
  abel

end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
end
