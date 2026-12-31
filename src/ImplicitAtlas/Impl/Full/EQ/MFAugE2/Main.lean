import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.Main
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.EQ.MFSimplexFrame.Main
import ImplicitAtlas.Impl.Full.EQ.MFSimplexHIso.Main
import ImplicitAtlas.Impl.Full.EQ.MFAugTotal.Main

/-!
# The augmented model computes singular homology (Pardon §8.7.3, (8.7.31))

The total homology of the augmented double complex of a saturated MF-set is the MF homology of the
standard simplex model: compose the identification of the total homology with the MF homology of
`Y` (`MFAugTotal.proved`) with the inverse of the map induced by a morphism from the standard
simplices (`MFSimplexHIso.proved`).
-/

set_option maxHeartbeats 4000000

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFAugE2

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical

/-- The standard simplices as an MF-set. -/
def stdMF : MFSet ℕ :=
  ⟨simplexFaceIndex, MFSimplex.Cells.simplexMFSetValid.1, MFSimplex.Cells.simplexMFSetValid.2⟩

theorem stdMF_isSimplexModel : IsSimplexModel stdMF.toFaceIndex := by
  refine ⟨fun _ => Equiv.refl _, fun _ => OrderIso.refl _, fun n =>
    ⟨MFChainOps.isPLMap_emb stdMF n, MFChainOps.isPLMap_emb stdMF n, fun _ => rfl,
      fun _ => rfl⟩, fun n s => ⟨simplexFaceEmb n s, ?_, fun _ => rfl, fun _ => rfl⟩⟩
  change Finset.univ.map (simplexFaceEmb n s).toEmbedding = s.1
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  have hrange : Set.range (simplexFaceEmb n s) = (s.1 : Set (Fin (n + 1))) :=
    Finset.range_orderEmbOfFin s.1 (Nat.sub_add_cancel (Finset.card_pos.mpr s.2)).symm
  simpa only [Set.mem_range, Finset.mem_coe] using Set.ext_iff.mp hrange x

theorem proved : AugmentedE2Statement := by
  intro I Y hsat A X _ h n
  obtain ⟨φ, hφ⟩ := MFFrame.exists_hom stdMF stdMF_isSimplexModel Y hsat
  obtain ⟨β, -, hβ⟩ := MFSimplexHIso.proved Y hsat φ hφ X n
  obtain ⟨e, -⟩ := MFAugTotal.proved Y hsat A X h n
  exact ⟨stdMF, stdMF_isSimplexModel, ⟨e.symm.trans (LinearEquiv.ofBijective β hβ).symm⟩⟩

end ImplicitAtlas.Full.EQ.MFAugE2
