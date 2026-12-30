import Mathlib
import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.Main
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Orient.Main

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSimplex

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

private theorem simplexFaceEmb_image (n : ℕ) (s : (simplexCells n).S) :
    Finset.univ.map (simplexFaceEmb n s).toEmbedding = s.1 := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  have hrange : Set.range (simplexFaceEmb n s) = (s.1 : Set (Fin (n + 1))) :=
    Finset.range_orderEmbOfFin s.1 (Nat.sub_add_cancel (Finset.card_pos.mpr s.2)).symm
  simpa only [Set.mem_range, Finset.mem_coe] using Set.ext_iff.mp hrange x

theorem exists_frame : ∃ Δ : MFSet ℕ, Nonempty (SimplexFrame Δ) := by
  have hval : SimplexMFSetValid := Cells.simplexMFSetValid
  let Δ : MFSet ℕ := ⟨simplexFaceIndex, hval.1, hval.2⟩
  obtain ⟨orient, hpt, hface⟩ := Orient.simplexStandardOrient hval.1 hval.2
  refine ⟨Δ, ⟨{
    model := Δ
    points := fun _ => Equiv.refl _
    strata := fun _ => OrderIso.refl _
    cellsIso := fun n =>
      ⟨MFChainOps.isPLMap_emb Δ n, MFChainOps.isPLMap_emb Δ n, fun _ => rfl, fun _ => rfl⟩
    face_eq := fun n s =>
      ⟨simplexFaceEmb n s, simplexFaceEmb_image n s, fun _ => rfl, fun _ => rfl⟩
    map := FaceIndex.Hom.id Δ.toFaceIndex
    map_valid := MFChainOps.valid_id Δ
    orient := orient
    orient_point := hpt
    orient_face := hface
  }⟩⟩

theorem exists_simplexModel : ∃ Δ : MFSet ℕ, IsSimplexModel Δ.toFaceIndex := by
  obtain ⟨_, ⟨F⟩⟩ := exists_frame
  exact ⟨F.model, F.isSimplexModel⟩

end ImplicitAtlas.Full.EQ.MFSimplex
