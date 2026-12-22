import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Face.Regroup.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Face.Restriction.Main

/-! Pardon (7.1.6)–(7.1.7). Compatibility of the block composition (7.1.6) with a
first face map (7.1.2): a face map inserts a vertex into one factor and moves
no breakpoint, so the cut sequence after the face map is the one of the tail, the
regrouping is natural for the componentwise face map (`face_regroup`), and on each
block the face map commutes with the block evaluation (`face_block_compose`). -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u

namespace FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b d : FlowFactors t}

/-- A coarsening between decompositions with the same number of factors retains
every breakpoint: a strictly monotone self-map of `Fin (m+1)` is the identity. -/
theorem ιa_val_of_m_eq (e : Coarsens a b) (hm : b.m = a.m) (j : Fin (b.m + 1)) :
    (e.ιa j).val = j.val := by
  have hlt : ∀ k : Fin (b.m + 1), (e.ιa k).val < b.m + 1 := by
    intro k
    rw [hm]
    exact (e.ιa k).isLt
  have hfs : StrictMono (fun k : Fin (b.m + 1) => (⟨(e.ιa k).val, hlt k⟩ : Fin (b.m + 1))) :=
    fun x y hxy => e.ιa_mono hxy
  have h3 := hfs.le_id j
  have h4 := hfs.id_le j
  simp only [id_eq, Fin.le_def] at h3 h4
  exact le_antisymm h3 h4

/-- A face map (7.1.2) does not change the number of factors, so the composite
with any further coarsening has the same cut sequence as that coarsening. -/
theorem face_trans_cut (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d) :
    (e.trans c).cut = c.cut := by
  funext i
  by_cases h : i < d.m + 1
  · unfold cut
    rw [dif_pos h, dif_pos h]
    show (e.ιa (c.ιa ⟨i, h⟩)).val = (c.ιa ⟨i, h⟩).val
    exact ιa_val_of_m_eq e he.1 _
  · unfold cut
    rw [dif_neg h, dif_neg h, he.1]

end FlowFactors.Coarsens

namespace FModule
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t} {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

/-- (7.1.2) on each retained entry of the tensor word; beyond the last factor both
words end with the same tensor unit. -/
private def faceEntry (e : Coarsens a b) (he : e.IsFace) (n : ℕ) :
    W.blockEntry a n ⟶ W.blockEntry b n :=
  if h : n < b.m then
    eqToHom (W.blockEntry_at a ((⟨n, h⟩ : Fin b.m).cast he.1)) ≫
      W.faceComponent (e.facePosition he) ⟨n, h⟩ ≫ eqToHom (W.blockEntry_at b ⟨n, h⟩).symm
  else
    eqToHom (by
      have hna : ¬ n < a.m := by rw [← he.1]; exact h
      unfold blockEntry
      rw [dif_neg hna, dif_neg h])

private theorem faceEntry_at (e : Coarsens a b) (he : e.IsFace) (j : Fin b.m) :
    W.faceEntry e he j.val = eqToHom (W.blockEntry_at a (j.cast he.1)) ≫
      W.faceComponent (e.facePosition he) j ≫ eqToHom (W.blockEntry_at b j).symm :=
  dif_pos j.isLt

/-- Pardon (7.1.6)–(7.1.7): composing after a face map commutes with the block
decomposition along any further coarsening. -/
theorem byBlocks_face (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (B : ∀ i, c.Block i) (A : ∀ i, (e.trans c).Block i) :
    W.elemStep e (Or.inr he) ≫ W.byBlocks c B = W.byBlocks (e.trans c) A := by
  have h : (e.trans c).cut = c.cut := e.face_trans_cut he c
  unfold byBlocks
  rw [← Category.assoc, face_regroup W e he c h (W.faceEntry e he) (W.faceEntry_at e he),
    Category.assoc]
  congr 1
  rw [tensorFamMap_comp]
  refine congrArg (tensorFamMap d.m) ?_
  funext i
  exact face_block_compose W e he c h (W.faceEntry e he) (W.faceEntry_at e he) i (B i) (A i)

end FModule
end ImplicitAtlas.Full.FA
end
