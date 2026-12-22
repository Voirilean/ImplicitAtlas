import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Specs.Full.EQ.BorelDress

/-!
# Circle actions on products of PL manifolds with cells

Pardon, arXiv:1309.2370v6, §8.7.1, p. 84 (symmetric monoidal structure of the S¹-MF-sets, mixed
products of an MF-set with an S¹-MF-set).  The underlying space of `M.prod M'` is the product
`M.space × M'.space`, but its topology (`PLCellsData.topology`) is the one induced by the
embedding `Fin.append (M.emb ·) (M'.emb ·)` into Euclidean space and is *not* syntactically the
product topology.  This module proves that the two projections are continuous for that topology
and that the circle action which is trivial on the first factor and given by `m'` on the second
factor is continuous, so that it is a `Rotation` of `(M.prod M').space` for the topology
`PLCellsData.topology`.
-/

open Set Filter Topology

noncomputable section
namespace ImplicitAtlas.Full.EQ

theorem continuous_fst_prodCells (M M' : PLCellsData) :
    @Continuous (M.prod M').space M.space (PLCellsData.topology (M.prod M'))
      (PLCellsData.topology M) (fun p => p.1) := by
  letI : TopologicalSpace (M.prod M').space := PLCellsData.topology (M.prod M')
  have hι : @Continuous (M.prod M').space (Euc (M.amb + M'.amb))
      (PLCellsData.topology (M.prod M')) _ (M.prod M').emb := continuous_induced_dom
  have hg : Continuous (fun v : Euc (M.amb + M'.amb) =>
      fun i : Fin M.amb => v (Fin.castAdd M'.amb i)) :=
    continuous_pi fun i => continuous_apply _
  have hc := hg.comp hι
  have e : (M.emb ∘ fun p : (M.prod M').space => p.1) =
      (fun v : Euc (M.amb + M'.amb) => fun i : Fin M.amb => v (Fin.castAdd M'.amb i)) ∘
        (M.prod M').emb := by
    funext p i
    simp only [Function.comp, PLCellsData.prod, Fin.append_left]
  refine continuous_induced_rng.2 ?_
  rw [e]
  exact hc

theorem continuous_snd_prodCells (M M' : PLCellsData) :
    @Continuous (M.prod M').space M'.space (PLCellsData.topology (M.prod M'))
      (PLCellsData.topology M') (fun p => p.2) := by
  letI : TopologicalSpace (M.prod M').space := PLCellsData.topology (M.prod M')
  have hι : @Continuous (M.prod M').space (Euc (M.amb + M'.amb))
      (PLCellsData.topology (M.prod M')) _ (M.prod M').emb := continuous_induced_dom
  have hg : Continuous (fun v : Euc (M.amb + M'.amb) =>
      fun i : Fin M'.amb => v (Fin.natAdd M.amb i)) :=
    continuous_pi fun i => continuous_apply _
  have hc := hg.comp hι
  have e : (M'.emb ∘ fun p : (M.prod M').space => p.2) =
      (fun v : Euc (M.amb + M'.amb) => fun i : Fin M'.amb => v (Fin.natAdd M.amb i)) ∘
        (M.prod M').emb := by
    funext p i
    simp only [Function.comp, PLCellsData.prod, Fin.append_right]
  refine continuous_induced_rng.2 ?_
  rw [e]
  exact hc

/-- The map `Fin.append` is continuous on `Euc a × Euc b`. -/
theorem continuous_finAppend (a b : ℕ) :
    Continuous (fun v : Euc a × Euc b => (Fin.append v.1 v.2 : Euc (a + b))) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact (continuous_apply j).comp continuous_fst
  | right j =>
    simp only [Fin.append_right]
    exact (continuous_apply j).comp continuous_snd

/-- The circle action on a product `M.prod M'` which is trivial on `M` and given by `m'` on
`M'` is continuous for `PLCellsData.topology`: it is a `Rotation` of `(M.prod M').space`. -/
def prodTrivialLeftRotation (M M' : PLCellsData) (m' : Rotation M'.space) :
    @Rotation (M.prod M').space (PLCellsData.topology (M.prod M')) :=
  @Rotation.mk (M.prod M').space (PLCellsData.topology (M.prod M'))
    (fun t p => (p.1, m'.act t p.2))
    (by
      letI : TopologicalSpace (M.prod M').space := PLCellsData.topology (M.prod M')
      have h1 : Continuous (fun p : (M.prod M').space => p.1) := continuous_fst_prodCells M M'
      have h2 : Continuous (fun p : (M.prod M').space => p.2) := continuous_snd_prodCells M M'
      have h3 : Continuous (M.emb : M.space → Euc M.amb) := continuous_induced_dom
      have h4 : Continuous (M'.emb : M'.space → Euc M'.amb) := continuous_induced_dom
      have hA : Continuous (fun p : Circle × (M.prod M').space =>
          (M.emb p.2.1, M'.emb (m'.act p.1 p.2.2))) :=
        (h3.comp (h1.comp continuous_snd)).prod_mk
          (h4.comp (m'.continuous_act.comp (continuous_fst.prod_mk (h2.comp continuous_snd))))
      have hB := (continuous_finAppend M.amb M'.amb).comp hA
      exact continuous_induced_rng.2 hB)
    (fun p => Prod.ext rfl (m'.act_one p.2))
    (fun s t p => Prod.ext rfl (m'.act_mul s t p.2))

end ImplicitAtlas.Full.EQ
end
