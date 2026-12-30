import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.SimplexCube
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.StrictAndFace
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.BallOrient

/-!
# Geometric validity of the standard simplex MF-set (`EQ_MF_SIMPLEX_CELLS`)

Assembles `SimplexCube`, `StrictAndFace`, and `BallOrient` to prove
`simplexMFSetValid : SimplexMFSetValid`, i.e. `simplexFaceIndex.Valid ∧ strictFaces simplexFaceIndex`.
-/

open Set
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSimplex.Cells

/-- `PLEquiv` between the embedded closed face `(simplexCells n).emb '' (simplexCells n).closedFace s`
and `stdSimplex ℝ (Fin (s.1.card - 1 + 1))`. -/
def closedFaceToStdSimplexPLEquiv (n : ℕ) (s : (simplexCells n).S) :
    PLEquiv
      (Subtype.val : (simplexCells n).emb '' (simplexCells n).closedFace s → Euc (n + 1))
      (Subtype.val : stdSimplex ℝ (Fin (s.1.card - 1 + 1)) → Euc (s.1.card - 1 + 1)) := by
  have hfid := isFaceIdentification_simplexFaceIndex n s
  have hinj := hfid.1
  have hrange := hfid.2.1
  let fFwd : stdSimplex ℝ (Fin (s.1.card - 1 + 1)) →
      ((simplexCells n).emb '' (simplexCells n).closedFace s) :=
    fun x => ⟨(simplexFaceIndex.incl n s x).1,
      ⟨simplexFaceIndex.incl n s x, by rw [← hrange]; exact ⟨x, rfl⟩, rfl⟩⟩
  have hfBij : Function.Bijective fFwd := by
    refine ⟨fun x₁ x₂ h => hinj (Subtype.ext (congrArg
      (Subtype.val : ((simplexCells n).emb '' (simplexCells n).closedFace s) → Euc (n + 1)) h)), fun y => ?_⟩
    obtain ⟨z, hz, hzy⟩ := y.2
    rw [← hrange] at hz
    obtain ⟨x, rfl⟩ := hz
    exact ⟨x, Subtype.ext hzy⟩
  let eFwd : stdSimplex ℝ (Fin (s.1.card - 1 + 1)) ≃
      ((simplexCells n).emb '' (simplexCells n).closedFace s) :=
    Equiv.ofBijective fFwd hfBij
  refine
    { toEquiv := eFwd.symm
      pl := ?_
      pl_symm := ?_ }
  · obtain ⟨T, hT⟩ := isCompactPolyhedron_stdSimplex n
    refine ⟨T, ?_, fun _ _ => ⟨(simplexProjLin n s).toAffineMap, fun y _ => ?_⟩⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨z, _, hz⟩ := y.2
      rw [← hz]; exact hT ▸ z.2
    · funext i
      have hyeq : y.1 = (simplexFaceIndex.incl n s (eFwd.symm y)).1 :=
        (congrArg Subtype.val (eFwd.apply_symm_apply y)).symm
      change (eFwd.symm y).1 i = y.1 (simplexFaceEmb n s i)
      rw [hyeq, simplexFaceIndex_incl_apply]
  · obtain ⟨T, hT⟩ := isCompactPolyhedron_stdSimplex (s.1.card - 1)
    refine ⟨T, fun _ ⟨x, hx⟩ => hx ▸ hT ▸ x.2,
      fun _ _ => ⟨(simplexInclLin n s).toAffineMap, fun _ _ => rfl⟩⟩

lemma isCompactPolyhedron_closedFace (n : ℕ) (s : (simplexCells n).S) :
    IsCompactPolyhedron ((simplexCells n).emb '' (simplexCells n).closedFace s) := by
  have hfid := isFaceIdentification_simplexFaceIndex n s
  have hrange : Set.range (fun x : stdSimplex ℝ (Fin (s.1.card - 1 + 1)) =>
      (simplexFaceIndex.incl n s x).1) =
      (simplexCells n).emb '' (simplexCells n).closedFace s := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨simplexFaceIndex.incl n s x, by rw [← hfid.2.1]; exact ⟨x, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hfid.2.1] at hz
      obtain ⟨x, rfl⟩ := hz
      exact ⟨x, rfl⟩
  rw [← hrange]
  exact isCompactPolyhedron_range (isCompactPolyhedron_stdSimplex (s.1.card - 1))
    (closedFaceToStdSimplexPLEquiv n s).pl_symm

lemma isPLCells_simplexCells (n : ℕ) : (simplexCells n).IsPLCells := by
  classical
  have hfin : Finite (simplexCells n).S :=
    show Finite {T : Finset (Fin (n + 1)) // T.Nonempty} from inferInstance
  refine ⟨Subtype.val_injective, hfin, ?_, fun s => Finset.subset_univ s.1, fun s => ?_⟩
  · intro s
    have heq : {x : (simplexCells n).space | s ≤ (simplexCells n).strat x} =
        ⋂ i ∈ s.1, {x : (simplexCells n).space | x.1 i ≠ 0} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, simplexCells]
      constructor
      · intro hle i hi
        exact (Finset.mem_filter.mp (hle hi)).2
      · intro h i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi⟩
    rw [heq]
    refine isOpen_biInter_finset fun i _ => ?_
    have hcont : Continuous (fun x : (simplexCells n).space => x.1 i) :=
      (continuous_apply i).comp continuous_induced_dom
    exact isOpen_ne.preimage hcont
  · let k := s.1.card - 1
    let E := plTrans (closedFaceToStdSimplexPLEquiv n s) (stdSimplexToCubePLEquiv k)
    have hpoly : IsCompactPolyhedron ((simplexCells n).emb '' (simplexCells n).closedFace s) :=
      isCompactPolyhedron_closedFace n s
    have hball : IsPLBall k ((simplexCells n).emb '' (simplexCells n).closedFace s) :=
      ⟨hpoly, ⟨E⟩⟩
    refine ⟨plBall_isConnected hball, plBall_nonempty_orientation E, plBall_isPLManifold hball,
      fun x => ?_⟩
    constructor
    · rintro ⟨hx_cf, hx_int⟩
      have hx_mem : x.1 ∈ (simplexCells n).emb '' (simplexCells n).closedFace s := ⟨x, hx_cf, rfl⟩
      have hopen := (plBall_isPLInteriorPoint_iff hpoly E x.1 hx_mem).mp hx_int
      have hpos := (stdSimplexToCube_mem_openCube_iff k
        ((closedFaceToStdSimplexPLEquiv n s).toEquiv ⟨x.1, hx_mem⟩)).mp hopen
      apply Subtype.ext
      apply Finset.Subset.antisymm hx_cf
      intro j hj
      have hj' : j ∈ Set.range (simplexFaceEmb n s) := by rw [range_simplexFaceEmb]; exact hj
      obtain ⟨i, rfl⟩ := hj'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hxi : x.1 (simplexFaceEmb n s i) =
          ((closedFaceToStdSimplexPLEquiv n s).toEquiv ⟨x.1, hx_mem⟩).1 i := by
        have hback := congrArg Subtype.val
          ((closedFaceToStdSimplexPLEquiv n s).toEquiv.symm_apply_apply ⟨x.1, hx_mem⟩)
        change x.1 (simplexFaceEmb n s i) = _
        conv_lhs => rw [← hback]
        exact simplexFaceIndex_incl_apply n s _ i
      rw [hxi]
      exact (hpos i).ne'
    · intro hstrat
      have hx_cf : x ∈ (simplexCells n).closedFace s := le_of_eq hstrat
      refine ⟨hx_cf, ?_⟩
      have hx_mem : x.1 ∈ (simplexCells n).emb '' (simplexCells n).closedFace s := ⟨x, hx_cf, rfl⟩
      change IsPLInteriorPoint k ((simplexCells n).emb '' (simplexCells n).closedFace s) x.1
      rw [plBall_isPLInteriorPoint_iff hpoly E x.1 hx_mem]
      change ((stdSimplexToCubePLEquiv k).toEquiv
        ((closedFaceToStdSimplexPLEquiv n s).toEquiv ⟨x.1, hx_mem⟩)).1 ∈ openCube k
      rw [stdSimplexToCube_mem_openCube_iff k]
      intro i
      have hxi : ((closedFaceToStdSimplexPLEquiv n s).toEquiv ⟨x.1, hx_mem⟩).1 i =
          x.1 (simplexFaceEmb n s i) := by
        have hback := congrArg Subtype.val
          ((closedFaceToStdSimplexPLEquiv n s).toEquiv.symm_apply_apply ⟨x.1, hx_mem⟩)
        conv_rhs => rw [← hback]
        exact (simplexFaceIndex_incl_apply n s _ i).symm
      rw [hxi]
      have hmem : simplexFaceEmb n s i ∈ ((simplexCells n).strat x).1 := by
        rw [hstrat]; exact simplexFaceEmb_mem n s i
      have hne : x.1 (simplexFaceEmb n s i) ≠ 0 := (Finset.mem_filter.mp hmem).2
      exact lt_of_le_of_ne (x.2.1 _) hne.symm

/-- Main theorem for `EQ_MF_SIMPLEX_CELLS`. -/
theorem simplexMFSetValid : SimplexMFSetValid :=
  ⟨⟨isPLCells_simplexCells, isFaceIdentification_simplexFaceIndex⟩, strictFaces_simplexFaceIndex⟩

end ImplicitAtlas.Full.EQ.MFSimplex.Cells
