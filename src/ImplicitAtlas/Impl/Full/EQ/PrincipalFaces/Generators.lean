import Mathlib
import ImplicitAtlas.Specs.Full.EQ.PrincipalFaces

/-!
# Generators of S¹-MF chains: restriction, products and degrees
(Pardon, arXiv:1309.2370v6, §8.7.2, (8.7.6)–(8.7.10), pp. 84–86)

Facts used to see that the definitions of `PrincipalFaces` fit together:

* `principalGenerator.restrict`: the restriction of a generator (8.7.7) to the face of `M_i`
  along an equivariant continuous inclusion compatible with `c` is a generator (this is the
  restriction of the boundary of a generator in the differential of `C^{S¹,Y}_•(X)`);
* `principalGenerator.diag`: two generators give a generator for the diagonal action (8.7.10);
* `principalGenerator.mix`: a map `u : M → X` and a generator give a generator for the mixed
  product (8.7.9);
* degrees: `diagonalProductDegree p q = p + q + 1` and `forgetDegree`, `mixedProductDegree` fit:
  `dim (M × M') = dim M + dim M'` and `dim (M × M')/S¹ = dim (M × M') - 1`;
* `CircleMFSet.topDim_eq`: for a valid S¹-MF-set `dim M_i = dim N_i + 1`, hence on the generators
  of `C^{S¹,Y}_•(X)` of degree `n` the map (8.7.8) is the first branch of its definition and lands
  in degree `n + 1` (`forgetGen_eq`).
-/

open Set Filter Topology
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.EQ

/-! ## Generators -/

theorem principalGenerator.restrict {M M' X E : Type} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace X] [TopologicalSpace E] {m : Rotation M} {m' : Rotation M'}
    {a : Rotation X} {b : Rotation E} {c : M → E} {c' : M' → E} {f : M → X × E} {incl : M' → M}
    (hf : principalGenerator m a b c f) (hi : Continuous incl)
    (heq : ∀ t x, incl (m'.act t x) = m.act t (incl x)) (hc : ∀ x, c (incl x) = c' x) :
    principalGenerator m' a b c' (f ∘ incl) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1.comp hi, fun z => ?_, fun t z => ?_⟩
  · simp only [Function.comp]
    rw [h2, hc]
  · simp only [Function.comp]
    rw [heq, h3]

theorem principalGenerator.diag {M M' X X' E E' : Type} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E]
    [TopologicalSpace E'] {m : Rotation M} {m' : Rotation M'} {a : Rotation X}
    {a' : Rotation X'} {b : Rotation E} {b' : Rotation E'} {c : M → E} {c' : M' → E'}
    {f : M → X × E} {f' : M' → X' × E'}
    (hf : principalGenerator m a b c f) (hf' : principalGenerator m' a' b' c' f') :
    principalGenerator (m.prod m') (a.prod a') (b.prod b') (fun z => (c z.1, c' z.2))
      (fun z => (((f z.1).1, (f' z.2).1), ((f z.1).2, (f' z.2).2))) := by
  obtain ⟨h1, h2, h3⟩ := hf
  obtain ⟨h1', h2', h3'⟩ := hf'
  have k1 : Continuous fun z : M × M' => f z.1 := h1.comp continuous_fst
  have k2 : Continuous fun z : M × M' => f' z.2 := h1'.comp continuous_snd
  refine ⟨?_, fun z => ?_, fun t z => ?_⟩
  · exact ((continuous_fst.comp k1).prod_mk (continuous_fst.comp k2)).prod_mk
      ((continuous_snd.comp k1).prod_mk (continuous_snd.comp k2))
  · exact Prod.ext (h2 z.1) (h2' z.2)
  · change (((f (m.act t z.1)).1, (f' (m'.act t z.2)).1),
        ((f (m.act t z.1)).2, (f' (m'.act t z.2)).2)) =
      ((a.act t (f z.1).1, a'.act t (f' z.2).1), (b.act t (f z.1).2, b'.act t (f' z.2).2))
    rw [h3 t z.1, h3' t z.2]

theorem principalGenerator.mix {M M' X X' E : Type} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E] {m' : Rotation M'}
    {a' : Rotation X'} {b : Rotation E} {c' : M' → E} {f' : M' → X' × E} {u : M → X}
    (hu : Continuous u) (hf' : principalGenerator m' a' b c' f') :
    principalGenerator ((Rotation.trivial M).prod m') ((Rotation.trivial X).prod a') b
      (fun z => c' z.2) (fun z => ((u z.1, (f' z.2).1), (f' z.2).2)) := by
  obtain ⟨h1', h2', h3'⟩ := hf'
  have k2 : Continuous fun z : M × M' => f' z.2 := h1'.comp continuous_snd
  refine ⟨?_, fun z => h2' z.2, fun t z => ?_⟩
  · exact ((hu.comp continuous_fst).prod_mk (continuous_fst.comp k2)).prod_mk
      (continuous_snd.comp k2)
  · change ((u z.1, (f' (m'.act t z.2)).1), (f' (m'.act t z.2)).2) =
      ((u z.1, a'.act t (f' z.2).1), b.act t (f' z.2).2)
    rw [h3' t z.2]

/-! ## Degrees -/

theorem diagonalProductDegree_comm (p q : ℤ) :
    diagonalProductDegree p q = diagonalProductDegree q p := by
  unfold diagonalProductDegree
  ring

theorem diagonalProductDegree_assoc (p q r : ℤ) :
    diagonalProductDegree (diagonalProductDegree p q) r =
      diagonalProductDegree p (diagonalProductDegree q r) := by
  unfold diagonalProductDegree
  ring

/-- The dimension of the total space of the diagonal product is the sum of the dimensions of the
total spaces: `dim (M × M') = dim M + dim M'`. -/
theorem forgetDegree_diagonalProductDegree (p q : ℤ) :
    forgetDegree (diagonalProductDegree p q) = forgetDegree p + forgetDegree q := by
  unfold forgetDegree diagonalProductDegree
  ring

/-- The dimension of the quotient is one less than that of the total space. -/
theorem diagonalProductDegree_eq (p q : ℤ) :
    diagonalProductDegree p q = forgetDegree p + forgetDegree q - 1 := by
  unfold forgetDegree diagonalProductDegree
  ring

/-- The mixed product followed by the forgetful map is the product of the total spaces. -/
theorem forgetDegree_mixedProductDegree (p q : ℤ) :
    forgetDegree (mixedProductDegree p q) = p + forgetDegree q := by
  unfold forgetDegree mixedProductDegree
  ring

/-! ## Dimensions of a valid S¹-MF-set -/

/-- For a valid S¹-MF-set, `dim M_i = dim N_i + 1`: the stratification of `M_i` is pulled back
from `N_i`, the order isomorphism `σ` preserves the greatest stratum, and the dimensions of the
strata differ by one. -/
theorem CircleMFSet.topDim_eq {I : Type} (Y : CircleMFSet I) (i : I) :
    (Y.M.obj i).topDim = (Y.S.Nobj i).topDim + 1 := by
  have hM : (Y.M.obj i).IsPLCells := Y.M.valid.1 i
  have hN : (Y.S.Nobj i).IsPLCells := Y.valid.1.1 i
  have h1 : Y.S.σ i (Y.M.obj i).top ≤ (Y.S.Nobj i).top := hN.2.2.2.1 _
  have h2 : (Y.S.σ i).symm (Y.S.Nobj i).top ≤ (Y.M.obj i).top := hM.2.2.2.1 _
  have h3 : (Y.S.Nobj i).top ≤ Y.S.σ i (Y.M.obj i).top := (Y.S.σ i).symm_apply_le.mp h2
  have h4 : Y.S.σ i (Y.M.obj i).top = (Y.S.Nobj i).top := le_antisymm h1 h3
  have h5 := Y.valid.2.2.2.2.2.1 i (Y.M.obj i).top
  unfold PLCellsData.topDim
  rw [h5, h4]

open Classical in
/-- On a generator of `C^{S¹,Y}_n(X)` of a valid S¹-MF-set, the map (8.7.8) is the first branch of
its definition: the generator `(i, f)` goes to the generator `(i, pr₁ ∘ f)` of
`C^{M_Y}_{n+1}(X)` (`dim M_i = n + 1`) with the orientation module map induced by the bundle
orientation. -/
theorem forgetGen_eq {I : Type} (Y : CircleMFSet I) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (n : ℕ) (p : CGen Y.S X a n) :
    forgetGen Y.S X a n p =
      (DirectSum.lof ℤ (MFGen Y.M.toFaceIndex X (n + 1)) (fun r => MFOr Y.M.toFaceIndex r.1.1)
        ⟨⟨p.1.1, ⟨Prod.fst ∘ p.1.2, continuous_fst.comp p.2.1.1⟩⟩, by
          have h1 := Y.topDim_eq p.1.1
          have h2 := p.2.2
          change (Y.M.obj p.1.1).topDim = n + 1
          omega⟩) ∘ₗ
        specLinearMap (IsBundleOrientation (Y.M.obj p.1.1) (Y.S.Nobj p.1.1)
          (Y.S.rotM p.1.1) (Y.S.q p.1.1)) := by
  have h1 := Y.topDim_eq p.1.1
  have h2 := p.2.2
  have hd : (Y.M.obj p.1.1).topDim = n + 1 := by omega
  classical
  unfold forgetGen
  rw [dif_pos ⟨continuous_fst.comp p.2.1.1, hd⟩]

end ImplicitAtlas.Full.EQ
end
