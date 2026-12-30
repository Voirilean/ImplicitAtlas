import VirtualFundamentalClass.Specs.VirtualFundamentalClass


open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

/-- The spanning argument from P05D on the ambient product space.
The order is kernel first, followed by lifts of the fibre basis (MW, Lemma 8.1.7). -/
private theorem trackSignAux {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {d r m : ℕ} (hT : Module.finrank ℝ T = m) (h : d + r = m)
    (L : T →L[ℝ] Rn r) (A : Rn d →L[ℝ] T)
    (o : Orientation ℝ T (Fin m)) (e : Orientation ℝ (Rn r) (Fin r))
    (hL : Function.Surjective L) (hA : Function.Injective A)
    (hker : LinearMap.range A.toLinearMap = LinearMap.ker L.toLinearMap) :
    ∃ a : ℚ, kernelSign L A o e a := by
  subst h
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  choose v hv using fun j => hL (b j)
  let u := fun j : Fin d => A (EuclideanSpace.single j 1)
  let f := Fin.append u v
  let S := Submodule.span ℝ (Set.range f)
  -- The first block spans the kernel.
  have hk : LinearMap.ker L.toLinearMap ≤ S := by
    rw [← hker, LinearMap.range_le_iff_comap]
    apply top_unique
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change A (EuclideanSpace.basisFun (Fin d) ℝ i) ∈ S
    rw [EuclideanSpace.basisFun_apply]
    exact Submodule.subset_span ⟨Fin.castAdd r i, Fin.append_left u v i⟩
  -- The second block projects onto a basis of the target.
  have hm : Submodule.map L.toLinearMap S = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, Submodule.subset_span ⟨Fin.natAdd d j, Fin.append_right u v j⟩, hv j⟩
  have hs : S = ⊤ := by
    have hsur : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hL
    simpa only [sup_eq_left.mpr hk] using (LinearMap.map_eq_top_iff hsur).mp hm
  have hc : Fintype.card (Fin (d + r)) = Module.finrank ℝ T := by
    rw [Fintype.card_fin, hT]
  let w := basisOfTopLeSpanOfCardEqFinrank f hs.ge hc
  refine ⟨frameSign w o * frameSign b e, hA, hker, rfl, b, v, w, hv, ?_, rfl⟩
  intro i
  exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank f hs.ge hc) i

private theorem timeRank (n : ℕ) : Module.finrank ℝ (ℝ × Rn n) = n + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin,
    Nat.add_comm]

/-- MW (8.1.12): prefix the positive real unit, preserving the sign of
the chosen base frame even in dimension zero. -/
private theorem timeFrame {n : ℕ} (base : Orientation ℝ (Rn n) (Fin n)) :
    ∃ (o : Orientation ℝ (ℝ × Rn n) (Fin (n+1))) (b : Basis (Fin n) ℝ (Rn n))
      (w : Basis (Fin (n+1)) ℝ (ℝ × Rn n)),
    w 0 = (1, 0) ∧ (∀ i : Fin n, w i.succ = (0, b i)) ∧
    frameSign w o = frameSign b base := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let f : Fin (n+1) → ℝ × Rn n :=
    Fin.cons (α := fun _ => ℝ × Rn n) (1, 0) (fun i : Fin n => (0, b i))
  let S := Submodule.span ℝ (Set.range f)
  have h0 : ((1 : ℝ), (0 : Rn n)) ∈ S :=
    Submodule.subset_span ⟨0, Fin.cons_zero _ _⟩
  have hb : ⊤ ≤ S.comap (LinearMap.inr ℝ ℝ (Rn n)) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ((0 : ℝ), b i) ∈ S
    exact Submodule.subset_span ⟨i.succ, Fin.cons_succ _ _ i⟩
  have hs : ⊤ ≤ S := by
    rintro ⟨t, y⟩ _
    have hy : ((0 : ℝ), y) ∈ S := hb (show y ∈ (⊤ : Submodule ℝ (Rn n)) from Submodule.mem_top)
    simpa using S.add_mem (S.smul_mem t h0) hy
  have hc : Fintype.card (Fin (n+1)) = Module.finrank ℝ (ℝ × Rn n) := by
    rw [Fintype.card_fin, timeRank]
  let w := basisOfTopLeSpanOfCardEqFinrank f hs hc
  have hw : ⇑w = f := coe_basisOfTopLeSpanOfCardEqFinrank f hs hc
  have hw0 : w 0 = (1, 0) := by rw [hw]; exact Fin.cons_zero _ _
  have hws : ∀ i : Fin n, w i.succ = (0, b i) := by
    intro i
    rw [hw]
    exact Fin.cons_succ _ _ i
  by_cases h : b.orientation = base
  · exact ⟨w.orientation, b, w, hw0, hws, by simp [frameSign, h]⟩
  · exact ⟨-w.orientation, b, w, hw0, hws,
      by simp [frameSign, h, Module.Ray.ne_neg_self]⟩

theorem track_kernel_orientation :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (_hp : localized s p W.val) (_hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → ∀ x : ↥(track s P), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ A : Rn (d+1) →L[ℝ] (ℝ × Rn n), Function.Injective A →
      LinearMap.range A.toLinearMap = LinearMap.ker (familyD s P x.val.1 x.val.2).toLinearMap →
      ∃ (o : Orientation ℝ (ℝ × Rn n) (Fin (n+1))) (a : ℚ),
        timeFirst oB x.val.2 o ∧
        kernelSign (m := n+1) (familyD s P x.val.1 x.val.2) A o (fibreOrientation oE x.val.2) a := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d hd W p q hp hq c₀ c₁ _ _ P hP x _ A hA hker
  obtain ⟨o, b, w, h0, hs, hsign⟩ := timeFrame (n := n) (oB x.val.2)
  have hL := hP.2.2.2 x.val.1 x.property.1 x.val.2 x.property.2
  have hr : d + 1 + r = n + 1 := by omega
  obtain ⟨a, ha⟩ := trackSignAux (timeRank n) hr _ A o (fibreOrientation oE x.val.2) hL hA hker
  exact ⟨o, a, ⟨b, w, h0, hs, hsign⟩, ha⟩

end XT3PertGen
end
