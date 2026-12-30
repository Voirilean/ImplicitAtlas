import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackLocalEquation
import VirtualFundamentalClass.Impl.Orientation.ProductSubmersionSlice

open VFC
/-!
# Smooth chart transport on the interior of the cylinder zero set (P07BC)

McDuff–Wehrheim, Lemma 7.2.7, Lemma 7.2.11 and Proposition 8.1.13 (ii): at a zero `x` of the
collared family with parameter strictly between `0` and `1`, the local equation `F` of
`track_local_equation` (P07BA) is a submersion at `u₀`, so `product_submersion_slice` (P07BB)
gives a smooth parametrization `ψ` of its zero set with continuous left inverse `ρ`.  Composing
with the inverse of the base chart gives a partial homeomorphism of `ℝ^{d+1}` onto a neighbourhood
of `x` in the zero set `track s P`, smooth as a map into `ℝ × B`, whose chart derivative has
range the kernel of `familyD`.
-/

open Filter CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

/-- The chart `φ` obtained by lifting the submersion slice `ψ` of the local equation `F` through
the inverse of the base chart.  The zero set `T` enters only through the equivalence
`F u = 0 ↔ (u.1, c.symm u.2) ∈ T` near `u₀`. -/
theorem track_chart_of_slice {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (Rn n) B]
    [IsManifold 𝓘(ℝ, Rn n) ∞ B] {r d : ℕ} (hd : d + r = n)
    (T : Set (ℝ × B)) (x : ↥T) (F : ℝ × Rn n → Rn r)
    (hF0 : F (x.val.1, chartAt (Rn n) x.val.2 x.val.2) = 0)
    (hFev : ∀ᶠ u in 𝓝 (x.val.1, chartAt (Rn n) x.val.2 x.val.2), ContDiffAt ℝ ∞ F u ∧
      (F u = 0 ↔ (u.1, (chartAt (Rn n) x.val.2).symm u.2) ∈ T))
    (hsur : Function.Surjective (fderiv ℝ F (x.val.1, chartAt (Rn n) x.val.2 x.val.2))) :
    ∃ φ : PartialHomeomorph (Rn (d+1)) ↥T,
      0 ∈ φ.source ∧ φ 0 = x ∧
      ContMDiffOn 𝓘(ℝ, Rn (d+1)) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ∞
        (fun y => (φ y).val) φ.source ∧
      let A := fderiv ℝ (fun y => ((φ y).val.1, chartAt (Rn n) x.val.2 (φ y).val.2)) 0
      Function.Injective A ∧
        LinearMap.range A.toLinearMap =
          LinearMap.ker (fderiv ℝ F (x.val.1, chartAt (Rn n) x.val.2 x.val.2)).toLinearMap := by
  let c : PartialHomeomorph B (Rn n) := chartAt (Rn n) x.val.2
  let u₀ : ℝ × Rn n := (x.val.1, c x.val.2)
  have hx2 : x.val.2 ∈ c.source := mem_chart_source _ _
  have hu₀t : u₀.2 ∈ c.target := c.map_source hx2
  obtain ⟨ψ, ρ, hψ0, hρ0, hρc, hψy, hψρ, hinj, hrange⟩ :=
    product_submersion_slice hd F u₀ hF0 (hFev.mono fun u hu => hu.1) hsur
  -- an open neighbourhood `N` of `u₀` carrying all the needed pointwise facts
  have hN : ∀ᶠ u in 𝓝 u₀, ((F u = 0 ↔ (u.1, c.symm u.2) ∈ T) ∧ (F u = 0 → ψ (ρ u) = u)) ∧
      u.2 ∈ c.target := by
    filter_upwards [hFev, hψρ,
      (continuousAt_snd (p := u₀)).tendsto (c.open_target.mem_nhds hu₀t)] with u h1 h2 h3
    exact ⟨⟨h1.2, h2⟩, h3⟩
  obtain ⟨N, hNprop, hNopen, hu₀N⟩ := eventually_nhds_iff.mp hN
  have hψ0' : ContDiffAt ℝ ∞ ψ 0 := hψy.self_of_nhds.1
  have hV : ∀ᶠ y in 𝓝 (0 : Rn (d+1)),
      ψ y ∈ N ∧ ContDiffAt ℝ ∞ ψ y ∧ F (ψ y) = 0 ∧ ρ (ψ y) = y := by
    have hψN : ∀ᶠ y in 𝓝 (0 : Rn (d+1)), ψ y ∈ N :=
      hψ0'.continuousAt.eventually_mem (hNopen.mem_nhds (by rw [hψ0]; exact hu₀N))
    filter_upwards [hψN, hψy] with y h1 h2
    exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩
  obtain ⟨V, hVprop, hVopen, h0V⟩ := eventually_nhds_iff.mp hV
  have hψt : ∀ y ∈ V, (ψ y).2 ∈ c.target := fun y hy => (hNprop _ (hVprop y hy).1).2
  -- the lifted map `Φ`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Rn (d+1) → ℝ × B, ∀ y, Φ y = ((ψ y).1, c.symm (ψ y).2) :=
    ⟨fun y => ((ψ y).1, c.symm (ψ y).2), fun _ => rfl⟩
  have hΦg : ∀ y ∈ V, ((Φ y).1, c (Φ y).2) = ψ y := by
    intro y hy
    rw [hΦ]
    exact Prod.ext rfl (c.right_inv (hψt y hy))
  have hΦT : ∀ y ∈ V, Φ y ∈ T := by
    intro y hy
    obtain ⟨hyN, -, hFy, -⟩ := hVprop y hy
    rw [hΦ]
    exact ((hNprop _ hyN).1.1).mp hFy
  have hΦc : ContinuousOn Φ V := by
    intro y hy
    have hcy : ContinuousAt ψ y := (hVprop y hy).2.1.continuousAt
    have : ContinuousAt Φ y := by
      have h1 : ContinuousAt (fun y => ((ψ y).1, c.symm (ψ y).2)) y :=
        hcy.fst.prod ((c.continuousAt_symm (hψt y hy)).comp (f := fun y => (ψ y).2) hcy.snd)
      have h2 : Φ = fun y => ((ψ y).1, c.symm (ψ y).2) := funext hΦ
      rw [h2]; exact h1
    exact this.continuousWithinAt
  -- the open target
  have hD : IsOpen {z : ℝ × B | z.2 ∈ c.source} := c.open_source.preimage continuous_snd
  have hgc : ContinuousOn (fun z : ℝ × B => (z.1, c z.2)) {z : ℝ × B | z.2 ∈ c.source} :=
    continuous_fst.continuousOn.prod
      ((c.continuousOn).comp continuous_snd.continuousOn (fun z hz => hz))
  have hU : IsOpen (({z : ℝ × B | z.2 ∈ c.source} ∩ (fun z : ℝ × B => (z.1, c z.2)) ⁻¹' N) ∩
      ({z : ℝ × B | z.2 ∈ c.source} ∩ (fun z : ℝ × B => ρ (z.1, c z.2)) ⁻¹' V)) :=
    (hgc.isOpen_inter_preimage hD hNopen).inter
      ((hρc.comp_continuousOn hgc).isOpen_inter_preimage hD hVopen)
  -- the partial homeomorphism
  have key : ∃ φ : PartialHomeomorph (Rn (d+1)) ↥T,
      φ.source = V ∧ ∀ y ∈ V, (φ y).val = Φ y := by
    classical
    refine ⟨
      { toFun := fun y => if h : y ∈ V then ⟨Φ y, hΦT y h⟩ else x
        invFun := fun z => ρ (z.val.1, c z.val.2)
        source := V
        target := Subtype.val ⁻¹' (({z : ℝ × B | z.2 ∈ c.source} ∩
          (fun z : ℝ × B => (z.1, c z.2)) ⁻¹' N) ∩
          ({z : ℝ × B | z.2 ∈ c.source} ∩ (fun z : ℝ × B => ρ (z.1, c z.2)) ⁻¹' V))
        map_source' := ?_
        map_target' := ?_
        left_inv' := ?_
        right_inv' := ?_
        open_source := hVopen
        open_target := hU.preimage continuous_subtype_val
        continuousOn_toFun := ?_
        continuousOn_invFun := ?_ }, rfl, ?_⟩
    · intro y hy
      simp only [dif_pos hy]
      have hyN := (hVprop y hy).1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show (Φ y).2 ∈ c.source
        rw [hΦ]
        exact c.map_target (hψt y hy)
      · show ((Φ y).1, c (Φ y).2) ∈ N
        rw [hΦg y hy]; exact hyN
      · show (Φ y).2 ∈ c.source
        rw [hΦ]
        exact c.map_target (hψt y hy)
      · show ρ ((Φ y).1, c (Φ y).2) ∈ V
        rw [hΦg y hy, (hVprop y hy).2.2.2]; exact hy
    · intro z hz
      exact hz.2.2
    · intro y hy
      simp only [dif_pos hy]
      show ρ ((Φ y).1, c (Φ y).2) = y
      rw [hΦg y hy]
      exact (hVprop y hy).2.2.2
    · intro z hz
      obtain ⟨⟨hz2, hzN⟩, -, hzV⟩ := hz
      have hzN' := hNprop _ hzN
      have hz2' : c.symm (c z.val.2) = z.val.2 := c.left_inv hz2
      have hFz : F (z.val.1, c z.val.2) = 0 := by
        apply hzN'.1.1.mpr
        show (z.val.1, c.symm (c z.val.2)) ∈ T
        rw [hz2']
        exact z.property
      have hψz : ψ (ρ (z.val.1, c z.val.2)) = (z.val.1, c z.val.2) := hzN'.1.2 hFz
      show (if h : ρ (z.val.1, c z.val.2) ∈ V then
        (⟨Φ (ρ (z.val.1, c z.val.2)), hΦT _ h⟩ : ↥T) else x) = z
      have hzV' : ρ (z.val.1, c z.val.2) ∈ V := hzV
      rw [dif_pos hzV']
      apply Subtype.ext
      show Φ (ρ (z.val.1, c z.val.2)) = z.val
      rw [hΦ, hψz]
      exact Prod.ext rfl hz2'
    · rw [continuousOn_iff_continuous_restrict]
      have h1 : Set.restrict V (fun y => if h : y ∈ V then (⟨Φ y, hΦT y h⟩ : ↥T) else x) =
          fun y : ↥V => (⟨Φ y.val, hΦT y.val y.property⟩ : ↥T) := by
        funext y
        simp only [Set.restrict, dif_pos y.property]
      rw [h1]
      exact (hΦc.restrict).subtype_mk _
    · have h1 : ContinuousOn (fun z : ↥T => (z.val.1, c z.val.2))
          (Subtype.val ⁻¹' (({z : ℝ × B | z.2 ∈ c.source} ∩
            (fun z : ℝ × B => (z.1, c z.2)) ⁻¹' N) ∩
            ({z : ℝ × B | z.2 ∈ c.source} ∩ (fun z : ℝ × B => ρ (z.1, c z.2)) ⁻¹' V))) :=
        hgc.comp continuous_subtype_val.continuousOn (fun z hz => hz.1.1)
      exact hρc.comp_continuousOn h1
    · intro y hy
      show (if h : y ∈ V then (⟨Φ y, hΦT y h⟩ : ↥T) else x).val = Φ y
      rw [dif_pos hy]
  obtain ⟨φ, hsrc, hval⟩ := key
  have h0V' : (0 : Rn (d+1)) ∈ V := h0V
  have hψ0V := (hVprop 0 h0V').2.1
  refine ⟨φ, by rw [hsrc]; exact h0V', ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [hval 0 h0V', hΦ, hψ0]
    exact Prod.ext rfl (c.left_inv hx2)
  · intro y hy
    rw [hsrc] at hy
    have hψy' : ContDiffAt ℝ ∞ ψ y := (hVprop y hy).2.1
    have h1 : ContMDiffAt 𝓘(ℝ, Rn (d+1)) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ∞ Φ y := by
      have h2 : Φ = fun y => ((ψ y).1, c.symm (ψ y).2) := funext hΦ
      rw [h2]
      refine ContMDiffAt.prod_mk ?_ ?_
      · exact (contDiffAt_fst.comp y hψy').contMDiffAt
      · have h3 : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ c.symm (ψ y).2 :=
          contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hψt y hy))
        exact h3.comp y (contDiffAt_snd.comp y hψy').contMDiffAt
    have h4 : (fun y => (φ y).val) =ᶠ[𝓝 y] Φ := by
      filter_upwards [hVopen.mem_nhds hy] with y' hy'
      exact hval y' hy'
    exact (h1.congr_of_eventuallyEq h4).contMDiffWithinAt
  · intro A
    have heq : (fun y => ((φ y).val.1, c (φ y).val.2)) =ᶠ[𝓝 (0 : Rn (d+1))] ψ := by
      filter_upwards [hVopen.mem_nhds h0V'] with y hy
      rw [hval y hy]
      exact hΦg y hy
    have hA : A = fderiv ℝ ψ 0 := heq.fderiv_eq
    rw [hA]
    exact ⟨hinj, hrange⟩

theorem track_chart_transport :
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
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → ∀ x : ↥(track s P), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ φ : PartialHomeomorph (Rn (d+1)) ↥(track s P),
      0 ∈ φ.source ∧ φ 0 = x ∧
      ContMDiffOn 𝓘(ℝ, Rn (d+1)) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ∞
        (fun y => (φ y).val) φ.source ∧
      let A := fderiv ℝ (fun y => ((φ y).val.1, chartAt (Rn n) x.val.2 (φ y).val.2)) 0
      Function.Injective A ∧
        LinearMap.range A.toLinearMap = LinearMap.ker (familyD s P x.val.1 x.val.2).toLinearMap := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hpair s d hd W p q hp hq c₀ c₁ hf₀ hf₁ P hP x ht
  have hloc := track_local_equation oB oE hpair s d hd W p q hp hq c₀ c₁ hf₀ hf₁ P hP x ht
  obtain ⟨F, hF0, hFD, hFev⟩ := hloc
  have hsur : Function.Surjective (fderiv ℝ F (x.val.1, chartAt (Rn n) x.val.2 x.val.2)) := by
    rw [hFD]
    exact hP.2.2.2 x.val.1 (Set.Ioo_subset_Icc_self ht) x.val.2 x.property.2
  obtain ⟨φ, h1, h2, h3, h4⟩ := track_chart_of_slice hd (track s P) x F hF0 hFev hsur
  refine ⟨φ, h1, h2, h3, ?_⟩
  intro A
  refine ⟨h4.1, ?_⟩
  rw [← hFD]
  exact h4.2

end XT3PertGen
end
