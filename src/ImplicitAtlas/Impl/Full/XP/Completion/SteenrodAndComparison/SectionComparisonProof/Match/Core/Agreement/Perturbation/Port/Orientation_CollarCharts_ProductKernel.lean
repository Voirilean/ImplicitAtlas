import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open VFC
/-!
# Collar product coordinates: the kernel sign of the product chart

McDuff–Wehrheim, *Fredholm rl-structures* (arXiv:1508.01560), Proposition 8.1.13 (ii),
formula (8.1.19) and footnote 43 (pp. 137–138): the collar chart of the zero set of a
section `s + σ` is the product of the time interval with the chart of the zero set,
and the induced frame on the product chart is the endpoint kernel frame with the
time vector `(1, 0)` put first and zero time components placed on the lifts of the
fibre basis. We show that this frame carries the *same* sign `a` as the endpoint
kernel frame, i.e. the kernel sign is preserved when the time direction is prepended.

The proof is an abstract linear-algebra lemma `kernelSign_timeFirst` (one time
coordinate in front of a kernel-first frame), applied to the product coordinates
`L = vertical ∘ snd`, `A u = (u 0, Dφ (u ∘ succ))`.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

section TimeFirst

variable {d r : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **Prepending the time direction keeps the kernel sign.** Let `L : T → Rn r`,
`A : Rn d → T` be a kernel-first frame of `(L, base, e)` with sign `a`, and let
`L' = L ∘ snd`, `A' u = (u 0, A (u ∘ succ))` be the same data with one time
coordinate in front. Then there is an orientation `o` of `ℝ × T` whose
`timeFirst`-frame (time vector first, lifts with zero time component) is a
kernel-first frame of `(L', A', o, e)` with the *same* sign `a`. -/
private theorem kernelSign_timeFirst {n : ℕ} (L : T →L[ℝ] Rn r) (A : Rn d →L[ℝ] T)
    (base : Orientation ℝ T (Fin n)) (e : Orientation ℝ (Rn r) (Fin r)) (a : ℚ)
    (L' : ℝ × T →L[ℝ] Rn r) (A' : Rn (d + 1) →L[ℝ] (ℝ × T))
    (hL : ∀ v, L' v = L v.2) (hA : ∀ u, A' u = (u 0, A (fun i : Fin d => u i.succ)))
    (h : kernelSign L A base e a) :
    ∃ (o : Orientation ℝ (ℝ × T) (Fin (n + 1))),
      (∃ (b : Basis (Fin n) ℝ T) (w : Basis (Fin (n + 1)) ℝ (ℝ × T)),
        w 0 = (1, 0) ∧ (∀ i : Fin n, w i.succ = (0, b i)) ∧ frameSign w o = frameSign b base) ∧
      kernelSign (m := n + 1) L' A' o e a := by
  classical
  obtain ⟨hAi, hrng, h, b, v, w, hv, hw, ha⟩ := h
  subst h
  simp only [Fin.cast_refl] at hw
  set u : Fin d → T := fun j => A (EuclideanSpace.single j 1) with hu
  set u' : Fin (d + 1) → ℝ × T := fun j => A' (EuclideanSpace.single j 1) with hu'
  set v' : Fin r → ℝ × T := fun j => (0, v j) with hv'
  have hw' : ∀ i : Fin (d + r), w i = Fin.append u v i := fun i => by
    simpa only [hu] using hw i
  -- the lifted frames
  have hu'0 : u' 0 = (1, 0) := by
    have hz : (fun i : Fin d => (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) i.succ) = 0 := by
      funext i
      show (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) i.succ = (0 : ℝ)
      rw [EuclideanSpace.single_apply, if_neg (Fin.succ_ne_zero i)]
    simp only [hu', hA, hz, map_zero]
    simp [EuclideanSpace.single_apply]
  have hu'S : ∀ j : Fin d, u' (Fin.succ j) = (0, u j) := by
    intro j
    have hlam : (fun i : Fin d => (EuclideanSpace.single (Fin.succ j : Fin (d + 1)) (1 : ℝ)) i.succ)
        = (EuclideanSpace.single j (1 : ℝ) : Rn d) := by
      funext i
      simp [EuclideanSpace.single_apply]
    have h0 : (EuclideanSpace.single (Fin.succ j : Fin (d + 1)) (1 : ℝ)) 0 = (0 : ℝ) := by
      rw [EuclideanSpace.single_apply, if_neg (fun hh => Fin.succ_ne_zero j hh.symm)]
    simp only [hu', hu, hA, hlam, h0]
  have hv'l : ∀ j, v' j = (0, v j) := fun j => by simp only [hv']
  have hv'L : ∀ j, L' (v' j) = b j := fun j => by simp only [hv', hL, hv]
  -- `A'` is injective and has range `ker L'`
  have hinj : Function.Injective A' := by
    intro p q hpq
    simp only [hA] at hpq
    have h0 : p 0 = q 0 := congrArg Prod.fst hpq
    have h1 : (fun i : Fin d => p i.succ) = (fun i : Fin d => q i.succ) :=
      hAi (congrArg Prod.snd hpq)
    funext j
    refine Fin.cases ?_ ?_ j
    · exact h0
    · intro i
      exact congrFun h1 i
  have hAL : ∀ y : Rn d, L (A y) = 0 := by
    intro y
    have h1 : A y ∈ LinearMap.range A.toLinearMap := LinearMap.mem_range.mpr ⟨y, rfl⟩
    rw [hrng] at h1
    exact LinearMap.mem_ker.mp h1
  have hkerA : ∀ z : T, L z = 0 → ∃ (y : Rn d), A y = z := by
    intro z hz
    have h1 : z ∈ LinearMap.ker L.toLinearMap := LinearMap.mem_ker.mpr hz
    rw [← hrng] at h1
    exact LinearMap.mem_range.mp h1
  have hrange' : LinearMap.range A'.toLinearMap = LinearMap.ker L'.toLinearMap := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨p, rfl⟩
      show L' (A' p) = 0
      rw [hA, hL]
      exact hAL _
    · intro hv
      obtain ⟨y, hy⟩ := hkerA v.2 (by
        show L v.2 = 0
        rw [← hL]
        exact hv)
      refine ⟨Fin.cons v.1 (fun i : Fin d => y i), ?_⟩
      show A' (Fin.cons v.1 (fun i : Fin d => y i)) = v
      rw [hA]
      simp only [Fin.cons_zero, Fin.cons_succ, hy]
      try rfl
  -- the time-first frame spans
  haveI : Module.Free ℝ T := Module.Free.of_basis w
  haveI : Module.Finite ℝ T := Module.Finite.of_basis w
  set g : Fin (d + r + 1) → ℝ × T :=
    Fin.cons (α := fun _ => ℝ × T) (1, 0) (fun i : Fin (d + r) => (0, w i)) with hg
  have hg0 : g 0 = (1, 0) := by rw [hg]; exact Fin.cons_zero _ _
  have hgS : ∀ i : Fin (d + r), g (Fin.succ i) = (0, w i) := fun i => by
    rw [hg]; exact Fin.cons_succ _ _ i
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range g) := by
    rintro ⟨t, y⟩ -
    have h0 : ((1 : ℝ), (0 : T)) ∈ Submodule.span ℝ (Set.range g) :=
      Submodule.subset_span ⟨0, hg0.symm⟩
    have hy : ((0 : ℝ), y) ∈ Submodule.span ℝ (Set.range g) := by
      have hle : (⊤ : Submodule ℝ T) ≤
          (Submodule.span ℝ (Set.range g)).comap (LinearMap.inr ℝ ℝ T) := by
        rw [← w.span_eq]
        apply Submodule.span_le.2
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨Fin.succ i, (hgS i).symm⟩
      exact hle (show y ∈ (⊤ : Submodule ℝ T) from Submodule.mem_top)
    have hty : (t, y) = t • ((1 : ℝ), (0 : T)) + ((0 : ℝ), y) := by
      simp
    rw [hty]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) hy
  have hcard : Fintype.card (Fin (d + r + 1)) = Module.finrank ℝ (ℝ × T) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_eq_card_basis w]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨w', hw'g⟩ : ∃ (w' : Basis (Fin (d + r + 1)) ℝ (ℝ × T)), ⇑w' = g :=
    ⟨basisOfTopLeSpanOfCardEqFinrank g hspan hcard,
      coe_basisOfTopLeSpanOfCardEqFinrank g hspan hcard⟩
  have hw'0 : w' 0 = (1, 0) := by rw [hw'g]; exact hg0
  have hw'S : ∀ i : Fin (d + r), w' (Fin.succ i) = (0, w i) := fun i => by
    rw [hw'g]; exact hgS i
  -- and it is kernel-first for the product coordinates
  have hw'A : ∀ j : Fin (d + 1 + r),
      w' (Fin.cast (Nat.add_right_comm d 1 r) j) = Fin.append u' v' j := by
    intro j
    rw [hw'g]
    refine Fin.addCases ?_ ?_ j
    · intro i
      refine Fin.cases ?_ ?_ i
      · have he : Fin.cast (Nat.add_right_comm d 1 r) (Fin.castAdd r (0 : Fin (d + 1)))
            = (0 : Fin (d + r + 1)) := by
          apply Fin.ext
          simp
        rw [he, hg0, Fin.append_left]
        exact hu'0.symm
      · intro i₀
        have he : Fin.cast (Nat.add_right_comm d 1 r) (Fin.castAdd r (Fin.succ i₀))
            = Fin.succ (Fin.castAdd r i₀) := by
          apply Fin.ext
          simp
        rw [he, hgS, Fin.append_left, hu'S, hw' (Fin.castAdd r i₀), Fin.append_left]
    · intro i
      have he : Fin.cast (Nat.add_right_comm d 1 r) (Fin.natAdd (d + 1) i)
          = Fin.succ (Fin.natAdd d i) := by
        apply Fin.ext
        simp
        omega
      rw [he, hgS, Fin.append_right, hv'l, hw' (Fin.natAdd d i), Fin.append_right]
  -- choose the orientation so that the sign is the endpoint sign `a`
  by_cases hcase : w.orientation = base
  · refine ⟨w'.orientation, ⟨⟨w, w', hw'0, hw'S, ?_⟩, hinj, hrange',
      Nat.add_right_comm d 1 r, b, v', w', hv'L, hw'A, ?_⟩⟩
    · simp [frameSign, hcase]
    · rw [ha]
      simp [frameSign, hcase]
  · refine ⟨-w'.orientation, ⟨⟨w, w', hw'0, hw'S, ?_⟩, hinj, hrange',
      Nat.add_right_comm d 1 r, b, v', w', hv'L, hw'A, ?_⟩⟩
    · simp [frameSign, hcase, Module.Ray.ne_neg_self]
    · rw [ha]
      simp [frameSign, hcase, Module.Ray.ne_neg_self]

end TimeFirst

/-- **MW Prop. 8.1.13 (ii), (8.1.19), footnote 43 (pp. 137–138).** Given a zero chart
of `s + σ` with kernel sign `a`, the product collar chart (time coordinate in front,
`L = vertical ∘ snd`, `A u = (u 0, Dφ (u ∘ succ))`) carries a `timeFirst` orientation
with the same kernel sign `a`. -/
theorem collar_product_kernel_sign :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
    ∀ σ : Sec n r E,
    ∀ (x : ↥(zeros (s + σ))) (φ : PartialHomeomorph (Rn d) ↥(zeros (s + σ))) (a : ℚ),
      zeroChart oB oE (s + σ) x φ a →
    ∀ (L : ℝ × Rn n →L[ℝ] Rn r) (A : Rn (d+1) →L[ℝ] (ℝ × Rn n)),
      (∀ v, L v = vertical (s + σ) x.val v.2) →
      (∀ u, A u = (u 0, (fderiv ℝ (fun z => chartAt (Rn n) x.val (φ z).val) 0)
          (fun i : Fin d => u i.succ))) →
      ∃ o : Orientation ℝ (ℝ × Rn n) (Fin (n+1)), timeFirst oB x.val o ∧
        kernelSign (m := n+1) L A o (fibreOrientation oE x.val) a := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d _ σ x φ a hz L A hL hA
  unfold zeroChart at hz
  obtain ⟨-, -, -, hks⟩ := hz
  exact kernelSign_timeFirst (vertical (s + σ) x.val)
    (fderiv ℝ (fun z => chartAt (Rn n) x.val (φ z).val) 0) (oB x.val)
    (fibreOrientation oE x.val) a L A hL hA hks

end XT3PertGen
end
