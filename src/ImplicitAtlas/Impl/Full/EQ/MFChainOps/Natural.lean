import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Cross

/-!
# Subspaces and naturality of the index-wise product

The product `c ×_a τ` of a chain carried by `T ⊆ X` with a chain of `U ⊆ E` is carried by
`T × U` (this is the relative statement needed for `(E, E \ 0)` and for the boundary chains), and
the product commutes with the pushforward along a morphism of MF-sets and maps of `X` and `E`.
Nothing here needs any hypothesis on orientations.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical
open ImplicitAtlas.Full.HA.SmallChains (Pt)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (supportedOn single_mem_supportedOn
  supportedOn_induction shuffleChain_supportedOn)

section Subspace

variable {I : Type} {Y : MFSet I} {A X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  [LinearOrder A]

theorem range_plugGen_subset (a : A) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p)
    (ρ : C(Pt N, Pt p × E)) {T : Set X} {U : Set E} (hg : Set.range g.f ⊆ T)
    (hρ : ∀ u, (ρ u).2 ∈ U) : Set.range (plugGen a g hp ρ).f ⊆ T ×ˢ U := by
  rintro _ ⟨z, rfl⟩
  exact ⟨hg ⟨_, rfl⟩, hρ _⟩

theorem plug_mem_subspace (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p)
    {T : Set X} {U : Set E} (hg : Set.range g.f ⊆ T) {c : HA.singularChain ℤ (Pt p × E) N}
    (hc : c ∈ supportedOn ℤ (Set.univ ×ˢ U) N) (x : AugmentedOr Y A X g) :
    plug a n g hp c x ∈ augmentedSubspaceChains Y A (T ×ˢ U) n := by
  refine supportedOn_induction ℤ
    (P := fun c => plug a n g hp c x ∈ augmentedSubspaceChains Y A (T ×ˢ U) n) ?_ ?_ ?_ ?_ hc
  · intro σ hσ
    show plug a n g hp (HA.SmallChains.single ℤ σ 1) x ∈ _
    rw [plug_single]
    exact augGen_mem_subspace _ _ (range_plugGen_subset a g hp σ hg fun u => (hσ u).2)
  · show plug a n g hp 0 x ∈ _
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro c d h1 h2
    show plug a n g hp (c + d) x ∈ _
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h1 h2
  · intro r c h
    show plug a n g hp (r • c) x ∈ _
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r h

theorem ezChain_supportedOn (p m : ℕ) {U : Set E} {τ : HA.singularChain ℤ E m}
    (hτ : τ ∈ supportedOn ℤ U m) : ezChain p m τ ∈ supportedOn ℤ (Set.univ ×ˢ U) (p + m) :=
  shuffleChain_supportedOn ℤ p m
    (single_mem_supportedOn ℤ (ContinuousMap.id (Pt p)) (fun _ => Set.mem_univ _) 1) hτ

/-- **Relative chains.**  The product of a chain carried by `T` with a chain of `U` is carried by
`T × U`. -/
theorem augmentedCross_mem_subspace (a : A) (n M : ℕ) {m : ℕ} {T : Set X} {U : Set E}
    {τ : HA.singularChain ℤ E m} (hτ : τ ∈ supportedOn ℤ U m) {c : augmentedChain Y A X n}
    (hc : c ∈ augmentedSubspaceChains Y A T n) :
    augmentedCross a n M τ c ∈ augmentedSubspaceChains Y A (T ×ˢ U) M := by
  refine subspaceChains_le_comap (augmentedCross a n M τ)
    (augmentedSubspaceChains Y A (T ×ˢ U) M) (fun g x hd hg => ?_) hc
  rw [augmentedCross_augGen a _ _ _ g hd]
  unfold crossGen
  rw [LinearMap.smul_apply, LinearMap.comp_apply]
  exact Submodule.smul_mem _ _ (plug_mem_subspace a M g rfl hg (ezChain_supportedOn _ _ hτ) x)

end Subspace

section Natural

variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A X X' E E' : Type} [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace E] [TopologicalSpace E'] [LinearOrder A]

theorem augmentedPush_plug (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ₁ : C(X, X'))
    (ε : C(E, E')) (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p)
    (c : HA.singularChain ℤ (Pt p × E) N) (x : AugmentedOr Y A X g) :
    augmentedPush Y Y' A (X × E) (X' × E') φ (τ₁.prodMap ε) n (plug a n g hp c x) =
      plug a n (pushG φ hφ τ₁ g) hp
        (HA.SmallChains.push ℤ N ((ContinuousMap.id (Pt p)).prodMap ε) c) (pushOr φ hφ g.i x) := by
  have key : (augmentedPush Y Y' A (X × E) (X' × E') φ (τ₁.prodMap ε) n).comp
        ((plug a n g hp).flip x) =
      ((plug a n (pushG φ hφ τ₁ g) hp).flip (pushOr φ hφ g.i x)).comp
        (HA.SmallChains.push ℤ N ((ContinuousMap.id (Pt p)).prodMap ε)) := by
    refine chain_hom_ext _ _ fun σ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      HA.SmallChains.push_single, plug_single, plug_single,
      augmentedPush_augGen φ hφ (τ₁.prodMap ε) n]
    rfl
  exact LinearMap.congr_fun key c

/-- **Naturality** of the product in the MF-set, in `X` and in `E`. -/
theorem augmentedPush_cross (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ₁ : C(X, X'))
    (ε : C(E, E')) (a : A) (n M : ℕ) {m : ℕ} (τ : HA.singularChain ℤ E m)
    (c : augmentedChain Y A X n) :
    augmentedPush Y Y' A (X × E) (X' × E') φ (τ₁.prodMap ε) M (augmentedCross a n M τ c) =
      augmentedCross a n M (HA.SmallChains.push ℤ m ε τ)
        (augmentedPush Y Y' A X X' φ τ₁ n c) := by
  have key : (augmentedPush Y Y' A (X × E) (X' × E') φ (τ₁.prodMap ε) M).comp
        (augmentedCross a n M τ) =
      (augmentedCross a n M (HA.SmallChains.push ℤ m ε τ)).comp
        (augmentedPush Y Y' A X X' φ τ₁ n) := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    have hg' : AugmentedGen.degree Y' A (pushG φ hφ τ₁ g) = n := by
      rw [degree_pushG]
      exact hg
    rw [LinearMap.comp_apply, LinearMap.comp_apply, augmentedCross_augGen a _ _ _ g hg,
      augmentedPush_augGen φ hφ τ₁, augmentedCross_augGen a _ _ _ (pushG φ hφ τ₁ g) hg']
    unfold crossGen
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    rw [augmentedPush_plug φ hφ τ₁ ε, push_prod_ezChain]
    rfl
  exact LinearMap.congr_fun key c

end Natural

end ImplicitAtlas.Full.EQ.MFChainOps

end
