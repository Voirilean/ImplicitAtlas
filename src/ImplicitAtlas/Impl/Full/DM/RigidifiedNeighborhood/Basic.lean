import ImplicitAtlas.Specs.Full.DM.RigidifiedNeighborhood

/-!
# Elementary consequences of the rigidified image neighborhoods (DM04)

Basic facts about the definitions of Def. 9.1.3, footnote 30 and footnote 34 recorded in
`ImplicitAtlas.Specs.Full.DM.RigidifiedNeighborhood`: monotonicity of `markedNeighborhood` and
its description as an image, symmetry and transitivity of `mutuallyCofinal`, the forward
direction of footnote 30 (a neighborhood base is a neighborhood system), the elementary facts
about a rigidified image family, the resulting neighborhood system of the Gromov topology
(footnote 30 applied to Def. 9.1.3), and the neighborhood system attached to a thickened moduli
space (footnote 34).
-/

noncomputable section
namespace ImplicitAtlas.Full.DM

open GW Metric

variable {R M Y : Type}

/-! ### `markedNeighborhood` -/

section
variable (forget : R → M) (image : R → Set Y)

/-- Enlarging the ball enlarges the neighborhood. -/
theorem markedNeighborhood_mono {B B' : Set (Set Y)} (h : B ⊆ B') :
    markedNeighborhood forget image B ⊆ markedNeighborhood forget image B' :=
  fun _ ⟨z, hz, hz'⟩ => ⟨z, h hz, hz'⟩

/-- The Def. 9.1.3 neighborhood is the image under `forget` of the representatives with graph in
the ball: the existential quantifier runs over *all* representatives. -/
theorem markedNeighborhood_eq_image (B : Set (Set Y)) :
    markedNeighborhood forget image B = forget '' {z | image z ∈ B} := by
  ext m
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

end

/-! ### `mutuallyCofinal` -/

theorem mutuallyCofinal_refl (N : Set (Set M)) : mutuallyCofinal N N :=
  ⟨fun U hU => ⟨U, hU, subset_rfl⟩, fun U hU => ⟨U, hU, subset_rfl⟩⟩

/-- Equivalence of neighborhood bases is symmetric. -/
theorem mutuallyCofinal_symm {N P : Set (Set M)} (h : mutuallyCofinal N P) :
    mutuallyCofinal P N :=
  ⟨h.2, h.1⟩

/-- Equivalence of neighborhood bases is transitive. -/
theorem mutuallyCofinal_trans {N P Q : Set (Set M)} (h : mutuallyCofinal N P)
    (h' : mutuallyCofinal P Q) : mutuallyCofinal N Q := by
  refine ⟨?_, ?_⟩
  · intro U hU
    obtain ⟨V, hV, hVU⟩ := h.1 U hU
    obtain ⟨W, hW, hWV⟩ := h'.1 V hV
    exact ⟨W, hW, hWV.trans hVU⟩
  · intro W hW
    obtain ⟨V, hV, hVW⟩ := h'.2 W hW
    obtain ⟨U, hU, hUV⟩ := h.2 V hV
    exact ⟨U, hU, hUV.trans hVW⟩

/-! ### Footnote 30: a neighborhood base is a neighborhood system -/

/-- Footnote 30, forward direction: a neighborhood base of `x` in the sense that every
neighborhood `s` of `x` contains a member of `N x` is nonempty, consists of neighborhoods of
`x`, and is filtered. -/
theorem NeighborhoodSystem.of_base {X : Type} [TopologicalSpace X] {N : X → Set (Set X)}
    (h : ∀ x : X, ∀ s : Set X, s ∈ nhds x ↔ ∃ U ∈ N x, U ⊆ s) : NeighborhoodSystem X N := by
  refine ⟨fun x => ?_, fun x U hU => ?_, fun x U hU V hV => ?_⟩
  · obtain ⟨U, hU, -⟩ := Iff.mp (h x Set.univ) Filter.univ_mem
    exact ⟨U, hU⟩
  · exact mem_of_mem_nhds (Iff.mpr (h x U) ⟨U, hU, subset_rfl⟩)
  · obtain ⟨W, hW, hWsub⟩ := Iff.mp (h x (U ∩ V))
      (Filter.inter_mem (Iff.mpr (h x U) ⟨U, hU, subset_rfl⟩)
        (Iff.mpr (h x V) ⟨V, hV, subset_rfl⟩))
    exact ⟨W, hW, hWsub⟩

/-! ### Rigidified image families -/

section
variable {M : Type} {m : M} (F : RigidifiedFamily M m)

/-- Every image neighborhood of `m` contains `m`: the graph of the centre lies in every Hausdorff
ball about it. -/
theorem RigidifiedFamily.mem_neighborhoods {N : Set M} (hN : N ∈ F.neighborhoods) : m ∈ N := by
  obtain ⟨B, ⟨ε, hε, rfl⟩, rfl⟩ := hN
  exact ⟨F.centre, mem_hausdorffBall_self F.centre_compact hε, F.centre_forget⟩

/-- The Hausdorff balls are nested, hence so are the image neighborhoods. -/
theorem RigidifiedFamily.nested {N N' : Set M} (hN : N ∈ F.neighborhoods)
    (hN' : N' ∈ F.neighborhoods) : ∃ W ∈ F.neighborhoods, W ⊆ N ∩ N' := by
  obtain ⟨B, hB, rfl⟩ := hN
  obtain ⟨B', hB', rfl⟩ := hN'
  obtain ⟨B'', hB'', hsub⟩ := hausdorffBalls_nested hB hB'
  exact ⟨_, ⟨B'', hB'', rfl⟩,
    Set.subset_inter (markedNeighborhood_mono _ _ (hsub.trans Set.inter_subset_left))
      (markedNeighborhood_mono _ _ (hsub.trans Set.inter_subset_right))⟩

end

/-- A rigidified curve is stable (Def. 9.1.1): its automorphism group is trivial, hence finite. -/
theorem Rigidification.stable {g n : ℕ} {Γ : MarkedCurve g n} (ρ : Rigidification Γ) :
    IsStable (markedRelation g (n + ρ.ℓ)) (addMarks Γ ρ.ℓ ρ.y ρ.hy) :=
  @Finite.of_subsingleton _ ρ.rigid

/-! ### Footnote 30 applied to Def. 9.1.3 -/

/-- Once every point has a rigidification and the families of two rigidifications of the same
point are mutually cofinal, the union of the image neighborhood families is a neighborhood system
(nonempty, containing the point, filtered); by footnote 30 it defines a unique topology. -/
theorem NeighborhoodSystem.gromov {M : Type} {rig : ∀ m : M, Set (RigidifiedFamily M m)}
    (hrig : ∀ m : M, (rig m).Nonempty)
    (hcofinal : ∀ m : M, ∀ F ∈ rig m, ∀ G ∈ rig m,
      mutuallyCofinal F.neighborhoods G.neighborhoods) :
    NeighborhoodSystem M (fun m => ⋃ F ∈ rig m, F.neighborhoods) := by
  refine ⟨fun m => ?_, fun m U hU => ?_, fun m U hU V hV => ?_⟩
  · obtain ⟨F, hF⟩ := hrig m
    obtain ⟨B, hB⟩ := hausdorffBalls_nonempty (F.image F.centre)
    refine ⟨markedNeighborhood F.forget F.image B, ?_⟩
    rw [Set.mem_iUnion₂]
    exact ⟨F, hF, B, hB, rfl⟩
  · rw [Set.mem_iUnion₂] at hU
    obtain ⟨F, hF, B, hB, rfl⟩ := hU
    exact F.mem_neighborhoods ⟨B, hB, rfl⟩
  · rw [Set.mem_iUnion₂] at hU hV
    obtain ⟨F, hF, B, hB, rfl⟩ := hU
    obtain ⟨G, hG, B', hB', rfl⟩ := hV
    obtain ⟨N'', hN'', hsub⟩ := (hcofinal m F hF G hG).2 _ ⟨B', hB', rfl⟩
    obtain ⟨B'', hB'', rfl⟩ := hN''
    obtain ⟨C, hC, hCsub⟩ := hausdorffBalls_nested hB hB''
    refine ⟨markedNeighborhood F.forget F.image C, ?_, ?_⟩
    · rw [Set.mem_iUnion₂]
      exact ⟨F, hF, C, hC, rfl⟩
    · exact Set.subset_inter
        (markedNeighborhood_mono _ _ (hCsub.trans Set.inter_subset_left))
        ((markedNeighborhood_mono _ _ (hCsub.trans Set.inter_subset_right)).trans hsub)

/-! ### Footnote 34 -/

/-- The thickened neighborhoods of footnote 34 form a neighborhood system as soon as the images
are compact. -/
theorem thickenedNeighborhood_system {E : Type} [TopologicalSpace E] [MetricSpace Y]
    (image : M → Set Y) (coord : M → E) (hcompact : ∀ m : M, IsCompact (image m)) :
    NeighborhoodSystem M (thickenedNeighborhood image coord) := by
  refine ⟨fun m => ?_, fun m U hU => ?_, fun m U hU V hV => ?_⟩
  · obtain ⟨B, hB⟩ := hausdorffBalls_nonempty (image m)
    exact ⟨image ⁻¹' B ∩ coord ⁻¹' Set.univ, B, hB, Set.univ, Filter.univ_mem, rfl⟩
  · obtain ⟨B, ⟨ε, hε, rfl⟩, V, hV, rfl⟩ := hU
    exact ⟨mem_hausdorffBall_self (hcompact m) hε, mem_of_mem_nhds (x := coord m) hV⟩
  · obtain ⟨B, hB, V₁, hV₁, rfl⟩ := hU
    obtain ⟨B', hB', V₂, hV₂, rfl⟩ := hV
    obtain ⟨B'', hB'', hBsub⟩ := hausdorffBalls_nested hB hB'
    refine ⟨image ⁻¹' B'' ∩ coord ⁻¹' (V₁ ∩ V₂), ⟨B'', hB'', V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, rfl⟩, ?_⟩
    intro m' h
    obtain ⟨hm', hm'₂⟩ := h
    obtain ⟨hm'₂₁, hm'₂₂⟩ := hm'₂
    obtain ⟨h1, h2⟩ := hBsub hm'
    exact ⟨⟨h1, hm'₂₁⟩, ⟨h2, hm'₂₂⟩⟩

end ImplicitAtlas.Full.DM
end
