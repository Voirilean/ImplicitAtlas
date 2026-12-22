import ImplicitAtlas.Specs.Full.HF.StableTrajectories

/-!
# Isomorphism of Floer trajectories is an equivalence relation (card HF03)

Proofs for `TrajectoryIsoEquivalence` of `ImplicitAtlas.Specs.Full.HF.StableTrajectories`: the
isomorphisms `(ι₁, ι₂)` of Definition 10.2.2 are closed under inverse and composition.  Hence
`FloerModuli` is the set of isomorphism classes.
-/

noncomputable section
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : AN.SymplecticStructure I M}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0}
  {γp : σ.Orbit (Fin.last n)} {k : ℕ} {a b c : FloerTrajectory σ γm γp k}

namespace FloerTrajectory.Iso

/-- An isomorphism carries the domain of the `i`-th cylinder coordinate onto that of the target. -/
theorem mem_domain (e : FloerTrajectory.Iso a b) (i : Fin k) (c : a.tree.Branch) (x : AN.RiemannSphere)
    (hx : x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c) :
    e.mob c x ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i (e.branch c) := by
  unfold AN.cylinderDomain at hx ⊢
  by_cases hc : c = a.tree.main i
  · have hc' : e.branch c = b.tree.main i := by rw [hc]; exact e.main_eq i
    rw [if_pos hc] at hx
    rw [if_pos hc']
    subst hc
    intro hmem
    apply hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h
    · left
      apply (e.mob (a.tree.main i)).injective
      rw [h, e.negEnd_eq]
    · right
      apply (e.mob (a.tree.main i)).injective
      rw [h, e.posEnd_eq]
  · have hc' : e.branch c ≠ b.tree.main i := fun h => hc (by
      apply e.branch.injective
      rw [h, e.main_eq])
    rw [if_neg hc] at hx
    rw [if_neg hc']
    trivial

/-- The inverse direction of `mem_domain`. -/
theorem mem_domain_symm (e : FloerTrajectory.Iso a b) (i : Fin k) (c : b.tree.Branch)
    (x : AN.RiemannSphere)
    (hx : x ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i c) :
    (e.mob (e.branch.symm c)).symm x ∈
      AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (e.branch.symm c) := by
  unfold AN.cylinderDomain at hx ⊢
  by_cases hc : c = b.tree.main i
  · have hc0 : e.branch.symm c = a.tree.main i := by
      apply e.branch.injective
      rw [Equiv.apply_symm_apply, e.main_eq]
      exact hc
    rw [if_pos hc] at hx
    rw [if_pos hc0, hc0]
    intro hmem
    apply hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h
    · left
      rw [← e.negEnd_eq i, ← h]
      simp
    · right
      rw [← e.posEnd_eq i, ← h]
      simp
  · have hc0 : e.branch.symm c ≠ a.tree.main i := fun h => hc (by
      have := congrArg e.branch h
      rw [Equiv.apply_symm_apply, e.main_eq] at this
      exact this)
    rw [if_neg hc] at hx
    rw [if_neg hc0]
    trivial

/-- The pieces are preserved by the inverse branch bijection. -/
theorem piece_symm (e : FloerTrajectory.Iso a b) (c : b.tree.Branch) :
    a.tree.pieceOf (e.branch.symm c) = b.tree.pieceOf c := by
  have := e.piece_eq (e.branch.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- The inverse of an isomorphism of Floer trajectories. -/
def symm (e : FloerTrajectory.Iso a b) : FloerTrajectory.Iso b a where
  branch := e.branch.symm
  mob := fun c => (e.mob (e.branch.symm c)).symm
  shift := fun i => -e.shift i
  piece_eq := fun c => e.piece_symm c
  main_eq := fun i => (Equiv.symm_apply_eq _).mpr (e.main_eq i).symm
  mob_holomorphic := fun c => e.mob_symm_holomorphic _
  mob_symm_holomorphic := fun c => by
    simpa [Equiv.symm_symm] using e.mob_holomorphic (e.branch.symm c)
  negEnd_eq := fun i => by
    have hm : e.branch.symm (b.tree.main i) = a.tree.main i :=
      (Equiv.symm_apply_eq _).mpr (e.main_eq i).symm
    show (e.mob (e.branch.symm (b.tree.main i))).symm (b.tree.negEnd i) = a.tree.negEnd i
    rw [hm]
    exact (Equiv.symm_apply_eq _).mpr (e.negEnd_eq i).symm
  posEnd_eq := fun i => by
    have hm : e.branch.symm (b.tree.main i) = a.tree.main i :=
      (Equiv.symm_apply_eq _).mpr (e.main_eq i).symm
    show (e.mob (e.branch.symm (b.tree.main i))).symm (b.tree.posEnd i) = a.tree.posEnd i
    rw [hm]
    exact (Equiv.symm_apply_eq _).mpr (e.posEnd_eq i).symm
  glue := fun x y h => by
    have rt : ∀ z : b.tree.Preimage,
        preimageMap e.branch e.mob (preimageMap e.branch.symm
          (fun c => (e.mob (e.branch.symm c)).symm) z) = z := fun z => by
      simp [preimageMap]
    exact e.glue_symm _ _ (by rw [rt x, rt y]; exact h)
  glue_symm := fun x y h => by
    have rt : ∀ z : b.tree.Preimage,
        preimageMap e.branch e.mob (preimageMap e.branch.symm
          (fun c => (e.mob (e.branch.symm c)).symm) z) = z := fun z => by
      simp [preimageMap]
    have := e.glue _ _ h
    rwa [rt x, rt y] at this
  cylinder_eq := fun i c hp x hx => by
    have hp0 : a.tree.pieceOf (e.branch.symm c) = i := (e.piece_symm c).trans hp
    have h := e.cylinder_eq i (e.branch.symm c) hp0 _ (e.mem_domain_symm i c x hx)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    rw [h]
    refine Prod.ext rfl ?_
    show _ = _
    simp
  line_rel := fun i s => by
    have h : a.line.line i (s + -e.shift i) = b.line.line i (s + -e.shift i + e.shift i) :=
      e.line_rel i _
    rw [neg_add_cancel_right] at h
    exact h.symm
  vertex_rel := fun j => (e.vertex_rel j).symm
  map_eq := fun i c hp x hx => by
    have hp0 : a.tree.pieceOf (e.branch.symm c) = i := (e.piece_symm c).trans hp
    have h := e.map_eq i (e.branch.symm c) hp0 _ (e.mem_domain_symm i c x hx)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  orbit_rel := fun j => HEq.symm (e.orbit_rel j)

/-- The composite of two isomorphisms of Floer trajectories. -/
def trans (e₁ : FloerTrajectory.Iso a b) (e₂ : FloerTrajectory.Iso b c) :
    FloerTrajectory.Iso a c where
  branch := e₁.branch.trans e₂.branch
  mob := fun x => (e₁.mob x).trans (e₂.mob (e₁.branch x))
  shift := fun i => e₁.shift i + e₂.shift i
  piece_eq := fun x => (e₂.piece_eq _).trans (e₁.piece_eq x)
  main_eq := fun i => by
    show e₂.branch (e₁.branch (a.tree.main i)) = c.tree.main i
    rw [e₁.main_eq, e₂.main_eq]
  mob_holomorphic := fun x => (e₂.mob_holomorphic _).comp (e₁.mob_holomorphic x)
  mob_symm_holomorphic := fun x => (e₁.mob_symm_holomorphic x).comp (e₂.mob_symm_holomorphic _)
  negEnd_eq := fun i => by
    show e₂.mob (e₁.branch (a.tree.main i)) (e₁.mob (a.tree.main i) (a.tree.negEnd i)) =
      c.tree.negEnd i
    rw [e₁.negEnd_eq, e₁.main_eq]
    exact e₂.negEnd_eq i
  posEnd_eq := fun i => by
    show e₂.mob (e₁.branch (a.tree.main i)) (e₁.mob (a.tree.main i) (a.tree.posEnd i)) =
      c.tree.posEnd i
    rw [e₁.posEnd_eq, e₁.main_eq]
    exact e₂.posEnd_eq i
  glue := fun x y h => e₂.glue _ _ (e₁.glue _ _ h)
  glue_symm := fun x y h => e₁.glue_symm _ _ (e₂.glue_symm _ _ h)
  cylinder_eq := fun i x hp z hz => by
    have hp' : b.tree.pieceOf (e₁.branch x) = i := (e₁.piece_eq x).trans hp
    have h₁ := e₁.cylinder_eq i x hp z hz
    have h₂ := e₂.cylinder_eq i (e₁.branch x) hp' _ (e₁.mem_domain i x z hz)
    rw [h₁] at h₂
    refine h₂.trans (Prod.ext rfl ?_)
    show _ = _
    simp [add_assoc]
  line_rel := fun i s => by
    have h₁ := e₁.line_rel i s
    have h₂ := e₂.line_rel i (s + e₁.shift i)
    rw [add_assoc] at h₂
    exact h₁.trans h₂
  vertex_rel := fun j => (e₁.vertex_rel j).trans (e₂.vertex_rel j)
  map_eq := fun i x hp z hz => by
    have hp' : b.tree.pieceOf (e₁.branch x) = i := (e₁.piece_eq x).trans hp
    exact (e₂.map_eq i (e₁.branch x) hp' _ (e₁.mem_domain i x z hz)).trans
      (e₁.map_eq i x hp z hz)
  orbit_rel := fun j => HEq.trans (e₁.orbit_rel j) (e₂.orbit_rel j)

/-- An isomorphism maps the punctured graph of `a` into that of `b`. -/
theorem graphPoints_subset (e : FloerTrajectory.Iso a b) : a.graphPoints ⊆ b.graphPoints := by
  rintro y ⟨i, c, hc, x, hx, rfl⟩
  refine ⟨i, e.branch c, (e.piece_eq c).trans hc, e.mob c x, e.mem_domain i c x hx, ?_⟩
  rw [e.map_eq i c hc x hx, e.cylinder_eq i c hc x hx]
  have hl : a.line.line i (a.tree.cylinder i c x).2 =
      b.line.line i ((a.tree.cylinder i c x).2 + e.shift i) := e.line_rel i _
  exact Prod.ext rfl (Prod.ext rfl hl)

/-- **The compactified graph is an isomorphism invariant.** -/
theorem graph_eq (e : FloerTrajectory.Iso a b) : a.graph = b.graph := by
  unfold FloerTrajectory.graph
  rw [Set.Subset.antisymm (graphPoints_subset e) (graphPoints_subset e.symm)]

end FloerTrajectory.Iso

/-- Isomorphic Floer trajectories have the same compactified graph; this is what makes the balls of
the Gromov topology depend only on isomorphism classes. -/
theorem graphIsIsoInvariant (σ : AN.FloerHamiltonianSimplex symp n) (γm : σ.Orbit 0)
    (γp : σ.Orbit (Fin.last n)) : GraphIsIsoInvariant (σ := σ) (γm := γm) (γp := γp) :=
  fun _ _ ⟨e⟩ => FloerTrajectory.Iso.graph_eq e

/-- **Isomorphism of Floer trajectories is an equivalence relation**, so that `FloerModuli`
is the set of isomorphism classes of stable trajectories (end of Definition 10.2.2). -/
theorem trajectoryIsoEquivalence (σ : AN.FloerHamiltonianSimplex symp n) (γm : σ.Orbit 0)
    (γp : σ.Orbit (Fin.last n)) : TrajectoryIsoEquivalence σ γm γp := by
  refine ⟨fun a => trajectoryIso_refl a, ?_, ?_⟩
  · rintro ⟨k, a⟩ ⟨k', b⟩ ⟨h, ⟨e⟩⟩
    dsimp only at h
    subst h
    exact ⟨rfl, ⟨e.symm⟩⟩
  · rintro ⟨k, a⟩ ⟨k', b⟩ ⟨k'', c⟩ ⟨h₁, ⟨e₁⟩⟩ ⟨h₂, ⟨e₂⟩⟩
    dsimp only at h₁ h₂
    subst h₁
    subst h₂
    exact ⟨rfl, ⟨e₁.trans e₂⟩⟩

end ImplicitAtlas.Full.HF
end
