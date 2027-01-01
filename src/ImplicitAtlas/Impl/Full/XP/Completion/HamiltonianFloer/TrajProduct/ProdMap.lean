import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTraj

/-!
# Trajectory concatenation, `ProductMatch`, and stability (`ProdMap`)
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatLine
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTraj

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M}
  {m₀ m₁ n : ℕ}
  {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
  {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
  {σ : AN.FloerHamiltonianSimplex symp n}
  (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
  (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n)
  (hmid : e₀ (Fin.last m₀) = e₁ 0)
  {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
  {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)

/-- Concatenation of two Floer trajectories. -/
def concatTraj {k₀ k₁ : ℕ} (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (b : FloerTrajectory τ₁ r₁ γp₁ k₁) :
    FloerTrajectory σ γm γp (k₀ + k₁) where
  tree := concatTree a.tree b.tree
  line := concatLine e₀ e₁ he₀ he₁ hmid a.line b.line
  building := concatBuilding h₀ h₁ he₀ he₁ hmid hr hm hp a.building b.building
  equation := by
    intro i c hpc x hx v
    revert hpc hx
    refine Fin.addCases (fun i₀ hpc₀ hx₀ => ?_) (fun i₁ hpc₁ hx₁ => ?_) i
    · rcases emb_covers a.tree b.tree c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
      · have hc₀ := Fin.castAdd_injective k₀ k₁ (by simpa [concatTree] using hpc₀)
        simp only [concatTree, cylinderDomain_castAdd_embA] at hx₀
        have heq := a.equation i₀ c₀ hc₀ x hx₀ v
        have hcyl_fn : (concatTree a.tree b.tree).cylinder (Fin.castAdd k₁ i₀)
            (embA a.tree b.tree c₀) = a.tree.cylinder i₀ c₀ :=
          funext fun y => concatCylinder_castAdd_embA a.tree b.tree i₀ c₀ y
        have hcyl : cylinderDifferential (concatTree a.tree b.tree) (Fin.castAdd k₁ i₀)
            (embA a.tree b.tree c₀) x = cylinderDifferential a.tree i₀ c₀ x := by
          funext w; unfold cylinderDifferential; rw [hcyl_fn]
        have hmap : (concatBuilding h₀ h₁ he₀ he₁ hmid hr hm hp a.building b.building).map
            (Fin.castAdd k₁ i₀) (embA a.tree b.tree c₀) = a.building.map i₀ c₀ :=
          funext fun y => by simp [concatBuilding]
        rw [hmap, hcyl]
        simp only [concatTree, concatCylinder_castAdd_embA,
          concatLine_line_castAdd, floerJ_push h₀]
        exact heq
      · exact absurd (by simpa [concatTree] using hpc₀.symm) (castAdd_ne_natAdd _ _)
    · rcases emb_covers a.tree b.tree c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
      · exact absurd (by simpa [concatTree] using hpc₁) (castAdd_ne_natAdd _ _)
      · have hc₁ := natAdd_inj (by simpa [concatTree] using hpc₁)
        simp only [concatTree, cylinderDomain_natAdd_embB] at hx₁
        have heq := b.equation i₁ c₁ hc₁ x hx₁ v
        have hcyl_fn : (concatTree a.tree b.tree).cylinder (Fin.natAdd k₀ i₁)
            (embB a.tree b.tree c₁) = b.tree.cylinder i₁ c₁ :=
          funext fun y => concatCylinder_natAdd_embB a.tree b.tree i₁ c₁ y
        have hcyl : cylinderDifferential (concatTree a.tree b.tree) (Fin.natAdd k₀ i₁)
            (embB a.tree b.tree c₁) x = cylinderDifferential b.tree i₁ c₁ x := by
          funext w; unfold cylinderDifferential; rw [hcyl_fn]
        have hmap : (concatBuilding h₀ h₁ he₀ he₁ hmid hr hm hp a.building b.building).map
            (Fin.natAdd k₀ i₁) (embB a.tree b.tree c₁) = b.building.map i₁ c₁ :=
          funext fun y => by simp [concatBuilding]
        rw [hmap, hcyl]
        simp only [concatTree, concatCylinder_natAdd_embB,
          concatLine_line_natAdd, floerJ_push h₁]
        exact heq

/-- `ProductMatch` witness for `concatTraj`. -/
def concatProductMatch {k₀ k₁ : ℕ} (a : FloerTrajectory τ₀ γm₀ r₀ k₀)
    (b : FloerTrajectory τ₁ r₁ γp₁ k₁) :
    FloerTrajectory.ProductMatch e₀ e₁ a b (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b) where
  embA := embA a.tree b.tree
  embB := embB a.tree b.tree
  embA_injective := embA_injective a.tree b.tree
  embB_injective := embB_injective a.tree b.tree
  disjoint := embA_ne_embB a.tree b.tree
  covers := emb_covers a.tree b.tree
  pieceA := fun x => by simp [concatTraj, concatTree]
  pieceB := fun y => by simp [concatTraj, concatTree]
  mainA := fun i => by simp [concatTraj, concatTree]
  mainB := fun i => by simp [concatTraj, concatTree]
  endsA := fun i => ⟨by simp [concatTraj, concatTree], by simp [concatTraj, concatTree]⟩
  endsB := fun i => ⟨by simp [concatTraj, concatTree], by simp [concatTraj, concatTree]⟩
  glueA := glueRel_embA a.tree b.tree
  glueB := glueRel_embB a.tree b.tree
  cylinderA := fun i x _ z _ => by simp [concatTraj, concatTree]
  cylinderB := fun i y _ z _ => by simp [concatTraj, concatTree]
  lineA := fun i s => by simp [concatTraj]
  lineB := fun i s => by simp [concatTraj]
  mapA := fun i x _ z _ => by simp [concatTraj, concatBuilding]
  mapB := fun i y _ z _ => by simp [concatTraj, concatBuilding]
  orbitA := fun j => concatOrbit_A h₀ h₁ he₀ he₁ hmid a.building b.building j
  orbitB := fun j => concatOrbit_B h₀ h₁ he₀ he₁ hmid hr a.building b.building j

private theorem aut_preserves_embA {k₀ k₁ : ℕ} {a : FloerTrajectory τ₀ γm₀ r₀ k₀}
    {b : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (e : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b))
    (x : a.tree.Branch) :
    ∃ x' : a.tree.Branch, e.branch (embA a.tree b.tree x) = embA a.tree b.tree x' := by
  rcases emb_covers a.tree b.tree (e.branch (embA a.tree b.tree x)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
  · exact ⟨x', hx'.symm⟩
  · exfalso
    have hp := e.piece_eq (embA a.tree b.tree x)
    rw [← hy'] at hp
    simp only [concatTraj, concatTree, concatPieceOf_embB, concatPieceOf_embA] at hp
    exact castAdd_ne_natAdd _ _ hp.symm

private theorem aut_preserves_embB {k₀ k₁ : ℕ} {a : FloerTrajectory τ₀ γm₀ r₀ k₀}
    {b : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (e : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b))
    (y : b.tree.Branch) :
    ∃ y' : b.tree.Branch, e.branch (embB a.tree b.tree y) = embB a.tree b.tree y' := by
  rcases emb_covers a.tree b.tree (e.branch (embB a.tree b.tree y)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
  · exfalso
    have hp := e.piece_eq (embB a.tree b.tree y)
    rw [← hx'] at hp
    simp only [concatTraj, concatTree, concatPieceOf_embB, concatPieceOf_embA] at hp
    exact castAdd_ne_natAdd _ _ hp
  · exact ⟨y', hy'.symm⟩

private def restrictAutA {k₀ k₁ : ℕ} {a : FloerTrajectory τ₀ γm₀ r₀ k₀}
    {b : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (e : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)) :
    FloerTrajectory.Aut a := by
  let f : a.tree.Branch → a.tree.Branch := fun x => (aut_preserves_embA h₀ h₁ he₀ he₁ hmid hr hm hp e x).choose
  have hf : ∀ x, embA a.tree b.tree (f x) = e.branch (embA a.tree b.tree x) :=
    fun x => (aut_preserves_embA h₀ h₁ he₀ he₁ hmid hr hm hp e x).choose_spec.symm
  have hfinj : Function.Injective f := fun x₁ x₂ h =>
    embA_injective a.tree b.tree (e.branch.injective (by rw [← hf, ← hf, h]))
  let br : a.tree.Branch ≃ a.tree.Branch := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine
    { branch := br
      mob := fun c => e.mob (embA a.tree b.tree c)
      shift := fun i => e.shift (Fin.castAdd k₁ i)
      piece_eq := fun c => by
        have hp := e.piece_eq (embA a.tree b.tree c)
        rw [← hf c] at hp
        simp only [concatTraj, concatTree, concatPieceOf_embA] at hp
        exact Fin.castAdd_injective _ _ hp
      main_eq := fun i => by
        apply embA_injective a.tree b.tree
        change embA a.tree b.tree (f (a.tree.main i)) = embA a.tree b.tree (a.tree.main i)
        rw [hf]; simpa [concatTraj, concatTree] using e.main_eq (Fin.castAdd k₁ i)
      mob_holomorphic := fun c => e.mob_holomorphic (embA a.tree b.tree c)
      mob_symm_holomorphic := fun c => e.mob_symm_holomorphic (embA a.tree b.tree c)
      negEnd_eq := fun i => by simpa [concatTraj, concatTree] using e.negEnd_eq (Fin.castAdd k₁ i)
      posEnd_eq := fun i => by simpa [concatTraj, concatTree] using e.posEnd_eq (Fin.castAdd k₁ i)
      glue := fun x y hxy => by
        first
        | (rw [glueRel_embA a.tree b.tree] at hxy ⊢
           simpa [preimageMap, br, hf] using e.glue _ _ hxy)
        | (have h1 : (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (embA a.tree b.tree x.1, x.2) (embA a.tree b.tree y.1, y.2) ∨
              (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (embA a.tree b.tree y.1, y.2) (embA a.tree b.tree x.1, x.2) := by
             rcases hxy with h | h
             · exact Or.inl ((glueRel_embA a.tree b.tree x y).mp h)
             · exact Or.inr ((glueRel_embA a.tree b.tree y x).mp h)
           rcases e.glue (embA a.tree b.tree x.1, x.2) (embA a.tree b.tree y.1, y.2) h1 with h | h
           · exact Or.inl ((glueRel_embA a.tree b.tree _ _).mpr (by simpa [preimageMap, br, hf] using h))
           · exact Or.inr ((glueRel_embA a.tree b.tree _ _).mpr (by simpa [preimageMap, br, hf] using h)))
      glue_symm := fun x y hxy => by
        first
        | (rw [glueRel_embA a.tree b.tree] at hxy ⊢
           exact e.glue_symm _ _ (by simpa [preimageMap, br, hf] using hxy))
        | (have h1 : (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (preimageMap e.branch e.mob (embA a.tree b.tree x.1, x.2))
              (preimageMap e.branch e.mob (embA a.tree b.tree y.1, y.2)) ∨
              (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (preimageMap e.branch e.mob (embA a.tree b.tree y.1, y.2))
              (preimageMap e.branch e.mob (embA a.tree b.tree x.1, x.2)) := by
             rcases hxy with h | h
             · exact Or.inl (by simpa [preimageMap, br, hf] using (glueRel_embA a.tree b.tree _ _).mp h)
             · exact Or.inr (by simpa [preimageMap, br, hf] using (glueRel_embA a.tree b.tree _ _).mp h)
           rcases e.glue_symm (embA a.tree b.tree x.1, x.2) (embA a.tree b.tree y.1, y.2) h1 with h | h
           · exact Or.inl ((glueRel_embA a.tree b.tree x y).mpr h)
           · exact Or.inr ((glueRel_embA a.tree b.tree y x).mpr h))
      cylinder_eq := fun i c hc x hx => by
        have hdom : x ∈ AN.cylinderDomain (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.main
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.negEnd
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.posEnd
            (Fin.castAdd k₁ i) (embA a.tree b.tree c) := by
          simpa [concatTraj, concatTree, cylinderDomain_castAdd_embA] using hx
        have hec := e.cylinder_eq (Fin.castAdd k₁ i) (embA a.tree b.tree c)
          (by simp [concatTraj, concatTree, hc]) x hdom
        rw [← hf c] at hec; simpa [concatTraj, concatTree, br] using hec
      line_rel := fun i s => by
        have hl := e.line_rel (Fin.castAdd k₁ i) s
        simp only [concatTraj, concatLine_line_castAdd] at hl
        exact (AN.FloerSimplex.faceInclusion e₀).injective hl
      vertex_rel := fun _ => rfl
      map_eq := fun i c hc x hx => by
        have hdom : x ∈ AN.cylinderDomain (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.main
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.negEnd
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.posEnd
            (Fin.castAdd k₁ i) (embA a.tree b.tree c) := by
          simpa [concatTraj, concatTree, cylinderDomain_castAdd_embA] using hx
        have hem := e.map_eq (Fin.castAdd k₁ i) (embA a.tree b.tree c)
          (by simp [concatTraj, concatTree, hc]) x hdom
        rw [← hf c] at hem; simpa [concatTraj, concatBuilding, br] using hem
      orbit_rel := fun _ => HEq.rfl }

private def restrictAutB {k₀ k₁ : ℕ} {a : FloerTrajectory τ₀ γm₀ r₀ k₀}
    {b : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (e : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)) :
    FloerTrajectory.Aut b := by
  let g : b.tree.Branch → b.tree.Branch := fun y => (aut_preserves_embB h₀ h₁ he₀ he₁ hmid hr hm hp e y).choose
  have hg : ∀ y, embB a.tree b.tree (g y) = e.branch (embB a.tree b.tree y) :=
    fun y => (aut_preserves_embB h₀ h₁ he₀ he₁ hmid hr hm hp e y).choose_spec.symm
  have hginj : Function.Injective g := fun y₁ y₂ h =>
    embB_injective a.tree b.tree (e.branch.injective (by rw [← hg, ← hg, h]))
  let br : b.tree.Branch ≃ b.tree.Branch := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine
    { branch := br
      mob := fun c => e.mob (embB a.tree b.tree c)
      shift := fun i => e.shift (Fin.natAdd k₀ i)
      piece_eq := fun c => by
        have hp := e.piece_eq (embB a.tree b.tree c)
        rw [← hg c] at hp
        simp only [concatTraj, concatTree, concatPieceOf_embB] at hp
        exact natAdd_inj hp
      main_eq := fun i => by
        apply embB_injective a.tree b.tree
        change embB a.tree b.tree (g (b.tree.main i)) = embB a.tree b.tree (b.tree.main i)
        rw [hg]; simpa [concatTraj, concatTree] using e.main_eq (Fin.natAdd k₀ i)
      mob_holomorphic := fun c => e.mob_holomorphic (embB a.tree b.tree c)
      mob_symm_holomorphic := fun c => e.mob_symm_holomorphic (embB a.tree b.tree c)
      negEnd_eq := fun i => by simpa [concatTraj, concatTree] using e.negEnd_eq (Fin.natAdd k₀ i)
      posEnd_eq := fun i => by simpa [concatTraj, concatTree] using e.posEnd_eq (Fin.natAdd k₀ i)
      glue := fun x y hxy => by
        first
        | (rw [glueRel_embB a.tree b.tree] at hxy ⊢
           simpa [preimageMap, br, hg] using e.glue _ _ hxy)
        | (have h1 : (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (embB a.tree b.tree x.1, x.2) (embB a.tree b.tree y.1, y.2) ∨
              (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (embB a.tree b.tree y.1, y.2) (embB a.tree b.tree x.1, x.2) := by
             rcases hxy with h | h
             · exact Or.inl ((glueRel_embB a.tree b.tree x y).mp h)
             · exact Or.inr ((glueRel_embB a.tree b.tree y x).mp h)
           rcases e.glue (embB a.tree b.tree x.1, x.2) (embB a.tree b.tree y.1, y.2) h1 with h | h
           · exact Or.inl ((glueRel_embB a.tree b.tree _ _).mpr (by simpa [preimageMap, br, hg] using h))
           · exact Or.inr ((glueRel_embB a.tree b.tree _ _).mpr (by simpa [preimageMap, br, hg] using h)))
      glue_symm := fun x y hxy => by
        first
        | (rw [glueRel_embB a.tree b.tree] at hxy ⊢
           exact e.glue_symm _ _ (by simpa [preimageMap, br, hg] using hxy))
        | (have h1 : (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (preimageMap e.branch e.mob (embB a.tree b.tree x.1, x.2))
              (preimageMap e.branch e.mob (embB a.tree b.tree y.1, y.2)) ∨
              (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.GlueRel
              (preimageMap e.branch e.mob (embB a.tree b.tree y.1, y.2))
              (preimageMap e.branch e.mob (embB a.tree b.tree x.1, x.2)) := by
             rcases hxy with h | h
             · exact Or.inl (by simpa [preimageMap, br, hg] using (glueRel_embB a.tree b.tree _ _).mp h)
             · exact Or.inr (by simpa [preimageMap, br, hg] using (glueRel_embB a.tree b.tree _ _).mp h)
           rcases e.glue_symm (embB a.tree b.tree x.1, x.2) (embB a.tree b.tree y.1, y.2) h1 with h | h
           · exact Or.inl ((glueRel_embB a.tree b.tree x y).mpr h)
           · exact Or.inr ((glueRel_embB a.tree b.tree y x).mpr h))
      cylinder_eq := fun i c hc x hx => by
        have hdom : x ∈ AN.cylinderDomain (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.main
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.negEnd
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.posEnd
            (Fin.natAdd k₀ i) (embB a.tree b.tree c) := by
          simpa [concatTraj, concatTree, cylinderDomain_natAdd_embB] using hx
        have hec := e.cylinder_eq (Fin.natAdd k₀ i) (embB a.tree b.tree c)
          (by simp [concatTraj, concatTree, hc]) x hdom
        rw [← hg c] at hec; simpa [concatTraj, concatTree, br] using hec
      line_rel := fun i s => by
        have hl := e.line_rel (Fin.natAdd k₀ i) s
        simp only [concatTraj, concatLine_line_natAdd] at hl
        exact (AN.FloerSimplex.faceInclusion e₁).injective hl
      vertex_rel := fun _ => rfl
      map_eq := fun i c hc x hx => by
        have hdom : x ∈ AN.cylinderDomain (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.main
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.negEnd
            (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).tree.posEnd
            (Fin.natAdd k₀ i) (embB a.tree b.tree c) := by
          simpa [concatTraj, concatTree, cylinderDomain_natAdd_embB] using hx
        have hem := e.map_eq (Fin.natAdd k₀ i) (embB a.tree b.tree c)
          (by simp [concatTraj, concatTree, hc]) x hdom
        rw [← hg c] at hem; simpa [concatTraj, concatBuilding, br] using hem
      orbit_rel := fun _ => HEq.rfl }

/-- Concatenation preserves stability. -/
theorem concatTraj_isStable {k₀ k₁ : ℕ} {a : FloerTrajectory τ₀ γm₀ r₀ k₀}
    {b : FloerTrajectory τ₁ r₁ γp₁ k₁} (ha : a.IsStable) (hb : b.IsStable) :
    (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).IsStable := by
  haveI : Finite (FloerTrajectory.Aut a) := ha
  haveI : Finite (FloerTrajectory.Aut b) := hb
  let Φ : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b) →
      FloerTrajectory.Aut a × FloerTrajectory.Aut b :=
    fun e => (restrictAutA h₀ h₁ he₀ he₁ hmid hr hm hp e,
      restrictAutB h₀ h₁ he₀ he₁ hmid hr hm hp e)
  refine Finite.of_injective Φ ?_
  intro e₁' e₂' h
  have hA := congrArg Prod.fst h
  have hB := congrArg Prod.snd h
  have hbr : e₁'.branch = e₂'.branch := by
    ext d
    rcases emb_covers a.tree b.tree d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have h1 := congrArg (fun e : FloerTrajectory.Aut a => e.branch x) hA
      have ha1 := (aut_preserves_embA h₀ h₁ he₀ he₁ hmid hr hm hp e₁' x).choose_spec
      have ha2 := (aut_preserves_embA h₀ h₁ he₀ he₁ hmid hr hm hp e₂' x).choose_spec
      dsimp [Φ, restrictAutA] at h1; rw [ha1, ha2, h1]
    · have h1 := congrArg (fun e : FloerTrajectory.Aut b => e.branch y) hB
      have hb1 := (aut_preserves_embB h₀ h₁ he₀ he₁ hmid hr hm hp e₁' y).choose_spec
      have hb2 := (aut_preserves_embB h₀ h₁ he₀ he₁ hmid hr hm hp e₂' y).choose_spec
      dsimp [Φ, restrictAutB] at h1; rw [hb1, hb2, h1]
  have hmob : e₁'.mob = e₂'.mob := by
    funext d
    rcases emb_covers a.tree b.tree d with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun e : FloerTrajectory.Aut a => e.mob x) hA
    · exact congrArg (fun e : FloerTrajectory.Aut b => e.mob y) hB
  have hsh : e₁'.shift = e₂'.shift := by
    funext i
    refine Fin.addCases (fun i₀ => ?_) (fun i₁ => ?_) i
    · exact congrArg (fun e : FloerTrajectory.Aut a => e.shift i₀) hA
    · exact congrArg (fun e : FloerTrajectory.Aut b => e.shift i₁) hB
  cases e₁'; cases e₂'; congr

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap
end
