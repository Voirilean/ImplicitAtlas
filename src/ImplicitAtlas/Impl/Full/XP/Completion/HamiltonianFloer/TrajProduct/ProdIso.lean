import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap

/-!
# Isomorphism congruence and `prodMap` on `FloerModuli` (`ProdIso`)
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatLine
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTraj
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdIso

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

/-- Concatenation respects trajectory isomorphisms in both arguments. -/
def concatTraj_iso {k₀ k₁ : ℕ}
    {a a' : FloerTrajectory τ₀ γm₀ r₀ k₀} {b b' : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (ea : FloerTrajectory.Iso a a') (eb : FloerTrajectory.Iso b b') :
    FloerTrajectory.Iso (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)
      (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a' b') where
  branch :=
    { toFun := Fin.addCases (fun x => embA a'.tree b'.tree (ea.branch x))
        (fun y => embB a'.tree b'.tree (eb.branch y))
      invFun := Fin.addCases (fun x => embA a.tree b.tree (ea.branch.symm x))
        (fun y => embB a.tree b.tree (eb.branch.symm y))
      left_inv := Fin.addCases (fun x => by simp [embA]) (fun y => by simp [embB])
      right_inv := Fin.addCases (fun x => by simp [embA]) (fun y => by simp [embB]) }
  mob := Fin.addCases ea.mob eb.mob
  shift := Fin.addCases ea.shift eb.shift
  piece_eq := Fin.addCases
    (fun x => by
      simp only [concatTraj, concatTree, Equiv.coe_fn_mk, Fin.addCases_left]
      exact (concatPieceOf_embA a'.tree b'.tree (ea.branch x)).trans
        (by rw [ea.piece_eq]; exact (concatPieceOf_embA a.tree b.tree x).symm))
    (fun y => by
      simp only [concatTraj, concatTree, Equiv.coe_fn_mk, Fin.addCases_right]
      exact (concatPieceOf_embB a'.tree b'.tree (eb.branch y)).trans
        (by rw [eb.piece_eq]; exact (concatPieceOf_embB a.tree b.tree y).symm))
  main_eq := Fin.addCases
    (fun i => by simp [concatTraj, concatTree, embA, ea.main_eq])
    (fun i => by simp [concatTraj, concatTree, embB, eb.main_eq])
  mob_holomorphic := Fin.addCases
    (fun c => by simpa using ea.mob_holomorphic c)
    (fun c => by simpa using eb.mob_holomorphic c)
  mob_symm_holomorphic := Fin.addCases
    (fun c => by simpa using ea.mob_symm_holomorphic c)
    (fun c => by simpa using eb.mob_symm_holomorphic c)
  negEnd_eq := Fin.addCases
    (fun i => by simp [concatTraj, concatTree, embA, ea.negEnd_eq])
    (fun i => by simp [concatTraj, concatTree, embB, eb.negEnd_eq])
  posEnd_eq := Fin.addCases
    (fun i => by simp [concatTraj, concatTree, embA, ea.posEnd_eq])
    (fun i => by simp [concatTraj, concatTree, embB, eb.posEnd_eq])
  glue := by
    first
    | (rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hrel
       simp only [concatTraj] at hrel ⊢
       rcases emb_covers a.tree b.tree c₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
       · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
         · have hrel' : a.tree.GlueRel (a₁, x₁) (a₂, x₂) :=
             (glueRel_embA a.tree b.tree (a₁, x₁) (a₂, x₂)).mpr hrel
           have hg := ea.glue (a₁, x₁) (a₂, x₂) hrel'
           have hg' := (glueRel_embA a'.tree b'.tree (ea.branch a₁, ea.mob a₁ x₁)
             (ea.branch a₂, ea.mob a₂ x₂)).mp hg
           simpa [preimageMap, embA] using hg'
         · rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
           · exfalso
             refine Fin.addCases (motive := fun n =>
               (embA a.tree b.tree a₁, x₁) = (concatTree a.tree b.tree).bubbleNode n 0 →
               (embB a.tree b.tree b₂, x₂) = (concatTree a.tree b.tree).bubbleNode n 1 → False) ?_ ?_ n hn1 hn2
             · intro n₀ _ h2; simp [concatTree] at h2
               exact embA_ne_embB a.tree b.tree _ _ h2.1.symm
             · intro n₁ h1 _; simp [concatTree] at h1
               exact embA_ne_embB a.tree b.tree _ _ h1.1
           · right
             revert hi hi1 hi2
             refine Fin.addCases (fun i₀ hi₀ h1 h2 => ?_) (fun i₁ _ h1 _ => ?_) i
             · by_cases hlt : i₀.val + 1 < k₀
               · exfalso
                 have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                     Fin.castAdd k₁ ⟨i₀.val + 1, hlt⟩ := Fin.ext rfl
                 rw [hidx] at h2
                 simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_castAdd,
                   concatNegEnd_castAdd, Prod.mk.injEq] at h2
                 exact embA_ne_embB a.tree b.tree _ _ h2.1.symm
               · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                     Fin.natAdd k₀ ⟨0, by have := b.tree.one_le; omega⟩ := by ext; simp; omega
                 rw [hidx] at h2
                 simp only [concatTree, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint,
                   concatMain_castAdd, concatPosEnd_castAdd, concatMain_natAdd, concatNegEnd_natAdd,
                   Prod.mk.injEq, (embA_injective a.tree b.tree).eq_iff,
                   (embB_injective a.tree b.tree).eq_iff] at h1 h2
                 refine ⟨Fin.castAdd k₁ i₀, hi₀, ?_, ?_⟩
                 · rw [h1.1, h1.2]
                   simp only [preimageMap, concatTree, AN.FloerCylinderTree.posPoint,
                     concatMain_castAdd, concatPosEnd_castAdd, Equiv.coe_fn_mk,
                     embA, Fin.addCases_left, ea.main_eq, ea.posEnd_eq]
                 · rw [hidx, h2.1, h2.2]
                   simp only [preimageMap, concatTree, AN.FloerCylinderTree.negPoint,
                     concatMain_natAdd, concatNegEnd_natAdd, Equiv.coe_fn_mk,
                     embB, Fin.addCases_right, eb.main_eq, eb.negEnd_eq]
             · exfalso
               simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_natAdd,
                 Prod.mk.injEq] at h1
               exact embA_ne_embB a.tree b.tree _ _ h1.1
       · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
         · exfalso
           rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
           · refine Fin.addCases (motive := fun n =>
               (embB a.tree b.tree b₁, x₁) = (concatTree a.tree b.tree).bubbleNode n 0 →
               (embA a.tree b.tree a₂, x₂) = (concatTree a.tree b.tree).bubbleNode n 1 → False) ?_ ?_ n hn1 hn2
             · intro n₀ h1 _; simp [concatTree] at h1
               exact embA_ne_embB a.tree b.tree _ _ h1.1.symm
             · intro n₁ _ h2; simp [concatTree] at h2
               exact embA_ne_embB a.tree b.tree _ _ h2.1
           · revert hi hi1 hi2
             refine Fin.addCases (fun i₀ _ h1 _ => ?_) (fun i₁ hi₁ _ h2 => ?_) i
             · simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_castAdd,
                 Prod.mk.injEq] at h1
               exact embA_ne_embB a.tree b.tree _ _ h1.1.symm
             · have hlt : i₁.val + 1 < k₁ := by simp at hi₁; omega
               have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, hi₁⟩ : Fin (k₀ + k₁)) =
                   Fin.natAdd k₀ ⟨i₁.val + 1, hlt⟩ := by ext; simp; omega
               rw [hidx] at h2
               simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_natAdd,
                 Prod.mk.injEq] at h2
               exact embA_ne_embB a.tree b.tree _ _ h2.1
         · have hrel' : b.tree.GlueRel (b₁, x₁) (b₂, x₂) :=
             (glueRel_embB a.tree b.tree (b₁, x₁) (b₂, x₂)).mpr hrel
           have hg := eb.glue (b₁, x₁) (b₂, x₂) hrel'
           have hg' := (glueRel_embB a'.tree b'.tree (eb.branch b₁, eb.mob b₁ x₁)
             (eb.branch b₂, eb.mob b₂ x₂)).mp hg
           simpa [preimageMap, embB] using hg')
    | (let br : (concatTree a.tree b.tree).Branch ≃ (concatTree a'.tree b'.tree).Branch :=
         { toFun := Fin.addCases (fun x => embA a'.tree b'.tree (ea.branch x))
             (fun y => embB a'.tree b'.tree (eb.branch y))
           invFun := Fin.addCases (fun x => embA a.tree b.tree (ea.branch.symm x))
             (fun y => embB a.tree b.tree (eb.branch.symm y))
           left_inv := Fin.addCases (fun x => by simp [embA]) (fun y => by simp [embB])
           right_inv := Fin.addCases (fun x => by simp [embA]) (fun y => by simp [embB]) }
       let mb : (concatTree a.tree b.tree).Branch → AN.RiemannSphere ≃ AN.RiemannSphere :=
         Fin.addCases ea.mob eb.mob
       have hdir : ∀ q₁ q₂ : (concatTree a.tree b.tree).Preimage,
           (concatTree a.tree b.tree).GlueRel q₁ q₂ →
           (concatTree a'.tree b'.tree).GlueRel (preimageMap br mb q₁) (preimageMap br mb q₂) ∨
           (concatTree a'.tree b'.tree).GlueRel (preimageMap br mb q₂) (preimageMap br mb q₁) := by
         rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hrel
         rcases emb_covers a.tree b.tree c₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
         · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
           · have hrel' : a.tree.GlueRel (a₁, x₁) (a₂, x₂) :=
               (glueRel_embA a.tree b.tree (a₁, x₁) (a₂, x₂)).mpr hrel
             rcases ea.glue (a₁, x₁) (a₂, x₂) (Or.inl hrel') with hg | hg
             · exact Or.inl (by
                 have hg' := (glueRel_embA a'.tree b'.tree (ea.branch a₁, ea.mob a₁ x₁)
                   (ea.branch a₂, ea.mob a₂ x₂)).mp hg
                 simpa [preimageMap, br, mb, embA] using hg')
             · exact Or.inr (by
                 have hg' := (glueRel_embA a'.tree b'.tree (ea.branch a₂, ea.mob a₂ x₂)
                   (ea.branch a₁, ea.mob a₁ x₁)).mp hg
                 simpa [preimageMap, br, mb, embA] using hg')
           · exact Or.inl (by
               rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
               · exfalso
                 refine Fin.addCases (motive := fun n =>
                   (embA a.tree b.tree a₁, x₁) = (concatTree a.tree b.tree).bubbleNode n 0 →
                   (embB a.tree b.tree b₂, x₂) = (concatTree a.tree b.tree).bubbleNode n 1 → False) ?_ ?_ n hn1 hn2
                 · intro n₀ _ h2; simp [concatTree] at h2
                   exact embA_ne_embB a.tree b.tree _ _ h2.1.symm
                 · intro n₁ h1 _; simp [concatTree] at h1
                   exact embA_ne_embB a.tree b.tree _ _ h1.1
               · right
                 revert hi hi1 hi2
                 refine Fin.addCases (fun i₀ hi₀ h1 h2 => ?_) (fun i₁ _ h1 _ => ?_) i
                 · by_cases hlt : i₀.val + 1 < k₀
                   · exfalso
                     have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                         Fin.castAdd k₁ ⟨i₀.val + 1, hlt⟩ := Fin.ext rfl
                     rw [hidx] at h2
                     simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_castAdd,
                       concatNegEnd_castAdd, Prod.mk.injEq] at h2
                     exact embA_ne_embB a.tree b.tree _ _ h2.1.symm
                   · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                         Fin.natAdd k₀ ⟨0, by have := b.tree.one_le; omega⟩ := by ext; simp; omega
                     rw [hidx] at h2
                     simp only [concatTree, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint,
                       concatMain_castAdd, concatPosEnd_castAdd, concatMain_natAdd, concatNegEnd_natAdd,
                       Prod.mk.injEq, (embA_injective a.tree b.tree).eq_iff,
                       (embB_injective a.tree b.tree).eq_iff] at h1 h2
                     refine ⟨Fin.castAdd k₁ i₀, hi₀, ?_, ?_⟩
                     · rw [h1.1, h1.2]
                       simp only [preimageMap, br, mb, concatTree, AN.FloerCylinderTree.posPoint,
                         concatMain_castAdd, concatPosEnd_castAdd, Equiv.coe_fn_mk,
                         embA, Fin.addCases_left, ea.main_eq, ea.posEnd_eq]
                     · rw [hidx, h2.1, h2.2]
                       simp only [preimageMap, br, mb, concatTree, AN.FloerCylinderTree.negPoint,
                         concatMain_natAdd, concatNegEnd_natAdd, Equiv.coe_fn_mk,
                         embB, Fin.addCases_right, eb.main_eq, eb.negEnd_eq]
                 · exfalso
                   simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_natAdd,
                     Prod.mk.injEq] at h1
                   exact embA_ne_embB a.tree b.tree _ _ h1.1)
         · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
           · exfalso
             rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
             · refine Fin.addCases (motive := fun n =>
                 (embB a.tree b.tree b₁, x₁) = (concatTree a.tree b.tree).bubbleNode n 0 →
                 (embA a.tree b.tree a₂, x₂) = (concatTree a.tree b.tree).bubbleNode n 1 → False) ?_ ?_ n hn1 hn2
               · intro n₀ h1 _; simp [concatTree] at h1
                 exact embA_ne_embB a.tree b.tree _ _ h1.1.symm
               · intro n₁ _ h2; simp [concatTree] at h2
                 exact embA_ne_embB a.tree b.tree _ _ h2.1
             · revert hi hi1 hi2
               refine Fin.addCases (fun i₀ _ h1 _ => ?_) (fun i₁ hi₁ _ h2 => ?_) i
               · simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_castAdd,
                   Prod.mk.injEq] at h1
                 exact embA_ne_embB a.tree b.tree _ _ h1.1.symm
               · have hlt : i₁.val + 1 < k₁ := by simp at hi₁; omega
                 have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, hi₁⟩ : Fin (k₀ + k₁)) =
                     Fin.natAdd k₀ ⟨i₁.val + 1, hlt⟩ := by ext; simp; omega
                 rw [hidx] at h2
                 simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_natAdd,
                   Prod.mk.injEq] at h2
                 exact embA_ne_embB a.tree b.tree _ _ h2.1
           · have hrel' : b.tree.GlueRel (b₁, x₁) (b₂, x₂) :=
               (glueRel_embB a.tree b.tree (b₁, x₁) (b₂, x₂)).mpr hrel
             rcases eb.glue (b₁, x₁) (b₂, x₂) (Or.inl hrel') with hg | hg
             · exact Or.inl (by
                 have hg' := (glueRel_embB a'.tree b'.tree (eb.branch b₁, eb.mob b₁ x₁)
                   (eb.branch b₂, eb.mob b₂ x₂)).mp hg
                 simpa [preimageMap, br, mb, embB] using hg')
             · exact Or.inr (by
                 have hg' := (glueRel_embB a'.tree b'.tree (eb.branch b₂, eb.mob b₂ x₂)
                   (eb.branch b₁, eb.mob b₁ x₁)).mp hg
                 simpa [preimageMap, br, mb, embB] using hg')
       intro p₁ p₂ hrel
       rcases hrel with h | h
       · exact hdir p₁ p₂ h
       · exact (hdir p₂ p₁ h).symm)
  glue_symm := by
    first
    | (rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hrel
       simp only [concatTraj] at hrel ⊢
       rcases emb_covers a.tree b.tree c₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
       · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
         · apply (glueRel_embA a.tree b.tree (a₁, x₁) (a₂, x₂)).mp
           apply ea.glue_symm (a₁, x₁) (a₂, x₂)
           apply (glueRel_embA a'.tree b'.tree (ea.branch a₁, ea.mob a₁ x₁)
             (ea.branch a₂, ea.mob a₂ x₂)).mpr
           simpa [preimageMap, embA] using hrel
         · rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
           · exfalso
             refine Fin.addCases (motive := fun n =>
               (embA a'.tree b'.tree (ea.branch a₁), ea.mob a₁ x₁) = (concatTree a'.tree b'.tree).bubbleNode n 0 →
               (embB a'.tree b'.tree (eb.branch b₂), eb.mob b₂ x₂) = (concatTree a'.tree b'.tree).bubbleNode n 1 → False)
               ?_ ?_ n (by simpa [preimageMap, embA] using hn1) (by simpa [preimageMap, embB] using hn2)
             · intro n₀ _ h2; simp [concatTree] at h2
               exact embA_ne_embB a'.tree b'.tree _ _ h2.1.symm
             · intro n₁ h1 _; simp [concatTree] at h1
               exact embA_ne_embB a'.tree b'.tree _ _ h1.1
           · right
             have hi1' : (embA a'.tree b'.tree (ea.branch a₁), ea.mob a₁ x₁) =
                 (concatTree a'.tree b'.tree).posPoint i := by simpa [preimageMap, embA] using hi1
             have hi2' : (embB a'.tree b'.tree (eb.branch b₂), eb.mob b₂ x₂) =
                 (concatTree a'.tree b'.tree).negPoint ⟨i.val + 1, hi⟩ := by simpa [preimageMap, embB] using hi2
             clear hi1 hi2; revert hi hi1' hi2'
             refine Fin.addCases (fun i₀ hi₀ h1 h2 => ?_) (fun i₁ _ h1 _ => ?_) i
             · by_cases hlt : i₀.val + 1 < k₀
               · exfalso
                 have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                     Fin.castAdd k₁ ⟨i₀.val + 1, hlt⟩ := Fin.ext rfl
                 rw [hidx] at h2
                 simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_castAdd,
                   Prod.mk.injEq] at h2
                 exact embA_ne_embB a'.tree b'.tree _ _ h2.1.symm
               · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                     Fin.natAdd k₀ ⟨0, by have := b.tree.one_le; omega⟩ := by ext; simp; omega
                 rw [hidx] at h2
                 simp only [concatTree, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint,
                   concatMain_castAdd, concatPosEnd_castAdd, concatMain_natAdd, concatNegEnd_natAdd,
                   Prod.mk.injEq, (embA_injective a'.tree b'.tree).eq_iff,
                   (embB_injective a'.tree b'.tree).eq_iff] at h1 h2
                 have ha1 : a₁ = a.tree.main i₀ := ea.branch.injective (h1.1.trans (ea.main_eq i₀).symm)
                 have hx1 : x₁ = a.tree.posEnd i₀ := (ea.mob a₁).injective (by rw [h1.2, ha1, ea.posEnd_eq])
                 have hb2 : b₂ = b.tree.main ⟨0, by have := b.tree.one_le; omega⟩ :=
                   eb.branch.injective (h2.1.trans (eb.main_eq _).symm)
                 have hx2 : x₂ = b.tree.negEnd ⟨0, by have := b.tree.one_le; omega⟩ :=
                   (eb.mob b₂).injective (by rw [h2.2, hb2, eb.negEnd_eq])
                 refine ⟨Fin.castAdd k₁ i₀, hi₀, ?_, ?_⟩
                 · rw [ha1, hx1]; simp only [concatTree, AN.FloerCylinderTree.posPoint,
                     concatMain_castAdd, concatPosEnd_castAdd]
                 · rw [hidx, hb2, hx2]; simp only [concatTree, AN.FloerCylinderTree.negPoint,
                     concatMain_natAdd, concatNegEnd_natAdd]
             · exfalso
               simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_natAdd,
                 Prod.mk.injEq] at h1
               exact embA_ne_embB a'.tree b'.tree _ _ h1.1
       · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
         · exfalso
           rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
           · refine Fin.addCases (motive := fun n =>
               (embB a'.tree b'.tree (eb.branch b₁), eb.mob b₁ x₁) = (concatTree a'.tree b'.tree).bubbleNode n 0 →
               (embA a'.tree b'.tree (ea.branch a₂), ea.mob a₂ x₂) = (concatTree a'.tree b'.tree).bubbleNode n 1 → False)
               ?_ ?_ n (by simpa [preimageMap, embB] using hn1) (by simpa [preimageMap, embA] using hn2)
             · intro n₀ h1 _; simp [concatTree] at h1
               exact embA_ne_embB a'.tree b'.tree _ _ h1.1.symm
             · intro n₁ _ h2; simp [concatTree] at h2
               exact embA_ne_embB a'.tree b'.tree _ _ h2.1
           · have hi1' : (embB a'.tree b'.tree (eb.branch b₁), eb.mob b₁ x₁) =
                 (concatTree a'.tree b'.tree).posPoint i := by simpa [preimageMap, embB] using hi1
             have hi2' : (embA a'.tree b'.tree (ea.branch a₂), ea.mob a₂ x₂) =
                 (concatTree a'.tree b'.tree).negPoint ⟨i.val + 1, hi⟩ := by simpa [preimageMap, embA] using hi2
             clear hi1 hi2; revert hi hi1' hi2'
             refine Fin.addCases (fun i₀ _ h1 _ => ?_) (fun i₁ hi₁ _ h2 => ?_) i
             · simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_castAdd,
                 Prod.mk.injEq] at h1
               exact embA_ne_embB a'.tree b'.tree _ _ h1.1.symm
             · have hlt : i₁.val + 1 < k₁ := by simp at hi₁; omega
               have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, hi₁⟩ : Fin (k₀ + k₁)) =
                   Fin.natAdd k₀ ⟨i₁.val + 1, hlt⟩ := by ext; simp; omega
               rw [hidx] at h2
               simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_natAdd,
                 Prod.mk.injEq] at h2
               exact embA_ne_embB a'.tree b'.tree _ _ h2.1
         · apply (glueRel_embB a.tree b.tree (b₁, x₁) (b₂, x₂)).mp
           apply eb.glue_symm (b₁, x₁) (b₂, x₂)
           apply (glueRel_embB a'.tree b'.tree (eb.branch b₁, eb.mob b₁ x₁)
             (eb.branch b₂, eb.mob b₂ x₂)).mpr
           simpa [preimageMap, embB] using hrel)
    | (let br : (concatTree a.tree b.tree).Branch ≃ (concatTree a'.tree b'.tree).Branch :=
         { toFun := Fin.addCases (fun x => embA a'.tree b'.tree (ea.branch x))
             (fun y => embB a'.tree b'.tree (eb.branch y))
           invFun := Fin.addCases (fun x => embA a.tree b.tree (ea.branch.symm x))
             (fun y => embB a.tree b.tree (eb.branch.symm y))
           left_inv := Fin.addCases (fun x => by simp [embA]) (fun y => by simp [embB])
           right_inv := Fin.addCases (fun x => by simp [embA]) (fun y => by simp [embB]) }
       let mb : (concatTree a.tree b.tree).Branch → AN.RiemannSphere ≃ AN.RiemannSphere :=
         Fin.addCases ea.mob eb.mob
       have hdir : ∀ q₁ q₂ : (concatTree a.tree b.tree).Preimage,
           (concatTree a'.tree b'.tree).GlueRel (preimageMap br mb q₁) (preimageMap br mb q₂) →
           (concatTree a.tree b.tree).GlueRel q₁ q₂ ∨ (concatTree a.tree b.tree).GlueRel q₂ q₁ := by
         rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hrel
         rcases emb_covers a.tree b.tree c₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩
         · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
           · have hrel' : a'.tree.GlueRel (preimageMap ea.branch ea.mob (a₁, x₁))
                 (preimageMap ea.branch ea.mob (a₂, x₂)) :=
               (glueRel_embA a'.tree b'.tree (ea.branch a₁, ea.mob a₁ x₁)
                 (ea.branch a₂, ea.mob a₂ x₂)).mpr (by simpa [preimageMap, br, mb, embA] using hrel)
             rcases ea.glue_symm (a₁, x₁) (a₂, x₂) (Or.inl hrel') with hg | hg
             · exact Or.inl ((glueRel_embA a.tree b.tree (a₁, x₁) (a₂, x₂)).mp hg)
             · exact Or.inr ((glueRel_embA a.tree b.tree (a₂, x₂) (a₁, x₁)).mp hg)
           · exact Or.inl (by
               rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
               · exfalso
                 refine Fin.addCases (motive := fun n =>
                   (embA a'.tree b'.tree (ea.branch a₁), ea.mob a₁ x₁) = (concatTree a'.tree b'.tree).bubbleNode n 0 →
                   (embB a'.tree b'.tree (eb.branch b₂), eb.mob b₂ x₂) = (concatTree a'.tree b'.tree).bubbleNode n 1 → False)
                   ?_ ?_ n (by simpa [preimageMap, br, mb, embA] using hn1) (by simpa [preimageMap, br, mb, embB] using hn2)
                 · intro n₀ _ h2; simp [concatTree] at h2
                   exact embA_ne_embB a'.tree b'.tree _ _ h2.1.symm
                 · intro n₁ h1 _; simp [concatTree] at h1
                   exact embA_ne_embB a'.tree b'.tree _ _ h1.1
               · right
                 have hi1' : (embA a'.tree b'.tree (ea.branch a₁), ea.mob a₁ x₁) =
                     (concatTree a'.tree b'.tree).posPoint i := by simpa [preimageMap, br, mb, embA] using hi1
                 have hi2' : (embB a'.tree b'.tree (eb.branch b₂), eb.mob b₂ x₂) =
                     (concatTree a'.tree b'.tree).negPoint ⟨i.val + 1, hi⟩ := by simpa [preimageMap, br, mb, embB] using hi2
                 clear hi1 hi2; revert hi hi1' hi2'
                 refine Fin.addCases (fun i₀ hi₀ h1 h2 => ?_) (fun i₁ _ h1 _ => ?_) i
                 · by_cases hlt : i₀.val + 1 < k₀
                   · exfalso
                     have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                         Fin.castAdd k₁ ⟨i₀.val + 1, hlt⟩ := Fin.ext rfl
                     rw [hidx] at h2
                     simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_castAdd,
                       Prod.mk.injEq] at h2
                     exact embA_ne_embB a'.tree b'.tree _ _ h2.1.symm
                   · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
                         Fin.natAdd k₀ ⟨0, by have := b.tree.one_le; omega⟩ := by ext; simp; omega
                     rw [hidx] at h2
                     simp only [concatTree, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint,
                       concatMain_castAdd, concatPosEnd_castAdd, concatMain_natAdd, concatNegEnd_natAdd,
                       Prod.mk.injEq, (embA_injective a'.tree b'.tree).eq_iff,
                       (embB_injective a'.tree b'.tree).eq_iff] at h1 h2
                     have ha1 : a₁ = a.tree.main i₀ := ea.branch.injective (h1.1.trans (ea.main_eq i₀).symm)
                     have hx1 : x₁ = a.tree.posEnd i₀ := (ea.mob a₁).injective (by rw [h1.2, ha1, ea.posEnd_eq])
                     have hb2 : b₂ = b.tree.main ⟨0, by have := b.tree.one_le; omega⟩ :=
                       eb.branch.injective (h2.1.trans (eb.main_eq _).symm)
                     have hx2 : x₂ = b.tree.negEnd ⟨0, by have := b.tree.one_le; omega⟩ :=
                       (eb.mob b₂).injective (by rw [h2.2, hb2, eb.negEnd_eq])
                     refine ⟨Fin.castAdd k₁ i₀, hi₀, ?_, ?_⟩
                     · rw [ha1, hx1]; simp only [concatTree, AN.FloerCylinderTree.posPoint,
                         concatMain_castAdd, concatPosEnd_castAdd]
                     · rw [hidx, hb2, hx2]; simp only [concatTree, AN.FloerCylinderTree.negPoint,
                         concatMain_natAdd, concatNegEnd_natAdd]
                 · exfalso
                   simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_natAdd,
                     Prod.mk.injEq] at h1
                   exact embA_ne_embB a'.tree b'.tree _ _ h1.1)
         · rcases emb_covers a.tree b.tree c₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
           · exfalso
             rcases hrel with ⟨n, hn1, hn2⟩ | ⟨i, hi, hi1, hi2⟩
             · refine Fin.addCases (motive := fun n =>
                 (embB a'.tree b'.tree (eb.branch b₁), eb.mob b₁ x₁) = (concatTree a'.tree b'.tree).bubbleNode n 0 →
                 (embA a'.tree b'.tree (ea.branch a₂), ea.mob a₂ x₂) = (concatTree a'.tree b'.tree).bubbleNode n 1 → False)
                 ?_ ?_ n (by simpa [preimageMap, br, mb, embB] using hn1) (by simpa [preimageMap, br, mb, embA] using hn2)
               · intro n₀ h1 _; simp [concatTree] at h1
                 exact embA_ne_embB a'.tree b'.tree _ _ h1.1.symm
               · intro n₁ _ h2; simp [concatTree] at h2
                 exact embA_ne_embB a'.tree b'.tree _ _ h2.1
             · have hi1' : (embB a'.tree b'.tree (eb.branch b₁), eb.mob b₁ x₁) =
                   (concatTree a'.tree b'.tree).posPoint i := by simpa [preimageMap, br, mb, embB] using hi1
               have hi2' : (embA a'.tree b'.tree (ea.branch a₂), ea.mob a₂ x₂) =
                   (concatTree a'.tree b'.tree).negPoint ⟨i.val + 1, hi⟩ := by simpa [preimageMap, br, mb, embA] using hi2
               clear hi1 hi2; revert hi hi1' hi2'
               refine Fin.addCases (fun i₀ _ h1 _ => ?_) (fun i₁ hi₁ _ h2 => ?_) i
               · simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_castAdd,
                   Prod.mk.injEq] at h1
                 exact embA_ne_embB a'.tree b'.tree _ _ h1.1.symm
               · have hlt : i₁.val + 1 < k₁ := by simp at hi₁; omega
                 have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, hi₁⟩ : Fin (k₀ + k₁)) =
                     Fin.natAdd k₀ ⟨i₁.val + 1, hlt⟩ := by ext; simp; omega
                 rw [hidx] at h2
                 simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_natAdd,
                   Prod.mk.injEq] at h2
                 exact embA_ne_embB a'.tree b'.tree _ _ h2.1
           · have hrel' : b'.tree.GlueRel (preimageMap eb.branch eb.mob (b₁, x₁))
                 (preimageMap eb.branch eb.mob (b₂, x₂)) :=
               (glueRel_embB a'.tree b'.tree (eb.branch b₁, eb.mob b₁ x₁)
                 (eb.branch b₂, eb.mob b₂ x₂)).mpr (by simpa [preimageMap, br, mb, embB] using hrel)
             rcases eb.glue_symm (b₁, x₁) (b₂, x₂) (Or.inl hrel') with hg | hg
             · exact Or.inl ((glueRel_embB a.tree b.tree (b₁, x₁) (b₂, x₂)).mp hg)
             · exact Or.inr ((glueRel_embB a.tree b.tree (b₂, x₂) (b₁, x₁)).mp hg)
       intro p₁ p₂ hrel
       rcases hrel with h | h
       · exact hdir p₁ p₂ h
       · exact (hdir p₂ p₁ h).symm)
  cylinder_eq := by
    intro i c hc x hx
    revert hc hx
    refine Fin.addCases (fun i₀ hc₀ hx₀ => ?_) (fun i₁ hc₁ hx₁ => ?_) i
    · rcases emb_covers a.tree b.tree c with ⟨a₀, rfl⟩ | ⟨b₀, rfl⟩
      · have ha₀ := Fin.castAdd_injective k₀ k₁ (by simpa [concatTraj, concatTree] using hc₀)
        simp only [concatTraj, concatTree, cylinderDomain_castAdd_embA] at hx₀
        simp only [concatTraj, concatTree, Equiv.coe_fn_mk]
        have h1 : Fin.addCases (fun x => embA a'.tree b'.tree (ea.branch x))
            (fun y => embB a'.tree b'.tree (eb.branch y)) (embA a.tree b.tree a₀) =
            embA a'.tree b'.tree (ea.branch a₀) := Fin.addCases_left a₀
        have h2 : Fin.addCases ea.mob eb.mob (embA a.tree b.tree a₀) = ea.mob a₀ :=
          Fin.addCases_left a₀
        rw [h1, h2, Fin.addCases_left, concatCylinder_castAdd_embA, concatCylinder_castAdd_embA]
        exact ea.cylinder_eq i₀ a₀ ha₀ x hx₀
      · exact absurd (by simpa [concatTraj, concatTree] using hc₀.symm) (castAdd_ne_natAdd _ _)
    · rcases emb_covers a.tree b.tree c with ⟨a₀, rfl⟩ | ⟨b₀, rfl⟩
      · exact absurd (by simpa [concatTraj, concatTree] using hc₁) (castAdd_ne_natAdd _ _)
      · have hb₀ := natAdd_inj (by simpa [concatTraj, concatTree] using hc₁)
        simp only [concatTraj, concatTree, cylinderDomain_natAdd_embB] at hx₁
        simp only [concatTraj, concatTree, Equiv.coe_fn_mk]
        have h1 : Fin.addCases (fun x => embA a'.tree b'.tree (ea.branch x))
            (fun y => embB a'.tree b'.tree (eb.branch y)) (embB a.tree b.tree b₀) =
            embB a'.tree b'.tree (eb.branch b₀) := Fin.addCases_right b₀
        have h2 : Fin.addCases ea.mob eb.mob (embB a.tree b.tree b₀) = eb.mob b₀ :=
          Fin.addCases_right b₀
        rw [h1, h2, Fin.addCases_right, concatCylinder_natAdd_embB, concatCylinder_natAdd_embB]
        exact eb.cylinder_eq i₁ b₀ hb₀ x hx₁
  line_rel := Fin.addCases
    (fun i₀ s => by simp [concatTraj, ea.line_rel i₀ s])
    (fun i₁ s => by simp [concatTraj, eb.line_rel i₁ s])
  vertex_rel := fun j => by
    simp only [concatTraj, concatLine, concatVertex]
    split_ifs with h
    · rw [ea.vertex_rel ⟨j.val, by omega⟩]
    · rw [eb.vertex_rel ⟨j.val - k₀, by omega⟩]
  map_eq := by
    intro i c hc x hx
    revert hc hx
    refine Fin.addCases (fun i₀ hc₀ hx₀ => ?_) (fun i₁ hc₁ hx₁ => ?_) i
    · rcases emb_covers a.tree b.tree c with ⟨a₀, rfl⟩ | ⟨b₀, rfl⟩
      · have ha₀ := Fin.castAdd_injective k₀ k₁ (by simpa [concatTraj, concatTree] using hc₀)
        simp only [concatTraj, concatTree, cylinderDomain_castAdd_embA] at hx₀
        simp only [concatTraj, concatBuilding, Equiv.coe_fn_mk]
        have h1 : Fin.addCases (fun x => embA a'.tree b'.tree (ea.branch x))
            (fun y => embB a'.tree b'.tree (eb.branch y)) (embA a.tree b.tree a₀) =
            embA a'.tree b'.tree (ea.branch a₀) := Fin.addCases_left a₀
        have h2 : Fin.addCases ea.mob eb.mob (embA a.tree b.tree a₀) = ea.mob a₀ :=
          Fin.addCases_left a₀
        rw [h1, h2, concatMap_castAdd_embA, concatMap_castAdd_embA]
        exact ea.map_eq i₀ a₀ ha₀ x hx₀
      · exact absurd (by simpa [concatTraj, concatTree] using hc₀.symm) (castAdd_ne_natAdd _ _)
    · rcases emb_covers a.tree b.tree c with ⟨a₀, rfl⟩ | ⟨b₀, rfl⟩
      · exact absurd (by simpa [concatTraj, concatTree] using hc₁) (castAdd_ne_natAdd _ _)
      · have hb₀ := natAdd_inj (by simpa [concatTraj, concatTree] using hc₁)
        simp only [concatTraj, concatTree, cylinderDomain_natAdd_embB] at hx₁
        simp only [concatTraj, concatBuilding, Equiv.coe_fn_mk]
        have h1 : Fin.addCases (fun x => embA a'.tree b'.tree (ea.branch x))
            (fun y => embB a'.tree b'.tree (eb.branch y)) (embB a.tree b.tree b₀) =
            embB a'.tree b'.tree (eb.branch b₀) := Fin.addCases_right b₀
        have h2 : Fin.addCases ea.mob eb.mob (embB a.tree b.tree b₀) = eb.mob b₀ :=
          Fin.addCases_right b₀
        rw [h1, h2, concatMap_natAdd_embB, concatMap_natAdd_embB]
        exact eb.map_eq i₁ b₀ hb₀ x hx₁
  orbit_rel := fun j => by
    by_cases h : j.val ≤ k₀
    · let j₀ : Fin (k₀ + 1) := ⟨j.val, by omega⟩
      have hj : Fin.castLE (by omega) j₀ = j := Fin.ext rfl
      rw [← hj]
      exact (concatOrbit_A h₀ h₁ he₀ he₁ hmid a.building b.building j₀).trans
        ((ea.orbit_rel j₀).trans (concatOrbit_A h₀ h₁ he₀ he₁ hmid a'.building b'.building j₀).symm)
    · let j₁ : Fin (k₁ + 1) := ⟨j.val - k₀, by omega⟩
      have hj : (⟨k₀ + j₁.val, by have := j₁.isLt; omega⟩ : Fin (k₀ + k₁ + 1)) = j := by
        ext; simp [j₁]; omega
      rw [← hj]
      exact (concatOrbit_B h₀ h₁ he₀ he₁ hmid hr a.building b.building j₁).trans
        ((eb.orbit_rel j₁).trans (concatOrbit_B h₀ h₁ he₀ he₁ hmid hr a'.building b'.building j₁).symm)

/-- The product map on moduli spaces `FloerModuli τ₀ γm₀ r₀ × FloerModuli τ₁ r₁ γp₁ → FloerModuli σ γm γp`. -/
def prodMap :
    FloerModuli τ₀ γm₀ r₀ × FloerModuli τ₁ r₁ γp₁ → FloerModuli σ γm γp :=
  Function.uncurry <| Quot.lift₂
    (fun (a : StableTrajectory τ₀ γm₀ r₀) (b : StableTrajectory τ₁ r₁ γp₁) =>
      StableTrajectory.mk (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a.1.2 b.1.2)
        (concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp a.2 b.2))
    (by
      intro a b₁ b₂ hb
      obtain ⟨⟨k₀, ta⟩, ha⟩ := a; obtain ⟨⟨k₁, tb₁⟩, hb₁⟩ := b₁; obtain ⟨⟨k₁', tb₂⟩, hb₂⟩ := b₂
      obtain ⟨hk, ⟨eb⟩⟩ := hb; dsimp only at hk; subst hk
      exact Quot.sound ⟨rfl, ⟨concatTraj_iso h₀ h₁ he₀ he₁ hmid hr hm hp
        (FloerTrajectory.Iso.refl ta) eb⟩⟩)
    (by
      intro a₁ a₂ b ha
      obtain ⟨⟨k₀, ta₁⟩, ha₁⟩ := a₁; obtain ⟨⟨k₀', ta₂⟩, ha₂⟩ := a₂; obtain ⟨⟨k₁, tb⟩, hb⟩ := b
      obtain ⟨hk, ⟨ea⟩⟩ := ha; dsimp only at hk; subst hk
      exact Quot.sound ⟨rfl, ⟨concatTraj_iso h₀ h₁ he₀ he₁ hmid hr hm hp
        ea (FloerTrajectory.Iso.refl tb)⟩⟩)

theorem prodMap_mk {k₀ k₁ : ℕ} (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (ha : a.IsStable)
    (b : FloerTrajectory τ₁ r₁ γp₁ k₁) (hb : b.IsStable) :
    prodMap h₀ h₁ he₀ he₁ hmid hr hm hp (StableTrajectory.mk a ha, StableTrajectory.mk b hb) =
      StableTrajectory.mk (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)
        (concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp ha hb) := rfl

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdIso
end
