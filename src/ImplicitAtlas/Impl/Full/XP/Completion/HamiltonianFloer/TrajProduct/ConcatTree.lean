import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree

/-!
# Concatenation of Floer cylinder trees (`ConcatTree`)

Given `T₀ : AN.FloerCylinderTree k₀` and `T₁ : AN.FloerCylinderTree k₁`, constructs the
concatenated cylinder tree `concatTree T₀ T₁ : AN.FloerCylinderTree (k₀ + k₁)`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree

section FinHelpers

theorem natAdd_inj {a b : ℕ} : Function.Injective (Fin.natAdd a : Fin b → Fin (a + b)) := by
  intro x y h; have hv := congrArg Fin.val h; simp only [Fin.coe_natAdd] at hv; exact Fin.ext (by omega)

theorem castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv; omega

end FinHelpers

section Defs

variable {k₀ k₁ : ℕ} (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)

def embA : T₀.Branch → Fin (T₀.nBranch + T₁.nBranch) := Fin.castAdd T₁.nBranch
def embB : T₁.Branch → Fin (T₀.nBranch + T₁.nBranch) := Fin.natAdd T₀.nBranch

theorem embA_injective : Function.Injective (embA T₀ T₁) := Fin.castAdd_injective _ _
theorem embB_injective : Function.Injective (embB T₀ T₁) := natAdd_inj
theorem embA_ne_embB (x : T₀.Branch) (y : T₁.Branch) : embA T₀ T₁ x ≠ embB T₀ T₁ y :=
  castAdd_ne_natAdd x y
theorem emb_covers (d : Fin (T₀.nBranch + T₁.nBranch)) :
    (∃ x, embA T₀ T₁ x = d) ∨ ∃ y, embB T₀ T₁ y = d :=
  Fin.addCases (fun x => Or.inl ⟨x, rfl⟩) (fun y => Or.inr ⟨y, rfl⟩) d

def concatPieceOf : Fin (T₀.nBranch + T₁.nBranch) → Fin (k₀ + k₁) :=
  Fin.addCases (fun c => Fin.castAdd k₁ (T₀.pieceOf c)) (fun c => Fin.natAdd k₀ (T₁.pieceOf c))

def concatMain : Fin (k₀ + k₁) → Fin (T₀.nBranch + T₁.nBranch) :=
  Fin.addCases (fun i => embA T₀ T₁ (T₀.main i)) (fun i => embB T₀ T₁ (T₁.main i))

def concatNegEnd : Fin (k₀ + k₁) → AN.RiemannSphere := Fin.addCases T₀.negEnd T₁.negEnd
def concatPosEnd : Fin (k₀ + k₁) → AN.RiemannSphere := Fin.addCases T₀.posEnd T₁.posEnd

def concatBubbleNode :
    Fin (T₀.nBubble + T₁.nBubble) → Fin 2 → Fin (T₀.nBranch + T₁.nBranch) × AN.RiemannSphere :=
  Fin.addCases
    (fun n s => (embA T₀ T₁ (T₀.bubbleNode n s).1, (T₀.bubbleNode n s).2))
    (fun n s => (embB T₀ T₁ (T₁.bubbleNode n s).1, (T₁.bubbleNode n s).2))

def concatCylinder :
    Fin (k₀ + k₁) → Fin (T₀.nBranch + T₁.nBranch) → AN.RiemannSphere → AN.Cylinder :=
  Fin.addCases
    (fun i => Fin.addCases (fun c x => T₀.cylinder i c x) (fun _ _ => default))
    (fun i => Fin.addCases (fun _ _ => default) (fun c x => T₁.cylinder i c x))

@[simp] theorem concatPieceOf_embA (c : T₀.Branch) :
    concatPieceOf T₀ T₁ (embA T₀ T₁ c) = Fin.castAdd k₁ (T₀.pieceOf c) := Fin.addCases_left c
@[simp] theorem concatPieceOf_embB (c : T₁.Branch) :
    concatPieceOf T₀ T₁ (embB T₀ T₁ c) = Fin.natAdd k₀ (T₁.pieceOf c) := Fin.addCases_right c
@[simp] theorem concatMain_castAdd (i : Fin k₀) :
    concatMain T₀ T₁ (Fin.castAdd k₁ i) = embA T₀ T₁ (T₀.main i) := Fin.addCases_left i
@[simp] theorem concatMain_natAdd (i : Fin k₁) :
    concatMain T₀ T₁ (Fin.natAdd k₀ i) = embB T₀ T₁ (T₁.main i) := Fin.addCases_right i
@[simp] theorem concatNegEnd_castAdd (i : Fin k₀) :
    concatNegEnd T₀ T₁ (Fin.castAdd k₁ i) = T₀.negEnd i := Fin.addCases_left i
@[simp] theorem concatNegEnd_natAdd (i : Fin k₁) :
    concatNegEnd T₀ T₁ (Fin.natAdd k₀ i) = T₁.negEnd i := Fin.addCases_right i
@[simp] theorem concatPosEnd_castAdd (i : Fin k₀) :
    concatPosEnd T₀ T₁ (Fin.castAdd k₁ i) = T₀.posEnd i := Fin.addCases_left i
@[simp] theorem concatPosEnd_natAdd (i : Fin k₁) :
    concatPosEnd T₀ T₁ (Fin.natAdd k₀ i) = T₁.posEnd i := Fin.addCases_right i

@[simp] theorem concatBubbleNode_castAdd (n : Fin T₀.nBubble) (s : Fin 2) :
    concatBubbleNode T₀ T₁ (Fin.castAdd T₁.nBubble n) s =
      (embA T₀ T₁ (T₀.bubbleNode n s).1, (T₀.bubbleNode n s).2) := by simp only [concatBubbleNode, Fin.addCases_left]
@[simp] theorem concatBubbleNode_natAdd (n : Fin T₁.nBubble) (s : Fin 2) :
    concatBubbleNode T₀ T₁ (Fin.natAdd T₀.nBubble n) s =
      (embB T₀ T₁ (T₁.bubbleNode n s).1, (T₁.bubbleNode n s).2) := by simp only [concatBubbleNode, Fin.addCases_right]
@[simp] theorem concatCylinder_castAdd_embA (i : Fin k₀) (c : T₀.Branch) (x : AN.RiemannSphere) :
    concatCylinder T₀ T₁ (Fin.castAdd k₁ i) (embA T₀ T₁ c) x = T₀.cylinder i c x := by
  simp only [concatCylinder, embA, Fin.addCases_left]
@[simp] theorem concatCylinder_natAdd_embB (i : Fin k₁) (c : T₁.Branch) (x : AN.RiemannSphere) :
    concatCylinder T₀ T₁ (Fin.natAdd k₀ i) (embB T₀ T₁ c) x = T₁.cylinder i c x := by
  simp only [concatCylinder, embB, Fin.addCases_right]

theorem cylinderDomain_castAdd_embA (i : Fin k₀) (c : T₀.Branch) :
    AN.cylinderDomain (concatMain T₀ T₁) (concatNegEnd T₀ T₁) (concatPosEnd T₀ T₁)
      (Fin.castAdd k₁ i) (embA T₀ T₁ c) = AN.cylinderDomain T₀.main T₀.negEnd T₀.posEnd i c := by
  unfold AN.cylinderDomain
  simp only [concatMain_castAdd, concatNegEnd_castAdd, concatPosEnd_castAdd, (embA_injective T₀ T₁).eq_iff]

theorem cylinderDomain_natAdd_embB (i : Fin k₁) (c : T₁.Branch) :
    AN.cylinderDomain (concatMain T₀ T₁) (concatNegEnd T₀ T₁) (concatPosEnd T₀ T₁)
      (Fin.natAdd k₀ i) (embB T₀ T₁ c) = AN.cylinderDomain T₁.main T₁.negEnd T₁.posEnd i c := by
  unfold AN.cylinderDomain
  simp only [concatMain_natAdd, concatNegEnd_natAdd, concatPosEnd_natAdd, (embB_injective T₀ T₁).eq_iff]

private theorem nodeAdjacency_embA {u v : T₀.Branch} (h : (AN.nodeAdjacency T₀.bubbleNode).Adj u v) :
    (AN.nodeAdjacency (concatBubbleNode T₀ T₁)).Adj (embA T₀ T₁ u) (embA T₀ T₁ v) := by
  simp only [AN.nodeAdjacency, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨fun heq => h.1 (embA_injective T₀ T₁ heq), ?_⟩
  rcases h.2 with ⟨n, hu, hv⟩ | ⟨n, hv, hu⟩
  · exact Or.inl ⟨Fin.castAdd T₁.nBubble n, by simp [hu], by simp [hv]⟩
  · exact Or.inr ⟨Fin.castAdd T₁.nBubble n, by simp [hv], by simp [hu]⟩

private theorem nodeAdjacency_embB {u v : T₁.Branch} (h : (AN.nodeAdjacency T₁.bubbleNode).Adj u v) :
    (AN.nodeAdjacency (concatBubbleNode T₀ T₁)).Adj (embB T₀ T₁ u) (embB T₀ T₁ v) := by
  simp only [AN.nodeAdjacency, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨fun heq => h.1 (embB_injective T₀ T₁ heq), ?_⟩
  rcases h.2 with ⟨n, hu, hv⟩ | ⟨n, hv, hu⟩
  · exact Or.inl ⟨Fin.natAdd T₀.nBubble n, by simp [hu], by simp [hv]⟩
  · exact Or.inr ⟨Fin.natAdd T₀.nBubble n, by simp [hv], by simp [hu]⟩

/-- Concatenation of two `FloerCylinderTree`s. -/
def concatTree : AN.FloerCylinderTree (k₀ + k₁) where
  one_le := by have := T₀.one_le; omega
  nBranch := T₀.nBranch + T₁.nBranch
  nBubble := T₀.nBubble + T₁.nBubble
  pieceOf := concatPieceOf T₀ T₁
  main := concatMain T₀ T₁
  main_piece := Fin.addCases
    (fun i => by simp [T₀.main_piece i]) (fun i => by simp [T₁.main_piece i])
  negEnd := concatNegEnd T₀ T₁
  posEnd := concatPosEnd T₀ T₁
  negEnd_ne_posEnd := Fin.addCases
    (fun i => by simpa using T₀.negEnd_ne_posEnd i)
    (fun i => by simpa using T₁.negEnd_ne_posEnd i)
  bubbleNode := concatBubbleNode T₀ T₁
  bubbleNode_piece := Fin.addCases
    (fun n => by simp [T₀.bubbleNode_piece n]) (fun n => by simp [T₁.bubbleNode_piece n])
  bubbleNode_injective := by
    rintro ⟨n₁, s₁⟩ ⟨n₂, s₂⟩
    refine Fin.addCases (motive := fun n₁ =>
      concatBubbleNode T₀ T₁ n₁ s₁ = concatBubbleNode T₀ T₁ n₂ s₂ → (n₁, s₁) = (n₂, s₂)) ?_ ?_ n₁
    · intro a₁
      refine Fin.addCases (motive := fun n₂ =>
        concatBubbleNode T₀ T₁ (Fin.castAdd T₁.nBubble a₁) s₁ =
          concatBubbleNode T₀ T₁ n₂ s₂ → (Fin.castAdd T₁.nBubble a₁, s₁) = (n₂, s₂)) ?_ ?_ n₂
      · intro a₂ h
        simp only [concatBubbleNode_castAdd, Prod.mk.injEq, (embA_injective T₀ T₁).eq_iff] at h
        have heq := T₀.bubbleNode_injective (a₁ := (a₁, s₁)) (a₂ := (a₂, s₂)) (Prod.ext h.1 h.2)
        cases heq; rfl
      · intro b₂ h
        simp only [concatBubbleNode_castAdd, concatBubbleNode_natAdd, Prod.mk.injEq] at h
        exact absurd h.1 (embA_ne_embB T₀ T₁ _ _)
    · intro b₁
      refine Fin.addCases (motive := fun n₂ =>
        concatBubbleNode T₀ T₁ (Fin.natAdd T₀.nBubble b₁) s₁ =
          concatBubbleNode T₀ T₁ n₂ s₂ → (Fin.natAdd T₀.nBubble b₁, s₁) = (n₂, s₂)) ?_ ?_ n₂
      · intro a₂ h
        simp only [concatBubbleNode_castAdd, concatBubbleNode_natAdd, Prod.mk.injEq] at h
        exact absurd h.1.symm (embA_ne_embB T₀ T₁ _ _)
      · intro b₂ h
        simp only [concatBubbleNode_natAdd, Prod.mk.injEq, (embB_injective T₀ T₁).eq_iff] at h
        have heq := T₁.bubbleNode_injective (a₁ := (b₁, s₁)) (a₂ := (b₂, s₂)) (Prod.ext h.1 h.2)
        cases heq; rfl
  ends_ne_bubbleNode := by
    intro i n s
    refine Fin.addCases (motive := fun i =>
      (concatMain T₀ T₁ i, concatNegEnd T₀ T₁ i) ≠ concatBubbleNode T₀ T₁ n s ∧
      (concatMain T₀ T₁ i, concatPosEnd T₀ T₁ i) ≠ concatBubbleNode T₀ T₁ n s) ?_ ?_ i
    · intro i₀
      refine Fin.addCases (motive := fun n =>
        (concatMain T₀ T₁ (Fin.castAdd k₁ i₀), concatNegEnd T₀ T₁ (Fin.castAdd k₁ i₀)) ≠
          concatBubbleNode T₀ T₁ n s ∧
        (concatMain T₀ T₁ (Fin.castAdd k₁ i₀), concatPosEnd T₀ T₁ (Fin.castAdd k₁ i₀)) ≠
          concatBubbleNode T₀ T₁ n s) ?_ ?_ n
      · intro n₀
        simp only [concatMain_castAdd, concatNegEnd_castAdd, concatPosEnd_castAdd,
          concatBubbleNode_castAdd, ne_eq, Prod.mk.injEq, (embA_injective T₀ T₁).eq_iff]
        have h := T₀.ends_ne_bubbleNode i₀ n₀ s
        exact ⟨fun h' => h.1 (Prod.ext h'.1 h'.2), fun h' => h.2 (Prod.ext h'.1 h'.2)⟩
      · intro n₁
        simp only [concatMain_castAdd, concatNegEnd_castAdd, concatPosEnd_castAdd,
          concatBubbleNode_natAdd, ne_eq, Prod.mk.injEq]
        exact ⟨fun h' => embA_ne_embB T₀ T₁ _ _ h'.1, fun h' => embA_ne_embB T₀ T₁ _ _ h'.1⟩
    · intro i₁
      refine Fin.addCases (motive := fun n =>
        (concatMain T₀ T₁ (Fin.natAdd k₀ i₁), concatNegEnd T₀ T₁ (Fin.natAdd k₀ i₁)) ≠
          concatBubbleNode T₀ T₁ n s ∧
        (concatMain T₀ T₁ (Fin.natAdd k₀ i₁), concatPosEnd T₀ T₁ (Fin.natAdd k₀ i₁)) ≠
          concatBubbleNode T₀ T₁ n s) ?_ ?_ n
      · intro n₀
        simp only [concatMain_natAdd, concatNegEnd_natAdd, concatPosEnd_natAdd,
          concatBubbleNode_castAdd, ne_eq, Prod.mk.injEq]
        exact ⟨fun h' => embA_ne_embB T₀ T₁ _ _ h'.1.symm,
          fun h' => embA_ne_embB T₀ T₁ _ _ h'.1.symm⟩
      · intro n₁
        simp only [concatMain_natAdd, concatNegEnd_natAdd, concatPosEnd_natAdd,
          concatBubbleNode_natAdd, ne_eq, Prod.mk.injEq, (embB_injective T₀ T₁).eq_iff]
        have h := T₁.ends_ne_bubbleNode i₁ n₁ s
        exact ⟨fun h' => h.1 (Prod.ext h'.1 h'.2), fun h' => h.2 (Prod.ext h'.1 h'.2)⟩
  piece_connected := by
    refine Fin.addCases ?_ ?_
    · intro i₀
      have hc := (SimpleGraph.connected_iff _).mp (T₀.piece_connected i₀)
      refine (SimpleGraph.connected_iff _).mpr ⟨fun u v => ?_,
        ⟨⟨embA T₀ T₁ (T₀.main i₀), by simp [T₀.main_piece]⟩⟩⟩
      rcases emb_covers T₀ T₁ u.1 with ⟨u₀, hu⟩ | ⟨u₁, hu⟩
      · rcases emb_covers T₀ T₁ v.1 with ⟨v₀, hv⟩ | ⟨v₁, hv⟩
        · have hu₀ : T₀.pieceOf u₀ = i₀ := Fin.castAdd_injective _ _
            (by have h : concatPieceOf T₀ T₁ u.1 = Fin.castAdd k₁ i₀ := u.2
                rw [← hu, concatPieceOf_embA] at h; exact h)
          have hv₀ : T₀.pieceOf v₀ = i₀ := Fin.castAdd_injective _ _
            (by have h : concatPieceOf T₀ T₁ v.1 = Fin.castAdd k₁ i₀ := v.2
                rw [← hv, concatPieceOf_embA] at h; exact h)
          obtain ⟨w⟩ := hc.1 ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩
          let f : ((AN.nodeAdjacency T₀.bubbleNode).induce {c | T₀.pieceOf c = i₀}) →g
              ((AN.nodeAdjacency (concatBubbleNode T₀ T₁)).induce
                {c | concatPieceOf T₀ T₁ c = Fin.castAdd k₁ i₀}) :=
            ⟨fun x => ⟨embA T₀ T₁ x.1, by change concatPieceOf T₀ T₁ (embA T₀ T₁ x.1) = _
                                          rw [concatPieceOf_embA, show T₀.pieceOf x.1 = i₀ from x.2]⟩,
              fun h => nodeAdjacency_embA T₀ T₁ h⟩
          have hw := w.map f
          rw [show f ⟨u₀, hu₀⟩ = u from Subtype.ext hu,
              show f ⟨v₀, hv₀⟩ = v from Subtype.ext hv] at hw
          exact ⟨hw⟩
        · exact absurd (by have h : concatPieceOf T₀ T₁ v.1 = Fin.castAdd k₁ i₀ := v.2
                           rw [← hv, concatPieceOf_embB] at h; exact h.symm) (castAdd_ne_natAdd _ _)
      · exact absurd (by have h : concatPieceOf T₀ T₁ u.1 = Fin.castAdd k₁ i₀ := u.2
                         rw [← hu, concatPieceOf_embB] at h; exact h.symm) (castAdd_ne_natAdd _ _)
    · intro i₁
      have hc := (SimpleGraph.connected_iff _).mp (T₁.piece_connected i₁)
      refine (SimpleGraph.connected_iff _).mpr ⟨fun u v => ?_,
        ⟨⟨embB T₀ T₁ (T₁.main i₁), by simp [T₁.main_piece]⟩⟩⟩
      rcases emb_covers T₀ T₁ u.1 with ⟨u₀, hu⟩ | ⟨u₁, hu⟩
      · exact absurd (by have h : concatPieceOf T₀ T₁ u.1 = Fin.natAdd k₀ i₁ := u.2
                         rw [← hu, concatPieceOf_embA] at h; exact h) (castAdd_ne_natAdd _ _)
      · rcases emb_covers T₀ T₁ v.1 with ⟨v₀, hv⟩ | ⟨v₁, hv⟩
        · exact absurd (by have h : concatPieceOf T₀ T₁ v.1 = Fin.natAdd k₀ i₁ := v.2
                           rw [← hv, concatPieceOf_embA] at h; exact h) (castAdd_ne_natAdd _ _)
        · have hu₁ : T₁.pieceOf u₁ = i₁ := natAdd_inj
            (by have h : concatPieceOf T₀ T₁ u.1 = Fin.natAdd k₀ i₁ := u.2
                rw [← hu, concatPieceOf_embB] at h; exact h)
          have hv₁ : T₁.pieceOf v₁ = i₁ := natAdd_inj
            (by have h : concatPieceOf T₀ T₁ v.1 = Fin.natAdd k₀ i₁ := v.2
                rw [← hv, concatPieceOf_embB] at h; exact h)
          obtain ⟨w⟩ := hc.1 ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩
          let f : ((AN.nodeAdjacency T₁.bubbleNode).induce {c | T₁.pieceOf c = i₁}) →g
              ((AN.nodeAdjacency (concatBubbleNode T₀ T₁)).induce
                {c | concatPieceOf T₀ T₁ c = Fin.natAdd k₀ i₁}) :=
            ⟨fun x => ⟨embB T₀ T₁ x.1, by change concatPieceOf T₀ T₁ (embB T₀ T₁ x.1) = _
                                          rw [concatPieceOf_embB, show T₁.pieceOf x.1 = i₁ from x.2]⟩,
              fun h => nodeAdjacency_embB T₀ T₁ h⟩
          have hw := w.map f
          rw [show f ⟨u₁, hu₁⟩ = u from Subtype.ext hu,
              show f ⟨v₁, hv₁⟩ = v from Subtype.ext hv] at hw
          exact ⟨hw⟩
  piece_card := by
    refine Fin.addCases ?_ ?_
    · intro i₀
      have hB : (Finset.univ.filter fun n : Fin (T₀.nBubble + T₁.nBubble) =>
            concatPieceOf T₀ T₁ (concatBubbleNode T₀ T₁ n 0).1 = Fin.castAdd k₁ i₀).card =
          (Finset.univ.filter fun n : Fin T₀.nBubble => T₀.pieceOf (T₀.bubbleNode n 0).1 = i₀).card := by
        symm; refine Finset.card_bij (fun n _ => Fin.castAdd T₁.nBubble n)
          (fun n hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢; simp [hn])
          (fun _ _ _ _ h => Fin.castAdd_injective _ _ h) (fun n hn => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        refine Fin.addCases (motive := fun n =>
          concatPieceOf T₀ T₁ (concatBubbleNode T₀ T₁ n 0).1 = Fin.castAdd k₁ i₀ →
          ∃ a, ∃ (_ : a ∈ Finset.univ.filter (fun n : Fin T₀.nBubble => T₀.pieceOf (T₀.bubbleNode n 0).1 = i₀)),
            Fin.castAdd T₁.nBubble a = n) ?_ ?_ n hn
        · intro n₀ hn₀; simp only [concatBubbleNode_castAdd, concatPieceOf_embA] at hn₀
          exact ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castAdd_injective _ _ hn₀⟩, rfl⟩
        · intro n₁ hn₁; simp only [concatBubbleNode_natAdd, concatPieceOf_embB] at hn₁
          exact absurd hn₁.symm (castAdd_ne_natAdd _ _)
      have hC : (Finset.univ.filter fun c : Fin (T₀.nBranch + T₁.nBranch) =>
            concatPieceOf T₀ T₁ c = Fin.castAdd k₁ i₀).card =
          (Finset.univ.filter fun c : Fin T₀.nBranch => T₀.pieceOf c = i₀).card := by
        symm; refine Finset.card_bij (fun c _ => embA T₀ T₁ c)
          (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; simp [hc])
          (fun _ _ _ _ h => embA_injective T₀ T₁ h) (fun c hc => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
        · simp only [concatPieceOf_embA] at hc
          exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castAdd_injective _ _ hc⟩, rfl⟩
        · simp only [concatPieceOf_embB] at hc; exact absurd hc.symm (castAdd_ne_natAdd _ _)
      rw [hB, hC]; exact T₀.piece_card i₀
    · intro i₁
      have hB : (Finset.univ.filter fun n : Fin (T₀.nBubble + T₁.nBubble) =>
            concatPieceOf T₀ T₁ (concatBubbleNode T₀ T₁ n 0).1 = Fin.natAdd k₀ i₁).card =
          (Finset.univ.filter fun n : Fin T₁.nBubble => T₁.pieceOf (T₁.bubbleNode n 0).1 = i₁).card := by
        symm; refine Finset.card_bij (fun n _ => Fin.natAdd T₀.nBubble n)
          (fun n hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢; simp [hn])
          (fun _ _ _ _ h => natAdd_inj h) (fun n hn => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        refine Fin.addCases (motive := fun n =>
          concatPieceOf T₀ T₁ (concatBubbleNode T₀ T₁ n 0).1 = Fin.natAdd k₀ i₁ →
          ∃ a, ∃ (_ : a ∈ Finset.univ.filter (fun n : Fin T₁.nBubble => T₁.pieceOf (T₁.bubbleNode n 0).1 = i₁)),
            Fin.natAdd T₀.nBubble a = n) ?_ ?_ n hn
        · intro n₀ hn₀; simp only [concatBubbleNode_castAdd, concatPieceOf_embA] at hn₀
          exact absurd hn₀ (castAdd_ne_natAdd _ _)
        · intro n₁ hn₁; simp only [concatBubbleNode_natAdd, concatPieceOf_embB] at hn₁
          exact ⟨n₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, natAdd_inj hn₁⟩, rfl⟩
      have hC : (Finset.univ.filter fun c : Fin (T₀.nBranch + T₁.nBranch) =>
            concatPieceOf T₀ T₁ c = Fin.natAdd k₀ i₁).card =
          (Finset.univ.filter fun c : Fin T₁.nBranch => T₁.pieceOf c = i₁).card := by
        symm; refine Finset.card_bij (fun c _ => embB T₀ T₁ c)
          (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; simp [hc])
          (fun _ _ _ _ h => embB_injective T₀ T₁ h) (fun c hc => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
        · simp only [concatPieceOf_embA] at hc; exact absurd hc (castAdd_ne_natAdd _ _)
        · simp only [concatPieceOf_embB] at hc
          exact ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, natAdd_inj hc⟩, rfl⟩
      rw [hB, hC]; exact T₁.piece_card i₁
  cylinder := concatCylinder T₀ T₁
  cylinder_holomorphic := by
    intro i c
    refine Fin.addCases (motive := fun i => concatPieceOf T₀ T₁ c = i →
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x => (concatCylinder T₀ T₁ i c x).coord)
        (AN.cylinderDomain (concatMain T₀ T₁) (concatNegEnd T₀ T₁) (concatPosEnd T₀ T₁) i c)) ?_ ?_ i
    · intro i₀ hpc₀
      rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
      · rw [cylinderDomain_castAdd_embA]
        have hc₀ : T₀.pieceOf c₀ = i₀ := Fin.castAdd_injective k₀ k₁ (by simpa using hpc₀)
        simpa only [concatCylinder_castAdd_embA] using T₀.cylinder_holomorphic i₀ c₀ hc₀
      · exact absurd (by simpa using hpc₀.symm) (castAdd_ne_natAdd _ _)
    · intro i₁ hpc₁
      rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
      · exact absurd (by simpa using hpc₁) (castAdd_ne_natAdd _ _)
      · rw [cylinderDomain_natAdd_embB]
        simpa only [concatCylinder_natAdd_embB] using
          T₁.cylinder_holomorphic i₁ c₁ (natAdd_inj (by simpa using hpc₁))
  cylinder_node := Fin.addCases
    (fun n₀ => by simp [T₀.cylinder_node n₀]) (fun n₁ => by simp [T₁.cylinder_node n₁])
  cylinder_main_bijective := by
    refine Fin.addCases (fun i₀ => ?_) (fun i₁ => ?_)
    · rw [concatMain_castAdd, concatNegEnd_castAdd, concatPosEnd_castAdd]
      simpa only [concatCylinder_castAdd_embA] using T₀.cylinder_main_bijective i₀
    · rw [concatMain_natAdd, concatNegEnd_natAdd, concatPosEnd_natAdd]
      simpa only [concatCylinder_natAdd_embB] using T₁.cylinder_main_bijective i₁
  cylinder_tendsto_neg := Fin.addCases
    (fun i₀ => by simpa [concatMain_castAdd, concatNegEnd_castAdd, concatCylinder_castAdd_embA] using T₀.cylinder_tendsto_neg i₀)
    (fun i₁ => by simpa [concatMain_natAdd, concatNegEnd_natAdd, concatCylinder_natAdd_embB] using T₁.cylinder_tendsto_neg i₁)
  cylinder_tendsto_pos := Fin.addCases
    (fun i₀ => by simpa [concatMain_castAdd, concatPosEnd_castAdd, concatCylinder_castAdd_embA] using T₀.cylinder_tendsto_pos i₀)
    (fun i₁ => by simpa [concatMain_natAdd, concatPosEnd_natAdd, concatCylinder_natAdd_embB] using T₁.cylinder_tendsto_pos i₁)

end Defs
end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree
end
