import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism

/-!
# Concatenation of Floer trajectories (`ProductMapStep`, Part 1)

Given matching simplex faces `e₀ : Face m₀ n`, `e₁ : Face m₁ n` with `IsFaceOf e₀ τ₀ σ`,
`IsFaceOf e₁ τ₁ σ`, `e₀ 0 = 0`, `e₁ (Fin.last m₁) = Fin.last n`, `e₀ (Fin.last m₀) = e₁ 0`,
and matching orbits `γm₀ ≍ γm`, `r₀ ≍ r₁`, `γp₁ ≍ γp`, constructs the concatenated Floer
trajectory `concatTraj`, proves `FloerTrajectory.ProductMatch`, preserves `IsStable`,
and descends to `prodModuliMap : FloerModuli τ₀ γm₀ r₀ × FloerModuli τ₁ r₁ γp₁ → FloerModuli σ γm γp`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct

/-! ### General simplex face inclusion coordinate formula -/

section SimplexFace

variable {m n : ℕ}

/-- Coordinate description of `AN.FloerSimplex.faceInclusion e` for an arbitrary face `e`
(without requiring `e (Fin.last m) = Fin.last n`). Every coordinate is either constant `0`,
constant `1`, or a coordinate projection of the input simplex. -/
theorem faceInclusion_apply_eq (e : AN.FloerSimplex.Face m n) (j : Fin n) :
    (∀ x : AN.FloerSimplex m, (AN.FloerSimplex.faceInclusion e x).val j = 0) ∨
    ∃ r₀ : Fin (m + 1), ∀ x : AN.FloerSimplex m,
      (AN.FloerSimplex.faceInclusion e x).val j = AN.FloerSimplex.tail x r₀ := by
  by_cases hne : (Finset.univ.filter fun r : Fin (m + 1) => n ≤ j.val + (e r).val).Nonempty
  · right
    let r₀ : Fin (m + 1) :=
      (Finset.univ.filter fun r : Fin (m + 1) => n ≤ j.val + (e r).val).min' hne
    refine ⟨r₀, fun x => ?_⟩
    have hr₀ : n ≤ j.val + (e r₀).val := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    change (AN.FloerSimplex.faceMap e x).val j = _
    simp only [AN.FloerSimplex.faceMap]
    apply le_antisymm
    · apply Finset.sup'_le
      intro r _
      dsimp only
      split_ifs with h
      · exact AN.FloerSimplex.tail_anti x
          (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact (AN.FloerSimplex.tail_bounds x _).1
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ r₀))
      dsimp only
      rw [if_pos hr₀]
  · left
    intro x
    change (AN.FloerSimplex.faceMap e x).val j = 0
    simp only [AN.FloerSimplex.faceMap]
    apply le_antisymm
    · apply Finset.sup'_le
      intro r _
      dsimp only
      have hnot : ¬ n ≤ j.val + (e r).val := fun hr =>
        hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
      rw [if_neg hnot]
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (m + 1))))
      dsimp only
      split_ifs with h
      · exact (AN.FloerSimplex.tail_bounds x _).1
      · exact le_rfl

/-- Continuity of `AN.FloerSimplex.faceInclusion e` for any face `e : Face m n`. -/
theorem continuous_faceInclusion (e : AN.FloerSimplex.Face m n) :
    Continuous (AN.FloerSimplex.faceInclusion e) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  change Continuous (fun x : AN.FloerSimplex m => (AN.FloerSimplex.faceInclusion e x).val j)
  rcases faceInclusion_apply_eq e j with h0 | ⟨r₀, hr₀⟩
  · have heq : (fun x : AN.FloerSimplex m => (AN.FloerSimplex.faceInclusion e x).val j) = fun _ => 0 :=
      funext h0
    rw [heq]
    exact continuous_const
  · have heq : (fun x : AN.FloerSimplex m => (AN.FloerSimplex.faceInclusion e x).val j) =
        fun x => AN.FloerSimplex.tail x r₀ :=
      funext hr₀
    rw [heq]
    unfold AN.FloerSimplex.tail
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_subtype_val

/-- Smoothness of a Morse flow line pushed forward along any face `e : Face m n`. -/
theorem faceInclusion_smooth (e : AN.FloerSimplex.Face m n) {k : ℕ}
    (p : AN.FloerMorsePath m k) (i : Fin k) :
    ContDiff ℝ ⊤ (fun s => (AN.FloerSimplex.faceInclusion e (p.line i s)).val) := by
  rw [contDiff_pi]
  intro j
  rcases faceInclusion_apply_eq e j with h0 | ⟨r₀, hr₀⟩
  · have heq : (fun s => (AN.FloerSimplex.faceInclusion e (p.line i s)).val j) = fun _ => 0 :=
      funext fun s => h0 (p.line i s)
    rw [heq]
    exact contDiff_const
  · have heq : (fun s => (AN.FloerSimplex.faceInclusion e (p.line i s)).val j) =
        fun s => AN.FloerSimplex.tail (p.line i s) r₀ :=
      funext fun s => hr₀ (p.line i s)
    rw [heq]
    unfold AN.FloerSimplex.tail
    split_ifs
    · exact contDiff_const
    · exact (contDiff_pi.mp (p.smooth i)) _

/-- Morse flow ODE for a flow line pushed forward along any face `e : Face m n`. -/
theorem faceInclusion_flow (e : AN.FloerSimplex.Face m n) {k : ℕ}
    (p : AN.FloerMorsePath m k) (i : Fin k) (s : ℝ) (j : Fin n) :
    HasDerivAt (fun t => (AN.FloerSimplex.faceInclusion e (p.line i t)).val j)
      (AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j) s := by
  rcases faceInclusion_apply_eq e j with h0 | ⟨r₀, hr₀⟩
  · have heq : (fun t => (AN.FloerSimplex.faceInclusion e (p.line i t)).val j) = fun _ => 0 :=
      funext fun t => h0 (p.line i t)
    have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j = 0 := by
      unfold AN.FloerSimplex.velocity
      rw [h0 (p.line i s), mul_zero, Real.sin_zero, mul_zero]
    rw [heq, hvel]
    exact hasDerivAt_const s (0 : ℝ)
  · have heq : (fun t => (AN.FloerSimplex.faceInclusion e (p.line i t)).val j) =
        fun t => AN.FloerSimplex.tail (p.line i t) r₀ :=
      funext fun t => hr₀ (p.line i t)
    rw [heq]
    unfold AN.FloerSimplex.tail
    split_ifs with h0
    · have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j = 0 := by
        unfold AN.FloerSimplex.velocity
        rw [hr₀ (p.line i s), AN.FloerSimplex.tail, dif_pos h0, mul_one, Real.sin_pi, mul_zero]
      rw [hvel]
      exact hasDerivAt_const s (1 : ℝ)
    · have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j =
          AN.FloerSimplex.velocity (p.line i s).val ⟨m - r₀.val, by omega⟩ := by
        unfold AN.FloerSimplex.velocity
        rw [hr₀ (p.line i s), AN.FloerSimplex.tail, dif_neg h0]
      rw [hvel]
      exact p.flow i s ⟨m - r₀.val, by omega⟩

end SimplexFace

/-! ### `Fin` sum helpers -/

section FinHelpers

theorem fin_castAdd_injective (a b : ℕ) : Function.Injective (Fin.castAdd b : Fin a → Fin (a + b)) :=
  fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simpa only [Fin.coe_castAdd] using hv)

theorem fin_natAdd_injective (a b : ℕ) : Function.Injective (Fin.natAdd a : Fin b → Fin (a + b)) :=
  fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; simp only [Fin.coe_natAdd] at hv; omega)

theorem fin_castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
  omega

theorem fin_add_cases {a b : ℕ} (x : Fin (a + b)) :
    (∃ i : Fin a, Fin.castAdd b i = x) ∨ (∃ j : Fin b, Fin.natAdd a j = x) := by
  by_cases h : x.val < a
  · left; exact ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · right; exact ⟨⟨x.val - a, by omega⟩, Fin.ext (by simp only [Fin.coe_natAdd]; omega)⟩

/-- Combining two `Fin` equivalences on a sum. -/
def finAddCongr {a₁ a₂ b₁ b₂ : ℕ} (eA : Fin a₁ ≃ Fin a₂) (eB : Fin b₁ ≃ Fin b₂) :
    Fin (a₁ + b₁) ≃ Fin (a₂ + b₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr eA eB).trans finSumFinEquiv)

@[simp] theorem finAddCongr_castAdd {a₁ a₂ b₁ b₂ : ℕ} (eA : Fin a₁ ≃ Fin a₂) (eB : Fin b₁ ≃ Fin b₂)
    (x : Fin a₁) :
    finAddCongr eA eB (Fin.castAdd b₁ x) = Fin.castAdd b₂ (eA x) := by
  unfold finAddCongr
  have h1 : finSumFinEquiv.symm (Fin.castAdd b₁ x) = (Sum.inl x : Fin a₁ ⊕ Fin b₁) := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
  simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

@[simp] theorem finAddCongr_natAdd {a₁ a₂ b₁ b₂ : ℕ} (eA : Fin a₁ ≃ Fin a₂) (eB : Fin b₁ ≃ Fin b₂)
    (y : Fin b₁) :
    finAddCongr eA eB (Fin.natAdd a₁ y) = Fin.natAdd a₂ (eB y) := by
  unfold finAddCongr
  have h1 : finSumFinEquiv.symm (Fin.natAdd a₁ y) = (Sum.inr y : Fin a₁ ⊕ Fin b₁) := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
  simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

end FinHelpers

/-! ### Concatenation of cylinder trees -/

section ConcatTree

variable {k₀ k₁ : ℕ}

/-- Embed branches of `T₀` into `Fin (T₀.nBranch + T₁.nBranch)`. -/
abbrev embBranchA (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    T₀.Branch → Fin (T₀.nBranch + T₁.nBranch) :=
  Fin.castAdd T₁.nBranch

/-- Embed branches of `T₁` into `Fin (T₀.nBranch + T₁.nBranch)`. -/
abbrev embBranchB (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    T₁.Branch → Fin (T₀.nBranch + T₁.nBranch) :=
  Fin.natAdd T₀.nBranch

/-- Auxiliary `pieceOf` for the concatenated cylinder tree. -/
def concatPieceOf (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    Fin (T₀.nBranch + T₁.nBranch) → Fin (k₀ + k₁) :=
  Fin.addCases (fun x => Fin.castAdd k₁ (T₀.pieceOf x)) (fun y => Fin.natAdd k₀ (T₁.pieceOf y))

/-- Auxiliary `main` for the concatenated cylinder tree. -/
def concatMain (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    Fin (k₀ + k₁) → Fin (T₀.nBranch + T₁.nBranch) :=
  Fin.addCases (fun i => Fin.castAdd T₁.nBranch (T₀.main i))
    (fun j => Fin.natAdd T₀.nBranch (T₁.main j))

/-- Auxiliary `negEnd` for the concatenated cylinder tree. -/
def concatNegEnd (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    Fin (k₀ + k₁) → AN.RiemannSphere :=
  Fin.addCases T₀.negEnd T₁.negEnd

/-- Auxiliary `posEnd` for the concatenated cylinder tree. -/
def concatPosEnd (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    Fin (k₀ + k₁) → AN.RiemannSphere :=
  Fin.addCases T₀.posEnd T₁.posEnd

/-- Auxiliary `bubbleNode` for the concatenated cylinder tree. -/
def concatBubbleNode (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    Fin (T₀.nBubble + T₁.nBubble) → Fin 2 → Fin (T₀.nBranch + T₁.nBranch) × AN.RiemannSphere :=
  Fin.addCases
    (fun na s => (Fin.castAdd T₁.nBranch (T₀.bubbleNode na s).1, (T₀.bubbleNode na s).2))
    (fun nb s => (Fin.natAdd T₀.nBranch (T₁.bubbleNode nb s).1, (T₁.bubbleNode nb s).2))

/-- Auxiliary `cylinder` for the concatenated cylinder tree. -/
def concatCylinder (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    Fin (k₀ + k₁) → Fin (T₀.nBranch + T₁.nBranch) → AN.RiemannSphere → AN.Cylinder :=
  Fin.addCases
    (fun i => Fin.addCases (fun x => T₀.cylinder i x) (fun _ _ => default))
    (fun j => Fin.addCases (fun _ _ => default) (fun y => T₁.cylinder j y))

@[simp] theorem concatPieceOf_embA (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (x : T₀.Branch) :
    concatPieceOf T₀ T₁ (Fin.castAdd T₁.nBranch x) = Fin.castAdd k₁ (T₀.pieceOf x) :=
  Fin.addCases_left x

@[simp] theorem concatPieceOf_embB (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (y : T₁.Branch) :
    concatPieceOf T₀ T₁ (Fin.natAdd T₀.nBranch y) = Fin.natAdd k₀ (T₁.pieceOf y) :=
  Fin.addCases_right y

@[simp] theorem concatMain_left (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (i : Fin k₀) :
    concatMain T₀ T₁ (Fin.castAdd k₁ i) = Fin.castAdd T₁.nBranch (T₀.main i) :=
  Fin.addCases_left i

@[simp] theorem concatMain_right (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (j : Fin k₁) :
    concatMain T₀ T₁ (Fin.natAdd k₀ j) = Fin.natAdd T₀.nBranch (T₁.main j) :=
  Fin.addCases_right j

@[simp] theorem concatNegEnd_left (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (i : Fin k₀) : concatNegEnd T₀ T₁ (Fin.castAdd k₁ i) = T₀.negEnd i :=
  Fin.addCases_left i

@[simp] theorem concatNegEnd_right (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (j : Fin k₁) : concatNegEnd T₀ T₁ (Fin.natAdd k₀ j) = T₁.negEnd j :=
  Fin.addCases_right j

@[simp] theorem concatPosEnd_left (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (i : Fin k₀) : concatPosEnd T₀ T₁ (Fin.castAdd k₁ i) = T₀.posEnd i :=
  Fin.addCases_left i

@[simp] theorem concatPosEnd_right (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (j : Fin k₁) : concatPosEnd T₀ T₁ (Fin.natAdd k₀ j) = T₁.posEnd j :=
  Fin.addCases_right j

@[simp] theorem concatBubbleNode_left (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (na : Fin T₀.nBubble) (s : Fin 2) :
    concatBubbleNode T₀ T₁ (Fin.castAdd T₁.nBubble na) s =
      (Fin.castAdd T₁.nBranch (T₀.bubbleNode na s).1, (T₀.bubbleNode na s).2) := by
  unfold concatBubbleNode
  rw [Fin.addCases_left]

@[simp] theorem concatBubbleNode_right (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (nb : Fin T₁.nBubble) (s : Fin 2) :
    concatBubbleNode T₀ T₁ (Fin.natAdd T₀.nBubble nb) s =
      (Fin.natAdd T₀.nBranch (T₁.bubbleNode nb s).1, (T₁.bubbleNode nb s).2) := by
  unfold concatBubbleNode
  rw [Fin.addCases_right]

@[simp] theorem concatCylinder_left_left (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (i : Fin k₀) (x : T₀.Branch) (z : AN.RiemannSphere) :
    concatCylinder T₀ T₁ (Fin.castAdd k₁ i) (Fin.castAdd T₁.nBranch x) z = T₀.cylinder i x z := by
  unfold concatCylinder
  rw [Fin.addCases_left, Fin.addCases_left]

@[simp] theorem concatCylinder_right_right (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (j : Fin k₁) (y : T₁.Branch) (z : AN.RiemannSphere) :
    concatCylinder T₀ T₁ (Fin.natAdd k₀ j) (Fin.natAdd T₀.nBranch y) z = T₁.cylinder j y z := by
  unfold concatCylinder
  rw [Fin.addCases_right, Fin.addCases_right]

theorem cylinderDomain_concat_left (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (i : Fin k₀) (x : T₀.Branch) :
    AN.cylinderDomain (concatMain T₀ T₁) (concatNegEnd T₀ T₁) (concatPosEnd T₀ T₁)
      (Fin.castAdd k₁ i) (Fin.castAdd T₁.nBranch x) =
      AN.cylinderDomain T₀.main T₀.negEnd T₀.posEnd i x := by
  unfold AN.cylinderDomain
  rw [concatMain_left, concatNegEnd_left, concatPosEnd_left]
  by_cases hx : x = T₀.main i
  · rw [if_pos (congrArg (Fin.castAdd T₁.nBranch) hx), if_pos hx]
  · rw [if_neg (fun h => hx (fin_castAdd_injective _ _ h)), if_neg hx]

theorem cylinderDomain_concat_right (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (j : Fin k₁) (y : T₁.Branch) :
    AN.cylinderDomain (concatMain T₀ T₁) (concatNegEnd T₀ T₁) (concatPosEnd T₀ T₁)
      (Fin.natAdd k₀ j) (Fin.natAdd T₀.nBranch y) =
      AN.cylinderDomain T₁.main T₁.negEnd T₁.posEnd j y := by
  unfold AN.cylinderDomain
  rw [concatMain_right, concatNegEnd_right, concatPosEnd_right]
  by_cases hy : y = T₁.main j
  · rw [if_pos (congrArg (Fin.natAdd T₀.nBranch) hy), if_pos hy]
  · rw [if_neg (fun h => hy (fin_natAdd_injective _ _ h)), if_neg hy]

/-- Concatenation of two `AN.FloerCylinderTree`s by gluing `T₀`'s positive end `q_{k₀}`
to `T₁`'s negative end `q_0`. -/
def concatTree (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁) :
    AN.FloerCylinderTree (k₀ + k₁) where
  one_le := by have := T₀.one_le; omega
  nBranch := T₀.nBranch + T₁.nBranch
  nBubble := T₀.nBubble + T₁.nBubble
  pieceOf := concatPieceOf T₀ T₁
  main := concatMain T₀ T₁
  main_piece i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · rw [concatMain_left, concatPieceOf_embA, T₀.main_piece]
    · rw [concatMain_right, concatPieceOf_embB, T₁.main_piece]
  negEnd := concatNegEnd T₀ T₁
  posEnd := concatPosEnd T₀ T₁
  negEnd_ne_posEnd i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · rw [concatNegEnd_left, concatPosEnd_left]; exact T₀.negEnd_ne_posEnd i₀
    · rw [concatNegEnd_right, concatPosEnd_right]; exact T₁.negEnd_ne_posEnd i₁
  bubbleNode := concatBubbleNode T₀ T₁
  bubbleNode_piece n := by
    rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
    · simp only [concatBubbleNode_left, concatPieceOf_embA, T₀.bubbleNode_piece]
    · simp only [concatBubbleNode_right, concatPieceOf_embB, T₁.bubbleNode_piece]
  bubbleNode_injective := by
    rintro ⟨n₁, s₁⟩ ⟨n₂, s₂⟩ h
    rcases fin_add_cases n₁ with ⟨na₁, rfl⟩ | ⟨nb₁, rfl⟩ <;>
    rcases fin_add_cases n₂ with ⟨na₂, rfl⟩ | ⟨nb₂, rfl⟩
    · simp only [concatBubbleNode_left, Prod.mk.injEq] at h
      have h1 : T₀.bubbleNode na₁ s₁ = T₀.bubbleNode na₂ s₂ :=
        Prod.ext (fin_castAdd_injective _ _ h.1) h.2
      have h2 := Prod.mk.inj (T₀.bubbleNode_injective (a₁ := (na₁, s₁)) (a₂ := (na₂, s₂)) h1)
      exact Prod.ext (congrArg (Fin.castAdd T₁.nBubble) h2.1) h2.2
    · simp only [concatBubbleNode_left, concatBubbleNode_right, Prod.mk.injEq] at h
      exact absurd h.1 (fin_castAdd_ne_natAdd _ _)
    · simp only [concatBubbleNode_left, concatBubbleNode_right, Prod.mk.injEq] at h
      exact absurd h.1.symm (fin_castAdd_ne_natAdd _ _)
    · simp only [concatBubbleNode_right, Prod.mk.injEq] at h
      have h1 : T₁.bubbleNode nb₁ s₁ = T₁.bubbleNode nb₂ s₂ :=
        Prod.ext (fin_natAdd_injective _ _ h.1) h.2
      have h2 := Prod.mk.inj (T₁.bubbleNode_injective (a₁ := (nb₁, s₁)) (a₂ := (nb₂, s₂)) h1)
      exact Prod.ext (congrArg (Fin.natAdd T₀.nBubble) h2.1) h2.2
  ends_ne_bubbleNode i n s := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
    · simp only [concatMain_left, concatNegEnd_left, concatPosEnd_left, concatBubbleNode_left]
      constructor <;> intro h
      · have hp := Prod.mk.inj h
        exact (T₀.ends_ne_bubbleNode i₀ na s).1 (Prod.ext (fin_castAdd_injective _ _ hp.1) hp.2)
      · have hp := Prod.mk.inj h
        exact (T₀.ends_ne_bubbleNode i₀ na s).2 (Prod.ext (fin_castAdd_injective _ _ hp.1) hp.2)
    · simp only [concatMain_left, concatNegEnd_left, concatPosEnd_left, concatBubbleNode_right]
      exact ⟨fun h => fin_castAdd_ne_natAdd _ _ (Prod.mk.inj h).1,
             fun h => fin_castAdd_ne_natAdd _ _ (Prod.mk.inj h).1⟩
    · simp only [concatMain_right, concatNegEnd_right, concatPosEnd_right, concatBubbleNode_left]
      exact ⟨fun h => fin_castAdd_ne_natAdd _ _ (Prod.mk.inj h).1.symm,
             fun h => fin_castAdd_ne_natAdd _ _ (Prod.mk.inj h).1.symm⟩
    · simp only [concatMain_right, concatNegEnd_right, concatPosEnd_right, concatBubbleNode_right]
      constructor <;> intro h
      · have hp := Prod.mk.inj h
        exact (T₁.ends_ne_bubbleNode i₁ nb s).1 (Prod.ext (fin_natAdd_injective _ _ hp.1) hp.2)
      · have hp := Prod.mk.inj h
        exact (T₁.ends_ne_bubbleNode i₁ nb s).2 (Prod.ext (fin_natAdd_injective _ _ hp.1) hp.2)
  piece_connected i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨Fin.castAdd T₁.nBranch (T₀.main i₀), by
          rw [Set.mem_setOf_eq, concatPieceOf_embA, T₀.main_piece]⟩⟩⟩
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      rcases fin_add_cases c₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩
      swap
      · simp only [Set.mem_setOf_eq, concatPieceOf_embB] at hc₁
        exact absurd hc₁.symm (fin_castAdd_ne_natAdd _ _)
      rcases fin_add_cases c₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
      swap
      · simp only [Set.mem_setOf_eq, concatPieceOf_embB] at hc₂
        exact absurd hc₂.symm (fin_castAdd_ne_natAdd _ _)
      have hx₁ : T₀.pieceOf x₁ = i₀ := fin_castAdd_injective k₀ k₁ (by simpa using hc₁)
      have hx₂ : T₀.pieceOf x₂ = i₀ := fin_castAdd_injective k₀ k₁ (by simpa using hc₂)
      obtain ⟨w⟩ := (T₀.piece_connected i₀) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      let f : {x : T₀.Branch // T₀.pieceOf x = i₀} →
          {c : Fin (T₀.nBranch + T₁.nBranch) // concatPieceOf T₀ T₁ c = Fin.castAdd k₁ i₀} :=
        fun u => ⟨Fin.castAdd T₁.nBranch u.1, by rw [concatPieceOf_embA, u.2]⟩
      have hf : ∀ u v, ((AN.nodeAdjacency T₀.bubbleNode).induce {x | T₀.pieceOf x = i₀}).Adj u v →
          ((AN.nodeAdjacency (concatBubbleNode T₀ T₁)).induce
            {c | concatPieceOf T₀ T₁ c = Fin.castAdd k₁ i₀}).Adj (f u) (f v) := by
        intro u v hadj
        rcases hadj with ⟨hne, ⟨na, h1, h2⟩ | ⟨na, h1, h2⟩⟩
        · refine ⟨fun h => hne (fin_castAdd_injective _ _ h), Or.inl ⟨Fin.castAdd T₁.nBubble na, ?_, ?_⟩⟩
          · rw [concatBubbleNode_left]; exact congrArg (Fin.castAdd T₁.nBranch) h1
          · rw [concatBubbleNode_left]; exact congrArg (Fin.castAdd T₁.nBranch) h2
        · refine ⟨fun h => hne (fin_castAdd_injective _ _ h), Or.inr ⟨Fin.castAdd T₁.nBubble na, ?_, ?_⟩⟩
          · rw [concatBubbleNode_left]; exact congrArg (Fin.castAdd T₁.nBranch) h1
          · rw [concatBubbleNode_left]; exact congrArg (Fin.castAdd T₁.nBranch) h2
      exact ⟨w.map ⟨f, fun {_ _} => hf _ _⟩⟩
    · refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨Fin.natAdd T₀.nBranch (T₁.main i₁), by
          rw [Set.mem_setOf_eq, concatPieceOf_embB, T₁.main_piece]⟩⟩⟩
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      rcases fin_add_cases c₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩
      · simp only [Set.mem_setOf_eq, concatPieceOf_embA] at hc₁
        exact absurd hc₁ (fin_castAdd_ne_natAdd _ _)
      rcases fin_add_cases c₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
      · simp only [Set.mem_setOf_eq, concatPieceOf_embA] at hc₂
        exact absurd hc₂ (fin_castAdd_ne_natAdd _ _)
      have hy₁ : T₁.pieceOf y₁ = i₁ := fin_natAdd_injective k₀ k₁ (by simpa using hc₁)
      have hy₂ : T₁.pieceOf y₂ = i₁ := fin_natAdd_injective k₀ k₁ (by simpa using hc₂)
      obtain ⟨w⟩ := (T₁.piece_connected i₁) ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
      let f : {y : T₁.Branch // T₁.pieceOf y = i₁} →
          {c : Fin (T₀.nBranch + T₁.nBranch) // concatPieceOf T₀ T₁ c = Fin.natAdd k₀ i₁} :=
        fun u => ⟨Fin.natAdd T₀.nBranch u.1, by rw [concatPieceOf_embB, u.2]⟩
      have hf : ∀ u v, ((AN.nodeAdjacency T₁.bubbleNode).induce {y | T₁.pieceOf y = i₁}).Adj u v →
          ((AN.nodeAdjacency (concatBubbleNode T₀ T₁)).induce
            {c | concatPieceOf T₀ T₁ c = Fin.natAdd k₀ i₁}).Adj (f u) (f v) := by
        intro u v hadj
        rcases hadj with ⟨hne, ⟨nb, h1, h2⟩ | ⟨nb, h1, h2⟩⟩
        · refine ⟨fun h => hne (fin_natAdd_injective _ _ h), Or.inl ⟨Fin.natAdd T₀.nBubble nb, ?_, ?_⟩⟩
          · rw [concatBubbleNode_right]; exact congrArg (Fin.natAdd T₀.nBranch) h1
          · rw [concatBubbleNode_right]; exact congrArg (Fin.natAdd T₀.nBranch) h2
        · refine ⟨fun h => hne (fin_natAdd_injective _ _ h), Or.inr ⟨Fin.natAdd T₀.nBubble nb, ?_, ?_⟩⟩
          · rw [concatBubbleNode_right]; exact congrArg (Fin.natAdd T₀.nBranch) h1
          · rw [concatBubbleNode_right]; exact congrArg (Fin.natAdd T₀.nBranch) h2
      exact ⟨w.map ⟨f, fun {_ _} => hf _ _⟩⟩
  piece_card i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · have h1 : (Finset.univ.filter fun n : Fin (T₀.nBubble + T₁.nBubble) =>
          concatPieceOf T₀ T₁ (concatBubbleNode T₀ T₁ n 0).1 = Fin.castAdd k₁ i₀).card =
          (Finset.univ.filter fun na : Fin T₀.nBubble => T₀.pieceOf (T₀.bubbleNode na 0).1 = i₀).card := by
        refine Finset.card_bij (fun n hn => ⟨n.val, by
          rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
          · exact na.isLt
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatBubbleNode_right,
              concatPieceOf_embB] at hn
            exact absurd hn.symm (fin_castAdd_ne_natAdd _ _)⟩) ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
          rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
          · simp only [concatBubbleNode_left, concatPieceOf_embA] at hn
            exact fin_castAdd_injective k₀ k₁ hn
          · simp only [concatBubbleNode_right, concatPieceOf_embB] at hn
            exact absurd hn.symm (fin_castAdd_ne_natAdd _ _)
        · intro n₁ _ n₂ _ h
          dsimp only at h
          exact Fin.ext (Fin.mk.inj h)
        · intro na hna
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hna
          refine ⟨Fin.castAdd T₁.nBubble na, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatBubbleNode_left,
            concatPieceOf_embA, hna]
      have h2 : (Finset.univ.filter fun c : Fin (T₀.nBranch + T₁.nBranch) =>
          concatPieceOf T₀ T₁ c = Fin.castAdd k₁ i₀).card =
          (Finset.univ.filter fun x : T₀.Branch => T₀.pieceOf x = i₀).card := by
        refine Finset.card_bij (fun c hc => ⟨c.val, by
          rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · exact x.isLt
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatPieceOf_embB] at hc
            exact absurd hc.symm (fin_castAdd_ne_natAdd _ _)⟩) ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · simp only [concatPieceOf_embA] at hc
            exact fin_castAdd_injective k₀ k₁ hc
          · simp only [concatPieceOf_embB] at hc
            exact absurd hc.symm (fin_castAdd_ne_natAdd _ _)
        · intro c₁ _ c₂ _ h
          dsimp only at h
          exact Fin.ext (Fin.mk.inj h)
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨Fin.castAdd T₁.nBranch x, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatPieceOf_embA, hx]
      rw [h1, h2]
      exact T₀.piece_card i₀
    · have h1 : (Finset.univ.filter fun n : Fin (T₀.nBubble + T₁.nBubble) =>
          concatPieceOf T₀ T₁ (concatBubbleNode T₀ T₁ n 0).1 = Fin.natAdd k₀ i₁).card =
          (Finset.univ.filter fun nb : Fin T₁.nBubble => T₁.pieceOf (T₁.bubbleNode nb 0).1 = i₁).card := by
        refine Finset.card_bij (fun n hn => ⟨n.val - T₀.nBubble, by
          rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatBubbleNode_left,
              concatPieceOf_embA] at hn
            exact absurd hn (fin_castAdd_ne_natAdd _ _)
          · simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]; exact nb.isLt⟩) ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
          rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
          · simp only [concatBubbleNode_left, concatPieceOf_embA] at hn
            exact absurd hn (fin_castAdd_ne_natAdd _ _)
          · simp only [concatBubbleNode_right, concatPieceOf_embB] at hn
            have hnb : (⟨(Fin.natAdd T₀.nBubble nb).val - T₀.nBubble, by
                simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]; exact nb.isLt⟩ : Fin T₁.nBubble) = nb :=
              Fin.ext (by simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left])
            rw [hnb]
            exact fin_natAdd_injective k₀ k₁ hn
        · intro n₁ hn₁ n₂ hn₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
          rcases fin_add_cases n₁ with ⟨na₁, rfl⟩ | ⟨nb₁, rfl⟩
          · simp only [concatBubbleNode_left, concatPieceOf_embA] at hn₁
            exact absurd hn₁ (fin_castAdd_ne_natAdd _ _)
          rcases fin_add_cases n₂ with ⟨na₂, rfl⟩ | ⟨nb₂, rfl⟩
          · simp only [concatBubbleNode_left, concatPieceOf_embA] at hn₂
            exact absurd hn₂ (fin_castAdd_ne_natAdd _ _)
          have hv := congrArg Fin.val h
          simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left] at hv
          exact congrArg (Fin.natAdd T₀.nBubble) (Fin.ext hv)
        · intro nb hnb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnb
          refine ⟨Fin.natAdd T₀.nBubble nb, ?_, Fin.ext (by simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left])⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatBubbleNode_right,
            concatPieceOf_embB, hnb]
      have h2 : (Finset.univ.filter fun c : Fin (T₀.nBranch + T₁.nBranch) =>
          concatPieceOf T₀ T₁ c = Fin.natAdd k₀ i₁).card =
          (Finset.univ.filter fun y : T₁.Branch => T₁.pieceOf y = i₁).card := by
        refine Finset.card_bij (fun c hc => ⟨c.val - T₀.nBranch, by
          rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatPieceOf_embA] at hc
            exact absurd hc (fin_castAdd_ne_natAdd _ _)
          · simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]; exact y.isLt⟩) ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · simp only [concatPieceOf_embA] at hc
            exact absurd hc (fin_castAdd_ne_natAdd _ _)
          · simp only [concatPieceOf_embB] at hc
            have hy : (⟨(Fin.natAdd T₀.nBranch y).val - T₀.nBranch, by
                simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]; exact y.isLt⟩ : T₁.Branch) = y :=
              Fin.ext (by simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left])
            rw [hy]
            exact fin_natAdd_injective k₀ k₁ hc
        · intro c₁ hc₁ c₂ hc₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          rcases fin_add_cases c₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩
          · simp only [concatPieceOf_embA] at hc₁
            exact absurd hc₁ (fin_castAdd_ne_natAdd _ _)
          rcases fin_add_cases c₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
          · simp only [concatPieceOf_embA] at hc₂
            exact absurd hc₂ (fin_castAdd_ne_natAdd _ _)
          have hv := congrArg Fin.val h
          simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left] at hv
          exact congrArg (Fin.natAdd T₀.nBranch) (Fin.ext hv)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨Fin.natAdd T₀.nBranch y, ?_, Fin.ext (by simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left])⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatPieceOf_embB, hy]
      rw [h1, h2]
      exact T₁.piece_card i₁
  cylinder := concatCylinder T₀ T₁
  cylinder_holomorphic i c hc := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : T₀.pieceOf x = i₀ := fin_castAdd_injective k₀ k₁ (by simpa using hc)
      rw [cylinderDomain_concat_left]
      have hfun : (fun z => (concatCylinder T₀ T₁ (Fin.castAdd k₁ i₀) (Fin.castAdd T₁.nBranch x) z).coord) =
          fun z => (T₀.cylinder i₀ x z).coord := funext fun z => by rw [concatCylinder_left_left]
      rw [hfun]
      exact T₀.cylinder_holomorphic i₀ x hx
    · simp only [concatPieceOf_embB] at hc
      exact absurd hc.symm (fin_castAdd_ne_natAdd _ _)
    · simp only [concatPieceOf_embA] at hc
      exact absurd hc (fin_castAdd_ne_natAdd _ _)
    · have hy : T₁.pieceOf y = i₁ := fin_natAdd_injective k₀ k₁ (by simpa using hc)
      rw [cylinderDomain_concat_right]
      have hfun : (fun z => (concatCylinder T₀ T₁ (Fin.natAdd k₀ i₁) (Fin.natAdd T₀.nBranch y) z).coord) =
          fun z => (T₁.cylinder i₁ y z).coord := funext fun z => by rw [concatCylinder_right_right]
      rw [hfun]
      exact T₁.cylinder_holomorphic i₁ y hy
  cylinder_node n := by
    rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
    · simp only [concatBubbleNode_left, concatPieceOf_embA, concatCylinder_left_left]
      exact T₀.cylinder_node na
    · simp only [concatBubbleNode_right, concatPieceOf_embB, concatCylinder_right_right]
      exact T₁.cylinder_node nb
  cylinder_main_bijective i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · rw [concatMain_left, concatNegEnd_left, concatPosEnd_left]
      have hfun : (fun (x : {x : AN.RiemannSphere // x ≠ T₀.negEnd i₀ ∧ x ≠ T₀.posEnd i₀}) =>
          concatCylinder T₀ T₁ (Fin.castAdd k₁ i₀) (Fin.castAdd T₁.nBranch (T₀.main i₀)) x.1) =
          fun x => T₀.cylinder i₀ (T₀.main i₀) x.1 :=
        funext fun x => concatCylinder_left_left T₀ T₁ i₀ (T₀.main i₀) x.1
      rw [hfun]
      exact T₀.cylinder_main_bijective i₀
    · rw [concatMain_right, concatNegEnd_right, concatPosEnd_right]
      have hfun : (fun (x : {x : AN.RiemannSphere // x ≠ T₁.negEnd i₁ ∧ x ≠ T₁.posEnd i₁}) =>
          concatCylinder T₀ T₁ (Fin.natAdd k₀ i₁) (Fin.natAdd T₀.nBranch (T₁.main i₁)) x.1) =
          fun x => T₁.cylinder i₁ (T₁.main i₁) x.1 :=
        funext fun x => concatCylinder_right_right T₀ T₁ i₁ (T₁.main i₁) x.1
      rw [hfun]
      exact T₁.cylinder_main_bijective i₁
  cylinder_tendsto_neg i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · simp only [concatMain_left, concatNegEnd_left, concatCylinder_left_left]
      exact T₀.cylinder_tendsto_neg i₀
    · simp only [concatMain_right, concatNegEnd_right, concatCylinder_right_right]
      exact T₁.cylinder_tendsto_neg i₁
  cylinder_tendsto_pos i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · simp only [concatMain_left, concatPosEnd_left, concatCylinder_left_left]
      exact T₀.cylinder_tendsto_pos i₀
    · simp only [concatMain_right, concatPosEnd_right, concatCylinder_right_right]
      exact T₁.cylinder_tendsto_pos i₁

theorem concatTree_glueA (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (x y : T₀.Preimage) :
    T₀.GlueRel x y ↔
      (concatTree T₀ T₁).GlueRel (Fin.castAdd T₁.nBranch x.1, x.2)
        (Fin.castAdd T₁.nBranch y.1, y.2) := by
  constructor
  · rintro (⟨na, hx, hy⟩ | ⟨i₀, hi₀, hx, hy⟩)
    · left
      refine ⟨Fin.castAdd T₁.nBubble na, ?_, ?_⟩
      · change _ = concatBubbleNode T₀ T₁ _ _
        rw [concatBubbleNode_left, ← hx]
      · change _ = concatBubbleNode T₀ T₁ _ _
        rw [concatBubbleNode_left, ← hy]
    · right
      refine ⟨Fin.castAdd k₁ i₀, by simp only [Fin.coe_castAdd]; omega, ?_, ?_⟩
      · change (Fin.castAdd T₁.nBranch x.1, x.2) =
          (concatMain T₀ T₁ (Fin.castAdd k₁ i₀), concatPosEnd T₀ T₁ (Fin.castAdd k₁ i₀))
        rw [concatMain_left, concatPosEnd_left, hx]; rfl
      · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, by simp only [Fin.coe_castAdd]; omega⟩ : Fin (k₀ + k₁)) =
            Fin.castAdd k₁ ⟨i₀.val + 1, hi₀⟩ := Fin.ext rfl
        change (Fin.castAdd T₁.nBranch y.1, y.2) = (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _)
        rw [hidx, concatMain_left, concatNegEnd_left, hy]; rfl
  · rintro (⟨n, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
    · rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
      · left
        change (Fin.castAdd T₁.nBranch x.1, x.2) = concatBubbleNode T₀ T₁ _ _ at hx
        change (Fin.castAdd T₁.nBranch y.1, y.2) = concatBubbleNode T₀ T₁ _ _ at hy
        rw [concatBubbleNode_left] at hx hy
        have hx' := Prod.mk.inj hx
        have hy' := Prod.mk.inj hy
        exact ⟨na, Prod.ext (fin_castAdd_injective _ _ hx'.1) hx'.2,
                   Prod.ext (fin_castAdd_injective _ _ hy'.1) hy'.2⟩
      · change (Fin.castAdd T₁.nBranch x.1, x.2) = concatBubbleNode T₀ T₁ _ _ at hx
        rw [concatBubbleNode_right] at hx
        exact absurd (Prod.mk.inj hx).1 (fin_castAdd_ne_natAdd _ _)
    · rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
      · by_cases hi₀ : i₀.val + 1 < k₀
        · right
          have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi⟩ : Fin (k₀ + k₁)) =
              Fin.castAdd k₁ ⟨i₀.val + 1, hi₀⟩ := Fin.ext rfl
          change (Fin.castAdd T₁.nBranch x.1, x.2) =
            (concatMain T₀ T₁ (Fin.castAdd k₁ i₀), concatPosEnd T₀ T₁ (Fin.castAdd k₁ i₀)) at hx
          change (Fin.castAdd T₁.nBranch y.1, y.2) =
            (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _) at hy
          rw [concatMain_left, concatPosEnd_left] at hx
          rw [hidx, concatMain_left, concatNegEnd_left] at hy
          have hx' := Prod.mk.inj hx
          have hy' := Prod.mk.inj hy
          exact ⟨i₀, hi₀, Prod.ext (fin_castAdd_injective _ _ hx'.1) hx'.2,
                          Prod.ext (fin_castAdd_injective _ _ hy'.1) hy'.2⟩
        · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi⟩ : Fin (k₀ + k₁)) =
              Fin.natAdd k₀ ⟨0, by have := T₁.one_le; omega⟩ := by
            apply Fin.ext; simp only [Fin.coe_castAdd, Fin.coe_natAdd]; omega
          change (Fin.castAdd T₁.nBranch y.1, y.2) =
            (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _) at hy
          rw [hidx, concatMain_right] at hy
          exact absurd (Prod.mk.inj hy).1 (fin_castAdd_ne_natAdd _ _)
      · change (Fin.castAdd T₁.nBranch x.1, x.2) =
          (concatMain T₀ T₁ (Fin.natAdd k₀ i₁), concatPosEnd T₀ T₁ (Fin.natAdd k₀ i₁)) at hx
        rw [concatMain_right] at hx
        exact absurd (Prod.mk.inj hx).1 (fin_castAdd_ne_natAdd _ _)

theorem concatTree_glueB (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (x y : T₁.Preimage) :
    T₁.GlueRel x y ↔
      (concatTree T₀ T₁).GlueRel (Fin.natAdd T₀.nBranch x.1, x.2)
        (Fin.natAdd T₀.nBranch y.1, y.2) := by
  constructor
  · rintro (⟨nb, hx, hy⟩ | ⟨i₁, hi₁, hx, hy⟩)
    · left
      refine ⟨Fin.natAdd T₀.nBubble nb, ?_, ?_⟩
      · change _ = concatBubbleNode T₀ T₁ _ _
        rw [concatBubbleNode_right, ← hx]
      · change _ = concatBubbleNode T₀ T₁ _ _
        rw [concatBubbleNode_right, ← hy]
    · right
      refine ⟨Fin.natAdd k₀ i₁, by simp only [Fin.coe_natAdd]; omega, ?_, ?_⟩
      · change (Fin.natAdd T₀.nBranch x.1, x.2) =
          (concatMain T₀ T₁ (Fin.natAdd k₀ i₁), concatPosEnd T₀ T₁ (Fin.natAdd k₀ i₁))
        rw [concatMain_right, concatPosEnd_right, hx]; rfl
      · have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, by simp only [Fin.coe_natAdd]; omega⟩ : Fin (k₀ + k₁)) =
            Fin.natAdd k₀ ⟨i₁.val + 1, hi₁⟩ := Fin.ext (by simp only [Fin.coe_natAdd]; omega)
        change (Fin.natAdd T₀.nBranch y.1, y.2) = (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _)
        rw [hidx, concatMain_right, concatNegEnd_right, hy]; rfl
  · rintro (⟨n, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
    · rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
      · change (Fin.natAdd T₀.nBranch x.1, x.2) = concatBubbleNode T₀ T₁ _ _ at hx
        rw [concatBubbleNode_left] at hx
        exact absurd (Prod.mk.inj hx).1.symm (fin_castAdd_ne_natAdd _ _)
      · left
        change (Fin.natAdd T₀.nBranch x.1, x.2) = concatBubbleNode T₀ T₁ _ _ at hx
        change (Fin.natAdd T₀.nBranch y.1, y.2) = concatBubbleNode T₀ T₁ _ _ at hy
        rw [concatBubbleNode_right] at hx hy
        have hx' := Prod.mk.inj hx
        have hy' := Prod.mk.inj hy
        exact ⟨nb, Prod.ext (fin_natAdd_injective _ _ hx'.1) hx'.2,
                   Prod.ext (fin_natAdd_injective _ _ hy'.1) hy'.2⟩
    · rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
      · change (Fin.natAdd T₀.nBranch x.1, x.2) =
          (concatMain T₀ T₁ (Fin.castAdd k₁ i₀), concatPosEnd T₀ T₁ (Fin.castAdd k₁ i₀)) at hx
        rw [concatMain_left] at hx
        exact absurd (Prod.mk.inj hx).1.symm (fin_castAdd_ne_natAdd _ _)
      · right
        have hi₁ : i₁.val + 1 < k₁ := by simp only [Fin.coe_natAdd] at hi; omega
        have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, hi⟩ : Fin (k₀ + k₁)) =
            Fin.natAdd k₀ ⟨i₁.val + 1, hi₁⟩ := Fin.ext (by simp only [Fin.coe_natAdd]; omega)
        change (Fin.natAdd T₀.nBranch x.1, x.2) =
          (concatMain T₀ T₁ (Fin.natAdd k₀ i₁), concatPosEnd T₀ T₁ (Fin.natAdd k₀ i₁)) at hx
        change (Fin.natAdd T₀.nBranch y.1, y.2) =
          (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _) at hy
        rw [concatMain_right, concatPosEnd_right] at hx
        rw [hidx, concatMain_right, concatNegEnd_right] at hy
        have hx' := Prod.mk.inj hx
        have hy' := Prod.mk.inj hy
        exact ⟨i₁, hi₁, Prod.ext (fin_natAdd_injective _ _ hx'.1) hx'.2,
                        Prod.ext (fin_natAdd_injective _ _ hy'.1) hy'.2⟩

/-- Classification of `GlueRel` on `concatTree T₀ T₁` across the junction: the only cross-side
gluing pair is `(posPoint (k₀ - 1), negPoint k₀)`. -/
theorem concatTree_glue_cross (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (x : T₀.Preimage) (y : T₁.Preimage) :
    (concatTree T₀ T₁).GlueRel (Fin.castAdd T₁.nBranch x.1, x.2) (Fin.natAdd T₀.nBranch y.1, y.2) ↔
      x = T₀.posPoint ⟨k₀ - 1, by have := T₀.one_le; omega⟩ ∧
      y = T₁.negPoint ⟨0, by have := T₁.one_le; omega⟩ := by
  constructor
  · rintro (⟨n, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
    · rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
      · change (Fin.natAdd T₀.nBranch y.1, y.2) = concatBubbleNode T₀ T₁ _ _ at hy
        rw [concatBubbleNode_left] at hy
        exact absurd (Prod.mk.inj hy).1.symm (fin_castAdd_ne_natAdd _ _)
      · change (Fin.castAdd T₁.nBranch x.1, x.2) = concatBubbleNode T₀ T₁ _ _ at hx
        rw [concatBubbleNode_right] at hx
        exact absurd (Prod.mk.inj hx).1 (fin_castAdd_ne_natAdd _ _)
    · rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
      · by_cases hi₀ : i₀.val + 1 < k₀
        · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi⟩ : Fin (k₀ + k₁)) =
              Fin.castAdd k₁ ⟨i₀.val + 1, hi₀⟩ := Fin.ext rfl
          change (Fin.natAdd T₀.nBranch y.1, y.2) = (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _) at hy
          rw [hidx, concatMain_left] at hy
          exact absurd (Prod.mk.inj hy).1.symm (fin_castAdd_ne_natAdd _ _)
        · have hi₀_eq : i₀ = ⟨k₀ - 1, by have := T₀.one_le; omega⟩ :=
            Fin.ext (by change i₀.val = k₀ - 1; have := T₀.one_le; have := i₀.isLt; omega)
          have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi⟩ : Fin (k₀ + k₁)) =
              Fin.natAdd k₀ ⟨0, by have := T₁.one_le; omega⟩ := by
            apply Fin.ext
            have := T₀.one_le
            have := i₀.isLt
            simp only [Fin.coe_castAdd, Fin.coe_natAdd]
            omega
          change (Fin.castAdd T₁.nBranch x.1, x.2) =
            (concatMain T₀ T₁ (Fin.castAdd k₁ i₀), concatPosEnd T₀ T₁ (Fin.castAdd k₁ i₀)) at hx
          change (Fin.natAdd T₀.nBranch y.1, y.2) = (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _) at hy
          rw [concatMain_left, concatPosEnd_left] at hx
          rw [hidx, concatMain_right, concatNegEnd_right] at hy
          have hx' := Prod.mk.inj hx
          have hy' := Prod.mk.inj hy
          rw [hi₀_eq] at hx'
          exact ⟨Prod.ext (fin_castAdd_injective _ _ hx'.1) hx'.2,
                 Prod.ext (fin_natAdd_injective _ _ hy'.1) hy'.2⟩
      · change (Fin.castAdd T₁.nBranch x.1, x.2) =
          (concatMain T₀ T₁ (Fin.natAdd k₀ i₁), concatPosEnd T₀ T₁ (Fin.natAdd k₀ i₁)) at hx
        rw [concatMain_right] at hx
        exact absurd (Prod.mk.inj hx).1 (fin_castAdd_ne_natAdd _ _)
  · rintro ⟨rfl, rfl⟩
    right
    refine ⟨Fin.castAdd k₁ ⟨k₀ - 1, by have := T₀.one_le; omega⟩, by
      have := T₀.one_le; have := T₁.one_le; simp only [Fin.coe_castAdd]; omega, ?_, ?_⟩
    · change (Fin.castAdd T₁.nBranch (T₀.main _), T₀.posEnd _) =
        (concatMain T₀ T₁ _, concatPosEnd T₀ T₁ _)
      rw [concatMain_left, concatPosEnd_left]
    · have hidx : (⟨(Fin.castAdd k₁ (⟨k₀ - 1, by have := T₀.one_le; omega⟩ : Fin k₀)).val + 1,
          by have := T₀.one_le; have := T₁.one_le; simp only [Fin.coe_castAdd]; omega⟩ : Fin (k₀ + k₁)) =
          Fin.natAdd k₀ ⟨0, by have := T₁.one_le; omega⟩ := by
        apply Fin.ext; have := T₀.one_le; simp only [Fin.coe_castAdd, Fin.coe_natAdd]; omega
      change (Fin.natAdd T₀.nBranch (T₁.main _), T₁.negEnd _) =
        (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _)
      rw [hidx, concatMain_right, concatNegEnd_right]

theorem concatTree_glue_cross_rev (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)
    (y : T₁.Preimage) (x : T₀.Preimage) :
    ¬ (concatTree T₀ T₁).GlueRel (Fin.natAdd T₀.nBranch y.1, y.2)
        (Fin.castAdd T₁.nBranch x.1, x.2) := by
  rintro (⟨n, hy, hx⟩ | ⟨i, hi, hy, hx⟩)
  · rcases fin_add_cases n with ⟨na, rfl⟩ | ⟨nb, rfl⟩
    · change (Fin.natAdd T₀.nBranch y.1, y.2) = concatBubbleNode T₀ T₁ _ _ at hy
      rw [concatBubbleNode_left] at hy
      exact fin_castAdd_ne_natAdd _ _ (Prod.mk.inj hy).1.symm
    · change (Fin.castAdd T₁.nBranch x.1, x.2) = concatBubbleNode T₀ T₁ _ _ at hx
      rw [concatBubbleNode_right] at hx
      exact fin_castAdd_ne_natAdd _ _ (Prod.mk.inj hx).1
  · rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · change (Fin.natAdd T₀.nBranch y.1, y.2) =
        (concatMain T₀ T₁ (Fin.castAdd k₁ i₀), concatPosEnd T₀ T₁ (Fin.castAdd k₁ i₀)) at hy
      rw [concatMain_left] at hy
      exact fin_castAdd_ne_natAdd _ _ (Prod.mk.inj hy).1.symm
    · have hi₁ : i₁.val + 1 < k₁ := by simp only [Fin.coe_natAdd] at hi; omega
      have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, hi⟩ : Fin (k₀ + k₁)) =
          Fin.natAdd k₀ ⟨i₁.val + 1, hi₁⟩ := Fin.ext (by simp only [Fin.coe_natAdd]; omega)
      change (Fin.castAdd T₁.nBranch x.1, x.2) = (concatMain T₀ T₁ _, concatNegEnd T₀ T₁ _) at hx
      rw [hidx, concatMain_right] at hx
      exact fin_castAdd_ne_natAdd _ _ (Prod.mk.inj hx).1

end ConcatTree

/-! ### Concatenation of broken Morse flow lines -/

section ConcatLine

variable {m₀ m₁ n k₀ k₁ : ℕ}

/-- Auxiliary vertex sequence for `concatLine`. -/
def concatVertex (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁)
    (j : Fin (k₀ + k₁ + 1)) : Fin (n + 1) :=
  if h : j.val ≤ k₀ then e₀ (p₀.vertex ⟨j.val, by omega⟩)
  else e₁ (p₁.vertex ⟨j.val - k₀, by omega⟩)

theorem concatVertex_left (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁)
    (j : Fin (k₀ + 1)) :
    concatVertex e₀ e₁ p₀ p₁ (Fin.castLE (by omega) j) = e₀ (p₀.vertex j) := by
  unfold concatVertex
  have hj : (Fin.castLE (by omega : k₀ + 1 ≤ k₀ + k₁ + 1) j).val ≤ k₀ := by
    simp; omega
  rw [dif_pos hj]
  rfl

theorem concatVertex_right (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (hmid : e₀ (Fin.last m₀) = e₁ 0)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁)
    (j : Fin (k₁ + 1)) :
    concatVertex e₀ e₁ p₀ p₁ ⟨k₀ + j.val, by omega⟩ = e₁ (p₁.vertex j) := by
  unfold concatVertex
  by_cases hj : j.val = 0
  · have hle : k₀ + j.val ≤ k₀ := by omega
    rw [dif_pos hle]
    have hlast : (⟨k₀ + j.val, by omega⟩ : Fin (k₀ + 1)) = Fin.last k₀ := Fin.ext (by dsimp; omega)
    have hj0 : j = 0 := Fin.ext hj
    rw [hlast, p₀.last, hmid, hj0, p₁.first]
  · have hgt : ¬ k₀ + j.val ≤ k₀ := by omega
    rw [dif_neg hgt]
    have hsub : (⟨k₀ + j.val - k₀, by omega⟩ : Fin (k₁ + 1)) = j := Fin.ext (by dsimp; omega)
    rw [hsub]

/-- Concatenation of two broken Morse flow lines pushed forward along matching faces `e₀`, `e₁`. -/
def concatLine (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁) :
    AN.FloerMorsePath n (k₀ + k₁) where
  positive := by have := p₀.positive; omega
  vertex := concatVertex e₀ e₁ p₀ p₁
  first := by
    have h0 : (0 : Fin (k₀ + k₁ + 1)) = Fin.castLE (by omega) (0 : Fin (k₀ + 1)) := Fin.ext rfl
    rw [h0, concatVertex_left, p₀.first, he₀]
  last := by
    have hl : Fin.last (k₀ + k₁) = ⟨k₀ + (Fin.last k₁).val, by omega⟩ := Fin.ext rfl
    rw [hl, concatVertex_right e₀ e₁ hmid, p₁.last, he₁]
  ordered := by
    intro a b hab
    change a.val ≤ b.val at hab
    unfold concatVertex
    split_ifs with ha hb hb
    · exact e₀.monotone (p₀.ordered (show (⟨a.val, by omega⟩ : Fin (k₀ + 1)) ≤ ⟨b.val, by omega⟩ from hab))
    · have h1 : e₀ (p₀.vertex ⟨a.val, by omega⟩) ≤ e₀ (p₀.vertex (Fin.last k₀)) :=
        e₀.monotone (p₀.ordered (Fin.le_last _))
      have h2 : e₁ (p₁.vertex 0) ≤ e₁ (p₁.vertex ⟨b.val - k₀, by omega⟩) :=
        e₁.monotone (p₁.ordered (Fin.zero_le _))
      rw [p₀.last, hmid] at h1
      rw [p₁.first] at h2
      exact le_trans h1 h2
    · omega
    · exact e₁.monotone (p₁.ordered (show (⟨a.val - k₀, by omega⟩ : Fin (k₁ + 1)) ≤ ⟨b.val - k₀, by omega⟩ by
        change a.val - k₀ ≤ b.val - k₀; omega))
  line := Fin.addCases
    (fun i₀ s => AN.FloerSimplex.faceInclusion e₀ (p₀.line i₀ s))
    (fun i₁ s => AN.FloerSimplex.faceInclusion e₁ (p₁.line i₁ s))
  smooth i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · simp only [Fin.addCases_left]
      exact faceInclusion_smooth e₀ p₀ i₀
    · simp only [Fin.addCases_right]
      exact faceInclusion_smooth e₁ p₁ i₁
  flow i s j := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · simp only [Fin.addCases_left]
      exact faceInclusion_flow e₀ p₀ i₀ s j
    · simp only [Fin.addCases_right]
      exact faceInclusion_flow e₁ p₁ i₁ s j
  leftLimit i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · simp only [Fin.addCases_left]
      have hv : (Fin.castAdd k₁ i₀).castSucc = Fin.castLE (by omega) i₀.castSucc := Fin.ext rfl
      rw [hv, concatVertex_left]
      have hc := ((continuous_faceInclusion e₀).tendsto _).comp (p₀.leftLimit i₀)
      rwa [AN.FloerSimplex.faceInclusion_vertex] at hc
    · simp only [Fin.addCases_right]
      have hv : (Fin.natAdd k₀ i₁).castSucc = ⟨k₀ + i₁.castSucc.val, by omega⟩ := Fin.ext rfl
      rw [hv, concatVertex_right e₀ e₁ hmid]
      have hc := ((continuous_faceInclusion e₁).tendsto _).comp (p₁.leftLimit i₁)
      rwa [AN.FloerSimplex.faceInclusion_vertex] at hc
  rightLimit i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · simp only [Fin.addCases_left]
      have hv : (Fin.castAdd k₁ i₀).succ = Fin.castLE (by omega) i₀.succ := Fin.ext rfl
      rw [hv, concatVertex_left]
      have hc := ((continuous_faceInclusion e₀).tendsto _).comp (p₀.rightLimit i₀)
      rwa [AN.FloerSimplex.faceInclusion_vertex] at hc
    · simp only [Fin.addCases_right]
      have hv : (Fin.natAdd k₀ i₁).succ = ⟨k₀ + i₁.succ.val, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ, Fin.coe_natAdd]; omega)
      rw [hv, concatVertex_right e₀ e₁ hmid]
      have hc := ((continuous_faceInclusion e₁).tendsto _).comp (p₁.rightLimit i₁)
      rwa [AN.FloerSimplex.faceInclusion_vertex] at hc

end ConcatLine

/-! ### Orbit casting, concatenated smooth building, and concatenated trajectory -/

section ConcatTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M} {m₀ m₁ n k₀ k₁ : ℕ}

theorem orbit_type_eq {m : ℕ} {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) :
    τ.Orbit v = σ.Orbit (e v) := by
  unfold AN.FloerHamiltonianSimplex.Orbit
  have hH : τ.hamiltonian (AN.FloerSimplex.vertex v) =
      σ.hamiltonian (AN.FloerSimplex.vertex (e v)) := by
    rw [h.1 (AN.FloerSimplex.vertex v), AN.FloerSimplex.faceInclusion_vertex]
  rw [hH]

def castOrbit {m : ℕ} {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) : σ.Orbit (e v) :=
  cast (orbit_type_eq h v) γ

theorem castOrbit_heq {m : ℕ} {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) :
    HEq (castOrbit h v γ) γ :=
  cast_heq (orbit_type_eq h v) γ

theorem heq_orbit_loop {H₁ H₂ : M → AN.FloerTime → ℝ}
    {γ₁ : AN.FloerCappedOrbit symp H₁} {γ₂ : AN.FloerCappedOrbit symp H₂}
    (hH : H₁ = H₂) (h : HEq γ₁ γ₂) : γ₁.loop = γ₂.loop := by
  subst hH
  cases eq_of_heq h
  rfl

theorem heq_orbit_angleLoop {H₁ H₂ : M → AN.FloerTime → ℝ}
    {γ₁ : AN.FloerCappedOrbit symp H₁} {γ₂ : AN.FloerCappedOrbit symp H₂}
    (hH : H₁ = H₂) (h : HEq γ₁ γ₂) : γ₁.angleLoop = γ₂.angleLoop := by
  unfold AN.FloerCappedOrbit.angleLoop
  rw [heq_orbit_loop hH h]

theorem heq_orbit_cap {H₁ H₂ : M → AN.FloerTime → ℝ}
    {γ₁ : AN.FloerCappedOrbit symp H₁} {γ₂ : AN.FloerCappedOrbit symp H₂}
    (hH : H₁ = H₂) (h : HEq γ₁ γ₂) : HEq γ₁.cap γ₂.cap := by
  subst hH
  cases eq_of_heq h
  exact HEq.rfl

theorem cast_floerCap_toClass {γ₁ γ₂ : AN.FloerTime → M} (hγ : γ₁ = γ₂)
    (D : AN.FloerCap γ₁) :
    HEq D.toClass (cast (congrArg AN.FloerCap hγ) D).toClass := by
  subst hγ; exact HEq.rfl

theorem cast_floerCap_chain {γ₁ γ₂ : AN.FloerTime → M} (hγ : γ₁ = γ₂)
    (D : AN.FloerCap γ₁) :
    (cast (congrArg AN.FloerCap hγ) D).chain = D.chain := by
  subst hγ; rfl

theorem floerEnergyDensity_push {m : ℕ} {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (ℓ : ℝ → AN.FloerSimplex m) (u : ℝ × ℝ → M) (t s : ℝ) :
    AN.floerEnergyDensity σ (fun r => AN.FloerSimplex.faceInclusion e (ℓ r)) u t s =
      AN.floerEnergyDensity τ ℓ u t s := by
  unfold AN.floerEnergyDensity
  rw [← h.1 (ℓ s), ← h.2 (ℓ s)]

theorem floerJ_push {m : ℕ} {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (sx : AN.FloerSimplex m) (t : AN.FloerTime) (x : M) :
    floerJ σ (AN.FloerSimplex.faceInclusion e sx) t x = floerJ τ sx t x := by
  unfold floerJ
  rw [← h.1 sx, ← h.2 sx]

theorem concatVertex_of_le (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁)
    (j : Fin (k₀ + k₁ + 1)) (h : j.val ≤ k₀) :
    concatVertex e₀ e₁ p₀ p₁ j = e₀ (p₀.vertex ⟨j.val, by omega⟩) := by
  unfold concatVertex; rw [dif_pos h]

theorem concatVertex_of_not_le (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁)
    (j : Fin (k₀ + k₁ + 1)) (h : ¬ j.val ≤ k₀) :
    concatVertex e₀ e₁ p₀ p₁ j = e₁ (p₁.vertex ⟨j.val - k₀, by omega⟩) := by
  unfold concatVertex; rw [dif_neg h]

/-- Auxiliary `orbit` for `concatBuilding`. -/
def concatOrbit {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁)
    (j : Fin (k₀ + k₁ + 1)) :
    σ.Orbit (concatVertex e₀ e₁ p₀ p₁ j) :=
  if h : j.val ≤ k₀ then
    cast (congrArg σ.Orbit (concatVertex_of_le e₀ e₁ p₀ p₁ j h).symm)
      (castOrbit h₀ (p₀.vertex ⟨j.val, by omega⟩) (u₀.orbit ⟨j.val, by omega⟩))
  else
    cast (congrArg σ.Orbit (concatVertex_of_not_le e₀ e₁ p₀ p₁ j h).symm)
      (castOrbit h₁ (p₁.vertex ⟨j.val - k₀, by omega⟩) (u₁.orbit ⟨j.val - k₀, by omega⟩))

theorem concatOrbit_heq_A {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁)
    (j : Fin (k₀ + 1)) :
    HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.castLE (by omega) j)) (u₀.orbit j) := by
  unfold concatOrbit
  let jc : Fin (k₀ + k₁ + 1) := Fin.castLE (by omega : k₀ + 1 ≤ k₀ + k₁ + 1) j
  have hj : jc.val ≤ k₀ := by simp only [jc, Fin.coe_castLE]; omega
  rw [dif_pos hj]
  have hj_eq : (⟨jc.val, by omega⟩ : Fin (k₀ + 1)) = j := Fin.ext rfl
  have h1 := cast_heq (congrArg σ.Orbit (concatVertex_of_le e₀ e₁ p₀ p₁ jc hj).symm)
    (castOrbit h₀ (p₀.vertex ⟨jc.val, by omega⟩) (u₀.orbit ⟨jc.val, by omega⟩))
  have h2 := castOrbit_heq h₀ (p₀.vertex ⟨jc.val, by omega⟩) (u₀.orbit ⟨jc.val, by omega⟩)
  have h3 : HEq (u₀.orbit ⟨jc.val, by omega⟩) (u₀.orbit j) := by rw [hj_eq]
  exact h1.trans (h2.trans h3)

theorem concatOrbit_heq_B {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    (hr : HEq r₀ r₁)
    {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁)
    (j : Fin (k₁ + 1)) :
    HEq (concatOrbit h₀ h₁ u₀ u₁ ⟨k₀ + j.val, by omega⟩) (u₁.orbit j) := by
  unfold concatOrbit
  by_cases hj : j.val = 0
  · have hle : (⟨k₀ + j.val, by omega⟩ : Fin (k₀ + k₁ + 1)).val ≤ k₀ := by dsimp; omega
    rw [dif_pos hle]
    have h0 := cast_heq (congrArg σ.Orbit (concatVertex_of_le e₀ e₁ p₀ p₁ ⟨k₀ + j.val, by omega⟩ hle).symm)
      (castOrbit h₀ (p₀.vertex ⟨k₀ + j.val, by omega⟩) (u₀.orbit ⟨k₀ + j.val, by omega⟩))
    have h1 := castOrbit_heq h₀ (p₀.vertex ⟨k₀ + j.val, by omega⟩) (u₀.orbit ⟨k₀ + j.val, by omega⟩)
    have hlast : (⟨k₀ + j.val, by omega⟩ : Fin (k₀ + 1)) = Fin.last k₀ := Fin.ext (by dsimp; omega)
    have h1' : HEq (u₀.orbit ⟨k₀ + j.val, by omega⟩) (u₀.orbit (Fin.last k₀)) := by rw [hlast]
    have h2 : HEq (u₀.orbit (Fin.last k₀)) (cast (congrArg τ₀.Orbit p₀.last) (u₀.orbit (Fin.last k₀))) :=
      (cast_heq _ _).symm
    rw [u₀.orbit_last] at h2
    have h3 : HEq (cast (congrArg τ₁.Orbit p₁.first) (u₁.orbit 0)) (u₁.orbit 0) := cast_heq _ _
    rw [u₁.orbit_first] at h3
    have hj0 : (0 : Fin (k₁ + 1)) = j := Fin.ext hj.symm
    have h4 : HEq (u₁.orbit 0) (u₁.orbit j) := by rw [hj0]
    exact h0.trans (h1.trans (h1'.trans (h2.trans (hr.trans (h3.trans h4)))))
  · have hgt : ¬ (⟨k₀ + j.val, by omega⟩ : Fin (k₀ + k₁ + 1)).val ≤ k₀ := by dsimp; omega
    rw [dif_neg hgt]
    have h0 := cast_heq (congrArg σ.Orbit (concatVertex_of_not_le e₀ e₁ p₀ p₁ ⟨k₀ + j.val, by omega⟩ hgt).symm)
      (castOrbit h₁ (p₁.vertex ⟨k₀ + j.val - k₀, by omega⟩) (u₁.orbit ⟨k₀ + j.val - k₀, by omega⟩))
    have h1 := castOrbit_heq h₁ (p₁.vertex ⟨k₀ + j.val - k₀, by omega⟩)
      (u₁.orbit ⟨k₀ + j.val - k₀, by omega⟩)
    have hsub : (⟨k₀ + j.val - k₀, by omega⟩ : Fin (k₁ + 1)) = j := Fin.ext (by dsimp; omega)
    have h2 : HEq (u₁.orbit ⟨k₀ + j.val - k₀, by omega⟩) (u₁.orbit j) := by rw [hsub]
    exact h0.trans (h1.trans h2)

/-- Auxiliary `map` for `concatBuilding`. -/
def concatMap {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (u₀_map : Fin k₀ → T₀.Branch → AN.RiemannSphere → M)
    (u₁_map : Fin k₁ → T₁.Branch → AN.RiemannSphere → M) :
    Fin (k₀ + k₁) → (concatTree T₀ T₁).Branch → AN.RiemannSphere → M :=
  Fin.addCases
    (fun i₀ => Fin.addCases (fun x => u₀_map i₀ x) (fun _ _ => u₀_map i₀ (T₀.main i₀) OnePoint.infty))
    (fun i₁ => Fin.addCases (fun _ _ => u₁_map i₁ (T₁.main i₁) OnePoint.infty) (fun y => u₁_map i₁ y))

omit [TopologicalSpace M] in
@[simp] theorem concatMap_left_left {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (u₀_map : Fin k₀ → T₀.Branch → AN.RiemannSphere → M)
    (u₁_map : Fin k₁ → T₁.Branch → AN.RiemannSphere → M)
    (i₀ : Fin k₀) (x : T₀.Branch) (z : AN.RiemannSphere) :
    concatMap u₀_map u₁_map (Fin.castAdd k₁ i₀) (Fin.castAdd T₁.nBranch x) z = u₀_map i₀ x z := by
  unfold concatMap
  rw [Fin.addCases_left, Fin.addCases_left]

omit [TopologicalSpace M] in
@[simp] theorem concatMap_right_right {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (u₀_map : Fin k₀ → T₀.Branch → AN.RiemannSphere → M)
    (u₁_map : Fin k₁ → T₁.Branch → AN.RiemannSphere → M)
    (i₁ : Fin k₁) (y : T₁.Branch) (z : AN.RiemannSphere) :
    concatMap u₀_map u₁_map (Fin.natAdd k₀ i₁) (Fin.natAdd T₀.nBranch y) z = u₁_map i₁ y z := by
  unfold concatMap
  rw [Fin.addCases_right, Fin.addCases_right]

omit [TopologicalSpace M] in
theorem mainCylinderMap_concat_left {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (u₀_map : Fin k₀ → T₀.Branch → AN.RiemannSphere → M)
    (u₁_map : Fin k₁ → T₁.Branch → AN.RiemannSphere → M)
    (i₀ : Fin k₀) :
    (concatTree T₀ T₁).mainCylinderMap (concatMap u₀_map u₁_map) (Fin.castAdd k₁ i₀) =
      T₀.mainCylinderMap u₀_map i₀ := by
  funext q
  unfold AN.FloerCylinderTree.mainCylinderMap
  have hmain : (concatTree T₀ T₁).main (Fin.castAdd k₁ i₀) = Fin.castAdd T₁.nBranch (T₀.main i₀) :=
    concatMain_left T₀ T₁ i₀
  rw [hmain, concatMap_left_left]
  congr 1
  let p := ((concatTree T₀ T₁).mainEquiv (Fin.castAdd k₁ i₀)).symm q
  have hp : p.1 ≠ T₀.negEnd i₀ ∧ p.1 ≠ T₀.posEnd i₀ := by
    simpa [concatTree, concatNegEnd_left, concatPosEnd_left] using p.2
  have hq1 : T₀.cylinder i₀ (T₀.main i₀) p.1 = q := by
    have h := ((concatTree T₀ T₁).mainEquiv (Fin.castAdd k₁ i₀)).apply_symm_apply q
    change (concatTree T₀ T₁).cylinder (Fin.castAdd k₁ i₀) ((concatTree T₀ T₁).main (Fin.castAdd k₁ i₀)) p.1 = q at h
    simpa only [concatTree, concatMain_left, concatCylinder_left_left] using h
  have hq2 : T₀.cylinder i₀ (T₀.main i₀) ((T₀.mainEquiv i₀).symm q).1 = q :=
    (T₀.mainEquiv i₀).apply_symm_apply q
  exact congrArg Subtype.val ((T₀.cylinder_main_bijective i₀).injective (a₁ := ⟨p.1, hp⟩)
    (a₂ := (T₀.mainEquiv i₀).symm q) (hq1.trans hq2.symm))

omit [TopologicalSpace M] in
theorem mainCylinderMap_concat_right {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (u₀_map : Fin k₀ → T₀.Branch → AN.RiemannSphere → M)
    (u₁_map : Fin k₁ → T₁.Branch → AN.RiemannSphere → M)
    (i₁ : Fin k₁) :
    (concatTree T₀ T₁).mainCylinderMap (concatMap u₀_map u₁_map) (Fin.natAdd k₀ i₁) =
      T₁.mainCylinderMap u₁_map i₁ := by
  funext q
  unfold AN.FloerCylinderTree.mainCylinderMap
  have hmain : (concatTree T₀ T₁).main (Fin.natAdd k₀ i₁) = Fin.natAdd T₀.nBranch (T₁.main i₁) :=
    concatMain_right T₀ T₁ i₁
  rw [hmain, concatMap_right_right]
  congr 1
  let p := ((concatTree T₀ T₁).mainEquiv (Fin.natAdd k₀ i₁)).symm q
  have hp : p.1 ≠ T₁.negEnd i₁ ∧ p.1 ≠ T₁.posEnd i₁ := by
    simpa [concatTree, concatNegEnd_right, concatPosEnd_right] using p.2
  have hq1 : T₁.cylinder i₁ (T₁.main i₁) p.1 = q := by
    have h := ((concatTree T₀ T₁).mainEquiv (Fin.natAdd k₀ i₁)).apply_symm_apply q
    change (concatTree T₀ T₁).cylinder (Fin.natAdd k₀ i₁) ((concatTree T₀ T₁).main (Fin.natAdd k₀ i₁)) p.1 = q at h
    simpa only [concatTree, concatMain_right, concatCylinder_right_right] using h
  have hq2 : T₁.cylinder i₁ (T₁.main i₁) ((T₁.mainEquiv i₁).symm q).1 = q :=
    (T₁.mainEquiv i₁).apply_symm_apply q
  exact congrArg Subtype.val ((T₁.cylinder_main_bijective i₁).injective (a₁ := ⟨p.1, hp⟩)
    (a₂ := (T₁.mainEquiv i₁).symm q) (hq1.trans hq2.symm))

theorem pieceChain_concat_left {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (u₀_map : Fin k₀ → T₀.Branch → AN.RiemannSphere → M)
    (u₁_map : Fin k₁ → T₁.Branch → AN.RiemannSphere → M)
    (γ₀ γ₁ : AN.AngleCircle → M) (i₀ : Fin k₀) :
    (concatTree T₀ T₁).pieceChain (concatMap u₀_map u₁_map) γ₀ γ₁ (Fin.castAdd k₁ i₀) =
      T₀.pieceChain u₀_map γ₀ γ₁ i₀ := by
  unfold AN.FloerCylinderTree.pieceChain
  rw [mainCylinderMap_concat_left]
  congr 1
  refine Finset.sum_bij (fun c hc => ⟨c.val, by
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact x.isLt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree, concatPieceOf_embB] at hc
      exact absurd hc.1.symm (fin_castAdd_ne_natAdd _ _)⟩) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree] at hc ⊢
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp only [concatPieceOf_embA, concatMain_left] at hc
      exact ⟨fin_castAdd_injective k₀ k₁ hc.1, fun h => hc.2 (congrArg (Fin.castAdd T₁.nBranch) h)⟩
    · simp only [concatPieceOf_embB] at hc
      exact absurd hc.1.symm (fin_castAdd_ne_natAdd _ _)
  · intro c₁ _ c₂ _ h
    dsimp only at h
    exact Fin.ext (Fin.mk.inj h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨Fin.castAdd T₁.nBranch x, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree, concatPieceOf_embA,
      concatMain_left, hx.1, true_and]
    exact fun h => hx.2 (fin_castAdd_injective _ _ h)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree] at hc
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · congr 1; funext z; exact concatMap_left_left u₀_map u₁_map i₀ x z
    · simp only [concatPieceOf_embB] at hc
      exact absurd hc.1.symm (fin_castAdd_ne_natAdd _ _)

theorem pieceChain_concat_right {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (u₀_map : Fin k₀ → T₀.Branch → AN.RiemannSphere → M)
    (u₁_map : Fin k₁ → T₁.Branch → AN.RiemannSphere → M)
    (γ₀ γ₁ : AN.AngleCircle → M) (i₁ : Fin k₁) :
    (concatTree T₀ T₁).pieceChain (concatMap u₀_map u₁_map) γ₀ γ₁ (Fin.natAdd k₀ i₁) =
      T₁.pieceChain u₁_map γ₀ γ₁ i₁ := by
  unfold AN.FloerCylinderTree.pieceChain
  rw [mainCylinderMap_concat_right]
  congr 1
  refine Finset.sum_bij (fun c hc => ⟨c.val - T₀.nBranch, by
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree, concatPieceOf_embA] at hc
      exact absurd hc.1 (fin_castAdd_ne_natAdd _ _)
    · simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]; exact y.isLt⟩) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree] at hc ⊢
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp only [concatPieceOf_embA] at hc
      exact absurd hc.1 (fin_castAdd_ne_natAdd _ _)
    · simp only [concatPieceOf_embB, concatMain_right] at hc
      have hy : (⟨(Fin.natAdd T₀.nBranch y).val - T₀.nBranch, by
          simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]; exact y.isLt⟩ : T₁.Branch) = y :=
        Fin.ext (by simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left])
      rw [hy]
      exact ⟨fin_natAdd_injective k₀ k₁ hc.1, fun h => hc.2 (congrArg (Fin.natAdd T₀.nBranch) h)⟩
  · intro c₁ hc₁ c₂ hc₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree] at hc₁ hc₂
    rcases fin_add_cases c₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩
    · simp only [concatPieceOf_embA] at hc₁
      exact absurd hc₁.1 (fin_castAdd_ne_natAdd _ _)
    rcases fin_add_cases c₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
    · simp only [concatPieceOf_embA] at hc₂
      exact absurd hc₂.1 (fin_castAdd_ne_natAdd _ _)
    have hv := congrArg Fin.val h
    simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left] at hv
    exact congrArg (Fin.natAdd T₀.nBranch) (Fin.ext hv)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨Fin.natAdd T₀.nBranch y, ?_, Fin.ext (by simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left])⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree, concatPieceOf_embB,
      concatMain_right, hy.1, true_and]
    exact fun h => hy.2 (fin_natAdd_injective _ _ h)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, concatTree] at hc
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp only [concatPieceOf_embA] at hc
      exact absurd hc.1 (fin_castAdd_ne_natAdd _ _)
    · have hy : (⟨(Fin.natAdd T₀.nBranch y).val - T₀.nBranch, by
          simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]; exact y.isLt⟩ : T₁.Branch) = y :=
        Fin.ext (by simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left])
      dsimp only
      rw [hy]
      congr 1; funext z; exact concatMap_right_right u₀_map u₁_map i₁ y z

/-- Concatenation of two `AN.FloerSmoothBuilding`s along matching faces `e₀`, `e₁`. -/
def concatBuilding {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) :
    AN.FloerSmoothBuilding σ (concatTree T₀ T₁)
      (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁) γm γp where
  orbit := concatOrbit h₀ h₁ u₀ u₁
  orbit_first := by
    apply eq_of_heq
    have h1 : HEq (cast (congrArg σ.Orbit (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).first)
        (concatOrbit h₀ h₁ u₀ u₁ 0)) (concatOrbit h₀ h₁ u₀ u₁ 0) := cast_heq _ _
    have h2 : HEq (concatOrbit h₀ h₁ u₀ u₁ 0) (u₀.orbit 0) :=
      concatOrbit_heq_A h₀ h₁ u₀ u₁ 0
    have h3 : HEq (u₀.orbit 0) (cast (congrArg τ₀.Orbit p₀.first) (u₀.orbit 0)) :=
      (cast_heq _ _).symm
    rw [u₀.orbit_first] at h3
    exact h1.trans (h2.trans (h3.trans hm))
  orbit_last := by
    apply eq_of_heq
    have h1 : HEq (cast (congrArg σ.Orbit (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).last)
        (concatOrbit h₀ h₁ u₀ u₁ (Fin.last (k₀ + k₁))))
        (concatOrbit h₀ h₁ u₀ u₁ (Fin.last (k₀ + k₁))) := cast_heq _ _
    have hl : Fin.last (k₀ + k₁) = ⟨k₀ + (Fin.last k₁).val, by omega⟩ := Fin.ext rfl
    have h2 : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.last (k₀ + k₁))) (u₁.orbit (Fin.last k₁)) := by
      rw [hl]; exact concatOrbit_heq_B h₀ h₁ hr u₀ u₁ (Fin.last k₁)
    have h3 : HEq (u₁.orbit (Fin.last k₁))
        (cast (congrArg τ₁.Orbit p₁.last) (u₁.orbit (Fin.last k₁))) := (cast_heq _ _).symm
    rw [u₁.orbit_last] at h3
    exact h1.trans (h2.trans (h3.trans hp))
  map := concatMap u₀.map u₁.map
  map_smooth i c hc := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : T₀.pieceOf x = i₀ := fin_castAdd_injective k₀ k₁ (by simpa [concatTree] using hc)
      change ContMDiffOn _ _ _ (concatMap u₀.map u₁.map (Fin.castAdd k₁ i₀) (Fin.castAdd T₁.nBranch x))
        (AN.cylinderDomain (concatMain T₀ T₁) (concatNegEnd T₀ T₁) (concatPosEnd T₀ T₁)
          (Fin.castAdd k₁ i₀) (Fin.castAdd T₁.nBranch x))
      rw [cylinderDomain_concat_left]
      have hfun : concatMap u₀.map u₁.map (Fin.castAdd k₁ i₀) (Fin.castAdd T₁.nBranch x) = u₀.map i₀ x :=
        funext fun z => concatMap_left_left u₀.map u₁.map i₀ x z
      rw [hfun]
      exact u₀.map_smooth i₀ x hx
    · simp only [concatTree, concatPieceOf_embB] at hc
      exact absurd hc.symm (fin_castAdd_ne_natAdd _ _)
    · simp only [concatTree, concatPieceOf_embA] at hc
      exact absurd hc (fin_castAdd_ne_natAdd _ _)
    · have hy : T₁.pieceOf y = i₁ := fin_natAdd_injective k₀ k₁ (by simpa [concatTree] using hc)
      change ContMDiffOn _ _ _ (concatMap u₀.map u₁.map (Fin.natAdd k₀ i₁) (Fin.natAdd T₀.nBranch y))
        (AN.cylinderDomain (concatMain T₀ T₁) (concatNegEnd T₀ T₁) (concatPosEnd T₀ T₁)
          (Fin.natAdd k₀ i₁) (Fin.natAdd T₀.nBranch y))
      rw [cylinderDomain_concat_right]
      have hfun : concatMap u₀.map u₁.map (Fin.natAdd k₀ i₁) (Fin.natAdd T₀.nBranch y) = u₁.map i₁ y :=
        funext fun z => concatMap_right_right u₀.map u₁.map i₁ y z
      rw [hfun]
      exact u₁.map_smooth i₁ y hy
  map_node nd := by
    rcases fin_add_cases nd with ⟨na, rfl⟩ | ⟨nb, rfl⟩
    · simp only [concatTree, concatBubbleNode_left, concatPieceOf_embA, concatMap_left_left]
      exact u₀.map_node na
    · simp only [concatTree, concatBubbleNode_right, concatPieceOf_embB, concatMap_right_right]
      exact u₁.map_node nb
  asymptotic_neg i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · rw [mainCylinderMap_concat_left]
      have hv : (Fin.castAdd k₁ i₀).castSucc = Fin.castLE (by omega) i₀.castSucc := Fin.ext rfl
      have hH : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.castAdd k₁ i₀).castSucc)) =
          τ₀.hamiltonian (AN.FloerSimplex.vertex (p₀.vertex i₀.castSucc)) := by
        rw [hv, concatVertex_left, h₀.1 (AN.FloerSimplex.vertex _), AN.FloerSimplex.faceInclusion_vertex]
      have hheq : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.castAdd k₁ i₀).castSucc) (u₀.orbit i₀.castSucc) := by
        rw [hv]; exact concatOrbit_heq_A h₀ h₁ u₀ u₁ i₀.castSucc
      rw [heq_orbit_angleLoop hH hheq]
      exact u₀.asymptotic_neg i₀
    · rw [mainCylinderMap_concat_right]
      have hv : (Fin.natAdd k₀ i₁).castSucc = ⟨k₀ + i₁.castSucc.val, by omega⟩ := Fin.ext rfl
      have hH : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.natAdd k₀ i₁).castSucc)) =
          τ₁.hamiltonian (AN.FloerSimplex.vertex (p₁.vertex i₁.castSucc)) := by
        rw [hv, concatVertex_right e₀ e₁ hmid, h₁.1 (AN.FloerSimplex.vertex _),
          AN.FloerSimplex.faceInclusion_vertex]
      have hheq : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.natAdd k₀ i₁).castSucc) (u₁.orbit i₁.castSucc) := by
        rw [hv]; exact concatOrbit_heq_B h₀ h₁ hr u₀ u₁ i₁.castSucc
      rw [heq_orbit_angleLoop hH hheq]
      exact u₁.asymptotic_neg i₁
  asymptotic_pos i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · rw [mainCylinderMap_concat_left]
      have hv : (Fin.castAdd k₁ i₀).succ = Fin.castLE (by omega) i₀.succ := Fin.ext rfl
      have hH : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.castAdd k₁ i₀).succ)) =
          τ₀.hamiltonian (AN.FloerSimplex.vertex (p₀.vertex i₀.succ)) := by
        rw [hv, concatVertex_left, h₀.1 (AN.FloerSimplex.vertex _), AN.FloerSimplex.faceInclusion_vertex]
      have hheq : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.castAdd k₁ i₀).succ) (u₀.orbit i₀.succ) := by
        rw [hv]; exact concatOrbit_heq_A h₀ h₁ u₀ u₁ i₀.succ
      rw [heq_orbit_angleLoop hH hheq]
      exact u₀.asymptotic_pos i₀
    · rw [mainCylinderMap_concat_right]
      have hv : (Fin.natAdd k₀ i₁).succ = ⟨k₀ + i₁.succ.val, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ, Fin.coe_natAdd]; omega)
      have hH : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.natAdd k₀ i₁).succ)) =
          τ₁.hamiltonian (AN.FloerSimplex.vertex (p₁.vertex i₁.succ)) := by
        rw [hv, concatVertex_right e₀ e₁ hmid, h₁.1 (AN.FloerSimplex.vertex _),
          AN.FloerSimplex.faceInclusion_vertex]
      have hheq : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.natAdd k₀ i₁).succ) (u₁.orbit i₁.succ) := by
        rw [hv]; exact concatOrbit_heq_B h₀ h₁ hr u₀ u₁ i₁.succ
      rw [heq_orbit_angleLoop hH hheq]
      exact u₁.asymptotic_pos i₁
  finite_energy i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · rw [mainCylinderMap_concat_left]
      have hfe : AN.floerEnergy σ ((concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.castAdd k₁ i₀))
          (fun q : ℝ × ℝ => T₀.mainCylinderMap u₀.map i₀ ((q.1 : AN.AngleCircle), q.2)) =
          AN.floerEnergy τ₀ (p₀.line i₀)
          (fun q : ℝ × ℝ => T₀.mainCylinderMap u₀.map i₀ ((q.1 : AN.AngleCircle), q.2)) := by
        unfold AN.floerEnergy
        congr 1; funext q
        change ENNReal.ofReal (AN.floerEnergyDensity σ
          (Fin.addCases (fun i s => AN.FloerSimplex.faceInclusion e₀ (p₀.line i s))
            (fun j s => AN.FloerSimplex.faceInclusion e₁ (p₁.line j s)) (Fin.castAdd k₁ i₀))
          _ q.1 q.2) = _
        rw [Fin.addCases_left, floerEnergyDensity_push h₀]
      rw [hfe]
      exact u₀.finite_energy i₀
    · rw [mainCylinderMap_concat_right]
      have hfe : AN.floerEnergy σ ((concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.natAdd k₀ i₁))
          (fun q : ℝ × ℝ => T₁.mainCylinderMap u₁.map i₁ ((q.1 : AN.AngleCircle), q.2)) =
          AN.floerEnergy τ₁ (p₁.line i₁)
          (fun q : ℝ × ℝ => T₁.mainCylinderMap u₁.map i₁ ((q.1 : AN.AngleCircle), q.2)) := by
        unfold AN.floerEnergy
        congr 1; funext q
        change ENNReal.ofReal (AN.floerEnergyDensity σ
          (Fin.addCases (fun i s => AN.FloerSimplex.faceInclusion e₀ (p₀.line i s))
            (fun j s => AN.FloerSimplex.faceInclusion e₁ (p₁.line j s)) (Fin.natAdd k₀ i₁))
          _ q.1 q.2) = _
        rw [Fin.addCases_right, floerEnergyDensity_push h₁]
      rw [hfe]
      exact u₁.finite_energy i₁
  homology i D₀ D₁ hD₀ hD₁ := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · have hv0 : (Fin.castAdd k₁ i₀).castSucc = Fin.castLE (by omega) i₀.castSucc := Fin.ext rfl
      have hv1 : (Fin.castAdd k₁ i₀).succ = Fin.castLE (by omega) i₀.succ := Fin.ext rfl
      have hH0 : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.castAdd k₁ i₀).castSucc)) =
          τ₀.hamiltonian (AN.FloerSimplex.vertex (p₀.vertex i₀.castSucc)) := by
        rw [hv0, concatVertex_left, h₀.1 (AN.FloerSimplex.vertex _), AN.FloerSimplex.faceInclusion_vertex]
      have hH1 : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.castAdd k₁ i₀).succ)) =
          τ₀.hamiltonian (AN.FloerSimplex.vertex (p₀.vertex i₀.succ)) := by
        rw [hv1, concatVertex_left, h₀.1 (AN.FloerSimplex.vertex _), AN.FloerSimplex.faceInclusion_vertex]
      have hq0 : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.castAdd k₁ i₀).castSucc) (u₀.orbit i₀.castSucc) := by
        rw [hv0]; exact concatOrbit_heq_A h₀ h₁ u₀ u₁ i₀.castSucc
      have hq1 : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.castAdd k₁ i₀).succ) (u₀.orbit i₀.succ) := by
        rw [hv1]; exact concatOrbit_heq_A h₀ h₁ u₀ u₁ i₀.succ
      have hloop0 := heq_orbit_loop hH0 hq0
      have hloop1 := heq_orbit_loop hH1 hq1
      let D₀' : AN.FloerCap (u₀.orbit i₀.castSucc).loop := cast (congrArg AN.FloerCap hloop0) D₀
      let D₁' : AN.FloerCap (u₀.orbit i₀.succ).loop := cast (congrArg AN.FloerCap hloop1) D₁
      have h0' : D₀'.toClass = (u₀.orbit i₀.castSucc).cap := by
        apply eq_of_heq
        have h1 := (cast_floerCap_toClass hloop0 D₀).symm
        have h2 : HEq D₀.toClass (concatOrbit h₀ h₁ u₀ u₁ (Fin.castAdd k₁ i₀).castSucc).cap := by rw [hD₀]
        exact h1.trans (h2.trans (heq_orbit_cap hH0 hq0))
      have h1' : D₁'.toClass = (u₀.orbit i₀.succ).cap := by
        apply eq_of_heq
        have h1 := (cast_floerCap_toClass hloop1 D₁).symm
        have h2 : HEq D₁.toClass (concatOrbit h₀ h₁ u₀ u₁ (Fin.castAdd k₁ i₀).succ).cap := by rw [hD₁]
        exact h1.trans (h2.trans (heq_orbit_cap hH1 hq1))
      have hhom := u₀.homology i₀ D₀' D₁' h0' h1'
      rw [cast_floerCap_chain hloop0 D₀, cast_floerCap_chain hloop1 D₁] at hhom
      rw [pieceChain_concat_left, heq_orbit_angleLoop hH0 hq0, heq_orbit_angleLoop hH1 hq1]
      exact hhom
    · have hv0 : (Fin.natAdd k₀ i₁).castSucc = ⟨k₀ + i₁.castSucc.val, by omega⟩ := Fin.ext rfl
      have hv1 : (Fin.natAdd k₀ i₁).succ = ⟨k₀ + i₁.succ.val, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ, Fin.coe_natAdd]; omega)
      have hH0 : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.natAdd k₀ i₁).castSucc)) =
          τ₁.hamiltonian (AN.FloerSimplex.vertex (p₁.vertex i₁.castSucc)) := by
        rw [hv0, concatVertex_right e₀ e₁ hmid, h₁.1 (AN.FloerSimplex.vertex _),
          AN.FloerSimplex.faceInclusion_vertex]
      have hH1 : σ.hamiltonian (AN.FloerSimplex.vertex (concatVertex e₀ e₁ p₀ p₁ (Fin.natAdd k₀ i₁).succ)) =
          τ₁.hamiltonian (AN.FloerSimplex.vertex (p₁.vertex i₁.succ)) := by
        rw [hv1, concatVertex_right e₀ e₁ hmid, h₁.1 (AN.FloerSimplex.vertex _),
          AN.FloerSimplex.faceInclusion_vertex]
      have hq0 : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.natAdd k₀ i₁).castSucc) (u₁.orbit i₁.castSucc) := by
        rw [hv0]; exact concatOrbit_heq_B h₀ h₁ hr u₀ u₁ i₁.castSucc
      have hq1 : HEq (concatOrbit h₀ h₁ u₀ u₁ (Fin.natAdd k₀ i₁).succ) (u₁.orbit i₁.succ) := by
        rw [hv1]; exact concatOrbit_heq_B h₀ h₁ hr u₀ u₁ i₁.succ
      have hloop0 := heq_orbit_loop hH0 hq0
      have hloop1 := heq_orbit_loop hH1 hq1
      let D₀' : AN.FloerCap (u₁.orbit i₁.castSucc).loop := cast (congrArg AN.FloerCap hloop0) D₀
      let D₁' : AN.FloerCap (u₁.orbit i₁.succ).loop := cast (congrArg AN.FloerCap hloop1) D₁
      have h0' : D₀'.toClass = (u₁.orbit i₁.castSucc).cap := by
        apply eq_of_heq
        have h1 := (cast_floerCap_toClass hloop0 D₀).symm
        have h2 : HEq D₀.toClass (concatOrbit h₀ h₁ u₀ u₁ (Fin.natAdd k₀ i₁).castSucc).cap := by rw [hD₀]
        exact h1.trans (h2.trans (heq_orbit_cap hH0 hq0))
      have h1' : D₁'.toClass = (u₁.orbit i₁.succ).cap := by
        apply eq_of_heq
        have h1 := (cast_floerCap_toClass hloop1 D₁).symm
        have h2 : HEq D₁.toClass (concatOrbit h₀ h₁ u₀ u₁ (Fin.natAdd k₀ i₁).succ).cap := by rw [hD₁]
        exact h1.trans (h2.trans (heq_orbit_cap hH1 hq1))
      have hhom := u₁.homology i₁ D₀' D₁' h0' h1'
      rw [cast_floerCap_chain hloop0 D₀, cast_floerCap_chain hloop1 D₁] at hhom
      rw [pieceChain_concat_right, heq_orbit_angleLoop hH0 hq0, heq_orbit_angleLoop hH1 hq1]
      exact hhom

/-- Concatenation of two solved `FloerTrajectory`s along matching faces `e₀`, `e₁`. -/
def concatTraj {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (b : FloerTrajectory τ₁ r₁ γp₁ k₁) :
    FloerTrajectory σ γm γp (k₀ + k₁) where
  tree := concatTree a.tree b.tree
  line := concatLine e₀ e₁ he₀ he₁ hmid a.line b.line
  building := concatBuilding h₀ h₁ he₀ he₁ hmid hr hm hp a.building b.building
  equation := by
    intro i c hc x hx v
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases fin_add_cases c with ⟨x₀, rfl⟩ | ⟨y₁, rfl⟩
    · have hx₀ : a.tree.pieceOf x₀ = i₀ := fin_castAdd_injective k₀ k₁ (by simpa [concatTree] using hc)
      have hx' : x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i₀ x₀ := by
        simpa [concatTree, cylinderDomain_concat_left] using hx
      have hmap : concatMap a.building.map b.building.map (Fin.castAdd k₁ i₀)
          (Fin.castAdd b.tree.nBranch x₀) = a.building.map i₀ x₀ :=
        funext fun z => concatMap_left_left a.building.map b.building.map i₀ x₀ z
      have hcyl : (fun z => (concatCylinder a.tree b.tree (Fin.castAdd k₁ i₀)
          (Fin.castAdd b.tree.nBranch x₀) z).coord) =
          fun z => (a.tree.cylinder i₀ x₀ z).coord :=
        funext fun z => by rw [concatCylinder_left_left]
      have hcd : cylinderDifferential (concatTree a.tree b.tree) (Fin.castAdd k₁ i₀)
          (Fin.castAdd b.tree.nBranch x₀) x = cylinderDifferential a.tree i₀ x₀ x := by
        funext w; unfold cylinderDifferential; dsimp only [concatTree]; rw [hcyl, concatCylinder_left_left]
      have hline : (concatLine e₀ e₁ he₀ he₁ hmid a.line b.line).line (Fin.castAdd k₁ i₀) =
          fun s => AN.FloerSimplex.faceInclusion e₀ (a.line.line i₀ s) := by
        dsimp only [concatLine]; exact Fin.addCases_left i₀
      change floerJ σ ((concatLine e₀ e₁ he₀ he₁ hmid a.line b.line).line (Fin.castAdd k₁ i₀)
          (concatCylinder a.tree b.tree (Fin.castAdd k₁ i₀) (Fin.castAdd b.tree.nBranch x₀) x).2)
          (AN.unitCircleToAngle.symm (concatCylinder a.tree b.tree (Fin.castAdd k₁ i₀)
            (Fin.castAdd b.tree.nBranch x₀) x).1)
          (concatMap a.building.map b.building.map (Fin.castAdd k₁ i₀) (Fin.castAdd b.tree.nBranch x₀) x)
          (mfderiv 𝓘(ℝ, ℂ) I (concatMap a.building.map b.building.map (Fin.castAdd k₁ i₀)
            (Fin.castAdd b.tree.nBranch x₀)) x v,
           cylinderDifferential (concatTree a.tree b.tree) (Fin.castAdd k₁ i₀)
            (Fin.castAdd b.tree.nBranch x₀) x v) =
        (mfderiv 𝓘(ℝ, ℂ) I (concatMap a.building.map b.building.map (Fin.castAdd k₁ i₀)
          (Fin.castAdd b.tree.nBranch x₀)) x (Complex.I * v),
         cylinderDifferential (concatTree a.tree b.tree) (Fin.castAdd k₁ i₀)
          (Fin.castAdd b.tree.nBranch x₀) x (Complex.I * v))
      rw [hline, concatCylinder_left_left, hmap, hcd, floerJ_push h₀]
      exact a.equation i₀ x₀ hx₀ x hx' v
    · simp only [concatTree, concatPieceOf_embB] at hc
      exact absurd hc.symm (fin_castAdd_ne_natAdd _ _)
    · simp only [concatTree, concatPieceOf_embA] at hc
      exact absurd hc (fin_castAdd_ne_natAdd _ _)
    · have hy₁ : b.tree.pieceOf y₁ = i₁ := fin_natAdd_injective k₀ k₁ (by simpa [concatTree] using hc)
      have hx' : x ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i₁ y₁ := by
        simpa [concatTree, cylinderDomain_concat_right] using hx
      have hmap : concatMap a.building.map b.building.map (Fin.natAdd k₀ i₁)
          (Fin.natAdd a.tree.nBranch y₁) = b.building.map i₁ y₁ :=
        funext fun z => concatMap_right_right a.building.map b.building.map i₁ y₁ z
      have hcyl : (fun z => (concatCylinder a.tree b.tree (Fin.natAdd k₀ i₁)
          (Fin.natAdd a.tree.nBranch y₁) z).coord) =
          fun z => (b.tree.cylinder i₁ y₁ z).coord :=
        funext fun z => by rw [concatCylinder_right_right]
      have hcd : cylinderDifferential (concatTree a.tree b.tree) (Fin.natAdd k₀ i₁)
          (Fin.natAdd a.tree.nBranch y₁) x = cylinderDifferential b.tree i₁ y₁ x := by
        funext w; unfold cylinderDifferential; dsimp only [concatTree]; rw [hcyl, concatCylinder_right_right]
      have hline : (concatLine e₀ e₁ he₀ he₁ hmid a.line b.line).line (Fin.natAdd k₀ i₁) =
          fun s => AN.FloerSimplex.faceInclusion e₁ (b.line.line i₁ s) := by
        dsimp only [concatLine]; exact Fin.addCases_right i₁
      change floerJ σ ((concatLine e₀ e₁ he₀ he₁ hmid a.line b.line).line (Fin.natAdd k₀ i₁)
          (concatCylinder a.tree b.tree (Fin.natAdd k₀ i₁) (Fin.natAdd a.tree.nBranch y₁) x).2)
          (AN.unitCircleToAngle.symm (concatCylinder a.tree b.tree (Fin.natAdd k₀ i₁)
            (Fin.natAdd a.tree.nBranch y₁) x).1)
          (concatMap a.building.map b.building.map (Fin.natAdd k₀ i₁) (Fin.natAdd a.tree.nBranch y₁) x)
          (mfderiv 𝓘(ℝ, ℂ) I (concatMap a.building.map b.building.map (Fin.natAdd k₀ i₁)
            (Fin.natAdd a.tree.nBranch y₁)) x v,
           cylinderDifferential (concatTree a.tree b.tree) (Fin.natAdd k₀ i₁)
            (Fin.natAdd a.tree.nBranch y₁) x v) =
        (mfderiv 𝓘(ℝ, ℂ) I (concatMap a.building.map b.building.map (Fin.natAdd k₀ i₁)
          (Fin.natAdd a.tree.nBranch y₁)) x (Complex.I * v),
         cylinderDifferential (concatTree a.tree b.tree) (Fin.natAdd k₀ i₁)
          (Fin.natAdd a.tree.nBranch y₁) x (Complex.I * v))
      rw [hline, concatCylinder_right_right, hmap, hcd, floerJ_push h₁]
      exact b.equation i₁ y₁ hy₁ x hx' v

/-- Canonical `FloerTrajectory.ProductMatch` witness for `concatTraj`. -/
def concatTraj_match {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (b : FloerTrajectory τ₁ r₁ γp₁ k₁) :
    FloerTrajectory.ProductMatch e₀ e₁ a b
      (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b) where
  embA := Fin.castAdd b.tree.nBranch
  embB := Fin.natAdd a.tree.nBranch
  embA_injective := fin_castAdd_injective _ _
  embB_injective := fin_natAdd_injective _ _
  disjoint := fin_castAdd_ne_natAdd
  covers := fin_add_cases
  pieceA x := concatPieceOf_embA a.tree b.tree x
  pieceB y := concatPieceOf_embB a.tree b.tree y
  mainA i := concatMain_left a.tree b.tree i
  mainB j := concatMain_right a.tree b.tree j
  endsA i := ⟨concatNegEnd_left a.tree b.tree i, concatPosEnd_left a.tree b.tree i⟩
  endsB j := ⟨concatNegEnd_right a.tree b.tree j, concatPosEnd_right a.tree b.tree j⟩
  glueA := concatTree_glueA a.tree b.tree
  glueB := concatTree_glueB a.tree b.tree
  cylinderA i x _ z _ := concatCylinder_left_left a.tree b.tree i x z
  cylinderB j y _ z _ := concatCylinder_right_right a.tree b.tree j y z
  lineA i s := by dsimp only [concatTraj, concatLine]; rw [Fin.addCases_left]
  lineB j s := by dsimp only [concatTraj, concatLine]; rw [Fin.addCases_right]
  mapA i x _ z _ := concatMap_left_left a.building.map b.building.map i x z
  mapB j y _ z _ := concatMap_right_right a.building.map b.building.map j y z
  orbitA j := concatOrbit_heq_A h₀ h₁ a.building b.building j
  orbitB j := concatOrbit_heq_B h₀ h₁ hr a.building b.building j

/-! ### Functoriality on isomorphisms and stability preservation -/

/-- Auxiliary `mob` for `concatIso`. -/
def concatMob {k₀ k₁ : ℕ} {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    (mobA : T₀.Branch → AN.RiemannSphere ≃ AN.RiemannSphere)
    (mobB : T₁.Branch → AN.RiemannSphere ≃ AN.RiemannSphere) :
    (concatTree T₀ T₁).Branch → AN.RiemannSphere ≃ AN.RiemannSphere :=
  Fin.addCases (m := T₀.nBranch) (n := T₁.nBranch)
    (motive := fun _ => AN.RiemannSphere ≃ AN.RiemannSphere) mobA mobB

@[simp] theorem concatMob_left {k₀ k₁ : ℕ} {T₀ : AN.FloerCylinderTree k₀}
    {T₁ : AN.FloerCylinderTree k₁}
    (mobA : T₀.Branch → AN.RiemannSphere ≃ AN.RiemannSphere)
    (mobB : T₁.Branch → AN.RiemannSphere ≃ AN.RiemannSphere) (x : T₀.Branch) :
    concatMob mobA mobB (Fin.castAdd T₁.nBranch x) = mobA x :=
  Fin.addCases_left x

@[simp] theorem concatMob_right {k₀ k₁ : ℕ} {T₀ : AN.FloerCylinderTree k₀}
    {T₁ : AN.FloerCylinderTree k₁}
    (mobA : T₀.Branch → AN.RiemannSphere ≃ AN.RiemannSphere)
    (mobB : T₁.Branch → AN.RiemannSphere ≃ AN.RiemannSphere) (y : T₁.Branch) :
    concatMob mobA mobB (Fin.natAdd T₀.nBranch y) = mobB y :=
  Fin.addCases_right y

/-- Helper for `concatIso.glue`: operates directly on `concatTree` without unfolding `concatTraj`. -/
private theorem concatIso_glue
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {a a' : FloerTrajectory τ₀ γm₀ r₀ k₀} {b b' : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (isoA : FloerTrajectory.Iso a a') (isoB : FloerTrajectory.Iso b b')
    (p q : (concatTree a.tree b.tree).Preimage) (hrel : (concatTree a.tree b.tree).GlueRel p q) :
    (concatTree a'.tree b'.tree).GlueRel
      (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree)
        (finAddCongr isoA.branch isoB.branch) (concatMob isoA.mob isoB.mob) p)
      (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree)
        (finAddCongr isoA.branch isoB.branch) (concatMob isoA.mob isoB.mob) q) := by
  let br : (concatTree a.tree b.tree).Branch ≃ (concatTree a'.tree b'.tree).Branch :=
    finAddCongr isoA.branch isoB.branch
  let mb := concatMob isoA.mob isoB.mob
  have hpreL : ∀ (x : Fin a.tree.nBranch) (z : AN.RiemannSphere),
      preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb
        (Fin.castAdd b.tree.nBranch x, z) =
        (Fin.castAdd b'.tree.nBranch (isoA.branch x), isoA.mob x z) := fun x z =>
    Prod.ext (finAddCongr_castAdd isoA.branch isoB.branch x)
      (congrArg (fun e : AN.RiemannSphere ≃ AN.RiemannSphere => e z) (concatMob_left isoA.mob isoB.mob x))
  have hpreR : ∀ (y : Fin b.tree.nBranch) (z : AN.RiemannSphere),
      preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb
        (Fin.natAdd a.tree.nBranch y, z) =
        (Fin.natAdd a'.tree.nBranch (isoB.branch y), isoB.mob y z) := fun y z =>
    Prod.ext (finAddCongr_natAdd isoA.branch isoB.branch y)
      (congrArg (fun e : AN.RiemannSphere ≃ AN.RiemannSphere => e z) (concatMob_right isoA.mob isoB.mob y))
  change (concatTree a'.tree b'.tree).GlueRel
    (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb p)
    (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb q)
  rcases fin_add_cases p.1 with ⟨xp, hxp⟩ | ⟨yp, hyp⟩ <;>
  rcases fin_add_cases q.1 with ⟨xq, hxq⟩ | ⟨yq, hyq⟩
  · have hp : p = (Fin.castAdd b.tree.nBranch xp, p.2) := Prod.ext hxp.symm rfl
    have hq : q = (Fin.castAdd b.tree.nBranch xq, q.2) := Prod.ext hxq.symm rfl
    rw [hp, hq] at hrel ⊢
    rw [hpreL, hpreL]
    have hA := (concatTree_glueA a.tree b.tree (xp, p.2) (xq, q.2)).mpr hrel
    exact (concatTree_glueA a'.tree b'.tree _ _).mp (isoA.glue (xp, p.2) (xq, q.2) hA)
  · have hp : p = (Fin.castAdd b.tree.nBranch xp, p.2) := Prod.ext hxp.symm rfl
    have hq : q = (Fin.natAdd a.tree.nBranch yq, q.2) := Prod.ext hyq.symm rfl
    rw [hp, hq] at hrel ⊢
    rw [hpreL, hpreR]
    obtain ⟨hx, hy⟩ := (concatTree_glue_cross a.tree b.tree (xp, p.2) (yq, q.2)).mp hrel
    refine (concatTree_glue_cross a'.tree b'.tree (isoA.branch xp, isoA.mob xp p.2)
      (isoB.branch yq, isoB.mob yq q.2)).mpr ⟨?_, ?_⟩
    · have h1 := (Prod.mk.inj hx).1
      have h2 := (Prod.mk.inj hx).2
      dsimp [AN.FloerCylinderTree.posPoint] at h1 h2
      rw [h1, h2]
      exact Prod.ext (isoA.main_eq _) (isoA.posEnd_eq _)
    · have h1 := (Prod.mk.inj hy).1
      have h2 := (Prod.mk.inj hy).2
      dsimp [AN.FloerCylinderTree.negPoint] at h1 h2
      rw [h1, h2]
      exact Prod.ext (isoB.main_eq _) (isoB.negEnd_eq _)
  · have hp : p = (Fin.natAdd a.tree.nBranch yp, p.2) := Prod.ext hyp.symm rfl
    have hq : q = (Fin.castAdd b.tree.nBranch xq, q.2) := Prod.ext hxq.symm rfl
    rw [hp, hq] at hrel
    exact (concatTree_glue_cross_rev a.tree b.tree (yp, p.2) (xq, q.2) hrel).elim
  · have hp : p = (Fin.natAdd a.tree.nBranch yp, p.2) := Prod.ext hyp.symm rfl
    have hq : q = (Fin.natAdd a.tree.nBranch yq, q.2) := Prod.ext hyq.symm rfl
    rw [hp, hq] at hrel ⊢
    rw [hpreR, hpreR]
    have hB := (concatTree_glueB a.tree b.tree (yp, p.2) (yq, q.2)).mpr hrel
    exact (concatTree_glueB a'.tree b'.tree _ _).mp (isoB.glue (yp, p.2) (yq, q.2) hB)

/-- Helper for `concatIso.glue_symm`: operates directly on `concatTree` without unfolding `concatTraj`. -/
private theorem concatIso_glue_symm
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {a a' : FloerTrajectory τ₀ γm₀ r₀ k₀} {b b' : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (isoA : FloerTrajectory.Iso a a') (isoB : FloerTrajectory.Iso b b')
    (p q : (concatTree a.tree b.tree).Preimage)
    (hrel : (concatTree a'.tree b'.tree).GlueRel
      (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree)
        (finAddCongr isoA.branch isoB.branch) (concatMob isoA.mob isoB.mob) p)
      (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree)
        (finAddCongr isoA.branch isoB.branch) (concatMob isoA.mob isoB.mob) q)) :
    (concatTree a.tree b.tree).GlueRel p q := by
  let br : (concatTree a.tree b.tree).Branch ≃ (concatTree a'.tree b'.tree).Branch :=
    finAddCongr isoA.branch isoB.branch
  let mb := concatMob isoA.mob isoB.mob
  have hpreL : ∀ (x : Fin a.tree.nBranch) (z : AN.RiemannSphere),
      preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb
        (Fin.castAdd b.tree.nBranch x, z) =
        (Fin.castAdd b'.tree.nBranch (isoA.branch x), isoA.mob x z) := fun x z =>
    Prod.ext (finAddCongr_castAdd isoA.branch isoB.branch x)
      (congrArg (fun e : AN.RiemannSphere ≃ AN.RiemannSphere => e z) (concatMob_left isoA.mob isoB.mob x))
  have hpreR : ∀ (y : Fin b.tree.nBranch) (z : AN.RiemannSphere),
      preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb
        (Fin.natAdd a.tree.nBranch y, z) =
        (Fin.natAdd a'.tree.nBranch (isoB.branch y), isoB.mob y z) := fun y z =>
    Prod.ext (finAddCongr_natAdd isoA.branch isoB.branch y)
      (congrArg (fun e : AN.RiemannSphere ≃ AN.RiemannSphere => e z) (concatMob_right isoA.mob isoB.mob y))
  change (concatTree a'.tree b'.tree).GlueRel
    (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb p)
    (preimageMap (T := concatTree a.tree b.tree) (T' := concatTree a'.tree b'.tree) br mb q) at hrel
  rcases fin_add_cases p.1 with ⟨xp, hxp⟩ | ⟨yp, hyp⟩ <;>
  rcases fin_add_cases q.1 with ⟨xq, hxq⟩ | ⟨yq, hyq⟩
  · have hp : p = (Fin.castAdd b.tree.nBranch xp, p.2) := Prod.ext hxp.symm rfl
    have hq : q = (Fin.castAdd b.tree.nBranch xq, q.2) := Prod.ext hxq.symm rfl
    rw [hp, hq] at hrel ⊢
    rw [hpreL, hpreL] at hrel
    have hA' := (concatTree_glueA a'.tree b'.tree (isoA.branch xp, isoA.mob xp p.2)
      (isoA.branch xq, isoA.mob xq q.2)).mpr hrel
    exact (concatTree_glueA a.tree b.tree _ _).mp (isoA.glue_symm (xp, p.2) (xq, q.2) hA')
  · have hp : p = (Fin.castAdd b.tree.nBranch xp, p.2) := Prod.ext hxp.symm rfl
    have hq : q = (Fin.natAdd a.tree.nBranch yq, q.2) := Prod.ext hyq.symm rfl
    rw [hp, hq] at hrel ⊢
    rw [hpreL, hpreR] at hrel
    obtain ⟨hx, hy⟩ := (concatTree_glue_cross a'.tree b'.tree
      (isoA.branch xp, isoA.mob xp p.2) (isoB.branch yq, isoB.mob yq q.2)).mp hrel
    refine (concatTree_glue_cross a.tree b.tree (xp, p.2) (yq, q.2)).mpr ⟨?_, ?_⟩
    · have h1 : xp = a.tree.main ⟨k₀ - 1, by have := a.tree.one_le; omega⟩ := by
        apply isoA.branch.injective
        rw [isoA.main_eq]
        exact (Prod.mk.inj hx).1
      have h2 : p.2 = a.tree.posEnd ⟨k₀ - 1, by have := a.tree.one_le; omega⟩ := by
        apply (isoA.mob (a.tree.main ⟨k₀ - 1, by have := a.tree.one_le; omega⟩)).injective
        rw [isoA.posEnd_eq, ← h1]
        exact (Prod.mk.inj hx).2
      exact Prod.ext h1 h2
    · have h1 : yq = b.tree.main ⟨0, by have := b.tree.one_le; omega⟩ := by
        apply isoB.branch.injective
        rw [isoB.main_eq]
        exact (Prod.mk.inj hy).1
      have h2 : q.2 = b.tree.negEnd ⟨0, by have := b.tree.one_le; omega⟩ := by
        apply (isoB.mob (b.tree.main ⟨0, by have := b.tree.one_le; omega⟩)).injective
        rw [isoB.negEnd_eq, ← h1]
        exact (Prod.mk.inj hy).2
      exact Prod.ext h1 h2
  · have hp : p = (Fin.natAdd a.tree.nBranch yp, p.2) := Prod.ext hyp.symm rfl
    have hq : q = (Fin.castAdd b.tree.nBranch xq, q.2) := Prod.ext hxq.symm rfl
    rw [hp, hq] at hrel
    rw [hpreR, hpreL] at hrel
    exact (concatTree_glue_cross_rev a'.tree b'.tree
      (isoB.branch yp, isoB.mob yp p.2) (isoA.branch xq, isoA.mob xq q.2) hrel).elim
  · have hp : p = (Fin.natAdd a.tree.nBranch yp, p.2) := Prod.ext hyp.symm rfl
    have hq : q = (Fin.natAdd a.tree.nBranch yq, q.2) := Prod.ext hyq.symm rfl
    rw [hp, hq] at hrel ⊢
    rw [hpreR, hpreR] at hrel
    have hB' := (concatTree_glueB a'.tree b'.tree (isoB.branch yp, isoB.mob yp p.2)
      (isoB.branch yq, isoB.mob yq q.2)).mpr hrel
    exact (concatTree_glueB a.tree b.tree _ _).mp (isoB.glue_symm (yp, p.2) (yq, q.2) hB')

/-- Concatenating two isomorphisms yields an isomorphism of concatenated trajectories. -/
def concatIso {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    {a a' : FloerTrajectory τ₀ γm₀ r₀ k₀} {b b' : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (isoA : FloerTrajectory.Iso a a') (isoB : FloerTrajectory.Iso b b') :
    FloerTrajectory.Iso
      (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)
      (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a' b') where
  branch := finAddCongr isoA.branch isoB.branch
  mob := concatMob isoA.mob isoB.mob
  shift := Fin.addCases (m := k₀) (n := k₁) isoA.shift isoB.shift
  piece_eq c := by
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · change concatPieceOf a'.tree b'.tree (finAddCongr isoA.branch isoB.branch (Fin.castAdd b.tree.nBranch x)) =
        concatPieceOf a.tree b.tree (Fin.castAdd b.tree.nBranch x)
      rw [finAddCongr_castAdd, concatPieceOf_embA, concatPieceOf_embA, isoA.piece_eq]
    · change concatPieceOf a'.tree b'.tree (finAddCongr isoA.branch isoB.branch (Fin.natAdd a.tree.nBranch y)) =
        concatPieceOf a.tree b.tree (Fin.natAdd a.tree.nBranch y)
      rw [finAddCongr_natAdd, concatPieceOf_embB, concatPieceOf_embB, isoB.piece_eq]
  main_eq i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · change finAddCongr isoA.branch isoB.branch (concatMain a.tree b.tree (Fin.castAdd k₁ i₀)) =
        concatMain a'.tree b'.tree (Fin.castAdd k₁ i₀)
      rw [concatMain_left, finAddCongr_castAdd, concatMain_left, isoA.main_eq]
    · change finAddCongr isoA.branch isoB.branch (concatMain a.tree b.tree (Fin.natAdd k₀ i₁)) =
        concatMain a'.tree b'.tree (Fin.natAdd k₀ i₁)
      rw [concatMain_right, finAddCongr_natAdd, concatMain_right, isoB.main_eq]
  mob_holomorphic c := by
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simpa only [concatMob_left] using isoA.mob_holomorphic x
    · simpa only [concatMob_right] using isoB.mob_holomorphic y
  mob_symm_holomorphic c := by
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simpa only [concatMob_left] using isoA.mob_symm_holomorphic x
    · simpa only [concatMob_right] using isoB.mob_symm_holomorphic y
  negEnd_eq i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · dsimp only [concatTraj, concatTree]
      rw [concatMain_left, concatNegEnd_left, concatNegEnd_left, concatMob_left]
      exact isoA.negEnd_eq i₀
    · dsimp only [concatTraj, concatTree]
      rw [concatMain_right, concatNegEnd_right, concatNegEnd_right, concatMob_right]
      exact isoB.negEnd_eq i₁
  posEnd_eq i := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · dsimp only [concatTraj, concatTree]
      rw [concatMain_left, concatPosEnd_left, concatPosEnd_left, concatMob_left]
      exact isoA.posEnd_eq i₀
    · dsimp only [concatTraj, concatTree]
      rw [concatMain_right, concatPosEnd_right, concatPosEnd_right, concatMob_right]
      exact isoB.posEnd_eq i₁
  glue p q hrel := concatIso_glue isoA isoB p q hrel
  glue_symm p q hrel := concatIso_glue_symm isoA isoB p q hrel
  cylinder_eq i c hc x hx := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases fin_add_cases c with ⟨x₀, rfl⟩ | ⟨y₁, rfl⟩
    · have hx₀ : a.tree.pieceOf x₀ = i₀ := fin_castAdd_injective k₀ k₁ (by simpa [concatTraj, concatTree] using hc)
      have hx' : x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i₀ x₀ := by
        simpa [concatTraj, concatTree, cylinderDomain_concat_left] using hx
      dsimp only [concatTraj, concatTree]
      rw [finAddCongr_castAdd, concatMob_left, Fin.addCases_left,
        concatCylinder_left_left, concatCylinder_left_left]
      exact isoA.cylinder_eq i₀ x₀ hx₀ x hx'
    · simp only [concatTraj, concatTree, concatPieceOf_embB] at hc
      exact absurd hc.symm (fin_castAdd_ne_natAdd _ _)
    · simp only [concatTraj, concatTree, concatPieceOf_embA] at hc
      exact absurd hc (fin_castAdd_ne_natAdd _ _)
    · have hy₁ : b.tree.pieceOf y₁ = i₁ := fin_natAdd_injective k₀ k₁ (by simpa [concatTraj, concatTree] using hc)
      have hx' : x ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i₁ y₁ := by
        simpa [concatTraj, concatTree, cylinderDomain_concat_right] using hx
      dsimp only [concatTraj, concatTree]
      rw [finAddCongr_natAdd, concatMob_right, Fin.addCases_right,
        concatCylinder_right_right, concatCylinder_right_right]
      exact isoB.cylinder_eq i₁ y₁ hy₁ x hx'
  line_rel i s := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · change (concatLine e₀ e₁ he₀ he₁ hmid a.line b.line).line (Fin.castAdd k₁ i₀) s =
        (concatLine e₀ e₁ he₀ he₁ hmid a'.line b'.line).line (Fin.castAdd k₁ i₀)
          (s + Fin.addCases isoA.shift isoB.shift (Fin.castAdd k₁ i₀))
      simp only [concatLine, Fin.addCases_left]
      exact congrArg (AN.FloerSimplex.faceInclusion e₀) (isoA.line_rel i₀ s)
    · change (concatLine e₀ e₁ he₀ he₁ hmid a.line b.line).line (Fin.natAdd k₀ i₁) s =
        (concatLine e₀ e₁ he₀ he₁ hmid a'.line b'.line).line (Fin.natAdd k₀ i₁)
          (s + Fin.addCases isoA.shift isoB.shift (Fin.natAdd k₀ i₁))
      simp only [concatLine, Fin.addCases_right]
      exact congrArg (AN.FloerSimplex.faceInclusion e₁) (isoB.line_rel i₁ s)
  vertex_rel j := by
    by_cases hj : j.val ≤ k₀
    · have hjeq : j = Fin.castLE (by omega) (⟨j.val, by omega⟩ : Fin (k₀ + 1)) := Fin.ext rfl
      change concatVertex e₀ e₁ a.line b.line j = concatVertex e₀ e₁ a'.line b'.line j
      rw [hjeq, concatVertex_left, concatVertex_left]
      exact congrArg e₀ (isoA.vertex_rel ⟨j.val, by omega⟩)
    · have hjeq : j = ⟨k₀ + (⟨j.val - k₀, by omega⟩ : Fin (k₁ + 1)).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change concatVertex e₀ e₁ a.line b.line j = concatVertex e₀ e₁ a'.line b'.line j
      rw [hjeq, concatVertex_right e₀ e₁ hmid, concatVertex_right e₀ e₁ hmid]
      exact congrArg e₁ (isoB.vertex_rel ⟨j.val - k₀, by omega⟩)
  map_eq i c hc x hx := by
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases fin_add_cases c with ⟨x₀, rfl⟩ | ⟨y₁, rfl⟩
    · have hx₀ : a.tree.pieceOf x₀ = i₀ := fin_castAdd_injective k₀ k₁ (by simpa [concatTraj, concatTree] using hc)
      have hx' : x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i₀ x₀ := by
        simpa [concatTraj, concatTree, cylinderDomain_concat_left] using hx
      dsimp only [concatTraj, concatTree, concatBuilding]
      rw [finAddCongr_castAdd, concatMob_left, concatMap_left_left, concatMap_left_left]
      exact isoA.map_eq i₀ x₀ hx₀ x hx'
    · simp only [concatTraj, concatTree, concatPieceOf_embB] at hc
      exact absurd hc.symm (fin_castAdd_ne_natAdd _ _)
    · simp only [concatTraj, concatTree, concatPieceOf_embA] at hc
      exact absurd hc (fin_castAdd_ne_natAdd _ _)
    · have hy₁ : b.tree.pieceOf y₁ = i₁ := fin_natAdd_injective k₀ k₁ (by simpa [concatTraj, concatTree] using hc)
      have hx' : x ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i₁ y₁ := by
        simpa [concatTraj, concatTree, cylinderDomain_concat_right] using hx
      dsimp only [concatTraj, concatTree, concatBuilding]
      rw [finAddCongr_natAdd, concatMob_right, concatMap_right_right, concatMap_right_right]
      exact isoB.map_eq i₁ y₁ hy₁ x hx'
  orbit_rel j := by
    by_cases hj : j.val ≤ k₀
    · have hjeq : j = Fin.castLE (by omega) (⟨j.val, by omega⟩ : Fin (k₀ + 1)) := Fin.ext rfl
      change HEq (concatOrbit h₀ h₁ a.building b.building j)
        (concatOrbit h₀ h₁ a'.building b'.building j)
      rw [hjeq]
      exact (concatOrbit_heq_A h₀ h₁ a.building b.building _).trans
        ((isoA.orbit_rel _).trans (concatOrbit_heq_A h₀ h₁ a'.building b'.building _).symm)
    · have hjeq : j = ⟨k₀ + (⟨j.val - k₀, by omega⟩ : Fin (k₁ + 1)).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change HEq (concatOrbit h₀ h₁ a.building b.building j)
        (concatOrbit h₀ h₁ a'.building b'.building j)
      rw [hjeq]
      exact (concatOrbit_heq_B h₀ h₁ hr a.building b.building _).trans
        ((isoB.orbit_rel _).trans (concatOrbit_heq_B h₀ h₁ hr a'.building b'.building _).symm)

/-- Restriction of an automorphism of `concatTraj a b` to the `a`-factor. -/
def splitAutA {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    {a : FloerTrajectory τ₀ γm₀ r₀ k₀} {b : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (φ : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)) :
    FloerTrajectory.Aut a :=
  have hA : ∀ x : a.tree.Branch, (φ.branch (Fin.castAdd b.tree.nBranch x)).val < a.tree.nBranch := by
    intro x
    have hpc := φ.piece_eq (Fin.castAdd b.tree.nBranch x)
    rcases fin_add_cases (φ.branch (Fin.castAdd b.tree.nBranch x)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
    · rw [← hx']; exact x'.isLt
    · rw [← hy'] at hpc
      simp only [concatTraj, concatTree, concatPieceOf_embA, concatPieceOf_embB] at hpc
      exact absurd hpc.symm (fin_castAdd_ne_natAdd _ _)
  have hA_symm : ∀ x : a.tree.Branch,
      (φ.branch.symm (Fin.castAdd b.tree.nBranch x)).val < a.tree.nBranch := by
    intro x
    have hpc := φ.piece_eq (φ.branch.symm (Fin.castAdd b.tree.nBranch x))
    rw [Equiv.apply_symm_apply] at hpc
    rcases fin_add_cases (φ.branch.symm (Fin.castAdd b.tree.nBranch x)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
    · rw [← hx']; exact x'.isLt
    · rw [← hy'] at hpc
      simp only [concatTraj, concatTree, concatPieceOf_embA, concatPieceOf_embB] at hpc
      exact absurd hpc (fin_castAdd_ne_natAdd _ _)
  let brA : a.tree.Branch ≃ a.tree.Branch :=
    { toFun := fun x => ⟨(φ.branch (Fin.castAdd b.tree.nBranch x)).val, hA x⟩
      invFun := fun x => ⟨(φ.branch.symm (Fin.castAdd b.tree.nBranch x)).val, hA_symm x⟩
      left_inv := fun x => by
        apply Fin.ext
        have h1 : Fin.castAdd b.tree.nBranch ⟨(φ.branch (Fin.castAdd b.tree.nBranch x)).val, hA x⟩ =
            φ.branch (Fin.castAdd b.tree.nBranch x) := Fin.ext rfl
        change (φ.branch.symm (Fin.castAdd b.tree.nBranch _)).val = x.val
        rw [h1, Equiv.symm_apply_apply]; rfl
      right_inv := fun x => by
        apply Fin.ext
        have h1 : Fin.castAdd b.tree.nBranch ⟨(φ.branch.symm (Fin.castAdd b.tree.nBranch x)).val, hA_symm x⟩ =
            φ.branch.symm (Fin.castAdd b.tree.nBranch x) := Fin.ext rfl
        change (φ.branch (Fin.castAdd b.tree.nBranch _)).val = x.val
        rw [h1, Equiv.apply_symm_apply]; rfl }
  have hbrA : ∀ x, Fin.castAdd b.tree.nBranch (brA x) = φ.branch (Fin.castAdd b.tree.nBranch x) :=
    fun _ => Fin.ext rfl
  { branch := brA
    mob := fun x => φ.mob (Fin.castAdd b.tree.nBranch x)
    shift := fun i => φ.shift (Fin.castAdd k₁ i)
    piece_eq := fun x => by
      have h := φ.piece_eq (Fin.castAdd b.tree.nBranch x)
      rw [← hbrA x] at h
      simp only [concatTraj, concatTree, concatPieceOf_embA] at h
      exact fin_castAdd_injective k₀ k₁ h
    main_eq := fun i => by
      apply fin_castAdd_injective a.tree.nBranch b.tree.nBranch
      rw [hbrA]
      have h := φ.main_eq (Fin.castAdd k₁ i)
      simpa only [concatTraj, concatTree, concatMain_left] using h
    mob_holomorphic := fun x => φ.mob_holomorphic (Fin.castAdd b.tree.nBranch x)
    mob_symm_holomorphic := fun x => φ.mob_symm_holomorphic (Fin.castAdd b.tree.nBranch x)
    negEnd_eq := fun i => by
      have h := φ.negEnd_eq (Fin.castAdd k₁ i)
      simpa only [concatTraj, concatTree, concatMain_left, concatNegEnd_left] using h
    posEnd_eq := fun i => by
      have h := φ.posEnd_eq (Fin.castAdd k₁ i)
      simpa only [concatTraj, concatTree, concatMain_left, concatPosEnd_left] using h
    glue := fun x y hrel => by
      have h1 := (concatTree_glueA a.tree b.tree x y).mp hrel
      have h2 := φ.glue _ _ h1
      have h3 : preimageMap φ.branch φ.mob (Fin.castAdd b.tree.nBranch x.1, x.2) =
          (Fin.castAdd b.tree.nBranch (brA x.1), φ.mob (Fin.castAdd b.tree.nBranch x.1) x.2) :=
        Prod.ext (hbrA x.1).symm rfl
      have h4 : preimageMap φ.branch φ.mob (Fin.castAdd b.tree.nBranch y.1, y.2) =
          (Fin.castAdd b.tree.nBranch (brA y.1), φ.mob (Fin.castAdd b.tree.nBranch y.1) y.2) :=
        Prod.ext (hbrA y.1).symm rfl
      rw [h3, h4] at h2
      exact (concatTree_glueA a.tree b.tree _ _).mpr h2
    glue_symm := fun x y hrel => by
      have h1 := (concatTree_glueA a.tree b.tree
        (preimageMap brA (fun c => φ.mob (Fin.castAdd b.tree.nBranch c)) x)
        (preimageMap brA (fun c => φ.mob (Fin.castAdd b.tree.nBranch c)) y)).mp hrel
      dsimp only [preimageMap] at h1
      have h3 : (Fin.castAdd b.tree.nBranch (brA x.1), φ.mob (Fin.castAdd b.tree.nBranch x.1) x.2) =
          preimageMap φ.branch φ.mob (Fin.castAdd b.tree.nBranch x.1, x.2) :=
        Prod.ext (hbrA x.1) rfl
      have h4 : (Fin.castAdd b.tree.nBranch (brA y.1), φ.mob (Fin.castAdd b.tree.nBranch y.1) y.2) =
          preimageMap φ.branch φ.mob (Fin.castAdd b.tree.nBranch y.1, y.2) :=
        Prod.ext (hbrA y.1) rfl
      rw [h3, h4] at h1
      exact (concatTree_glueA a.tree b.tree x y).mpr (φ.glue_symm _ _ h1)
    cylinder_eq := fun i x hx z hz => by
      have hc : (concatTree a.tree b.tree).pieceOf (Fin.castAdd b.tree.nBranch x) = Fin.castAdd k₁ i := by
        simp [concatTree, hx]
      have hz' : z ∈ AN.cylinderDomain (concatTree a.tree b.tree).main
          (concatTree a.tree b.tree).negEnd (concatTree a.tree b.tree).posEnd
          (Fin.castAdd k₁ i) (Fin.castAdd b.tree.nBranch x) := by
        simpa [concatTree, cylinderDomain_concat_left] using hz
      have h := φ.cylinder_eq (Fin.castAdd k₁ i) (Fin.castAdd b.tree.nBranch x) hc z hz'
      rw [← hbrA x] at h
      simpa only [concatTraj, concatTree, concatCylinder_left_left] using h
    line_rel := fun i s => by
      have h := φ.line_rel (Fin.castAdd k₁ i) s
      simp only [concatTraj, concatLine, Fin.addCases_left] at h
      exact (AN.FloerSimplex.faceInclusion e₀).injective h
    vertex_rel := fun _ => rfl
    map_eq := fun i x hx z hz => by
      have hc : (concatTree a.tree b.tree).pieceOf (Fin.castAdd b.tree.nBranch x) = Fin.castAdd k₁ i := by
        simp [concatTree, hx]
      have hz' : z ∈ AN.cylinderDomain (concatTree a.tree b.tree).main
          (concatTree a.tree b.tree).negEnd (concatTree a.tree b.tree).posEnd
          (Fin.castAdd k₁ i) (Fin.castAdd b.tree.nBranch x) := by
        simpa [concatTree, cylinderDomain_concat_left] using hz
      have h := φ.map_eq (Fin.castAdd k₁ i) (Fin.castAdd b.tree.nBranch x) hc z hz'
      rw [← hbrA x] at h
      simpa only [concatTraj, concatTree, concatBuilding, concatMap_left_left] using h
    orbit_rel := fun _ => HEq.rfl }

/-- Restriction of an automorphism of `concatTraj a b` to the `b`-factor. -/
def splitAutB {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    {a : FloerTrajectory τ₀ γm₀ r₀ k₀} {b : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (φ : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)) :
    FloerTrajectory.Aut b :=
  have hB : ∀ y : b.tree.Branch, a.tree.nBranch ≤ (φ.branch (Fin.natAdd a.tree.nBranch y)).val := by
    intro y
    have hpc := φ.piece_eq (Fin.natAdd a.tree.nBranch y)
    rcases fin_add_cases (φ.branch (Fin.natAdd a.tree.nBranch y)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
    · rw [← hx'] at hpc
      simp only [concatTraj, concatTree, concatPieceOf_embA, concatPieceOf_embB] at hpc
      exact absurd hpc (fin_castAdd_ne_natAdd _ _)
    · rw [← hy']; simp only [Fin.coe_natAdd]; omega
  have hB_symm : ∀ y : b.tree.Branch,
      a.tree.nBranch ≤ (φ.branch.symm (Fin.natAdd a.tree.nBranch y)).val := by
    intro y
    have hpc := φ.piece_eq (φ.branch.symm (Fin.natAdd a.tree.nBranch y))
    rw [Equiv.apply_symm_apply] at hpc
    rcases fin_add_cases (φ.branch.symm (Fin.natAdd a.tree.nBranch y)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
    · rw [← hx'] at hpc
      simp only [concatTraj, concatTree, concatPieceOf_embA, concatPieceOf_embB] at hpc
      exact absurd hpc.symm (fin_castAdd_ne_natAdd _ _)
    · rw [← hy']; simp only [Fin.coe_natAdd]; omega
  have hlt_sub : ∀ y : b.tree.Branch,
      (φ.branch (Fin.natAdd a.tree.nBranch y)).val - a.tree.nBranch < b.tree.nBranch := fun y => by
    have h1 : (φ.branch (Fin.natAdd a.tree.nBranch y)).val < a.tree.nBranch + b.tree.nBranch :=
      (φ.branch (Fin.natAdd a.tree.nBranch y)).isLt
    have h2 := hB y
    omega
  have hlt_sub_symm : ∀ y : b.tree.Branch,
      (φ.branch.symm (Fin.natAdd a.tree.nBranch y)).val - a.tree.nBranch < b.tree.nBranch := fun y => by
    have h1 : (φ.branch.symm (Fin.natAdd a.tree.nBranch y)).val < a.tree.nBranch + b.tree.nBranch :=
      (φ.branch.symm (Fin.natAdd a.tree.nBranch y)).isLt
    have h2 := hB_symm y
    omega
  let brB : b.tree.Branch ≃ b.tree.Branch :=
    { toFun := fun y => ⟨(φ.branch (Fin.natAdd a.tree.nBranch y)).val - a.tree.nBranch, hlt_sub y⟩
      invFun := fun y => ⟨(φ.branch.symm (Fin.natAdd a.tree.nBranch y)).val - a.tree.nBranch, hlt_sub_symm y⟩
      left_inv := fun y => by
        apply Fin.ext
        have h1 : Fin.natAdd a.tree.nBranch
            ⟨(φ.branch (Fin.natAdd a.tree.nBranch y)).val - a.tree.nBranch, hlt_sub y⟩ =
            φ.branch (Fin.natAdd a.tree.nBranch y) := Fin.ext (by
          simp only [Fin.coe_natAdd]; have := hB y; omega)
        change (φ.branch.symm (Fin.natAdd a.tree.nBranch _)).val - a.tree.nBranch = y.val
        rw [h1, Equiv.symm_apply_apply]; simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left]
      right_inv := fun y => by
        apply Fin.ext
        have h1 : Fin.natAdd a.tree.nBranch
            ⟨(φ.branch.symm (Fin.natAdd a.tree.nBranch y)).val - a.tree.nBranch, hlt_sub_symm y⟩ =
            φ.branch.symm (Fin.natAdd a.tree.nBranch y) := Fin.ext (by
          simp only [Fin.coe_natAdd]; have := hB_symm y; omega)
        change (φ.branch (Fin.natAdd a.tree.nBranch _)).val - a.tree.nBranch = y.val
        rw [h1, Equiv.apply_symm_apply]; simp only [Fin.coe_natAdd, Nat.add_sub_cancel_left] }
  have hbrB : ∀ y, Fin.natAdd a.tree.nBranch (brB y) = φ.branch (Fin.natAdd a.tree.nBranch y) := fun y =>
    Fin.ext (by dsimp only [brB, Equiv.coe_fn_mk]; simp only [Fin.coe_natAdd]; have := hB y; omega)
  { branch := brB
    mob := fun y => φ.mob (Fin.natAdd a.tree.nBranch y)
    shift := fun j => φ.shift (Fin.natAdd k₀ j)
    piece_eq := fun y => by
      have h := φ.piece_eq (Fin.natAdd a.tree.nBranch y)
      rw [← hbrB y] at h
      simp only [concatTraj, concatTree, concatPieceOf_embB] at h
      exact fin_natAdd_injective k₀ k₁ h
    main_eq := fun j => by
      apply fin_natAdd_injective a.tree.nBranch b.tree.nBranch
      rw [hbrB]
      have h := φ.main_eq (Fin.natAdd k₀ j)
      simpa only [concatTraj, concatTree, concatMain_right] using h
    mob_holomorphic := fun y => φ.mob_holomorphic (Fin.natAdd a.tree.nBranch y)
    mob_symm_holomorphic := fun y => φ.mob_symm_holomorphic (Fin.natAdd a.tree.nBranch y)
    negEnd_eq := fun j => by
      have h := φ.negEnd_eq (Fin.natAdd k₀ j)
      simpa only [concatTraj, concatTree, concatMain_right, concatNegEnd_right] using h
    posEnd_eq := fun j => by
      have h := φ.posEnd_eq (Fin.natAdd k₀ j)
      simpa only [concatTraj, concatTree, concatMain_right, concatPosEnd_right] using h
    glue := fun x y hrel => by
      have h1 := (concatTree_glueB a.tree b.tree x y).mp hrel
      have h2 := φ.glue _ _ h1
      have h3 : preimageMap φ.branch φ.mob (Fin.natAdd a.tree.nBranch x.1, x.2) =
          (Fin.natAdd a.tree.nBranch (brB x.1), φ.mob (Fin.natAdd a.tree.nBranch x.1) x.2) :=
        Prod.ext (hbrB x.1).symm rfl
      have h4 : preimageMap φ.branch φ.mob (Fin.natAdd a.tree.nBranch y.1, y.2) =
          (Fin.natAdd a.tree.nBranch (brB y.1), φ.mob (Fin.natAdd a.tree.nBranch y.1) y.2) :=
        Prod.ext (hbrB y.1).symm rfl
      rw [h3, h4] at h2
      exact (concatTree_glueB a.tree b.tree _ _).mpr h2
    glue_symm := fun x y hrel => by
      have h1 := (concatTree_glueB a.tree b.tree
        (preimageMap brB (fun c => φ.mob (Fin.natAdd a.tree.nBranch c)) x)
        (preimageMap brB (fun c => φ.mob (Fin.natAdd a.tree.nBranch c)) y)).mp hrel
      dsimp only [preimageMap] at h1
      have h3 : (Fin.natAdd a.tree.nBranch (brB x.1), φ.mob (Fin.natAdd a.tree.nBranch x.1) x.2) =
          preimageMap φ.branch φ.mob (Fin.natAdd a.tree.nBranch x.1, x.2) :=
        Prod.ext (hbrB x.1) rfl
      have h4 : (Fin.natAdd a.tree.nBranch (brB y.1), φ.mob (Fin.natAdd a.tree.nBranch y.1) y.2) =
          preimageMap φ.branch φ.mob (Fin.natAdd a.tree.nBranch y.1, y.2) :=
        Prod.ext (hbrB y.1) rfl
      rw [h3, h4] at h1
      exact (concatTree_glueB a.tree b.tree x y).mpr (φ.glue_symm _ _ h1)
    cylinder_eq := fun j y hy z hz => by
      have hc : (concatTree a.tree b.tree).pieceOf (Fin.natAdd a.tree.nBranch y) = Fin.natAdd k₀ j := by
        simp [concatTree, hy]
      have hz' : z ∈ AN.cylinderDomain (concatTree a.tree b.tree).main
          (concatTree a.tree b.tree).negEnd (concatTree a.tree b.tree).posEnd
          (Fin.natAdd k₀ j) (Fin.natAdd a.tree.nBranch y) := by
        simpa [concatTree, cylinderDomain_concat_right] using hz
      have h := φ.cylinder_eq (Fin.natAdd k₀ j) (Fin.natAdd a.tree.nBranch y) hc z hz'
      rw [← hbrB y] at h
      simpa only [concatTraj, concatTree, concatCylinder_right_right] using h
    line_rel := fun j s => by
      have h := φ.line_rel (Fin.natAdd k₀ j) s
      simp only [concatTraj, concatLine, Fin.addCases_right] at h
      exact (AN.FloerSimplex.faceInclusion e₁).injective h
    vertex_rel := fun _ => rfl
    map_eq := fun j y hy z hz => by
      have hc : (concatTree a.tree b.tree).pieceOf (Fin.natAdd a.tree.nBranch y) = Fin.natAdd k₀ j := by
        simp [concatTree, hy]
      have hz' : z ∈ AN.cylinderDomain (concatTree a.tree b.tree).main
          (concatTree a.tree b.tree).negEnd (concatTree a.tree b.tree).posEnd
          (Fin.natAdd k₀ j) (Fin.natAdd a.tree.nBranch y) := by
        simpa [concatTree, cylinderDomain_concat_right] using hz
      have h := φ.map_eq (Fin.natAdd k₀ j) (Fin.natAdd a.tree.nBranch y) hc z hz'
      rw [← hbrB y] at h
      simpa only [concatTraj, concatTree, concatBuilding, concatMap_right_right] using h
    orbit_rel := fun _ => HEq.rfl }

theorem splitAut_injective {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    {a : FloerTrajectory τ₀ γm₀ r₀ k₀} {b : FloerTrajectory τ₁ r₁ γp₁ k₁} :
    Function.Injective (fun φ : FloerTrajectory.Aut (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b) =>
      (splitAutA h₀ h₁ he₀ he₁ hmid hr hm hp φ, splitAutB h₀ h₁ he₀ he₁ hmid hr hm hp φ)) := by
  intro φ₁ φ₂ h
  have hA := congrArg Prod.fst h
  have hB := congrArg Prod.snd h
  have hbr : φ₁.branch = φ₂.branch := by
    apply Equiv.ext
    intro c
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := congrArg (fun ψ : FloerTrajectory.Aut a => (ψ.branch x).val) hA
      exact Fin.ext hx
    · have hy := congrArg (fun ψ : FloerTrajectory.Aut b => (ψ.branch y).val) hB
      have hge1 : a.tree.nBranch ≤ (φ₁.branch (Fin.natAdd a.tree.nBranch y)).val := by
        have hpc := φ₁.piece_eq (Fin.natAdd a.tree.nBranch y)
        rcases fin_add_cases (φ₁.branch (Fin.natAdd a.tree.nBranch y)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
        · rw [← hx'] at hpc
          simp only [concatTraj, concatTree, concatPieceOf_embA, concatPieceOf_embB] at hpc
          exact absurd hpc (fin_castAdd_ne_natAdd _ _)
        · rw [← hy']; simp only [Fin.coe_natAdd]; omega
      have hge2 : a.tree.nBranch ≤ (φ₂.branch (Fin.natAdd a.tree.nBranch y)).val := by
        have hpc := φ₂.piece_eq (Fin.natAdd a.tree.nBranch y)
        rcases fin_add_cases (φ₂.branch (Fin.natAdd a.tree.nBranch y)) with ⟨x', hx'⟩ | ⟨y', hy'⟩
        · rw [← hx'] at hpc
          simp only [concatTraj, concatTree, concatPieceOf_embA, concatPieceOf_embB] at hpc
          exact absurd hpc (fin_castAdd_ne_natAdd _ _)
        · rw [← hy']; simp only [Fin.coe_natAdd]; omega
      dsimp [splitAutB] at hy
      exact Fin.ext (by omega)
  have hmob : φ₁.mob = φ₂.mob := by
    funext c
    rcases fin_add_cases c with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun ψ : FloerTrajectory.Aut a => ψ.mob x) hA
    · exact congrArg (fun ψ : FloerTrajectory.Aut b => ψ.mob y) hB
  have hshift : φ₁.shift = φ₂.shift := by
    funext i
    rcases fin_add_cases i with ⟨i₀, rfl⟩ | ⟨i₁, rfl⟩
    · exact congrArg (fun ψ : FloerTrajectory.Aut a => ψ.shift i₀) hA
    · exact congrArg (fun ψ : FloerTrajectory.Aut b => ψ.shift i₁) hB
  cases φ₁; cases φ₂
  simp only [FloerTrajectory.Match.mk.injEq] at hbr hmob hshift ⊢
  exact ⟨hbr, hmob, hshift⟩

theorem concatTraj_isStable {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    {a : FloerTrajectory τ₀ γm₀ r₀ k₀} {b : FloerTrajectory τ₁ r₁ γp₁ k₁}
    (ha : a.IsStable) (hb : b.IsStable) :
    (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).IsStable := by
  haveI : Finite (FloerTrajectory.Aut a) := ha
  haveI : Finite (FloerTrajectory.Aut b) := hb
  exact Finite.of_injective _ (splitAut_injective h₀ h₁ he₀ he₁ hmid hr hm hp)

/-- The product (concatenation) map on stable Floer trajectory moduli spaces. -/
def prodModuliMap {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp) :
    FloerModuli τ₀ γm₀ r₀ × FloerModuli τ₁ r₁ γp₁ → FloerModuli σ γm γp :=
  fun p =>
    Quot.liftOn₂ p.1 p.2
      (fun a b => StableTrajectory.mk
        (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a.1.2 b.1.2)
        (concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp a.2 b.2))
      (by
        rintro ⟨⟨k₀, a⟩, ha⟩ ⟨⟨k₁, b₁⟩, hb₁⟩ ⟨⟨k₁', b₂⟩, hb₂⟩ ⟨hk, ⟨isoB⟩⟩
        dsimp only at hk
        subst hk
        exact Quot.sound ⟨rfl, ⟨concatIso h₀ h₁ he₀ he₁ hmid hr hm hp
          (FloerTrajectory.Iso.refl a) isoB⟩⟩)
      (by
        rintro ⟨⟨k₀, a₁⟩, ha₁⟩ ⟨⟨k₀', a₂⟩, ha₂⟩ ⟨⟨k₁, b⟩, hb⟩ ⟨hk, ⟨isoA⟩⟩
        dsimp only at hk
        subst hk
        exact Quot.sound ⟨rfl, ⟨concatIso h₀ h₁ he₀ he₁ hmid hr hm hp
          isoA (FloerTrajectory.Iso.refl b)⟩⟩)

theorem prodModuliMap_mk {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
    {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
    {σ : AN.FloerHamiltonianSimplex symp n}
    (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
    {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
    {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (ha : a.IsStable)
    (b : FloerTrajectory τ₁ r₁ γp₁ k₁) (hb : b.IsStable) :
    prodModuliMap h₀ h₁ he₀ he₁ hmid hr hm hp (StableTrajectory.mk a ha, StableTrajectory.mk b hb) =
      StableTrajectory.mk (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b)
        (concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp ha hb) :=
  rfl

end ConcatTrajectory

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct
end
