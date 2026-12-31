import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree

/-!
# Glue relations on `concatTree` and concatenation of Morse paths (`ConcatLine`)
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatLine

section GlueRel

variable {k₀ k₁ : ℕ} (T₀ : AN.FloerCylinderTree k₀) (T₁ : AN.FloerCylinderTree k₁)

theorem glueRel_embA (x y : T₀.Preimage) :
    T₀.GlueRel x y ↔
      (concatTree T₀ T₁).GlueRel (embA T₀ T₁ x.1, x.2) (embA T₀ T₁ y.1, y.2) := by
  constructor
  · rintro (⟨n, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
    · left; refine ⟨Fin.castAdd T₁.nBubble n, ?_, ?_⟩
      · ext <;> simp [concatTree, hx]
      · ext <;> simp [concatTree, hy]
    · right
      refine ⟨Fin.castAdd k₁ i, by simp; omega, ?_, ?_⟩
      · ext <;> simp [concatTree, AN.FloerCylinderTree.posPoint, hx]
      · have hidx : (⟨(Fin.castAdd k₁ i).val + 1, by simp; omega⟩ : Fin (k₀ + k₁)) =
            Fin.castAdd k₁ ⟨i.val + 1, hi⟩ := Fin.ext rfl
        rw [hidx]; simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_castAdd,
          concatNegEnd_castAdd, hy]
  · rintro (⟨n, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
    · refine Fin.addCases (motive := fun n =>
        (embA T₀ T₁ x.1, x.2) = (concatTree T₀ T₁).bubbleNode n 0 →
        (embA T₀ T₁ y.1, y.2) = (concatTree T₀ T₁).bubbleNode n 1 → _) ?_ ?_ n hx hy
      · intro n₀ hx₀ hy₀
        left
        simp only [concatTree, concatBubbleNode_castAdd, Prod.mk.injEq,
          (embA_injective T₀ T₁).eq_iff] at hx₀ hy₀
        exact ⟨n₀, Prod.ext hx₀.1 hx₀.2, Prod.ext hy₀.1 hy₀.2⟩
      · intro n₁ hx₁ _
        simp only [concatTree, concatBubbleNode_natAdd, Prod.mk.injEq] at hx₁
        exact absurd hx₁.1 (embA_ne_embB T₀ T₁ _ _)
    · refine Fin.addCases (motive := fun i => ∀ (hi : i.val + 1 < k₀ + k₁),
        (embA T₀ T₁ x.1, x.2) = (concatTree T₀ T₁).posPoint i →
        (embA T₀ T₁ y.1, y.2) = (concatTree T₀ T₁).negPoint ⟨i.val + 1, hi⟩ → _) ?_ ?_ i hi hx hy
      · intro i₀ hi₀ hx₀ hy₀
        by_cases hlt : i₀.val + 1 < k₀
        · right
          have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
              Fin.castAdd k₁ ⟨i₀.val + 1, hlt⟩ := Fin.ext rfl
          rw [hidx] at hy₀
          simp only [concatTree, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint,
            concatMain_castAdd, concatPosEnd_castAdd, concatNegEnd_castAdd, Prod.mk.injEq,
            (embA_injective T₀ T₁).eq_iff] at hx₀ hy₀
          exact ⟨i₀, hlt, Prod.ext hx₀.1 hx₀.2, Prod.ext hy₀.1 hy₀.2⟩
        · have hidx : (⟨(Fin.castAdd k₁ i₀).val + 1, hi₀⟩ : Fin (k₀ + k₁)) =
              Fin.natAdd k₀ ⟨0, by have := T₁.one_le; omega⟩ := by ext; simp; omega
          rw [hidx] at hy₀
          simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_natAdd,
            Prod.mk.injEq] at hy₀
          exact absurd hy₀.1 (embA_ne_embB T₀ T₁ _ _)
      · intro i₁ _ hx₁ _
        simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_natAdd,
          Prod.mk.injEq] at hx₁
        exact absurd hx₁.1 (embA_ne_embB T₀ T₁ _ _)

theorem glueRel_embB (x y : T₁.Preimage) :
    T₁.GlueRel x y ↔
      (concatTree T₀ T₁).GlueRel (embB T₀ T₁ x.1, x.2) (embB T₀ T₁ y.1, y.2) := by
  constructor
  · rintro (⟨n, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
    · left; refine ⟨Fin.natAdd T₀.nBubble n, ?_, ?_⟩
      · ext <;> simp [concatTree, hx]
      · ext <;> simp [concatTree, hy]
    · right
      refine ⟨Fin.natAdd k₀ i, by simp; omega, ?_, ?_⟩
      · ext <;> simp [concatTree, AN.FloerCylinderTree.posPoint, hx]
      · have hidx : (⟨(Fin.natAdd k₀ i).val + 1, by simp; omega⟩ : Fin (k₀ + k₁)) =
            Fin.natAdd k₀ ⟨i.val + 1, hi⟩ := by ext; simp; omega
        rw [hidx]; simp only [concatTree, AN.FloerCylinderTree.negPoint, concatMain_natAdd,
          concatNegEnd_natAdd, hy]
  · rintro (⟨n, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
    · refine Fin.addCases (motive := fun n =>
        (embB T₀ T₁ x.1, x.2) = (concatTree T₀ T₁).bubbleNode n 0 →
        (embB T₀ T₁ y.1, y.2) = (concatTree T₀ T₁).bubbleNode n 1 → _) ?_ ?_ n hx hy
      · intro n₀ hx₀ _
        simp only [concatTree, concatBubbleNode_castAdd, Prod.mk.injEq] at hx₀
        exact absurd hx₀.1.symm (embA_ne_embB T₀ T₁ _ _)
      · intro n₁ hx₁ hy₁
        left
        simp only [concatTree, concatBubbleNode_natAdd, Prod.mk.injEq,
          (embB_injective T₀ T₁).eq_iff] at hx₁ hy₁
        exact ⟨n₁, Prod.ext hx₁.1 hx₁.2, Prod.ext hy₁.1 hy₁.2⟩
    · refine Fin.addCases (motive := fun i => ∀ (hi : i.val + 1 < k₀ + k₁),
        (embB T₀ T₁ x.1, x.2) = (concatTree T₀ T₁).posPoint i →
        (embB T₀ T₁ y.1, y.2) = (concatTree T₀ T₁).negPoint ⟨i.val + 1, hi⟩ → _) ?_ ?_ i hi hx hy
      · intro i₀ _ hx₀ _
        simp only [concatTree, AN.FloerCylinderTree.posPoint, concatMain_castAdd,
          Prod.mk.injEq] at hx₀
        exact absurd hx₀.1.symm (embA_ne_embB T₀ T₁ _ _)
      · intro i₁ hi₁ hx₁ hy₁
        right
        have hlt : i₁.val + 1 < k₁ := by simp only [Fin.coe_natAdd] at hi₁; omega
        have hidx : (⟨(Fin.natAdd k₀ i₁).val + 1, hi₁⟩ : Fin (k₀ + k₁)) =
            Fin.natAdd k₀ ⟨i₁.val + 1, hlt⟩ := by ext; simp; omega
        rw [hidx] at hy₁
        simp only [concatTree, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint,
          concatMain_natAdd, concatPosEnd_natAdd, concatNegEnd_natAdd, Prod.mk.injEq,
          (embB_injective T₀ T₁).eq_iff] at hx₁ hy₁
        exact ⟨i₁, hlt, Prod.ext hx₁.1 hx₁.2, Prod.ext hy₁.1 hy₁.2⟩

end GlueRel

section SimplexFace

variable {m n : ℕ}

def firstFaceIndex (e : AN.FloerSimplex.Face m n) (j : Fin n)
    (h : n ≤ j.val + (e (Fin.last m)).val) : Fin (m + 1) :=
  (Finset.univ.filter fun r : Fin (m + 1) => n ≤ j.val + (e r).val).min'
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem firstFaceIndex_spec (e : AN.FloerSimplex.Face m n) (j : Fin n)
    (h : n ≤ j.val + (e (Fin.last m)).val) :
    n ≤ j.val + (e (firstFaceIndex e j h)).val :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun r : Fin (m + 1) => n ≤ j.val + (e r).val)
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)).2

theorem firstFaceIndex_le (e : AN.FloerSimplex.Face m n) (j : Fin n)
    (h : n ≤ j.val + (e (Fin.last m)).val) {r : Fin (m + 1)} (hr : n ≤ j.val + (e r).val) :
    firstFaceIndex e j h ≤ r :=
  Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)

theorem faceInclusion_apply_eq (e : AN.FloerSimplex.Face m n) (x : AN.FloerSimplex m) (j : Fin n) :
    (AN.FloerSimplex.faceInclusion e x).val j =
      if h : n ≤ j.val + (e (Fin.last m)).val then
        AN.FloerSimplex.tail x (firstFaceIndex e j h)
      else 0 := by
  change (AN.FloerSimplex.faceMap e x).val j = _
  simp only [AN.FloerSimplex.faceMap]
  split_ifs with h
  · apply le_antisymm
    · apply Finset.sup'_le; intro r _; dsimp only
      split_ifs with hr
      · exact AN.FloerSimplex.tail_anti x (firstFaceIndex_le e j h hr)
      · exact (AN.FloerSimplex.tail_bounds x _).1
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (firstFaceIndex e j h)))
      dsimp only; rw [if_pos (firstFaceIndex_spec e j h)]
  · apply le_antisymm
    · apply Finset.sup'_le; intro r _; dsimp only
      have hnr : ¬ n ≤ j.val + (e r).val := by
        have hle : (e r).val ≤ (e (Fin.last m)).val := e.monotone (Fin.le_last r)
        omega
      rw [if_neg hnr]
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (m + 1))))
      dsimp only
      split_ifs <;> [exact (AN.FloerSimplex.tail_bounds x _).1; exact le_rfl]

theorem continuous_faceInclusion (e : AN.FloerSimplex.Face m n) :
    Continuous (AN.FloerSimplex.faceInclusion e) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun j => ?_
  have heq : (fun x : AN.FloerSimplex m => (AN.FloerSimplex.faceInclusion e x).val j) =
      fun x => if h : n ≤ j.val + (e (Fin.last m)).val then
        AN.FloerSimplex.tail x (firstFaceIndex e j h) else 0 :=
    funext fun x => faceInclusion_apply_eq e x j
  change Continuous (fun x : AN.FloerSimplex m => (AN.FloerSimplex.faceInclusion e x).val j)
  rw [heq]; split_ifs with h
  · unfold AN.FloerSimplex.tail; split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_subtype_val
  · exact continuous_const

theorem faceInclusion_smooth {k : ℕ} (e : AN.FloerSimplex.Face m n)
    (p : AN.FloerMorsePath m k) (i : Fin k) :
    ContDiff ℝ ⊤ (fun s => (AN.FloerSimplex.faceInclusion e (p.line i s)).val) := by
  rw [contDiff_pi]; intro j
  have heq : (fun s => (AN.FloerSimplex.faceInclusion e (p.line i s)).val j) =
      fun s => if h : n ≤ j.val + (e (Fin.last m)).val then
        AN.FloerSimplex.tail (p.line i s) (firstFaceIndex e j h) else 0 :=
    funext fun s => faceInclusion_apply_eq e (p.line i s) j
  rw [heq]; split_ifs with h
  · unfold AN.FloerSimplex.tail; split_ifs
    · exact contDiff_const
    · exact (contDiff_pi.mp (p.smooth i)) _
  · exact contDiff_const

theorem faceInclusion_flow {k : ℕ} (e : AN.FloerSimplex.Face m n)
    (p : AN.FloerMorsePath m k) (i : Fin k) (s : ℝ) (j : Fin n) :
    HasDerivAt (fun t => (AN.FloerSimplex.faceInclusion e (p.line i t)).val j)
      (AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j) s := by
  have heq : (fun t => (AN.FloerSimplex.faceInclusion e (p.line i t)).val j) =
      fun t => if h : n ≤ j.val + (e (Fin.last m)).val then
        AN.FloerSimplex.tail (p.line i t) (firstFaceIndex e j h) else 0 :=
    funext fun t => faceInclusion_apply_eq e (p.line i t) j
  rw [heq]; split_ifs with h
  · unfold AN.FloerSimplex.tail; split_ifs with h0
    · have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j = 0 := by
        unfold AN.FloerSimplex.velocity
        rw [faceInclusion_apply_eq, dif_pos h, AN.FloerSimplex.tail, dif_pos h0,
          mul_one, Real.sin_pi, mul_zero]
      rw [hvel]; exact hasDerivAt_const s (1 : ℝ)
    · have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j =
          AN.FloerSimplex.velocity (p.line i s).val ⟨m - (firstFaceIndex e j h).val, by omega⟩ := by
        unfold AN.FloerSimplex.velocity
        rw [faceInclusion_apply_eq, dif_pos h, AN.FloerSimplex.tail, dif_neg h0]
      rw [hvel]; exact p.flow i s ⟨m - (firstFaceIndex e j h).val, by omega⟩
  · have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j = 0 := by
      unfold AN.FloerSimplex.velocity
      rw [faceInclusion_apply_eq, dif_neg h, mul_zero, Real.sin_zero, mul_zero]
    rw [hvel]; exact hasDerivAt_const s (0 : ℝ)

end SimplexFace

section ConcatPath

variable {m₀ m₁ n k₀ k₁ : ℕ}

def concatVertex (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁)
    (j : Fin (k₀ + k₁ + 1)) : Fin (n + 1) :=
  if h : j.val ≤ k₀ then e₀ (p₀.vertex ⟨j.val, by omega⟩)
  else e₁ (p₁.vertex ⟨j.val - k₀, by omega⟩)

def concatLineFun (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁) :
    Fin (k₀ + k₁) → ℝ → AN.FloerSimplex n :=
  Fin.addCases
    (fun i s => AN.FloerSimplex.faceInclusion e₀ (p₀.line i s))
    (fun i s => AN.FloerSimplex.faceInclusion e₁ (p₁.line i s))

@[simp] theorem concatLineFun_castAdd (e₀ : AN.FloerSimplex.Face m₀ n)
    (e₁ : AN.FloerSimplex.Face m₁ n) (p₀ : AN.FloerMorsePath m₀ k₀)
    (p₁ : AN.FloerMorsePath m₁ k₁) (i : Fin k₀) (s : ℝ) :
    concatLineFun e₀ e₁ p₀ p₁ (Fin.castAdd k₁ i) s =
      AN.FloerSimplex.faceInclusion e₀ (p₀.line i s) := by
  simp only [concatLineFun, Fin.addCases_left]

@[simp] theorem concatLineFun_natAdd (e₀ : AN.FloerSimplex.Face m₀ n)
    (e₁ : AN.FloerSimplex.Face m₁ n) (p₀ : AN.FloerMorsePath m₀ k₀)
    (p₁ : AN.FloerMorsePath m₁ k₁) (i : Fin k₁) (s : ℝ) :
    concatLineFun e₀ e₁ p₀ p₁ (Fin.natAdd k₀ i) s =
      AN.FloerSimplex.faceInclusion e₁ (p₁.line i s) := by
  simp only [concatLineFun, Fin.addCases_right]

/-- Concatenation of two broken Morse flow lines along `e₀`, `e₁`. -/
def concatLine (e₀ : AN.FloerSimplex.Face m₀ n) (e₁ : AN.FloerSimplex.Face m₁ n)
    (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n)
    (hmid : e₀ (Fin.last m₀) = e₁ 0)
    (p₀ : AN.FloerMorsePath m₀ k₀) (p₁ : AN.FloerMorsePath m₁ k₁) :
    AN.FloerMorsePath n (k₀ + k₁) where
  positive := by have := p₀.positive; omega
  vertex := concatVertex e₀ e₁ p₀ p₁
  first := by simp [concatVertex, p₀.first, he₀]
  last := by
    have hpos := p₁.positive; unfold concatVertex; rw [dif_neg (by simp; omega)]
    have hidx : (⟨(Fin.last (k₀ + k₁)).val - k₀, by omega⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by ext; simp
    rw [hidx, p₁.last, he₁]
  ordered := by
    intro a b hab; have hab' : a.val ≤ b.val := hab; unfold concatVertex
    split_ifs with ha hb hb
    · exact e₀.monotone (p₀.ordered (Fin.mk_le_mk.mpr hab'))
    · exact (e₀.monotone (Fin.le_last _)).trans (hmid.le.trans (e₁.monotone (Fin.zero_le _)))
    · omega
    · exact e₁.monotone (p₁.ordered (Fin.mk_le_mk.mpr (by omega)))
  line := concatLineFun e₀ e₁ p₀ p₁
  smooth := Fin.addCases
    (fun i => by simpa only [concatLineFun_castAdd] using faceInclusion_smooth e₀ p₀ i)
    (fun i => by simpa only [concatLineFun_natAdd] using faceInclusion_smooth e₁ p₁ i)
  flow := Fin.addCases
    (fun i s j => by simpa only [concatLineFun_castAdd] using faceInclusion_flow e₀ p₀ i s j)
    (fun i s j => by simpa only [concatLineFun_natAdd] using faceInclusion_flow e₁ p₁ i s j)
  leftLimit := by
    refine Fin.addCases ?_ ?_
    · intro i₀
      have hle : (Fin.castAdd k₁ i₀).castSucc.val ≤ k₀ := Nat.le_of_lt i₀.isLt
      have hfun : concatLineFun e₀ e₁ p₀ p₁ (Fin.castAdd k₁ i₀) =
          ⇑(AN.FloerSimplex.faceInclusion e₀) ∘ p₀.line i₀ := funext (concatLineFun_castAdd _ _ _ _ i₀)
      rw [hfun]; simp only [concatVertex, dif_pos hle]
      have hidx : (⟨(Fin.castAdd k₁ i₀).castSucc.val, by omega⟩ : Fin (k₀ + 1)) = i₀.castSucc :=
        Fin.ext rfl
      rw [hidx, ← AN.FloerSimplex.faceInclusion_vertex]
      exact ((continuous_faceInclusion e₀).tendsto _).comp (p₀.leftLimit i₀)
    · intro i₁
      have hfun : concatLineFun e₀ e₁ p₀ p₁ (Fin.natAdd k₀ i₁) =
          ⇑(AN.FloerSimplex.faceInclusion e₁) ∘ p₁.line i₁ := funext (concatLineFun_natAdd _ _ _ _ i₁)
      rw [hfun]; simp only [concatVertex]
      by_cases h0 : i₁.val = 0
      · have hle : (Fin.natAdd k₀ i₁).castSucc.val ≤ k₀ := by simp [h0]
        rw [dif_pos hle]
        have hidx : (⟨(Fin.natAdd k₀ i₁).castSucc.val, by omega⟩ : Fin (k₀ + 1)) = Fin.last k₀ := by
          ext; simp [h0]
        have hi₁ : i₁.castSucc = 0 := by ext; simp [h0]
        rw [hidx, p₀.last, hmid, ← p₁.first, ← hi₁, ← AN.FloerSimplex.faceInclusion_vertex]
        exact ((continuous_faceInclusion e₁).tendsto _).comp (p₁.leftLimit i₁)
      · have hgt : ¬ (Fin.natAdd k₀ i₁).castSucc.val ≤ k₀ := by simp; omega
        rw [dif_neg hgt]
        have hidx : (⟨(Fin.natAdd k₀ i₁).castSucc.val - k₀, by omega⟩ : Fin (k₁ + 1)) =
            i₁.castSucc := by ext; simp
        rw [hidx, ← AN.FloerSimplex.faceInclusion_vertex]
        exact ((continuous_faceInclusion e₁).tendsto _).comp (p₁.leftLimit i₁)
  rightLimit := by
    refine Fin.addCases ?_ ?_
    · intro i₀
      have hle : (Fin.castAdd k₁ i₀).succ.val ≤ k₀ := by simp; omega
      have hfun : concatLineFun e₀ e₁ p₀ p₁ (Fin.castAdd k₁ i₀) =
          ⇑(AN.FloerSimplex.faceInclusion e₀) ∘ p₀.line i₀ := funext (concatLineFun_castAdd _ _ _ _ i₀)
      rw [hfun]; simp only [concatVertex, dif_pos hle]
      have hidx : (⟨(Fin.castAdd k₁ i₀).succ.val, by omega⟩ : Fin (k₀ + 1)) = i₀.succ :=
        Fin.ext rfl
      rw [hidx, ← AN.FloerSimplex.faceInclusion_vertex]
      exact ((continuous_faceInclusion e₀).tendsto _).comp (p₀.rightLimit i₀)
    · intro i₁
      have hgt : ¬ (Fin.natAdd k₀ i₁).succ.val ≤ k₀ := by simp; omega
      have hfun : concatLineFun e₀ e₁ p₀ p₁ (Fin.natAdd k₀ i₁) =
          ⇑(AN.FloerSimplex.faceInclusion e₁) ∘ p₁.line i₁ := funext (concatLineFun_natAdd _ _ _ _ i₁)
      rw [hfun]; simp only [concatVertex, dif_neg hgt]
      have hidx : (⟨(Fin.natAdd k₀ i₁).succ.val - k₀, by omega⟩ : Fin (k₁ + 1)) = i₁.succ := by
        ext; simp; omega
      rw [hidx, ← AN.FloerSimplex.faceInclusion_vertex]
      exact ((continuous_faceInclusion e₁).tendsto _).comp (p₁.rightLimit i₁)

@[simp] theorem concatLine_line_castAdd (e₀ : AN.FloerSimplex.Face m₀ n)
    (e₁ : AN.FloerSimplex.Face m₁ n) (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n)
    (hmid : e₀ (Fin.last m₀) = e₁ 0) (p₀ : AN.FloerMorsePath m₀ k₀)
    (p₁ : AN.FloerMorsePath m₁ k₁) (i : Fin k₀) (s : ℝ) :
    (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.castAdd k₁ i) s =
      AN.FloerSimplex.faceInclusion e₀ (p₀.line i s) :=
  concatLineFun_castAdd e₀ e₁ p₀ p₁ i s

@[simp] theorem concatLine_line_natAdd (e₀ : AN.FloerSimplex.Face m₀ n)
    (e₁ : AN.FloerSimplex.Face m₁ n) (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n)
    (hmid : e₀ (Fin.last m₀) = e₁ 0) (p₀ : AN.FloerMorsePath m₀ k₀)
    (p₁ : AN.FloerMorsePath m₁ k₁) (i : Fin k₁) (s : ℝ) :
    (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.natAdd k₀ i) s =
      AN.FloerSimplex.faceInclusion e₁ (p₁.line i s) :=
  concatLineFun_natAdd e₀ e₁ p₀ p₁ i s

end ConcatPath

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatLine
end
