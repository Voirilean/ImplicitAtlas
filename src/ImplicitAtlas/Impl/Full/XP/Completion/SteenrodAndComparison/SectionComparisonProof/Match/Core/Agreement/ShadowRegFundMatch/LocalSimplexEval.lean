import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.LocalPartition
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.Basic

/-!
# Singular local evaluation of `localCocycle`

Computes `localCocycle f hf` on `Shadow.simplexImage (stairPart f hf) d (f ∘ VFC.barySimplex 1)`
(obtaining `+1` via exact cancellation of `refineSign` and `pullSign`) and proves that for any
singular cycle `z_cyc` with local degree `μ` at `f 0` along `barySimplex 1` and any Steenrod cycle
`y_st` matching `[z_cyc]` under `Shadow.Matches`, `localCocycle f hf (evalCoord (stairPart f hf) d y_st) = μ`.
-/

open CategoryTheory
open scoped Classical NNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

section LocalSimplexEval

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℕ} (f : C(VFC.Rn d, X)) (hf : Topology.IsOpenEmbedding f)

local instance (priority := high) partsOrder (Q : Pieces X) : LinearOrder ↥Q.parts := nerveOrder Q
local instance (priority := high) partsLT (Q : Pieces X) : LT ↥Q.parts := (nerveOrder Q).toPreorder.toLT
local instance (priority := high) partsLE (Q : Pieces X) : LE ↥Q.parts := (nerveOrder Q).toPreorder.toLE

/-- The unit barycentric simplex pushed into `X` along `f`. -/
def baryF : C(VFC.DeltaQ d, X) :=
  ⟨fun u => f (VFC.barySimplex 1 u), f.continuous.comp (VFC.continuous_barySimplex 1)⟩

theorem barySimplex_mem_interior (u : VFC.DeltaQ d) : VFC.barySimplex 1 u ∈ stairInterior d 1 := by
  intro i
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    have : 1 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ (u.val i.succ : ℝ) := (u.val i.succ).coe_nonneg
  have h1 : (u.val i.succ : ℝ) ≤ 1 := by
    have hsum : (∑ j : Fin (d + 1), (u.val j : ℝ)) = 1 := by exact_mod_cast u.property
    have hle := Finset.single_le_sum (f := fun j : Fin (d + 1) => (u.val j : ℝ))
      (fun j _ => (u.val j : ℝ≥0).coe_nonneg) (Finset.mem_univ i.succ)
    linarith
  have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  have hlt1 : 1 / ((d : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  change (1 : ℝ) * ((u.val i.succ : ℝ) - 1 / ((d : ℝ) + 1)) ∈ Set.Ioo (-1) 1
  constructor <;> linarith

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] in
theorem label_eq_of_mem {P : Pieces X} {E : ↥P.parts} {x : X} (hx : x ∈ E.val) :
    Shadow.label P x = E := by
  apply Subtype.ext; by_contra hne
  exact Set.disjoint_left.mp (P.pairwiseDisjoint (P.covers x).choose_spec.1 E.2 hne)
    (P.covers x).choose_spec.2 hx

omit [T2Space X] in
theorem label_baryF_vertex (a : Fin (d + 1)) :
    Shadow.label (stairPart f hf) (baryF f (Shadow.vertex d a)) = innerPart f hf a := by
  refine label_eq_of_mem ⟨VFC.barySimplex 1 (Shadow.vertex d a), ?_, rfl⟩
  have hInt := barySimplex_mem_interior (d := d) (Shadow.vertex d a)
  cases a using Fin.cases with
  | zero =>
    refine ⟨hInt, fun i => ?_⟩
    change (1 : ℝ) * (((if i.succ = (0 : Fin (d + 1)) then (1 : ℝ≥0) else 0) : ℝ) - 1 / ((d : ℝ) + 1)) < 0
    rw [if_neg (Fin.succ_ne_zero i)]; simp only [NNReal.coe_zero, zero_sub, one_mul]
    have : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    linarith
  | succ j =>
    refine ⟨hInt, ?_, fun i hi => ?_⟩
    · simp only [VFC.barySimplex, Shadow.vertex, Fin.eta, if_pos rfl, ↓reduceIte, NNReal.coe_one, one_mul]
      have : 1 / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    · simp only [VFC.barySimplex, Shadow.vertex, if_neg (fun h => ne_of_lt hi (Fin.succ_injective _ h)),
        NNReal.coe_zero, zero_sub, one_mul]
      have : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
      linarith

omit [T2Space X] in
theorem refineSign_eq_pullSign_inner :
    HA.CompactCech.refineSign ℚ (stairPartRef f hf) (topCechIdx f hf) =
      (pullSign (innerPart f hf) Finset.univ : ℚ) := by
  let e := @monoEquivOfFin ↥(stairPart f hf).parts _ (nerveOrder (stairPart f hf))
    (stairPart f hf).parts.card (Fintype.card_coe _)
  unfold HA.CompactCech.refineSign pullSign inversions
  have hcard : ((Finset.univ ×ˢ Finset.univ).filter
        (fun ab : Fin (d + 1) × Fin (d + 1) => ab.1 < ab.2 ∧ innerPart f hf ab.2 < innerPart f hf ab.1)).card =
      (((topCechIdx f hf) ×ˢ (topCechIdx f hf)).filter
        (fun ab => ab.1 < ab.2 ∧ stairPartRef f hf ab.2 < stairPartRef f hf ab.1)).card := by
    refine Finset.card_bij (fun ab _ => (e.symm (innerPart f hf ab.2), e.symm (innerPart f hf ab.1))) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab ⊢
      refine ⟨⟨Finset.mem_image.mpr ⟨ab.2, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨ab.1, Finset.mem_univ _, rfl⟩⟩,
        (@OrderIso.lt_iff_lt _ _ (nerveOrder (stairPart f hf)).toPreorder _ e.symm).2 hab.2, ?_⟩
      change stairPartRef f hf ((nerveEnum (stairPart f hf)).symm (innerPart f hf ab.1)) <
        stairPartRef f hf ((nerveEnum (stairPart f hf)).symm (innerPart f hf ab.2))
      rw [stairPartRef_inner, stairPartRef_inner]; exact stairIdx_mono d hab.1
    · intro ab₁ _ ab₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (innerPart_injective f hf (e.symm.injective heq.2))
        (innerPart_injective f hf (e.symm.injective heq.1))
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, topCechIdx, Finset.mem_image, Finset.mem_univ, true_and] at hij
      obtain ⟨⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩, h1, h2⟩ := hij
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      rw [stairPartRef_inner, stairPartRef_inner] at h2
      exact ⟨(stairIdx_mono d).lt_iff_lt.1 h2,
        (@OrderIso.lt_iff_lt _ _ (nerveOrder (stairPart f hf)).toPreorder _ e.symm).1 h1⟩
  rw [← hcard]; push_cast; rfl

omit [T2Space X] in
theorem localCocycle_simplexImage_bary :
    localCocycle f hf (Shadow.simplexImage (stairPart f hf) d (baryF f)) = 1 := by
  have hlab : lab (stairPart f hf) d (baryF f) = innerPart f hf := funext (label_baryF_vertex f hf)
  rw [simplexImage_eq, hlab]
  have hcond : (Finset.univ.image (innerPart f hf)).card = d + 1 ∧
      ∃ x : X, ∀ E ∈ Finset.univ.image (innerPart f hf), x ∈ closure E.val := (topNerveFace f hf).2
  split_ifs with h
  · have hEq : (⟨_, h⟩ : nerveFaces (stairPart f hf) d) = topNerveFace f hf :=
      Subtype.ext (by ext E; simp [topNerveFace])
    rw [hEq]; unfold localCocycle
    rw [Finsupp.linearCombination_single, if_pos rfl, refineSign_eq_pullSign_inner]
    rw [smul_eq_mul, ← Int.cast_mul, ← sq, pullSign, ← pow_mul, mul_comm, pow_mul]; norm_num
  · exfalso; exact h (by convert hcond)

omit [T2Space X] in
theorem baryF_mem_Sm_Vset : single ℚ (baryF f) 1 ∈ Sm ℚ (Vset (stairPart f hf)) d := by
  rw [mem_Sm_iff]; intro σ hσ
  have hEq : σ = baryF f := by
    have := Finsupp.mem_support_iff.mp hσ; by_contra hne; exact this (Finsupp.single_eq_of_ne (Ne.symm hne))
  subst hEq; refine ⟨f 0, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨a, ha⟩ := mem_iUnion_innerSet (barySimplex_mem_interior (d := d) u)
  change f 0 ∈ closure (Shadow.label (stairPart f hf) (f (VFC.barySimplex 1 u))).val
  rw [label_eq_of_mem (E := innerPart f hf a) ⟨VFC.barySimplex 1 u, ha, rfl⟩]
  exact mem_closure_innerPart_zero f hf a

theorem bd_baryF_mem_Sm_compl {k : ℕ} (f : C(VFC.Rn (k + 1), X)) (hf : Topology.IsOpenEmbedding f) :
    bd ℚ k (single ℚ (baryF f) 1) ∈
      Sm ℚ (fun a : Fin (k + 2) => (closure (innerPart f hf a).val)ᶜ) k := by
  rw [bd_single]; refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(baryF f).comp (coface k j), ⟨j, ?_⟩, rfl⟩
  rintro _ ⟨u, rfl⟩ hmem
  have hst := closure_innerPart_subset f hf j hmem
  cases j using Fin.cases with
  | zero =>
    obtain ⟨y, ⟨_, hy0, _⟩, hyf⟩ := hst
    have hy : y = VFC.barySimplex 1 (coface k 0 u) := hf.injective hyf
    have hsum : ∑ i : Fin (k + 1), ((coface k 0 u).val i.succ : ℝ) = 1 := by
      have htot : (∑ l : Fin (k + 2), ((coface k 0 u).val l : ℝ)) = 1 := by exact_mod_cast (coface k 0 u).property
      rw [Fin.sum_univ_succ] at htot
      have h0 : ((coface k 0 u).val (0 : Fin (k + 2)) : ℝ) = 0 := by
        have hcv := coface_val k 0 u (0 : Fin (k + 2))
        have hne : ∀ l : Fin (k + 1), (0 : Fin (k + 2)).succAbove l ≠ 0 := fun l => Fin.succ_ne_zero l
        simp only [hne, ↓reduceIte, Finset.sum_const_zero] at hcv
        exact_mod_cast hcv
      linarith
    have hle : ∑ i : Fin (k + 1), ((coface k 0 u).val i.succ : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
      have hpt : ∀ i : Fin (k + 1), ((coface k 0 u).val i.succ : ℝ) ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun i => by
        have hci := hy ▸ hy0 i
        change (1 : ℝ) * (((coface k 0 u).val i.succ : ℝ) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) ≤ 0 at hci
        linarith
      calc ∑ i : Fin (k + 1), ((coface k 0 u).val i.succ : ℝ)
          ≤ ∑ _ : Fin (k + 1), (1 / (((k + 1 : ℕ) : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hpt i
        _ = ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1)) := by simp
    have hlt : ((k + 1 : ℕ) : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  | succ m =>
    obtain ⟨y, ⟨_, hym⟩, hyf⟩ := hst
    have hy : y = VFC.barySimplex 1 (coface k m.succ u) := hf.injective hyf
    have h0 : ((coface k m.succ u).val m.succ : ℝ) = 0 := by
      have hcv := coface_val k m.succ u m.succ
      simp only [Fin.succAbove_ne, ↓reduceIte, Finset.sum_const_zero] at hcv
      exact_mod_cast hcv
    have hcm := hy ▸ hym
    change 0 ≤ (1 : ℝ) * (((coface k m.succ u).val m.succ : ℝ) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) at hcm
    rw [h0] at hcm
    have hpos : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    linarith

omit [T2Space X] in
theorem localCocycle_nu_compl (c : HA.singularChain ℚ X d)
    (hc : c ∈ Sm ℚ (fun a : Fin (d + 1) => (closure (innerPart f hf a).val)ᶜ) d) :
    localCocycle f hf (nu (stairPart f hf) d c) = 0 := by
  have hle : Sm ℚ (fun a : Fin (d + 1) => (closure (innerPart f hf a).val)ᶜ) d ≤
      LinearMap.ker ((localCocycle f hf).comp (nu (stairPart f hf) d)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, ⟨a, ha⟩, rfl⟩
    change localCocycle f hf (nu (stairPart f hf) d (single ℚ σ 1)) = 0
    rw [nu_single, localCocycle]
    have hne : Finset.univ.image (lab (stairPart f hf) d σ) ≠ (topNerveFace f hf).1 := fun heq => by
      have hmem : innerPart f hf a ∈ Finset.univ.image (lab (stairPart f hf) d σ) :=
        heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have h1 : σ (Shadow.vertex d j) ∈ closure (innerPart f hf a).val := by
        rw [← hj]; exact subset_closure ((stairPart f hf).covers _).choose_spec.2
      exact ha (Set.mem_range_self _) h1
    have h0 : Shadow.simplexImage (stairPart f hf) d σ (topNerveFace f hf) = 0 := by
      rw [simplexImage_apply]; split_ifs with h
      · exfalso; exact hne (by convert h)
      · rfl
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : U = topNerveFace f hf
    · subst hU; rw [h0, zero_smul]
    · rw [if_neg hU, smul_zero]
  exact hle hc

end LocalSimplexEval

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
