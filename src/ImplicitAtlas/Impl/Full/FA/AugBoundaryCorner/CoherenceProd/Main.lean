import ImplicitAtlas.Specs.Full.FA.AugCornerChart
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.Step

/-!
# (CC, product): induction along the lattice path

Under the chart independence of the germ relation `IsProdValue`, the iterated boundary
orientation along a product chain is the product of the iterated boundary orientations of the
factors, with the sign `cornerProdSign`.  The induction is on `p_A + p_B`: the first step of the
lattice path is a step of one factor.
-/

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped DirectSum Classical TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
open ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace (core core_pinned
  cornerSection_zero_heq boundaryIso_heq zsmul_heq le_codim_head elementary_of_codim)

/-! ## Lattice paths -/

section Paths

variable {p q : ℕ}

/-- The first coordinate of the path at time `i`. -/
def P1 (π : LatticePath p q) (i : ℕ) : ℕ := (π.pos ⟨min i (p + q), by omega⟩).1.val

/-- The second coordinate of the path at time `i`. -/
def P2 (π : LatticePath p q) (i : ℕ) : ℕ := (π.pos ⟨min i (p + q), by omega⟩).2.val

theorem P1_of_fin (π : LatticePath p q) (k : Fin (p + q + 1)) : (π.pos k).1.val = P1 π k.val := by
  have e : (⟨min k.val (p + q), by omega⟩ : Fin (p + q + 1)) = k := by
    ext
    have := k.isLt
    simp
    omega
  unfold P1
  rw [e]

theorem P2_of_fin (π : LatticePath p q) (k : Fin (p + q + 1)) : (π.pos k).2.val = P2 π k.val := by
  have e : (⟨min k.val (p + q), by omega⟩ : Fin (p + q + 1)) = k := by
    ext
    have := k.isLt
    simp
    omega
  unfold P2
  rw [e]

theorem P1_le (π : LatticePath p q) (i : ℕ) : P1 π i ≤ p := by
  have := (π.pos ⟨min i (p + q), by omega⟩).1.isLt
  unfold P1
  omega

theorem P2_le (π : LatticePath p q) (i : ℕ) : P2 π i ≤ q := by
  have := (π.pos ⟨min i (p + q), by omega⟩).2.isLt
  unfold P2
  omega

theorem P_step (π : LatticePath p q) (i : ℕ) (hi : i < p + q) :
    (P1 π (i + 1) = P1 π i + 1 ∧ P2 π (i + 1) = P2 π i) ∨
      (P1 π (i + 1) = P1 π i ∧ P2 π (i + 1) = P2 π i + 1) := by
  have h := π.step ⟨i, hi⟩
  rw [P1_of_fin, P1_of_fin, P2_of_fin, P2_of_fin] at h
  simpa using h

theorem P_zero (π : LatticePath p q) : P1 π 0 = 0 ∧ P2 π 0 = 0 := by
  have h1 := P1_of_fin π 0
  have h2 := P2_of_fin π 0
  rw [π.start] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem P_last (π : LatticePath p q) : P1 π (p + q) = p ∧ P2 π (p + q) = q := by
  have h1 := P1_of_fin π (Fin.last (p + q))
  have h2 := P2_of_fin π (Fin.last (p + q))
  rw [π.stop] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem P1_mono (π : LatticePath p q) : Monotone (P1 π) := by
  refine monotone_nat_of_le_succ fun i => ?_
  by_cases hi : i < p + q
  · rcases P_step π i hi with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · have e : min (i + 1) (p + q) = min i (p + q) := by omega
    unfold P1
    simp only [e, le_refl]

theorem P2_mono (π : LatticePath p q) : Monotone (P2 π) := by
  refine monotone_nat_of_le_succ fun i => ?_
  by_cases hi : i < p + q
  · rcases P_step π i hi with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · have e : min (i + 1) (p + q) = min i (p + q) := by omega
    unfold P2
    simp only [e, le_refl]

theorem one_le_P1 (π : LatticePath p q) (h1 : P1 π 1 = 1) (i : ℕ) : 1 ≤ P1 π (i + 1) := by
  have := P1_mono π (show 1 ≤ i + 1 by omega)
  omega

theorem one_le_P2 (π : LatticePath p q) (h1 : P2 π 1 = 1) (i : ℕ) : 1 ≤ P2 π (i + 1) := by
  have := P2_mono π (show 1 ≤ i + 1 by omega)
  omega

theorem invCount_eq_sum (π : LatticePath p q) :
    π.invCount = ∑ i ∈ Finset.range (p + q),
      (if P2 π (i + 1) = P2 π i + 1 then P1 π i else 0) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => if P2 π (i + 1) = P2 π i + 1 then P1 π i else 0) (p + q)]
  unfold LatticePath.invCount
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P2_of_fin, P2_of_fin, P1_of_fin]
  rfl

theorem count_steps (g : ℕ → ℕ) : ∀ n : ℕ,
    (∀ i < n, g (i + 1) = g i + 1 ∨ g (i + 1) = g i) →
    (∑ i ∈ Finset.range n, (if g (i + 1) = g i + 1 then 1 else 0)) + g 0 = g n
  | 0, _ => by simp
  | n + 1, h => by
    have ih := count_steps g n fun i hi => h i (by omega)
    rw [Finset.sum_range_succ]
    rcases h n (by omega) with e | e
    · rw [if_pos e]
      omega
    · have ne : ¬ g (n + 1) = g n + 1 := by omega
      rw [if_neg ne]
      omega

/-- The tail of a path whose first step is in the first factor. -/
def tailA {a q : ℕ} (π : LatticePath (a + 1) q) (h1 : P1 π 1 = 1) : LatticePath a q where
  pos k :=
    (⟨P1 π (k.val + 1) - 1, by
        have := P1_le π (k.val + 1)
        have : 1 ≤ P1 π (k.val + 1) := one_le_P1 π h1 k.val
        omega⟩,
      ⟨P2 π (k.val + 1), Nat.lt_succ_of_le (P2_le π _)⟩)
  start := by
    have h2 : P2 π 1 = 0 := by
      have h0 := P_zero π
      rcases P_step π 0 (by omega) with ⟨-, e⟩ | ⟨e, -⟩
      · rw [zero_add] at e
        omega
      · rw [zero_add] at e
        omega
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show P1 π (0 + 1) - 1 = 0
      rw [zero_add, h1]
    · show P2 π (0 + 1) = 0
      rw [zero_add, h2]
  stop := by
    have e : a + q + 1 = a + 1 + q := by omega
    have h := P_last π
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show P1 π (a + q + 1) - 1 = a
      rw [e, h.1]
      omega
    · show P2 π (a + q + 1) = q
      rw [e, h.2]
  step k := by
    have hk := k.isLt
    have h := P_step π (k.val + 1) (by omega)
    have g1 : 1 ≤ P1 π (k.val + 1) := one_le_P1 π h1 k.val
    show (P1 π (k.val + 1 + 1) - 1 = P1 π (k.val + 1) - 1 + 1 ∧
        P2 π (k.val + 1 + 1) = P2 π (k.val + 1)) ∨
      (P1 π (k.val + 1 + 1) - 1 = P1 π (k.val + 1) - 1 ∧
        P2 π (k.val + 1 + 1) = P2 π (k.val + 1) + 1)
    omega

/-- The tail of a path whose first step is in the second factor. -/
def tailB {p b : ℕ} (π : LatticePath p (b + 1)) (h1 : P2 π 1 = 1) : LatticePath p b where
  pos k :=
    (⟨P1 π (k.val + 1), Nat.lt_succ_of_le (P1_le π _)⟩,
      ⟨P2 π (k.val + 1) - 1, by
        have := P2_le π (k.val + 1)
        have : 1 ≤ P2 π (k.val + 1) := one_le_P2 π h1 k.val
        omega⟩)
  start := by
    have h2 : P1 π 1 = 0 := by
      have h0 := P_zero π
      rcases P_step π 0 (by omega) with ⟨-, e⟩ | ⟨e, -⟩
      · rw [zero_add] at e
        omega
      · rw [zero_add] at e
        omega
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show P1 π (0 + 1) = 0
      rw [zero_add, h2]
    · show P2 π (0 + 1) - 1 = 0
      rw [zero_add, h1]
  stop := by
    have e : p + b + 1 = p + (b + 1) := by omega
    have h := P_last π
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show P1 π (p + b + 1) = p
      rw [e, h.1]
    · show P2 π (p + b + 1) - 1 = b
      rw [e, h.2]
      omega
  step k := by
    have hk := k.isLt
    have h := P_step π (k.val + 1) (by omega)
    have g1 : 1 ≤ P2 π (k.val + 1) := one_le_P2 π h1 k.val
    show (P1 π (k.val + 1 + 1) = P1 π (k.val + 1) + 1 ∧
        P2 π (k.val + 1 + 1) - 1 = P2 π (k.val + 1) - 1) ∨
      (P1 π (k.val + 1 + 1) = P1 π (k.val + 1) ∧
        P2 π (k.val + 1 + 1) - 1 = P2 π (k.val + 1) - 1 + 1)
    omega

theorem tailA_P {a q : ℕ} (π : LatticePath (a + 1) q) (h1 : P1 π 1 = 1) (i : ℕ)
    (hi : i ≤ a + q) :
    P1 (tailA π h1) i = P1 π (i + 1) - 1 ∧ P2 (tailA π h1) i = P2 π (i + 1) := by
  have h3 := P1_of_fin (tailA π h1) ⟨i, by omega⟩
  have h4 := P2_of_fin (tailA π h1) ⟨i, by omega⟩
  exact ⟨h3.symm, h4.symm⟩

theorem tailB_P {p b : ℕ} (π : LatticePath p (b + 1)) (h1 : P2 π 1 = 1) (i : ℕ)
    (hi : i ≤ p + b) :
    P1 (tailB π h1) i = P1 π (i + 1) ∧ P2 (tailB π h1) i = P2 π (i + 1) - 1 := by
  have h3 := P1_of_fin (tailB π h1) ⟨i, by omega⟩
  have h4 := P2_of_fin (tailB π h1) ⟨i, by omega⟩
  exact ⟨h3.symm, h4.symm⟩

theorem invCount_tailA {a q : ℕ} (π : LatticePath (a + 1) q) (h1 : P1 π 1 = 1) :
    π.invCount = (tailA π h1).invCount + q := by
  have h0 := P_zero π
  have h2 : P2 π 1 = 0 := by
    rcases P_step π 0 (by omega) with ⟨-, e⟩ | ⟨e, -⟩
    · rw [zero_add] at e
      omega
    · rw [zero_add] at e
      omega
  have g1 : ∀ i, 1 ≤ P1 π (i + 1) := one_le_P1 π h1
  have hcount : (∑ i ∈ Finset.range (a + q),
      (if P2 (tailA π h1) (i + 1) = P2 (tailA π h1) i + 1 then 1 else 0)) = q := by
    have key := count_steps (P2 (tailA π h1)) (a + q) fun i hi => by
      rcases P_step (tailA π h1) i hi with ⟨-, e⟩ | ⟨-, e⟩ <;> omega
    rw [(P_zero (tailA π h1)).2, (P_last (tailA π h1)).2, add_zero] at key
    exact key
  rw [invCount_eq_sum, invCount_eq_sum]
  have e : a + 1 + q = a + q + 1 := by omega
  rw [e, Finset.sum_range_succ']
  have f0 : (if P2 π (0 + 1) = P2 π 0 + 1 then P1 π 0 else 0) = 0 := by
    rw [zero_add, h2, h0.2]
    simp
  rw [f0, add_zero]
  conv_rhs => arg 2; rw [← hcount]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have t1 := tailA_P π h1 i (by omega)
  have t2 := tailA_P π h1 (i + 1) (by omega)
  have := g1 i
  rw [t1.1, t1.2, t2.2]
  split_ifs <;> omega

theorem invCount_tailB {p b : ℕ} (π : LatticePath p (b + 1)) (h1 : P2 π 1 = 1) :
    π.invCount = (tailB π h1).invCount := by
  have h0 := P_zero π
  have g1 : ∀ i, 1 ≤ P2 π (i + 1) := one_le_P2 π h1
  rw [invCount_eq_sum, invCount_eq_sum]
  have e : p + (b + 1) = p + b + 1 := by omega
  rw [e, Finset.sum_range_succ']
  have f0 : (if P2 π (0 + 1) = P2 π 0 + 1 then P1 π 0 else 0) = 0 := by
    rw [h0.1]
    simp
  rw [f0, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have t1 := tailB_P π h1 i (by omega)
  have t2 := tailB_P π h1 (i + 1) (by omega)
  have := g1 i
  have := g1 (i + 1)
  rw [t1.1, t1.2, t2.2]
  split_ifs <;> omega

end Paths

/-! ## Signs -/

section Signs

variable (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)

theorem cornerProdSign_tailA {a pB : ℕ} (π : LatticePath (a + 1) pB) (h1 : P1 π 1 = 1) :
    cornerProdSign c d π = cornerProdSign c d (tailA π h1) := by
  have e : (pB : ℤ) * (A.vdim - ((a + 1 : ℕ) : ℤ)) + (π.invCount : ℤ) =
      (pB : ℤ) * (A.vdim - (a : ℤ)) + ((tailA π h1).invCount : ℤ) := by
    rw [invCount_tailA π h1]
    push_cast
    ring
  unfold cornerProdSign
  rw [e]

theorem cornerProdSign_tailB {pA b : ℕ} (π : LatticePath pA (b + 1)) (h1 : P2 π 1 = 1)
    (n : ℤ) (hn : n = A.vdim - (pA : ℤ)) :
    cornerProdSign c d π =
      ((n.negOnePow : ℤˣ) : ℤ) * cornerProdSign c d (tailB π h1) := by
  have e : ((b + 1 : ℕ) : ℤ) * (A.vdim - (pA : ℤ)) + (π.invCount : ℤ) =
      n + ((b : ℤ) * (A.vdim - (pA : ℤ)) + ((tailB π h1).invCount : ℤ)) := by
    rw [invCount_tailB π h1, hn]
    push_cast
    ring
  unfold cornerProdSign
  rw [e, Int.negOnePow_add]
  push_cast
  ring

end Signs

/-! ## The induction -/

set_option maxHeartbeats 2000000 in
theorem key (hC : ProdChartIndependenceStatement) (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (hT : c.F.X.Supp T) (hA : c.F.X.Supp A) (hB : c.F.X.Supp B) :
    ∀ (n pA pB : ℕ), pA + pB = n →
      ∀ (α : BarFlag (c.F.X.Strata A) pA) (β : BarFlag (c.F.X.Strata B) pB)
        (hα : α (Fin.last pA) = c.top A hA) (hβ : β (Fin.last pB) = c.top B hB),
        (α 0).codim = pA → (β 0).codim = pB →
        ∀ (π : LatticePath pA pB) (σ : BarFlag (c.F.X.Strata T) (n + 1)),
        (∀ (k : Fin (n + 1)) (i : Fin (pA + pB + 1)), i.val = k.val →
          σ k.castSucc = prodStratum c.F.X d (α (π.pos i).1) (β (π.pos i).2)) →
        ∀ (hσ : σ (Fin.last (n + 1)) = c.top T hT)
          (xA : CornerSpace c.F.toFlowCategoryDiagram A (α 0))
          (xB : CornerSpace c.F.toFlowCategoryDiagram B (β 0))
          (z : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d (α 0) (β 0)))
          (z' : CornerSpace c.F.toFlowCategoryDiagram T (σ 0)),
        z.val = c.F.X.toFModuleData.prodMap d
          ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (xA.val, xB.val)) →
        z'.val = z.val →
        ∃ V : ↥((c.ω.O T (prodStratum c.F.X d (α 0) (β 0))).fiber z),
          HEq V (cornerProdSign c d π • cornerSection c T hT (n + 1) σ hσ z') ∧
          IsProdValue c d (α 0) (β 0) xA xB z
            (cornerSection c A hA pA α hα xA) (cornerSection c B hB pB β hβ xB) V := by
  intro n
  induction n with
  | zero =>
    intro pA pB hn α β hα hβ hcA hcB π σ hσc hσ xA xB z z' hz hz'
    obtain rfl : pA = 0 := by omega
    obtain rfl : pB = 0 := by omega
    have h0 : σ 0 = prodStratum c.F.X d (α 0) (β 0) := by
      have h := hσc 0 0 rfl
      rw [π.start] at h
      exact h
    have h1 : σ (Fin.succ 0) = c.top T hT := hσ
    have hlt : σ 0 < σ (Fin.succ 0) := σ.strictMono (Fin.succ_pos 0)
    have hcp : (prodStratum c.F.X d (α 0) (β 0)).codim = 1 := by
      rw [codim_prod' (D := c.F.toFlowCategoryDiagram) d, hcA, hcB]
    have h' : CornerAtlas.FaceIncidence T (σ 0) (σ (Fin.succ 0)) := by
      have hcl := FModule.Strata.codim_strictAnti hlt
      rw [h0] at hcl ⊢
      have e1 : (σ (Fin.succ 0)).codim = 0 := by omega
      have hle : prodStratum c.F.X d (α 0) (β 0) ≤ σ (Fin.succ 0) := h0 ▸ hlt.le
      exact ⟨hle, elementary_of_codim hle (by omega), by omega⟩
    have hinc : CornerAtlas.FaceIncidence T (prodStratum c.F.X d (α 0) (β 0)) (c.top T hT) := by
      rw [← h0, ← h1]
      exact h'
    have hzT : (c.F.toFlowCategoryDiagram.stratification T).level z.val ≤ c.top T hT :=
      z.property.trans hinc.1
    obtain ⟨V, hV⟩ : ∃ V, V = SystemLift.eps T d.k.val •
        (core c).boundaryIso T (c.top T hT) (prodStratum c.F.X d (α 0) (β 0)) hinc z.val
          z.property (c.ω.ω T hT ⟨z.val, hzT⟩) := ⟨_, rfl⟩
    have hzl : (c.F.toFlowCategoryDiagram.stratification T).level z'.val ≤ σ (Fin.succ 0) :=
      z'.property.trans h'.1
    have hR : cornerSection c T hT (0 + 1) σ hσ z' =
        (core c).boundaryIso T (σ (Fin.succ 0)) (σ 0) h' z'.val z'.property
          (cornerSection c T hT 0 ((Fin.succOrderEmb (0 + 1)).trans σ) hσ ⟨z'.val, hzl⟩) :=
      (core c).boundaryReadout T (σ (Fin.succ 0)) (σ 0) h' _ z'.val z'.property
    have hbd : HEq ((core c).boundaryIso T (c.top T hT) (prodStratum c.F.X d (α 0) (β 0)) hinc
          z.val z.property (c.ω.ω T hT ⟨z.val, hzT⟩))
        (cornerSection c T hT (0 + 1) σ hσ z') := by
      rw [hR]
      exact boundaryIso_heq (core c) T _ _ _ _ h1.symm h0.symm hinc h' _ _ hz'.symm _ _ _ _
        (cornerSection_zero_heq c T hT _ hσ _ _ hz'.symm).symm
    have hsgn : cornerProdSign c d π = SystemLift.eps T d.k.val := by
      have hinv : π.invCount = 0 := by
        rw [invCount_eq_sum]
        simp
      have e : ((0 : ℕ) : ℤ) * (A.vdim - ((0 : ℕ) : ℤ)) + (π.invCount : ℤ) = 0 := by
        rw [hinv]
        push_cast
        ring
      unfold cornerProdSign
      rw [e, Int.negOnePow_zero, Units.val_one, mul_one]
    refine ⟨V, ?_, ?_⟩
    · rw [hV, hsgn]
      exact zsmul_heq (core c) T _ _ h0.symm _ _ hz'.symm _ _ hbd _
    · intro l I J y y' foot foot' f hfi hfv foot₃ φ hφ w w' W hpush
      obtain ⟨hp, hinc2, F, -, hsign, hPV⟩ := prod_datum (core c) c.Atl.identification
        (core_pinned c) l d hT hA hB (α 0) hα (β 0) hβ
      have hFV : F xA xB (cornerSection c A hA 0 α hα xA) (cornerSection c B hB 0 β hβ xB) =
          (show ((core c).O T (prodStratum c.F.X d (α 0) (β 0))).fiber
            ⟨_, hp xA xB⟩ from
            (by
              have e : z = ⟨_, hp xA xB⟩ := Subtype.ext hz
              exact e ▸ V)) := by
        have e : z = ⟨_, hp xA xB⟩ := Subtype.ext hz
        subst e
        have eA : α 0 = c.top A hA := hα
        have eB : β 0 = c.top B hB := hβ
        have s := hsign xA xB ⟨xA.val, xA.property.trans eA.le⟩ ⟨xB.val, xB.property.trans eB.le⟩
          rfl rfl _ _ (cornerSection_zero_heq c A hA α hα xA ⟨xA.val, _⟩ rfl)
          (cornerSection_zero_heq c B hB β hβ xB ⟨xB.val, _⟩ rfl)
        have heps : SystemLift.eps T d.k.val =
            paritySign (((d.k : ℕ) : ℤ) + c.P.grade (c.Z.vertex T.σ) T.p) := rfl
        show _ = V
        rcases paritySign_cases (((d.k : ℕ) : ℤ) + c.P.grade (c.Z.vertex T.σ) T.p) with he | he
        · rw [hV, heps, he, one_zsmul]
          exact s.1 he
        · rw [hV, heps, he, neg_one_zsmul]
          exact s.2 he
      have e : z = ⟨_, hp xA xB⟩ := Subtype.ext hz
      subst e
      have G := hPV xA xB I J y y' foot foot' f hfi hfv foot₃ φ hφ
        (cornerSection c A hA 0 α hα xA) (cornerSection c B hB 0 β hβ xB) w w' W hpush
      rw [hFV] at G
      exact G
  | succ m ih =>
    intro pA pB hn α β hα hβ hcA hcB π σ hσc hσ xA xB z z' hz hz'
    let σ' : BarFlag (c.F.X.Strata T) (m + 1) := (Fin.succOrderEmb (m + 1 + 1)).trans σ
    have hσ' : σ' (Fin.last (m + 1)) = c.top T hT := hσ
    have h0 : σ 0 = prodStratum c.F.X d (α 0) (β 0) := by
      have h := hσc 0 0 rfl
      rw [π.start] at h
      exact h
    have hlt : σ 0 < σ (Fin.succ 0) := σ.strictMono (Fin.succ_pos 0)
    have hz1le : (c.F.toFlowCategoryDiagram.stratification T).level z'.val ≤ σ' 0 :=
      z'.property.trans hlt.le
    have h10 := P_zero π
    have hstep := P_step π 0 (by omega)
    rw [zero_add, h10.1, h10.2] at hstep
    rcases hstep with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [zero_add] at s1
      obtain ⟨a, rfl⟩ : ∃ a, pA = a + 1 := ⟨pA - 1, by have := P1_le π 1; omega⟩
      let α' : BarFlag (c.F.X.Strata A) a := (Fin.succOrderEmb (a + 1)).trans α
      have hα' : α' (Fin.last a) = c.top A hA := hα
      have hltA : α 0 < α' 0 := α.strictMono (Fin.succ_pos 0)
      have hcA' : (α' 0).codim = a := by
        have h1 := le_codim_head a α'
        have h2 := FModule.Strata.codim_strictAnti hltA
        omega
      have hA01 : CornerAtlas.FaceIncidence A (α 0) (α' 0) :=
        ⟨hltA.le, elementary_of_codim hltA.le (by omega), by omega⟩
      have hmono : prodStratum c.F.X d (α 0) (β 0) ≤ prodStratum c.F.X d (α' 0) (β 0) :=
        prodStratum_mono c.F.X d hltA.le (le_refl _)
      have hcod : ∀ (s : c.F.X.Strata A) (t : c.F.X.Strata B),
          (prodStratum c.F.X d s t).codim = s.codim + t.codim + 1 := fun s t =>
        codim_prod' (D := c.F.toFlowCategoryDiagram) d s t
      have hR : CornerAtlas.FaceIncidence T (prodStratum c.F.X d (α 0) (β 0))
          (prodStratum c.F.X d (α' 0) (β 0)) :=
        ⟨hmono, elementary_of_codim hmono (by rw [hcod, hcod]; omega),
          by rw [hcod, hcod]; omega⟩
      have hσc' : ∀ (k : Fin (m + 1)) (i : Fin (a + pB + 1)), i.val = k.val →
          σ' k.castSucc =
            prodStratum c.F.X d (α' ((tailA π s1).pos i).1) (β ((tailA π s1).pos i).2) := by
        intro k i hik
        have hi := i.isLt
        have h := hσc k.succ ⟨i.val + 1, by omega⟩ (by simp [hik])
        show σ (k.castSucc).succ = _
        rw [Fin.succ_castSucc, h]
        have g1 : 1 ≤ P1 π (i.val + 1) := one_le_P1 π s1 i.val
        have hj : i.val + 1 < a + 1 + pB + 1 := by omega
        have e1 : (π.pos ⟨i.val + 1, hj⟩).1 = (((tailA π s1).pos i).1).succ :=
          Fin.ext ((P1_of_fin π ⟨i.val + 1, hj⟩).trans (Nat.sub_add_cancel g1).symm)
        have e2 : (π.pos ⟨i.val + 1, hj⟩).2 = ((tailA π s1).pos i).2 :=
          Fin.ext (P2_of_fin π ⟨i.val + 1, hj⟩)
        rw [e1, e2]
        rfl
      have h1' : σ (Fin.succ 0) = prodStratum c.F.X d (α' 0) (β 0) := by
        have h := hσc' 0 0 rfl
        rw [(tailA π s1).start] at h
        exact h
      have hx1 : (c.F.toFlowCategoryDiagram.stratification A).level xA.val ≤ α' 0 :=
        xA.property.trans hltA.le
      have hz1 : (c.F.toFlowCategoryDiagram.stratification T).level z.val ≤
          prodStratum c.F.X d (α' 0) (β 0) := z.property.trans hmono
      obtain ⟨V1, hV1, hPV1⟩ := ih a pB (by omega) α' β hα' hβ hcA' hcB (tailA π s1) σ' hσc' hσ'
        ⟨xA.val, hx1⟩ xB ⟨z.val, hz1⟩ ⟨z'.val, hz1le⟩ hz hz'
      have G := step_A hC c d hA (α 0) (α' 0) (β 0) hA01 hR xA hx1 xB z hz1 hz _ _ V1 hPV1
      have rA : cornerSection c A hA (a + 1) α hα xA =
          (core c).boundaryIso A (α' 0) (α 0) hA01 xA.val xA.property
            (cornerSection c A hA a α' hα' ⟨xA.val, hx1⟩) :=
        (core c).boundaryReadout A (α' 0) (α 0) hA01 _ xA.val xA.property
      rw [← rA] at G
      refine ⟨_, ?_, G⟩
      have h' : CornerAtlas.FaceIncidence T (σ 0) (σ (Fin.succ 0)) := by
        rw [h0, h1']
        exact hR
      have rT : cornerSection c T hT (m + 1 + 1) σ hσ z' =
          (core c).boundaryIso T (σ (Fin.succ 0)) (σ 0) h' z'.val z'.property
            (cornerSection c T hT (m + 1) σ' hσ' ⟨z'.val, hz1le⟩) :=
        (core c).boundaryReadout T (σ (Fin.succ 0)) (σ 0) h' _ z'.val z'.property
      have hbd : HEq ((core c).boundaryIso T (prodStratum c.F.X d (α' 0) (β 0))
            (prodStratum c.F.X d (α 0) (β 0)) hR z.val z.property V1)
          ((core c).boundaryIso T (σ (Fin.succ 0)) (σ 0) h' z'.val z'.property
            (cornerProdSign c d (tailA π s1) •
              cornerSection c T hT (m + 1) σ' hσ' ⟨z'.val, hz1le⟩)) :=
        boundaryIso_heq (core c) T _ _ _ _ h1'.symm h0.symm hR h' _ _ hz'.symm _ _ _ _ hV1
      refine hbd.trans (heq_of_eq ?_)
      rw [cornerProdSign_tailA c d π s1, rT]
      simp only [← map_smul, ← map_zsmul]
    · rw [zero_add] at s2
      obtain ⟨b, rfl⟩ : ∃ b, pB = b + 1 := ⟨pB - 1, by have := P2_le π 1; omega⟩
      let β' : BarFlag (c.F.X.Strata B) b := (Fin.succOrderEmb (b + 1)).trans β
      have hβ' : β' (Fin.last b) = c.top B hB := hβ
      have hltB : β 0 < β' 0 := β.strictMono (Fin.succ_pos 0)
      have hcB' : (β' 0).codim = b := by
        have h1 := le_codim_head b β'
        have h2 := FModule.Strata.codim_strictAnti hltB
        omega
      have hB01 : CornerAtlas.FaceIncidence B (β 0) (β' 0) :=
        ⟨hltB.le, elementary_of_codim hltB.le (by omega), by omega⟩
      have hmono : prodStratum c.F.X d (α 0) (β 0) ≤ prodStratum c.F.X d (α 0) (β' 0) :=
        prodStratum_mono c.F.X d (le_refl _) hltB.le
      have hcod : ∀ (s : c.F.X.Strata A) (t : c.F.X.Strata B),
          (prodStratum c.F.X d s t).codim = s.codim + t.codim + 1 := fun s t =>
        codim_prod' (D := c.F.toFlowCategoryDiagram) d s t
      have hR : CornerAtlas.FaceIncidence T (prodStratum c.F.X d (α 0) (β 0))
          (prodStratum c.F.X d (α 0) (β' 0)) :=
        ⟨hmono, elementary_of_codim hmono (by rw [hcod, hcod]; omega),
          by rw [hcod, hcod]; omega⟩
      have hσc' : ∀ (k : Fin (m + 1)) (i : Fin (pA + b + 1)), i.val = k.val →
          σ' k.castSucc =
            prodStratum c.F.X d (α ((tailB π s2).pos i).1) (β' ((tailB π s2).pos i).2) := by
        intro k i hik
        have hi := i.isLt
        have h := hσc k.succ ⟨i.val + 1, by omega⟩ (by simp [hik])
        show σ (k.castSucc).succ = _
        rw [Fin.succ_castSucc, h]
        have g1 : 1 ≤ P2 π (i.val + 1) := one_le_P2 π s2 i.val
        have hj : i.val + 1 < pA + (b + 1) + 1 := by omega
        have e1 : (π.pos ⟨i.val + 1, hj⟩).1 = ((tailB π s2).pos i).1 :=
          Fin.ext (P1_of_fin π ⟨i.val + 1, hj⟩)
        have e2 : (π.pos ⟨i.val + 1, hj⟩).2 = (((tailB π s2).pos i).2).succ :=
          Fin.ext ((P2_of_fin π ⟨i.val + 1, hj⟩).trans (Nat.sub_add_cancel g1).symm)
        rw [e1, e2]
        rfl
      have h1' : σ (Fin.succ 0) = prodStratum c.F.X d (α 0) (β' 0) := by
        have h := hσc' 0 0 rfl
        rw [(tailB π s2).start] at h
        exact h
      have hx1 : (c.F.toFlowCategoryDiagram.stratification B).level xB.val ≤ β' 0 :=
        xB.property.trans hltB.le
      have hz1 : (c.F.toFlowCategoryDiagram.stratification T).level z.val ≤
          prodStratum c.F.X d (α 0) (β' 0) := z.property.trans hmono
      obtain ⟨V1, hV1, hPV1⟩ := ih pA b (by omega) α β' hα hβ' hcA hcB' (tailB π s2) σ' hσc' hσ'
        xA ⟨xB.val, hx1⟩ ⟨z.val, hz1⟩ ⟨z'.val, hz1le⟩ hz hz'
      have G := step_B hC c d hB (α 0) (β 0) (β' 0) hB01 hR xA xB hx1 z hz1 hz _ _ V1 hPV1
      have rB : cornerSection c B hB (b + 1) β hβ xB =
          (core c).boundaryIso B (β' 0) (β 0) hB01 xB.val xB.property
            (cornerSection c B hB b β' hβ' ⟨xB.val, hx1⟩) :=
        (core c).boundaryReadout B (β' 0) (β 0) hB01 _ xB.val xB.property
      rw [← rB] at G
      refine ⟨_, ?_, G⟩
      have h' : CornerAtlas.FaceIncidence T (σ 0) (σ (Fin.succ 0)) := by
        rw [h0, h1']
        exact hR
      have rT : cornerSection c T hT (m + 1 + 1) σ hσ z' =
          (core c).boundaryIso T (σ (Fin.succ 0)) (σ 0) h' z'.val z'.property
            (cornerSection c T hT (m + 1) σ' hσ' ⟨z'.val, hz1le⟩) :=
        (core c).boundaryReadout T (σ (Fin.succ 0)) (σ 0) h' _ z'.val z'.property
      have hbd : HEq ((core c).boundaryIso T (prodStratum c.F.X d (α 0) (β' 0))
            (prodStratum c.F.X d (α 0) (β 0)) hR z.val z.property V1)
          ((core c).boundaryIso T (σ (Fin.succ 0)) (σ 0) h' z'.val z'.property
            (cornerProdSign c d (tailB π s2) •
              cornerSection c T hT (m + 1) σ' hσ' ⟨z'.val, hz1le⟩)) :=
        boundaryIso_heq (core c) T _ _ _ _ h1'.symm h0.symm hR h' _ _ hz'.symm _ _ _ _ hV1
      refine (zsmul_heq (core c) T _ _ h0.symm _ _ hz'.symm _ _ hbd _).trans (heq_of_eq ?_)
      have hdim : cornerDim c.F.toFlowCategoryDiagram A (α 0) = A.vdim - (pA : ℤ) := by
        unfold cornerDim
        rw [hcA]
      rw [cornerProdSign_tailB c d π s2 _ hdim, rT]
      simp only [← map_smul, ← map_zsmul, smul_smul]

/-- **(CC, product)** under the chart independence of the germ relation. -/
theorem proved (hC : ProdChartIndependenceStatement) : CornerCoherenceProdStatement := by
  intro c T A B d hT hA hB pA pB α β hα hβ hcA hcB π σ hσc hσ xA xB z z' hz hz'
  refine key hC c d hT hA hB (pA + pB) pA pB rfl α β hα hβ hcA hcB π σ (fun k i hik => ?_) hσ
    xA xB z z' hz hz'
  have e : i = k := Fin.ext hik
  rw [e]
  exact hσc k

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd
