import ImplicitAtlas.Impl.Full.GW.CokernelComparison.EllipticGlobal
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.PeetreRange

/-!
# Rellich compactness, closed range, and finite-dimensional kernel of `sobolevOp`

Combines `elliptic_apriori_model` with Rellich compactness (`chart_rellich_relCompact`) via
Peetre's lemma (`SemiFredholm.peetre`) to prove that `sobolevOp M c H k p hadm` has closed range
and finite-dimensional kernel for every cover `H` and every `AdmissibleExponents k p`,
discharging conjunct 3 of `SobolevFredholm H k p c`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Rellich compactness of `SourceBanach H k p hadm` into the `W^{k-1, p}` seminorm. -/
theorem source_compactness (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (u : ℕ → SourceBanach H k p hadm) (hb : ∃ R : ℝ, ∀ m, ‖u m‖ ≤ R) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ δ > 0, ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → N ≤ s →
        H.norm (k - 1) p (H.source (sourceBanachVal H k p hadm (u (v r) - u (v s)))) < δ := by
  classical
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := admissible_isSobolevExponent hadm
  obtain ⟨R, hR⟩ := hb
  have hred_all : ∀ i : Fin H.count,
      ∃ (κ : Type) (_ : Fintype κ) (C : ℝ) (ic : κ → Fin H.count) (V' : κ → Set PlaneCoord),
        0 < C ∧ (∀ l, IsOpen (V' l) ∧ IsChartRelCompact (V' l) (H.core (ic l))) ∧
        ∀ w : Directions a, (∀ i' j, IsChartSobolev (H.core i') (k - 1) p' (H.source w i' j)) →
          chartSobolevNormVec (H.core i) (k - 1) p' (fun x j => H.source w i j x) ≤
            C * ∑ l : κ, chartSobolevNormVec (V' l) (k - 1) p' (fun x j => H.source w (ic l) j x) :=
    fun i => cover_relCompact_reduction H i (k - 1) hadm.2.1
  choose κ hκ C_red ic V' hCred hV' hred using hred_all
  letI : ∀ i, Fintype (κ i) := hκ
  let Idx := Σ i : Fin H.count, κ i × Fin H.dim
  letI : Fintype Idx := inferInstance
  let P : Idx → (ℕ → ℕ) → Prop := fun q φ =>
    ∀ η > 0, ∃ N : ℕ, ∀ r s, N ≤ r → N ≤ s →
      chartSobolevNorm (V' q.1 q.2.1) (k - 1) p'
        (fun x => H.source (sourceBanachVal H k p hadm (u (φ r))) (ic q.1 q.2.1) q.2.2 x -
                  H.source (sourceBanachVal H k p hadm (u (φ s))) (ic q.1 q.2.1) q.2.2 x) < η
  have hP : ∀ q : Idx, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ v : ℕ → ℕ, StrictMono v ∧ P q (φ ∘ v) := by
    intro q φ _
    refine chart_rellich_relCompact (H.isOpen (ic q.1 q.2.1)) (hV' q.1 q.2.1).1 (hV' q.1 q.2.1).2
      hadm.1 hp (fun m => H.source (sourceBanachVal H k p hadm (u (φ m))) (ic q.1 q.2.1) q.2.2)
      (fun m => (sourceBanachVal_mem H k p hadm (u (φ m)) (ic q.1 q.2.1) q.2.2).1)
      ⟨max R 0, fun m => ?_⟩
    have h1 : chartSobolevNorm (H.core (ic q.1 q.2.1)) k p'
        (H.source (sourceBanachVal H k p hadm (u (φ m))) (ic q.1 q.2.1) q.2.2) ≤ ‖u (φ m)‖ := by
      rw [norm_sourceBanach]; unfold directionNorm Cover.norm
      exact (Finset.single_le_sum (f := fun j₁ => chartSobolevNorm (H.core (ic q.1 q.2.1)) k p'
          (H.source (sourceBanachVal H k p hadm (u (φ m))) (ic q.1 q.2.1) j₁))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ q.2.2)).trans
        (Finset.single_le_sum (f := fun i₁ => ∑ j₁, chartSobolevNorm (H.core i₁) k p'
            (H.source (sourceBanachVal H k p hadm (u (φ m))) i₁ j₁))
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (ic q.1 q.2.1)))
    exact h1.trans ((hR (φ m)).trans (le_max_left _ _))
  have hmono : ∀ q φ v, P q φ → StrictMono v → P q (φ ∘ v) := fun q φ v hφ hv η hη => by
    obtain ⟨N, hN⟩ := hφ η hη
    exact ⟨N, fun r s hr hs => hN (v r) (v s) (hr.trans (hv.id_le r)) (hs.trans (hv.id_le s))⟩
  obtain ⟨v, hv, hPv⟩ := exists_common_subseq P hP hmono (Finset.univ : Finset Idx)
  refine ⟨v, hv, fun δ hδ => ?_⟩
  let Ctot : ℝ := ∑ i : Fin H.count, C_red i * ((Fintype.card (κ i) : ℝ) * (H.dim : ℝ)) + 1
  have hCtot : 0 < Ctot := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => mul_nonneg (hCred i).le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) zero_lt_one
  set η : ℝ := δ / Ctot
  have hη : 0 < η := div_pos hδ hCtot
  choose N hN using fun q : Idx => hPv q (Finset.mem_univ q) η hη
  refine ⟨Finset.univ.sup N, fun r s hr hs => ?_⟩
  have hsub_sob : ∀ i' j, IsChartSobolev (H.core i') (k - 1) p'
      (H.source (sourceBanachVal H k p hadm (u (v r) - u (v s))) i' j) := fun i' j =>
    (chartSobolevNorm_le_of_order_le (H.isOpen i') (Nat.sub_le k 1) hp
      (sourceBanachVal_mem H k p hadm (u (v r) - u (v s)) i' j).1).1
  have hchart_lt : ∀ i : Fin H.count,
      chartSobolevNormVec (H.core i) (k - 1) p'
        (fun x j => H.source (sourceBanachVal H k p hadm (u (v r) - u (v s))) i j x) ≤
        C_red i * ((Fintype.card (κ i) : ℝ) * (H.dim : ℝ)) * η := fun i => by
    have h1 := hred i (sourceBanachVal H k p hadm (u (v r) - u (v s))) hsub_sob
    have h2 : ∑ l : κ i, chartSobolevNormVec (V' i l) (k - 1) p'
          (fun x j => H.source (sourceBanachVal H k p hadm (u (v r) - u (v s))) (ic i l) j x) ≤
        ((Fintype.card (κ i) : ℝ) * (H.dim : ℝ)) * η := by
      have hterm : ∀ l : κ i, chartSobolevNormVec (V' i l) (k - 1) p'
            (fun x j => H.source (sourceBanachVal H k p hadm (u (v r) - u (v s))) (ic i l) j x) ≤
          (H.dim : ℝ) * η := fun l => by
        calc chartSobolevNormVec (V' i l) (k - 1) p' _
            ≤ ∑ _j : Fin H.dim, η := Finset.sum_le_sum fun j _ => by
              have hq := hN ⟨i, l, j⟩ r s ((Finset.le_sup (Finset.mem_univ _)).trans hr)
                ((Finset.le_sup (Finset.mem_univ _)).trans hs)
              have heq : H.source (sourceBanachVal H k p hadm (u (v r) - u (v s))) (ic i l) j =
                  fun x => H.source (sourceBanachVal H k p hadm (u (v r))) (ic i l) j x -
                           H.source (sourceBanachVal H k p hadm (u (v s))) (ic i l) j x := funext fun x => by
                rw [map_sub, source_sub]
              rw [heq]; exact hq.le
          _ = (H.dim : ℝ) * η := by simp [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ ∑ _l : κ i, (H.dim : ℝ) * η := Finset.sum_le_sum fun l _ => hterm l
        _ = ((Fintype.card (κ i) : ℝ) * (H.dim : ℝ)) * η := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (hCred i).le).trans (le_of_eq (by ring)))
  calc H.norm (k - 1) p (H.source (sourceBanachVal H k p hadm (u (v r) - u (v s))))
      = ∑ i : Fin H.count, chartSobolevNormVec (H.core i) (k - 1) p'
          (fun x j => H.source (sourceBanachVal H k p hadm (u (v r) - u (v s))) i j x) := rfl
    _ ≤ ∑ i : Fin H.count, C_red i * ((Fintype.card (κ i) : ℝ) * (H.dim : ℝ)) * η :=
        Finset.sum_le_sum fun i _ => hchart_lt i
    _ = (∑ i : Fin H.count, C_red i * ((Fintype.card (κ i) : ℝ) * (H.dim : ℝ))) * η := (Finset.sum_mul ..).symm
    _ < Ctot * η := mul_lt_mul_of_pos_right (by dsimp only [Ctot]; linarith) hη
    _ = δ := mul_div_cancel₀ δ hCtot.ne'

/-- Closed range and finite-dimensional kernel of `sobolevOp` on the model cover `M.H`. -/
theorem sobolevOp_semiFredholm_model {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    IsClosed (Set.range (sobolevOp M c M.H k p hadm)) ∧
      FiniteDimensional ℝ (LinearMap.ker (sobolevOp M c M.H k p hadm)) := by
  obtain ⟨C, hC, hE⟩ := elliptic_apriori_model M c k p hadm
  exact peetre (sobolevOp M c M.H k p hadm)
    (fun v => M.H.norm (k - 1) p (M.H.source (sourceBanachVal M.H k p hadm v)))
    C hC hE (source_compactness M.H k p hadm)

/-- Extensionality for `SourceBanach`: determined by its underlying direction. -/
theorem sourceBanach_ext {H : Cover a} {k : ℕ} {p : ℝ} {hadm : AdmissibleExponents k p}
    {u v : SourceBanach H k p hadm}
    (h : sourceBanachVal H k p hadm u = sourceBanachVal H k p hadm v) : u = v := by
  apply sub_eq_zero.1; apply norm_eq_zero.1
  rw [norm_sourceBanach, map_sub, h, sub_self]
  have hz := norm_sourceBanach H k p hadm (0 : SourceBanach H k p hadm)
  rw [norm_zero, map_zero] at hz; exact hz.symm

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
