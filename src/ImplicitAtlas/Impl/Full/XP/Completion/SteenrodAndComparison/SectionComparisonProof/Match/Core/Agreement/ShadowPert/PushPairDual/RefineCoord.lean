import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual.FlatCoord

/-!
# Refinement invariance of `evalCoord` on cycles

Proves that for a rational Steenrod cycle `y` and a refinement `P ≤ Q`, evaluating a nerve cocycle
`c` on `P` against the refined coordinate at `Q` equals evaluating `c` on the coordinate at `P`.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual

section RefineCoord

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem evalCoord_refine_eq (d : ℕ) {P Q : Pieces X} (hPQ : P ≤ Q)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ))) :
    let xy := ((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y
    c (nerveMap ℚ (NerveArrow.refine hPQ) d (evalCoord Q d xy)) = c (evalCoord P d xy) := by
  intro xy
  let Fsys := nerveSystem ℚ X
  have hxy_d : ((derivedLimit Fsys).d (-(d : ℤ)) (-(d : ℤ) + 1)).hom xy = 0 := by
    have hcomp := (derivedLimit Fsys).iCycles_d (-(d : ℤ)) (-(d : ℤ) + 1)
    simpa only [xy, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using congrArg (fun f => f.hom y) hcomp
  let σ : Fin 2 →o Pieces X :=
    ⟨fun k => if k.val = 0 then P else Q, fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [le_rfl, hPQ]⟩
  have h1 := congrArg (fun f : (derivedLimit Fsys).X (-(d : ℤ) + 1) => f 1 σ) hxy_d
  dsimp only at h1
  rw [derivedLimit_d_succ Fsys (-(d : ℤ)) xy 0 σ] at h1
  have hcast_zero : ∀ {a b : ℤ} (hab : a = b) (u : (Fsys.obj (σ 0)).X a),
      cast (congrArg (fun t => ((Fsys.obj (σ 0)).X t : Type)) hab) u = 0 → u = 0 := by
    rintro a _ rfl u hu; exact hu
  have hsum0 := hcast_zero (by push_cast; omega) _ h1
  rw [cast_eq_xIso] at hsum0
  have hEq : ((Fsys.obj (σ 0)).XIsoOfEq
      (show -(d : ℤ) - ((0 + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) by push_cast; omega)).hom.hom
      ((-1 : ℚ) ^ (0 + 1) •
        ((Fsys.obj (σ 0)).d (-(d : ℤ) - ((0 + 1 : ℕ) : ℤ))
          (-(d : ℤ) - ((0 + 1 : ℕ) : ℤ) + 1)).hom (xy 1 σ) +
      ((Fsys.obj (σ 0)).XIsoOfEq
        (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) - ((0 + 1 : ℕ) : ℤ) + 1 by push_cast; omega)).hom.hom
        (∑ k : Fin 2, (-1 : ℚ) ^ (k : ℕ) •
          ((Fsys.step (σ.mono (Fin.le_def.2 (Nat.zero_le (k.succAbove 0)) :
            (0 : Fin 2) ≤ k.succAbove 0))).f (-(d : ℤ) - ((0 : ℕ) : ℤ))).hom
            (xy 0 (faceChain σ k)))) = 0 := by
    rw [hsum0]; exact map_zero _
  rw [map_add, map_smul, pow_one, neg_one_smul] at hEq
  have hbdry : nerveCoordinates ℚ P d
      (((Fsys.obj (σ 0)).XIsoOfEq
        (show -(d : ℤ) - ((0 + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) by push_cast; omega)).hom.hom
        (((Fsys.obj (σ 0)).d (-(d : ℤ) - ((0 + 1 : ℕ) : ℤ))
          (-(d : ℤ) - ((0 + 1 : ℕ) : ℤ) + 1)).hom (xy 1 σ))) =
      nerveBoundary ℚ P d (nerveCoordinates ℚ P (d + 1)
        (((nerveComplex ℚ P).XIsoOfEq
          (show -(d : ℤ) - ((0 + 1 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) by push_cast; omega)).hom.hom
          (xy 1 σ))) := by
    change nerveCoordinates ℚ P d (((nerveComplex ℚ P).XIsoOfEq _).hom.hom
      (((nerveComplex ℚ P).d _ _).hom (xy 1 σ))) = _
    rw [xIso_d_comm (a' := -((d + 1 : ℕ) : ℤ)) (b' := -(d : ℤ))
      (by push_cast; omega) (by push_cast; omega)]
    exact nerveCoordinates_d ℚ P d _
  have htrans_iso : ∀ {a b c' : ℤ} (h1 : a = b) (h2 : b = c') (u : (Fsys.obj (σ 0)).X a),
      ((Fsys.obj (σ 0)).XIsoOfEq h2).hom.hom (((Fsys.obj (σ 0)).XIsoOfEq h1).hom.hom u) =
        ((Fsys.obj (σ 0)).XIsoOfEq (h1.trans h2)).hom.hom u := by
    rintro a _ _ rfl rfl u; simp
  rw [htrans_iso] at hEq
  have hcEq := congrArg (fun u => c (nerveCoordinates ℚ P d u)) hEq
  dsimp only at hcEq
  have hzeroR : c (nerveCoordinates ℚ P d 0) = 0 := by rw [map_zero, map_zero]
  have hc0 : ∀ v, c (nerveBoundary ℚ P d v) = 0 := fun v => LinearMap.congr_fun hc v
  rw [hzeroR, map_add, map_neg, map_add, map_neg, hbdry,
    hc0, neg_zero, zero_add, Fin.sum_univ_two] at hcEq
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    map_add, map_neg] at hcEq
  have hf0 : faceChain σ 0 = ⟨fun _ => Q, monotone_const⟩ := by ext k; fin_cases k; rfl
  have hf1 : faceChain σ 1 = ⟨fun _ => P, monotone_const⟩ := by ext k; fin_cases k; rfl
  have hterm0 : nerveCoordinates ℚ P d
      (((Fsys.obj (σ 0)).XIsoOfEq (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp)).hom.hom
        (((Fsys.step (σ.mono (Fin.le_def.2 (Nat.zero_le ((0 : Fin 2).succAbove 0)) :
          (0 : Fin 2) ≤ (0 : Fin 2).succAbove 0))).f (-(d : ℤ) - ((0 : ℕ) : ℤ))).hom
          (xy 0 (faceChain σ 0)))) =
      nerveMap ℚ (NerveArrow.refine hPQ) d (evalCoord Q d xy) := by
    have hstep0 : ((Fsys.step (σ.mono (Fin.le_def.2 (Nat.zero_le ((0 : Fin 2).succAbove 0)) :
          (0 : Fin 2) ≤ (0 : Fin 2).succAbove 0))).f (-(d : ℤ) - ((0 : ℕ) : ℤ))).hom
          (xy 0 (faceChain σ 0)) =
        ((nerveChainMap ℚ (NerveArrow.refine hPQ)).f (-(d : ℤ) - ((0 : ℕ) : ℤ))).hom
          (xy 0 ⟨fun _ => Q, monotone_const⟩) := by
      change ((nerveChainMap ℚ (NerveArrow.refine hPQ)).f _).hom (xy 0 (faceChain σ 0)) = _
      have hheq : ∀ (τ₁ τ₂ : Fin 1 →o Pieces X), τ₁ = τ₂ → HEq (xy 0 τ₁) (xy 0 τ₂) := by
        rintro τ _ rfl; rfl
      exact congrArg (((nerveChainMap ℚ (NerveArrow.refine hPQ)).f _).hom)
        (eq_of_heq (hheq _ _ hf0))
    change nerveCoordinates ℚ P d (((nerveComplex ℚ P).XIsoOfEq _).hom.hom _) = _
    rw [hstep0, xIso_map_comm (nerveChainMap ℚ (NerveArrow.refine hPQ)) (by simp)]
    exact nerveChainMap_apply ℚ (NerveArrow.refine hPQ) d _
  have hterm1 : nerveCoordinates ℚ P d
      (((Fsys.obj (σ 0)).XIsoOfEq (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp)).hom.hom
        (((Fsys.step (σ.mono (Fin.le_def.2 (Nat.zero_le ((1 : Fin 2).succAbove 0)) :
          (0 : Fin 2) ≤ (1 : Fin 2).succAbove 0))).f (-(d : ℤ) - ((0 : ℕ) : ℤ))).hom
          (xy 0 (faceChain σ 1)))) =
      evalCoord P d xy := by
    have hstep1 : Fsys.step (σ.mono (Fin.le_def.2 (Nat.zero_le ((1 : Fin 2).succAbove 0)) :
          (0 : Fin 2) ≤ (1 : Fin 2).succAbove 0)) = 𝟙 (nerveComplex ℚ P) := Fsys.step_id P
    have hval1 : ((Fsys.step (σ.mono (Fin.le_def.2 (Nat.zero_le ((1 : Fin 2).succAbove 0)) :
          (0 : Fin 2) ≤ (1 : Fin 2).succAbove 0))).f (-(d : ℤ) - ((0 : ℕ) : ℤ))).hom
          (xy 0 (faceChain σ 1)) =
        xy 0 ⟨fun _ => P, monotone_const⟩ := by
      rw [hstep1]
      have hheq : ∀ (τ₁ τ₂ : Fin 1 →o Pieces X), τ₁ = τ₂ → HEq (xy 0 τ₁) (xy 0 τ₂) := by
        rintro τ _ rfl; rfl
      change xy 0 (faceChain σ 1) = _; exact eq_of_heq (hheq _ _ hf1)
    change nerveCoordinates ℚ P d (((nerveComplex ℚ P).XIsoOfEq _).hom.hom _) = _
    rw [hval1]; rfl
  rw [hterm0, hterm1] at hcEq
  linarith

end RefineCoord

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual
end
