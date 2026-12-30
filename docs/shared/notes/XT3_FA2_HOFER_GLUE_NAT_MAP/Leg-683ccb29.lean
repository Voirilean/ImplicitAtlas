import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Interp

/-! # Transported stabilizations and coordinates for the two broken kernels -/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction

-- As in ModelChange.stabKernelEquiv, including a cast of the auxiliary index.
def stabKernelEquiv
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (eW : W₁ ≃L[ℝ] W₂) (eY : Y₁ ≃L[ℝ] Y₂)
    (hcomm : ∀ w : W₁, eY (D₁ w) = D₂ (eW w))
    {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (L₁ : Aux n₁ →ₗ[ℝ] Y₁) (L₂ : Aux n₂ →ₗ[ℝ] Y₂)
    (hL : ∀ a : Aux n₁, eY (L₁ a) = L₂ (auxCast hn a)) :
    stabilizedKernel D₁ L₁ ≃ₗ[ℝ] stabilizedKernel D₂ L₂ where
  toFun z := ⟨(auxCast hn z.1.1, eW z.1.2), by
    change L₂ (auxCast hn z.1.1) + D₂ (eW z.1.2) = 0
    rw [← hL z.1.1, ← hcomm z.1.2, ← map_add]
    have hz : L₁ z.1.1 + D₁ z.1.2 = 0 := z.2
    rw [hz, map_zero]⟩
  invFun z := ⟨((auxCast hn).symm z.1.1, eW.symm z.1.2), by
    change L₁ ((auxCast hn).symm z.1.1) + D₁ (eW.symm z.1.2) = 0
    apply eY.injective
    rw [map_add, map_zero, hL, (auxCast hn).apply_symm_apply, hcomm, eW.apply_symm_apply]
    exact z.2⟩
  left_inv z := Subtype.ext (Prod.ext ((auxCast hn).symm_apply_apply z.1.1) (eW.symm_apply_apply z.1.2))
  right_inv z := Subtype.ext (Prod.ext ((auxCast hn).apply_symm_apply z.1.1) (eW.apply_symm_apply z.1.2))
  map_add' z w := Subtype.ext (Prod.ext (map_add (auxCast hn) z.1.1 w.1.1) (map_add eW z.1.2 w.1.2))
  map_smul' c z := Subtype.ext (Prod.ext (map_smul (auxCast hn) c z.1.1) (map_smul eW c z.1.2))


variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m m' : FloerModelledDatum T p q k δ} {t : FloerTransport m m'} {n : ℕ}

/-- A single fixed stabilization in path coordinates together with a reference
operator and a common complement. -/
structure Leg (t : FloerTransport m m') (n : ℕ) where
  L : Aux n →ₗ[ℝ] t.Y
  D : t.W →L[ℝ] t.Y
  fred : fredholmCondition D
  Q : t.Y →L[ℝ] Aux n × t.W
  split : SplitBy (augmented D L) Q
  can : ∀ s, CanCorrect (augmented (t.path s).1 L) Q

namespace Leg

variable (B : Leg t n)

abbrev K := stabilizedKernel B.D B.L

abbrev A (s : unitInterval) := augmented (t.path s).1 B.L

theorem continuous_A : Continuous B.A := continuous_augmented _
  (continuous_subtype_val.comp t.path.continuous) B.L

theorem finite : FiniteDimensional ℝ B.K :=
  finiteDimensional_ker_augmented B.D B.fred B.L

def move (s : unitInterval) : B.K ≃ₗ[ℝ] operatorKernel (B.A s) :=
  changeKernel B.split.canCorrect (B.can s)

def decode : Aux n × t.W →L[ℝ] B.K :=
  (proj (augmented B.D B.L) B.Q).codRestrict _ (fun w => proj_mem B.split.canCorrect w)

theorem decode_apply (s : unitInterval) (z : operatorKernel (B.A s)) :
    B.decode z.1 = (B.move s).symm z := rfl

theorem start_eq (w : m.W) : t.exit (m.op w) = (t.path 0).1 (t.entry w) := by
  rw [t.path.source]
  change t.exit (m.op w) = t.exit (m.op (t.entry.symm (t.entry w)))
  rw [t.entry.symm_apply_apply]

theorem stop_eq (w : m'.W) : t.exit' (m'.op w) = (t.path 1).1 (t.entry' w) := by
  rw [t.path.target]
  change t.exit' (m'.op w) = t.exit' (m'.op (t.entry'.symm (t.entry' w)))
  rw [t.entry'.symm_apply_apply]

def start {n' : ℕ} (hn : n' = n) (L : Aux n' →ₗ[ℝ] m.Y)
    (hl : ∀ a, B.L (auxCast hn a) = t.exit (L a)) :
    stabilizedKernel m.op L ≃ₗ[ℝ] operatorKernel (B.A 0) :=
  stabKernelEquiv _ _ t.entry t.exit (start_eq (t := t)) hn L B.L (fun a => (hl a).symm)

def stop {n' : ℕ} (hn : n' = n) (L : Aux n' →ₗ[ℝ] m'.Y)
    (hl : ∀ a, B.L (auxCast hn a) = t.exit' (L a)) :
    stabilizedKernel m'.op L ≃ₗ[ℝ] operatorKernel (B.A 1) :=
  stabKernelEquiv _ _ t.entry' t.exit' (stop_eq (t := t)) hn L B.L (fun a => (hl a).symm)

end Leg
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
