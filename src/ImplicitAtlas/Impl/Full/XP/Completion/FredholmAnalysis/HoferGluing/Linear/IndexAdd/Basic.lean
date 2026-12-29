import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.NeckData
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.Rotation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.CompactComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.ConstOrbit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation.Basic

/-!
# Additivity of the Fredholm index under composition of relative homotopy classes ([FH93, Prop. 9])

Proves `FloerGluingLinearIndexAdd`:
for any matching pair `(m₁, m₂)` of modelled Floer data and any `m₃` in the composite relative
homotopy class `composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map)`,
`operatorIndex m₃.op = operatorIndex m₁.op + operatorIndex m₂.op`.

Proof outline:
1. If `Subsingleton T.E`, all three operators act between subsingleton Banach spaces and have
   index `0`.
2. If `Nontrivial T.E`:
   - `NeckGluingData.exists` replaces `(m₁, m₂, m₃)` by smooth neck-constant stages `(s₁, s₂, s₃)`
     in the same relative classes together with the constant-orbit stage `sq`.
   - `RotationSystem.exists` builds complete Banach models `(Wᵢ, Yᵢ, Dᵢ)` and `SO(2)` rotation
     isomorphisms `Φ : W₁ × W₂ ≃L[ℝ] W₃ × Wq` and `Ψ : Y₁ × Y₂ ≃L[ℝ] Y₃ × Yq`.
   - `isCompactOperator_conjComm` shows `Ψ.symm ∘ (D₃ × Dq) ∘ Φ - (D₁ × D₂)` is compact.
   - `CompactFredholm.Stability.compact_stable` + conjugation invariance + `index_prod` yield
     `operatorIndex D₃ + operatorIndex Dq = operatorIndex D₁ + operatorIndex D₂`.
   - `constOrbit_operatorIndex_eq_zero` proves `operatorIndex Dq = 0`.
   - `FloerLinearization.proved` (`FloerLinearizationIndex`) identifies `operatorIndex mᵢ.op` with
     `operatorIndex Dᵢ` for `i = 1, 2, 3`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm

/-- Conjugating a bounded linear operator by continuous linear equivalences preserves its
Fredholm index. -/
private theorem operatorIndex_conj {W₁ W₂ Y₁ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (Φ : W₁ ≃L[ℝ] W₂) (Ψ : Y₁ ≃L[ℝ] Y₂) (A : W₂ →L[ℝ] Y₂) :
    operatorIndex (Ψ.symm.toContinuousLinearMap.comp (A.comp Φ.toContinuousLinearMap)) =
      operatorIndex A := by
  let B : W₁ →L[ℝ] Y₁ := Ψ.symm.toContinuousLinearMap.comp (A.comp Φ.toContinuousLinearMap)
  have hker : ↥(LinearMap.ker B.toLinearMap) ≃ₗ[ℝ] ↥(LinearMap.ker A.toLinearMap) :=
    { toFun := fun ⟨w, hw⟩ => ⟨Φ w, by
        rw [LinearMap.mem_ker] at hw ⊢
        have h : Ψ.symm (A (Φ w)) = 0 := hw
        exact Ψ.symm.injective (h.trans (map_zero _).symm)⟩
      invFun := fun ⟨w, hw⟩ => ⟨Φ.symm w, by
        rw [LinearMap.mem_ker] at hw ⊢
        have hAw : A w = 0 := hw
        change Ψ.symm (A (Φ (Φ.symm w))) = 0
        rw [Φ.apply_symm_apply, hAw, map_zero]⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (Φ.symm_apply_apply w)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (Φ.apply_symm_apply w)
      map_add' := fun _ _ => Subtype.ext (map_add Φ _ _)
      map_smul' := fun c _ => Subtype.ext (_root_.map_smul Φ c _) }
  have hrange : (LinearMap.range B.toLinearMap).map Ψ.toLinearEquiv.toLinearMap =
      LinearMap.range A.toLinearMap := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨Φ w, by change A (Φ w) = Ψ (Ψ.symm (A (Φ w))); exact (Ψ.apply_symm_apply _).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨B (Φ.symm w), ⟨Φ.symm w, rfl⟩, by
        change Ψ (Ψ.symm (A (Φ (Φ.symm w)))) = A w
        rw [Ψ.apply_symm_apply, Φ.apply_symm_apply]⟩
  have hcoker : (Y₁ ⧸ LinearMap.range B.toLinearMap) ≃ₗ[ℝ] (Y₂ ⧸ LinearMap.range A.toLinearMap) :=
    (Submodule.Quotient.equiv (LinearMap.range B.toLinearMap)
        ((LinearMap.range B.toLinearMap).map Ψ.toLinearEquiv.toLinearMap)
        Ψ.toLinearEquiv rfl).trans
      (Submodule.quotEquivOfEq _ _ hrange)
  unfold operatorIndex
  rw [hker.finrank_eq, hcoker.finrank_eq]

private theorem operatorIndex_eq_zero_of_subsingleton_target'
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (hsub : Subsingleton T.E) (m : FloerModelledDatum T p q k δ) :
    operatorIndex m.op = 0 := by
  letI : Subsingleton m.stage.includeData.1.raw.target.E := hsub
  haveI : Subsingleton m.W := ⟨fun w₁ w₂ => by
    obtain ⟨ξ₁, hξ₁⟩ := m.src.isRealization.exists_rep w₁
    obtain ⟨ξ₂, hξ₂⟩ := m.src.isRealization.exists_rep w₂
    have heq : ξ₁ = ξ₂ := funext fun _ => Subsingleton.elim _ _
    rw [heq] at hξ₁
    exact m.src.isRealization.unique _ _ _ hξ₁ hξ₂⟩
  haveI : Subsingleton m.Y := ⟨fun y₁ y₂ => by
    obtain ⟨η₁, hη₁⟩ := m.tgt.isRealization.exists_rep y₁
    obtain ⟨η₂, hη₂⟩ := m.tgt.isRealization.exists_rep y₂
    have heq : η₁ = η₂ := funext fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
    rw [heq] at hη₁
    exact m.tgt.isRealization.unique _ _ _ hη₁ hη₂⟩
  haveI : Subsingleton (m.Y ⧸ LinearMap.range m.op.toLinearMap) := ⟨fun a b => by
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Subsingleton.elim y₁ y₂]⟩
  unfold operatorIndex
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  rfl

/-- **FH93 Proposition 9 / Pardon §C.13.5**: additivity of the Fredholm index under composition
of relative homotopy classes. -/
theorem proved : FloerGluingLinearIndexAdd := by
  intro T p q r k δ m₁ m₂ m₃ hmatch hcomp
  by_cases hnt : Nontrivial T.E
  · obtain ⟨nd, hcl₁, hcl₂, hcl₃⟩ := NeckGluingData.exists hnt m₁ m₂ m₃ hmatch hcomp
    obtain ⟨rs⟩ := RotationSystem.exists nd
    have hK : IsCompactOperator (conjComm rs) := isCompactOperator_conjComm rs
    have hfred12 : fredholmCondition (rs.D₁.prodMap rs.D₂) :=
      IntegralOrientation.fredholm_prod rs.D₁ rs.D₂ rs.fred₁ rs.fred₂
    have hstable := CompactFredholm.Stability.compact_stable
      (rs.D₁.prodMap rs.D₂) (conjComm rs) hfred12 hK
    have hsum_op : rs.D₁.prodMap rs.D₂ + conjComm rs =
        rs.Ψ.symm.toContinuousLinearMap.comp
          ((rs.D₃.prodMap rs.Dq).comp rs.Φ.toContinuousLinearMap) := by
      unfold conjComm; abel
    have hidx_eq : operatorIndex (rs.D₃.prodMap rs.Dq) = operatorIndex (rs.D₁.prodMap rs.D₂) := by
      have h1 := hstable.2
      rw [hsum_op, operatorIndex_conj rs.Φ rs.Ψ (rs.D₃.prodMap rs.Dq)] at h1
      exact h1
    rw [IntegralOrientation.index_prod rs.D₃ rs.Dq rs.fred₃ rs.fredq,
        IntegralOrientation.index_prod rs.D₁ rs.D₂ rs.fred₁ rs.fred₂] at hidx_eq
    have hDq0 : operatorIndex rs.Dq = 0 := constOrbit_operatorIndex_eq_zero hnt nd rs
    have hlinIdx : FloerLinearizationIndex := FloerLinearization.proved.2.2.2.2.2.2.2.2
    have hidx1 : operatorIndex m₁.op = operatorIndex rs.D₁ :=
      hlinIdx T p q k δ m₁.R nd.R m₁.stage nd.s₁ hcl₁.symm m₁.W m₁.Y rs.W₁ rs.Y₁ m₁.op rs.D₁
        m₁.linearization ⟨inferInstance, inferInstance, rs.ms₁, rs.mt₁, rs.hD₁⟩
    have hidx2 : operatorIndex m₂.op = operatorIndex rs.D₂ :=
      hlinIdx T q r k δ m₂.R nd.R m₂.stage nd.s₂ hcl₂.symm m₂.W m₂.Y rs.W₂ rs.Y₂ m₂.op rs.D₂
        m₂.linearization ⟨inferInstance, inferInstance, rs.ms₂, rs.mt₂, rs.hD₂⟩
    have hidx3 : operatorIndex m₃.op = operatorIndex rs.D₃ :=
      hlinIdx T p r k δ m₃.R nd.R m₃.stage nd.s₃ hcl₃.symm m₃.W m₃.Y rs.W₃ rs.Y₃ m₃.op rs.D₃
        m₃.linearization ⟨inferInstance, inferInstance, rs.ms₃, rs.mt₃, rs.hD₃⟩
    rw [hidx1, hidx2, hidx3]
    omega
  · have hsub : Subsingleton T.E := not_nontrivial_iff_subsingleton.mp hnt
    rw [operatorIndex_eq_zero_of_subsingleton_target' hsub m₁,
        operatorIndex_eq_zero_of_subsingleton_target' hsub m₂,
        operatorIndex_eq_zero_of_subsingleton_target' hsub m₃]
    ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
