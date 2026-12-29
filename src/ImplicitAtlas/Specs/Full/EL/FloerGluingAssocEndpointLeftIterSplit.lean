import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit

open scoped TensorProduct Manifold ContDiff unitInterval
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

set_option linter.unusedVariables false

noncomputable section

namespace ImplicitAtlas.Full.EL.FloerGluingAssoc

/-- Mirror of `projDs` in `Specs` (definitionally equal to `IndexAdd.projDs`). -/
def endpointProjDs {T : FloerTarget} (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (y : PlaneCoord) (ξ : T.E) : PlaneCoord →L[ℝ] T.E :=
  let vJ : T.E := Jq.endo (q.loop (y 0 : FloerTime)) ξ
  (1 / 2 : ℝ) •
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight ξ -
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight vJ)

structure EndpointLeftIterBaseBundle : Prop where
  cutoff_tail_bound :
    ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
      (D : SmoothTripleData T p q r s k δ) (ε : ℝ), 0 < ε →
      ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
        ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
          (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
          (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
          M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ →
          ∀ x : D.K,
            gluedL2Norm (F.inner 0)
              (F.G 0 x - ((F.G 0 x).1,
                F.entry (gL.dL.preglue (gL.d₁₂.preglue (x.1.1.2, x.2.1.1.2), x.2.2.1.2)))) ≤
              ε * tripleL2Norm D x
  iterated_two_residuals_le :
    ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
      {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
      (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
      (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
      (x : D.K)
      (z : stabilizedKernel (F.path 0).val (F.M 0).toLinearMap),
      let e1 : stabilizedKernel D.m₁.op D.C₁.L ≃ₗ[ℝ] stabilizedKernel D.m₁.op gL.S₁₂.L₁ :=
        stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
      let e2 : stabilizedKernel D.m₂.op D.C₂.L ≃ₗ[ℝ] stabilizedKernel D.m₂.op gL.S₁₂.L₂ :=
        stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
      let r12 : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W :=
        gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1) -
          (gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W)
      gluedL2Norm (F.inner 0)
          (F.G 0 x - ((F.leftIteratedEquiv x :
            stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) : Aux D.n × F.W)) ≤
        2 * gluedL2Norm (F.inner 0)
              (F.G 0 x - ((F.G 0 x).1,
                F.entry (gL.dL.preglue (gL.d₁₂.preglue (x.1.1.2, x.2.1.1.2), x.2.2.1.2)))) +
        2 * Real.sqrt ((∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (r12.1 i) ^ 2) +
              gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
                ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩) +
        gluedL2Norm (F.inner 0) (F.G 0 x - (z : Aux D.n × F.W))
  stabilized_right_inverse :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ) {n : ℕ} (L : Aux n →ₗ[ℝ] m.Y),
      Function.Surjective (stabilizedValue m.op L) →
      ∃ Q : m.Y →L[ℝ] Aux n × m.W, ∀ y : m.Y, stabilizedValue m.op L (Q y) = y
  floerL2NormSq_le_const :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : m.W, floerL2NormSq m w ≤ C * ‖w‖ ^ 2

structure EndpointLeftIterTubeProjBundle : Prop where
  crossProjDs_neg_to_pos :
    ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
      {R₀ : ℕ} (hSmooth₁ : IsSmoothEndConstantAt m₁ R₀) (hSmooth₂ : IsSmoothEndConstantAt m₂ R₀)
      {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0),
      ∃ (C L₀ : ℝ), 0 ≤ C ∧ (R₀ : ℝ) + 4 ≤ L₀ ∧
        ∀ (S c : ℝ), L₀ ≤ c → c + 1 + L₀ ≤ S →
          ∃ K : m₁.W →L[ℝ] m₂.Y,
            (∀ (w₁ : m₁.W) (ξ₁ : PlaneCoord → T.E), m₁.src.rel w₁ ξ₁ →
              m₂.tgt.rel (K w₁)
                (fun z => ψ (z 1 - c) • endpointProjDs q m₂.stage.path.plus z (ξ₁ (z - !₂[0, S])))) ∧
            ‖K‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S))
  crossProjDs_pos_to_neg :
    ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
      {R₀ : ℕ} (hSmooth₁ : IsSmoothEndConstantAt m₁ R₀) (hSmooth₂ : IsSmoothEndConstantAt m₂ R₀)
      {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0),
      ∃ (C L₀ : ℝ), 0 ≤ C ∧ (R₀ : ℝ) + 4 ≤ L₀ ∧
        ∀ (S c : ℝ), L₀ ≤ c → c + 1 + L₀ ≤ S →
          ∃ K : m₂.W →L[ℝ] m₁.Y,
            (∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
              m₁.tgt.rel (K w₂)
                (fun z => ψ (-(z 1) - c) • endpointProjDs q m₁.stage.path.minus z (ξ₂ (z + !₂[0, S])))) ∧
            ‖K‖ ≤ C * Real.exp (δ * (2 * (c + 1) - S))
  selfTailProjDs_tendsto_zero :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ) {R₀ : ℕ} (hSmooth : IsSmoothEndConstantAt m R₀)
      (b_end : Bool) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0)
      (w : m.W) {ε : ℝ} (hε : 0 < ε),
      let e : FloerEnd T := floerOrbitAt p q b_end
      let Je : AlmostComplexStructure T.I T.M := if b_end then m.stage.path.plus else m.stage.path.minus
      ∃ c₀ : ℝ, (R₀ : ℝ) + 4 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
        ∃ y : m.Y,
          (∀ ξ : PlaneCoord → T.E, m.src.rel w ξ →
            m.tgt.rel y (fun z => ψ ((if b_end then z 1 else -(z 1)) - c) • endpointProjDs e Je z (ξ z))) ∧
          ‖y‖ ≤ ε

structure EndpointLeftIterShiftOpsBundle : Prop where
  mkCutShiftSourceRight :
    ∀ {T : FloerTarget} {p q₁ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p q₁ k δ) (m_dst : FloerModelledDatum T p q₂ k δ)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a₀ a₁ c : ℝ)
      (hφ0 : ∀ s ≤ a₀, φ s = 0) (hφ1 : ∀ s, a₁ ≤ s → φ s = 1)
      (hmap : ∀ (t : FloerTime) (s : ℝ), a₀ - 1 ≤ s →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)),
      ∃ L : m_src.W →L[ℝ] m_dst.W,
        ∀ (w : m_src.W) (ξ : PlaneCoord → T.E),
          m_src.src.rel w ξ → m_dst.src.rel (L w) (fun y => φ (y 1) • ξ (y + !₂[0, c]))
  mkCutShiftSourceLeft :
    ∀ {T : FloerTarget} {p₁ p₂ q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p₁ q k δ) (m_dst : FloerModelledDatum T p₂ q k δ)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (b₀ b₁ c : ℝ)
      (hφ0 : ∀ s, b₀ ≤ s → φ s = 0) (hφ1 : ∀ s ≤ b₁, φ s = 1)
      (hmap : ∀ (t : FloerTime) (s : ℝ), s ≤ b₀ + 1 →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)),
      ∃ L : m_src.W →L[ℝ] m_dst.W,
        ∀ (w : m_src.W) (ξ : PlaneCoord → T.E),
          m_src.src.rel w ξ → m_dst.src.rel (L w) (fun y => φ (y 1) • ξ (y + !₂[0, c]))
  mkCutShiftSourceBand :
    ∀ {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a₀ b₀ c : ℝ)
      (hφ0_left : ∀ s ≤ a₀, φ s = 0) (hφ0_right : ∀ s, b₀ ≤ s → φ s = 0)
      (hmap : ∀ (t : FloerTime) (s : ℝ), a₀ - 1 ≤ s → s ≤ b₀ + 1 →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)),
      ∃ L : m_src.W →L[ℝ] m_dst.W,
        ∀ (w : m_src.W) (ξ : PlaneCoord → T.E),
          m_src.src.rel w ξ → m_dst.src.rel (L w) (fun y => φ (y 1) • ξ (y + !₂[0, c]))
  mkCutShiftTargetRight :
    ∀ {T : FloerTarget} {p q₁ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p q₁ k δ) (m_dst : FloerModelledDatum T p q₂ k δ)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a₀ a₁ c : ℝ)
      (hφ0 : ∀ s ≤ a₀, φ s = 0) (hφ1 : ∀ s, a₁ ≤ s → φ s = 1)
      (hJ : ∀ s : ℝ, a₀ - 1 ≤ s → m_dst.stage.path.J s = m_src.stage.path.J (s + c))
      (hmap : ∀ (t : FloerTime) (s : ℝ), a₀ - 1 ≤ s →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)),
      ∃ L : m_src.Y →L[ℝ] m_dst.Y,
        ∀ (w : m_src.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          m_src.tgt.rel w η → m_dst.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c]))
  mkCutShiftTargetLeft :
    ∀ {T : FloerTarget} {p₁ p₂ q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p₁ q k δ) (m_dst : FloerModelledDatum T p₂ q k δ)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (b₀ b₁ c : ℝ)
      (hφ0 : ∀ s, b₀ ≤ s → φ s = 0) (hφ1 : ∀ s ≤ b₁, φ s = 1)
      (hJ : ∀ s : ℝ, s ≤ b₀ + 1 → m_dst.stage.path.J s = m_src.stage.path.J (s + c))
      (hmap : ∀ (t : FloerTime) (s : ℝ), s ≤ b₀ + 1 →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)),
      ∃ L : m_src.Y →L[ℝ] m_dst.Y,
        ∀ (w : m_src.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          m_src.tgt.rel w η → m_dst.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c]))
  mkCutShiftTargetBand :
    ∀ {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a₀ b₀ c : ℝ)
      (hφ0_left : ∀ s ≤ a₀, φ s = 0) (hφ0_right : ∀ s, b₀ ≤ s → φ s = 0)
      (hJ : ∀ s : ℝ, a₀ - 1 ≤ s → s ≤ b₀ + 1 → m_dst.stage.path.J s = m_src.stage.path.J (s + c))
      (hmap : ∀ (t : FloerTime) (s : ℝ), a₀ - 1 ≤ s → s ≤ b₀ + 1 →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)),
      ∃ L : m_src.Y →L[ℝ] m_dst.Y,
        ∀ (w : m_src.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          m_src.tgt.rel w η → m_dst.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c]))
  weakEquation_cutShift :
    ∀ {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
      (q : ℝ → FloerEnd T) (Jq : ℝ → AlmostComplexStructure T.I T.M)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ)
      (I_zero I_match : Set ℝ) (hI_zero : IsOpen I_zero) (hI_match : IsOpen I_match)
      (hcov : ∀ s : ℝ, s ∈ I_zero ∨ s ∈ I_match)
      (hφ0 : ∀ s ∈ I_zero, φ s = 0)
      (hH : ∀ s ∈ I_match, m_dst.stage.path.H s = m_src.stage.path.H (s + c))
      (hJ : ∀ s ∈ I_match, m_dst.stage.path.J s = m_src.stage.path.J (s + c))
      (hu : ∀ y : PlaneCoord, y 1 ∈ I_match →
        m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + !₂[0, c]))
      (hneck : ∀ y : PlaneCoord, deriv φ (y 1) ≠ 0 →
        m_dst.stage.path.J (y 1) = Jq (y 1) ∧ m_dst.stage.map.outward true y = (q (y 1)).loop (y 0 : FloerTime))
      {w_src : m_src.W} {w_dst : m_dst.W}
      {ξ_s : PlaneCoord → T.E}
      {η_s η_d : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
      (hξ_s : m_src.src.rel w_src ξ_s)
      (hξ_d : m_dst.src.rel w_dst (fun y => φ (y 1) • ξ_s (y + !₂[0, c])))
      (hη_s : m_src.tgt.rel (m_src.op w_src) η_s)
      (hη_d : m_dst.tgt.rel (m_dst.op w_dst) η_d),
      ∀ᵐ y : PlaneCoord,
        η_d y = φ (y 1) • η_s (y + !₂[0, c]) +
          deriv φ (y 1) • endpointProjDs (q (y 1)) (Jq (y 1)) y (ξ_s (y + !₂[0, c]))
  exists_neumann_solution_2 :
    ∀ {Y Y₁ Y₂ : Type}
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
      [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
      (S₁ : Y →L[ℝ] Y₁) (S₂ : Y →L[ℝ] Y₂)
      (R₁ : Y₁ →L[ℝ] Y) (R₂ : Y₂ →L[ℝ] Y)
      (E : Y →L[ℝ] Y),
      (∀ y : Y, R₁ (S₁ y) + R₂ (S₂ y) = y) →
      (∀ y : Y, ‖S₁ (E y)‖ + ‖S₂ (E y)‖ ≤ (1 / 2 : ℝ) * (‖S₁ y‖ + ‖S₂ y‖)) →
      ∀ y₀ : Y,
        ∃ ζ : Y, ζ + E ζ = y₀ ∧ ‖S₁ ζ‖ + ‖S₂ ζ‖ ≤ 2 * (‖S₁ y₀‖ + ‖S₂ y₀‖)
  exists_neumann_solution_3 :
    ∀ {Y Y₁ Y₂ Y₃ : Type}
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
      [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
      [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
      (S₁ : Y →L[ℝ] Y₁) (S₂ : Y →L[ℝ] Y₂) (S₃ : Y →L[ℝ] Y₃)
      (R₁ : Y₁ →L[ℝ] Y) (R₂ : Y₂ →L[ℝ] Y) (R₃ : Y₃ →L[ℝ] Y)
      (E : Y →L[ℝ] Y),
      (∀ y : Y, R₁ (S₁ y) + R₂ (S₂ y) + R₃ (S₃ y) = y) →
      (∀ y : Y,
        ‖S₁ (E y)‖ + ‖S₂ (E y)‖ + ‖S₃ (E y)‖ ≤ (1 / 2 : ℝ) * (‖S₁ y‖ + ‖S₂ y‖ + ‖S₃ y‖)) →
      ∀ y₀ : Y,
        ∃ ζ : Y, ζ + E ζ = y₀ ∧
          ‖S₁ ζ‖ + ‖S₂ ζ‖ + ‖S₃ ζ‖ ≤ 2 * (‖S₁ y₀‖ + ‖S₂ y₀‖ + ‖S₃ y₀‖)
  exists_selfTailProjDs_kernel_bound :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ) (C : FloerCompactStabilization m)
      {R₀ : ℕ} (hSmooth : IsSmoothEndConstantAt m R₀)
      (b_end : Bool) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
      (hψ_supp : ∀ s : ℝ, s ∉ Set.Icc (0 : ℝ) 1 → ψ s = 0)
      {ε : ℝ} (hε : 0 < ε),
      let e : FloerEnd T := floerOrbitAt p q b_end
      let Je : AlmostComplexStructure T.I T.M := if b_end then m.stage.path.plus else m.stage.path.minus
      ∃ c₀ : ℝ, (R₀ : ℝ) + 4 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
        ∀ (x : stabilizedKernel m.op C.L) (y : m.Y) (ξ : PlaneCoord → T.E)
          (θ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          m.src.rel x.1.2 ξ →
          m.tgt.rel y θ →
          (∀ᵐ z : PlaneCoord, θ z = ψ ((if b_end then z 1 else -(z 1)) - c) • endpointProjDs e Je z (ξ z)) →
          ‖y‖ ≤ ε * Real.sqrt (stabilizedL2NormSq m C.n x.1)
  floerL2NormSq_cutShift_le :
    ∀ {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
      (φ : ℝ → ℝ) (c : ℝ)
      (hφ_le : ∀ s : ℝ, |φ s| ≤ 1)
      (hJ : ∀ s : ℝ, φ s ≠ 0 → m_dst.stage.path.J s = m_src.stage.path.J (s + c))
      (hmap : ∀ (t : FloerTime) (s : ℝ), φ s ≠ 0 →
        m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c))
      {w_src : m_src.W} {w_dst : m_dst.W}
      (hrel : ∀ ξ, m_src.src.rel w_src ξ →
        m_dst.src.rel w_dst (fun y => φ (y 1) • ξ (y + !₂[0, c]))),
      floerL2NormSq m_dst w_dst ≤ floerL2NormSq m_src w_src
  floerL2NormSq_add_le :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ) (u v : m.W),
      floerL2NormSq m (u + v) ≤ 2 * floerL2NormSq m u + 2 * floerL2NormSq m v
  target_rep_ae :
    ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ)
      {w : m.Y} {η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)},
      m.tgt.rel w η₁ → m.tgt.rel w η₂ → ∀ᵐ y : PlaneCoord, η₁ y = η₂ y

def EndpointLeftIterShiftOpsStep : Prop :=
  EndpointLeftIterTubeProjBundle → EndpointLeftIterShiftOpsBundle

def EndpointLeftIterStage1Step : Prop :=
  EndpointLeftIterBaseBundle →
  EndpointLeftIterTubeProjBundle →
  EndpointLeftIterShiftOpsBundle →
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (ε : ℝ), 0 < ε →
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ : ℝ) (gL : LeftIteratedGluing D L₁ L₂),
        M₁ ≤ L₁ →
        ∀ x : D.K,
          let e1 := stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm
          let e2 := stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm
          let r12 : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W :=
            gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (e1 x.1, e2 x.2.1) -
              (gL.κ₁₂ (e1 x.1, e2 x.2.1) : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W)
          Real.sqrt ((∑ i : Fin (gL.S₁₂.n₁ + gL.S₁₂.n₂), (r12.1 i) ^ 2) +
            gL.d₁₂.inner ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
              ⟨r12.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩) ≤
            ε * tripleL2Norm D x

def EndpointLeftIterStage2Step : Prop :=
  EndpointLeftIterBaseBundle →
  EndpointLeftIterTubeProjBundle →
  EndpointLeftIterShiftOpsBundle →
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (ε : ℝ), 0 < ε →
    ∃ M₁ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₁ ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M₁ ≤ L₁ → M₁ + L₁ ≤ L₂ →
        ∀ x : D.K,
          ∃ z : stabilizedKernel (F.path 0).val (F.M 0).toLinearMap,
            gluedL2Norm (F.inner 0) (F.G 0 x - (z : Aux D.n × F.W)) ≤ ε * tripleL2Norm D x

end ImplicitAtlas.Full.EL.FloerGluingAssoc

end
