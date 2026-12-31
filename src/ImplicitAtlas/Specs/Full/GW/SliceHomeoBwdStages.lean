import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages

/-!
# Flat Decomposition of `XT3_GW_REG_SLICE_COMP_BWD` (Pardon B.1.9 Local Inverse)

Splits `ImplicitAtlas.Full.GW.SliceHomeoStages.SliceHomeoBwd` into three independent
proof obligations:
1. `PerturbedC1Close`: local `C¹` elliptic stability for perturbed `J`-holomorphic maps on a disc;
2. `SliceHomeoBwdNonempty`: continuous local inverse for `Nonempty ↥B` (`thickenedTopology gm`),
   assuming `PerturbedC1Close`;
3. `SliceHomeoBwdEmpty`: continuous local inverse for `IsEmpty ↥B` (`PresentsGromov`),
   assuming `PerturbedC1Close`.
-/

noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoStages

namespace ImplicitAtlas.Full.GW.SliceHomeoBwdStages

/-- Local `C¹` elliptic stability on the unit disc for perturbed `J`-holomorphic equations
`∂_y u - A(u) ∂_x u = F(z, u(z))`: `C⁰`-close solutions with `C¹`-close smooth perturbations
are `C¹`-close on every smaller disc `ball 0 r` (`r < 1`). -/
def PerturbedC1Close : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] E) (V : Set E), IsOpen V → ContDiffOn ℝ ∞ A V →
    (∀ y ∈ V, ∀ w : E, A y (A y w) = -w) →
    ∀ (u₀ : ℂ → E) (F₀ : ℂ × E → E),
      Set.MapsTo u₀ (Metric.ball 0 1) V → ContDiffOn ℝ ∞ u₀ (Metric.ball 0 1) →
      ContDiffOn ℝ ∞ F₀ (Metric.ball 0 1 ×ˢ V) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        fderiv ℝ u₀ z Complex.I - A (u₀ z) (fderiv ℝ u₀ z 1) = F₀ (z, u₀ z)) →
      ∀ r : ℝ, 0 < r → r < 1 → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (u : ℂ → E) (F : ℂ × E → E),
            Set.MapsTo u (Metric.ball 0 1) V → ContDiffOn ℝ ∞ u (Metric.ball 0 1) →
            ContDiffOn ℝ ∞ F (Metric.ball 0 1 ×ˢ V) →
            (∀ z ∈ Metric.ball (0 : ℂ) 1,
              fderiv ℝ u z Complex.I - A (u z) (fderiv ℝ u z 1) = F (z, u z)) →
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖u z - u₀ z‖ < δ) →
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ p ∈ V, ‖p - u₀ z‖ < δ →
              ‖F (z, p) - F₀ (z, p)‖ < δ ∧ ‖fderiv ℝ F (z, p) - fderiv ℝ F₀ (z, p)‖ < δ) →
            ∀ z ∈ Metric.ball (0 : ℂ) r, ‖fderiv ℝ u z - fderiv ℝ u₀ z‖ < ε

/-- Continuous local inverse on an open neighborhood of `a.classOf` for `Nonempty ↥B`,
assuming `PerturbedC1Close`. -/
def SliceHomeoBwdNonempty : Prop :=
  PerturbedC1Close →
    Wrap (fun {_ _ _ _ _ _ _ _ J _ _ _ _} data β _ τ _ B a S =>
      letI := τ B
      Nonempty ↥B →
      ∀ h : S.center.IsModuliPoint S.input,
        ∃ V : Set (ThickenedMapSpace J β (FinFam data B)), IsOpen V ∧ a.classOf ∈ V ∧
          ∃ bwd : ThickenedMapSpace J β (FinFam data B) → S.Solutions,
            ContinuousOn bwd V ∧ bwd a.classOf = ⟨S.center, h⟩ ∧
            ∀ y ∈ V, S.Same (bwd y) y)

/-- Continuous local inverse on an open neighborhood of `a.classOf` for `IsEmpty ↥B`,
assuming `PerturbedC1Close`. -/
def SliceHomeoBwdEmpty : Prop :=
  PerturbedC1Close →
    Wrap (fun {_ _ _ _ _ _ _ _ J _ _ _ _} data β _ τ _ B a S =>
      letI := τ B
      IsEmpty ↥B →
      ∀ h : S.center.IsModuliPoint S.input,
        ∃ V : Set (ThickenedMapSpace J β (FinFam data B)), IsOpen V ∧ a.classOf ∈ V ∧
          ∃ bwd : ThickenedMapSpace J β (FinFam data B) → S.Solutions,
            ContinuousOn bwd V ∧ bwd a.classOf = ⟨S.center, h⟩ ∧
            ∀ y ∈ V, S.Same (bwd y) y)

end ImplicitAtlas.Full.GW.SliceHomeoBwdStages
end
