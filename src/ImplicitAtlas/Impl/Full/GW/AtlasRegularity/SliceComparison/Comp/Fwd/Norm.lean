import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic

/-!
# Pullback helpers along `CurvePatch.norm`
Derivative, complex-structure, and homology pullback lemmas along `P.norm b`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical DM Filter Topology

section NormHelpers

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {J : TameJ W} {β : H₂ X}

lemma contMDiff_norm_real {P : CurvePatch g n} (b : P.B) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P.norm b) := contMDiff_real_of_complex (P.norm b).contMDiff

lemma contMDiff_norm_symm_real {P : CurvePatch g n} (b : P.B) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P.norm b).symm := contMDiff_real_of_complex (P.norm b).symm.contMDiff

lemma mfderiv_norm_j {P : CurvePatch g n} (b : P.B)
    (z : (P.obj b).val.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.norm b) z ((P.obj b).val.curve.surface.j z v) =
      (P.geom.norm b).surface.j (P.norm b z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.norm b) z v) := by
  have hC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (P.norm b) z :=
    (P.norm b).contMDiff.mdifferentiable (by simp) z
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (P.norm b) z
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (P.norm b) z) := hC.hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.norm b) z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (P.norm b) z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z (P.norm b))
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (P.norm b) z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr (hf.restrictScalars ℝ)
  rw [hhasR.mfderiv]
  let vC : ℂ := v
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (P.norm b) z) (Complex.I • vC) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (P.norm b) z) vC
  exact map_smul _ Complex.I vC

lemma mfderiv_comp_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z]
    {P : CurvePatch g n} (b : P.B)
    (f : (P.geom.norm b).surface.carrier → Z) (z : (P.obj b).val.curve.N)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (f ∘ P.norm b) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f (P.norm b z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.norm b) z v) := by
  have hn : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.norm b) z :=
    (contMDiff_norm_real b).mdifferentiable (by simp) z
  have hns : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.norm b).symm (P.norm b z) :=
    (contMDiff_norm_symm_real b).mdifferentiable (by simp) (P.norm b z)
  by_cases hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f (P.norm b z)
  · exact congrArg (fun L => L v) (mfderiv_comp z hf hn)
  · have hfn : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (f ∘ P.norm b) z := by
      intro hcomp
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ((f ∘ P.norm b) ∘ (P.norm b).symm)
          (P.norm b z) := by
        refine MDifferentiableAt.comp (P.norm b z) ?_ hns
        simpa [(P.norm b).symm_apply_apply] using hcomp
      have h2 : (f ∘ P.norm b) ∘ (P.norm b).symm = f :=
        funext fun y => by simp [Function.comp_apply, (P.norm b).apply_symm_apply]
      rw [h2] at h1
      exact hf h1
    rw [mfderiv_zero_of_not_mdifferentiableAt hfn, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl

lemma dbar_eq_norm {P : CurvePatch g n} (b : P.B) (u : P.F.fibre b → X)
    (z : (P.obj b).val.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    normalizedDbar J (P.obj b).val.curve.surface (P.obj b).val.curve.ν
      (fun z' => u (P.realise b z')) z v =
      AN.antilinearPart ((P.geom.norm b).surface.j (P.norm b z))
        (⇑(J.ac.endo (u ((P.geom.norm b).ν (P.norm b z)))))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q' => u ((P.geom.norm b).ν q')) (P.norm b z)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P.norm b) z v) := by
  have hu_comp : (fun z' => u (P.realise b z')) ∘ (P.obj b).val.curve.ν =
      (fun q' => u ((P.geom.norm b).ν q')) ∘ P.norm b :=
    funext fun z' => congrArg u (P.descent b z')
  have h1 := mfderiv_comp_norm (F := V) b (fun q' => u ((P.geom.norm b).ν q')) z v
  have h2 := mfderiv_comp_norm (F := V) b (fun q' => u ((P.geom.norm b).ν q')) z
    ((P.obj b).val.curve.surface.j z v)
  rw [← hu_comp] at h1 h2
  rw [mfderiv_norm_j] at h2
  have haux : ∀ (x₁ x₂ : X) (j₁ j₂ : ℂ → ℂ) (du₁ du₂ : ℂ → V) (v₁ v₂ : ℂ),
      x₁ = x₂ → du₁ v₁ = du₂ v₂ → du₁ (j₁ v₁) = du₂ (j₂ v₂) →
      AN.antilinearPart j₁ (⇑(J.ac.endo x₁)) du₁ v₁ =
      AN.antilinearPart j₂ (⇑(J.ac.endo x₂)) du₂ v₂ := by
    rintro _ _ _ _ _ _ _ _ rfl h₁ h₂
    simp only [AN.antilinearPart, h₁, h₂]
  exact haux _ _ _ _ _ _ _ _ (congrArg u (P.descent b z)) h1 h2

lemma pushChain_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(B, C)) (g : C(A, B)) (k : ℕ) (c : AN.SingHom.Chain k A) :
    AN.SingHom.pushChain (f.comp g) k c = AN.SingHom.pushChain f k (AN.SingHom.pushChain g k c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsingle σ m =>
    rw [AN.SingHom.pushChain_single, AN.SingHom.pushChain_single, AN.SingHom.pushChain_single,
      ContinuousMap.comp_assoc]

lemma homologyMap_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(B, C)) (g : C(A, B)) (k : ℕ) (c : AN.SingHom.Homology k A) :
    AN.SingHom.homologyMap (f.comp g) k c =
      AN.SingHom.homologyMap f k (AN.SingHom.homologyMap g k c) := by
  induction c using Submodule.Quotient.induction_on with
  | _ x =>
    show AN.SingHom.relClass (AN.SingHom.pushChain (f.comp g) k x.1) _ =
      AN.SingHom.relClass (AN.SingHom.pushChain f k (AN.SingHom.pushChain g k x.1)) _
    exact congrArg (Submodule.Quotient.mk (p := (AN.SingHom.relBoundaries (∅ : Set C) k).comap
      (AN.SingHom.relCycles (∅ : Set C) k).subtype)) (Subtype.ext (pushChain_comp f g k x.1))

lemma pushesCurveClass_of_norm {P : CurvePatch g n} (b : P.B)
    {u : P.F.fibre b → X}
    (hrep : (P.geom.norm b).surface.PushesFundamentalClass
      (fun q => u ((P.geom.norm b).ν q)) β) :
    PushesCurveClass (P.obj b).val.curve.surface (P.obj b).val.curve.ν
      (fun z => u (P.realise b z)) β := by
  obtain ⟨hf, c, hc_fund, hc_push⟩ := hrep
  let ψ := (P.norm b).symm
  have hcont : Continuous ((fun z => u (P.realise b z)) ∘ (P.obj b).val.curve.ν) := by
    have heq : ((fun z => u (P.realise b z)) ∘ (P.obj b).val.curve.ν) =
        (fun q => u ((P.geom.norm b).ν q)) ∘ P.norm b :=
      funext fun z => congrArg u (P.descent b z)
    rw [heq]
    exact hf.comp (P.norm b).continuous
  have hfund : AN.IsFundamentalClass (P.obj b).val.curve.surface
      (AN.SingHom.homologyMap ⟨ψ, ψ.continuous⟩ 2 c) :=
    GromovBubbling.ClassBiholo.Basic.proved
      (P.geom.norm b).surface (P.obj b).val.curve.surface ψ hc_fund
  refine ⟨hcont, AN.SingHom.homologyMap ⟨ψ, ψ.continuous⟩ 2 c, hfund, ?_⟩
  have hcomp : ContinuousMap.comp ⟨(fun z => u (P.realise b z)) ∘ (P.obj b).val.curve.ν, hcont⟩
      ⟨ψ, ψ.continuous⟩ = ⟨fun q => u ((P.geom.norm b).ν q), hf⟩ := by
    ext q
    change u (P.realise b ((P.obj b).val.curve.ν ((P.norm b).symm q))) = u ((P.geom.norm b).ν q)
    rw [P.descent b, (P.norm b).apply_symm_apply]
  exact (homologyMap_comp ⟨(fun z => u (P.realise b z)) ∘ (P.obj b).val.curve.ν, hcont⟩
    ⟨ψ, ψ.continuous⟩ 2 c).symm.trans (by rw [hcomp]; exact hc_push)

end NormHelpers

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
