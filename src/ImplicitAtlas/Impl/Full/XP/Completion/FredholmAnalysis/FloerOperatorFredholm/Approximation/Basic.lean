import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff

theorem proved :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      (∀ (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
          (hU : U.weighted x.raw.k x.raw.δ),
          ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) →
          (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
            U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
              else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
          ∀ (W Y : Type)
            [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
            [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
            (ms : FloerSourceModel ⟨{ x.raw with map := U }, hU⟩ W)
            (mt : FloerTargetModel ⟨{ x.raw with map := U }, hU⟩ Y) (A : W →L[ℝ] Y),
            RealizesFloerDerivativeOn ms mt A → fredholmCondition A) →
      ∀ (W Y : Type)
        [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
        RealizesFloerDerivativeOn ms mt A → fredholmCondition A := by
  intro x hnt hSmooth W Y _ _ _ _ _ _ ms mt A hA
  obtain ⟨O, hOopen, hOdiag, hPert⟩ := Perturbation.proved x hnt
  obtain ⟨U, hU, hUsmooth, hUconst, hUO⟩ := SmoothMap.proved x hnt O hOopen hOdiag
  let x₀ : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  obtain ⟨c⟩ := FloerConnectionSection.Norm.floerNormChoice_nonempty x₀.raw
  obtain ⟨W₀, instW₀g, instW₀s, instW₀c, ms₀, -⟩ := FloerModels.proved.1 x₀ c
  obtain ⟨Y₀, instY₀g, instY₀s, instY₀c, mt₀, -⟩ := FloerModels.proved.2.1 x₀ c
  letI := instW₀g
  letI := instW₀s
  letI := instW₀c
  letI := instY₀g
  letI := instY₀s
  letI := instY₀c
  obtain ⟨A₀, hA₀⟩ := FloerOperatorBound.proved x₀ W₀ Y₀ ms₀ mt₀
  have hFred₀ : fredholmCondition A₀ := hSmooth U hU hUsmooth hUconst W₀ Y₀ ms₀ mt₀ A₀ hA₀
  obtain ⟨e, f, hdecomp⟩ := hPert U hU hUsmooth hUconst hUO W Y ms mt A hA W₀ Y₀ ms₀ mt₀ A₀ hA₀
  obtain ⟨ε, hε, hSmall⟩ := FredholmTools.fredholmCondition_add_small A₀ hFred₀
  obtain ⟨K, E, hK, hE, hEq⟩ := hdecomp ε hε
  have hFredAE : fredholmCondition (A₀ + E) := hSmall E hE
  have hFredAEK : fredholmCondition (A₀ + E + K) :=
    FredholmTools.fredholmCondition_add_compact (A₀ + E) K hFredAE hK
  rw [← hEq] at hFredAEK
  have hFredBack : fredholmCondition
      ((f.symm : Y₀ →L[ℝ] Y).comp (((f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W))).comp (e : W →L[ℝ] W₀))) :=
    FredholmTools.fredholmCondition_comp_continuousLinearEquiv
      ((f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W))) hFredAEK e f.symm
  have hId :
      (f.symm : Y₀ →L[ℝ] Y).comp (((f : Y →L[ℝ] Y₀).comp (A.comp (e.symm : W₀ →L[ℝ] W))).comp (e : W →L[ℝ] W₀)) = A := by
    ext w
    simp
  rwa [hId] at hFredBack

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation

end
