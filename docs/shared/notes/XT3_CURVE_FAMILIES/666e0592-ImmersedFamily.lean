import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Realize
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ComplexVertical

/-! Assemble a curve family from a proper holomorphic nodal projection and
explicit immersions of the normalizing surfaces. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Immerse

open Pad AN ImplicitAtlas.Full.DM.Impl.Deformation
variable {g n : ℕ} {B T : Type} [TopologicalSpace B] [ChartedSpace (BaseModel g n) B]
  [IsManifold 𝓘(ℂ,BaseModel g n) ω B] [T2Space B]
  [TopologicalSpace T] [ChartedSpace (TotalModel g n) T]
  [IsManifold 𝓘(ℂ,TotalModel g n) ω T] [T2Space T]
  (P : NodalCurveFamily B T n)
  (hp : ContMDiff 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,BaseModel g n) ω P.proj)
  (hs : ∀ i, ContMDiff 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n) ω (P.mark i))
  (ho : IsOpen (P.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n)))
  (hn : ∀ p, p ∉ P.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) →
    P.HasNodeChart 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) p)
  (C : B → StableMarked g n)
  (r : ∀ b, (C b).val.curve.C ≃ₜ ↥(P.fibre b))
  (h : ∀ b, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g n) ω (into P b (C b).val.curve (r b)))
  (hi : ∀ b, inj (TotalModel g n) (into P b (C b).val.curve (r b)))
  (hr : ∀ b x, (r b x).val ∈ P.smoothLocus 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) ↔
    x ∉ (C b).val.curve.nodes)

def geometry : NodalGeometry P 𝓘(ℝ,BaseModel g n) 𝓘(ℝ,TotalModel g n) where
  base := isManifold_real _ B
  total := isManifold_real _ T
  base_finite := inferInstance
  total_finite := inferInstance
  base_hausdorff := inferInstance
  total_hausdorff := inferInstance
  projection := contMDiff_real hp
  sections i := contMDiff_real (hs i)
  marked_smooth i := section_regular P hp _ (hs i) (P.mark_section i)
  open_smooth := ho
  nodes := hn
  norm b := norm P hp b (C b).val.curve (r b) (h b) (hi b) (hr b)
  j x _ := complexStructure _ hp x
  sq x _ v := Subtype.ext (by
    show Complex.I • (Complex.I • (show TotalModel g n from v.1)) = -(show TotalModel g n from v.1)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul])
  smooth_j := by
    letI := isManifold_real (TotalModel g n) T
    exact ⟨jbundle (E := TotalModel g n) (M := T),contMDiff_jbundle.contMDiffOn,
      fun _ _ _ => rfl⟩
  compatible b z _ v := Subtype.ext (by
    let f := into P b (C b).val.curve (r b)
    show Complex.I • (show TotalModel g n from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g n) f z v) =
      (show TotalModel g n from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g n)
        f z (Complex.I * (show ℂ from v)))
    have hh : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g n) ω f := h b
    rw [derive hh,derive hh]
    exact ((mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g n) f z).map_smul Complex.I (show ℂ from v)).symm)

def assembled (hm : ∀ b i, (r b ((C b).val.mark i)).val = P.mark i b)
    (hk : ∀ K : Set B, IsCompact K → IsCompact (P.proj ⁻¹' K)) : CurveFamilyData g n where
  B := B
  T := T
  F := P
  geom := geometry P hp hs ho hn C r h hi hr
  hol := hp
  proper := hk
  sections := hs
  obj := C
  realise := r
  mark := hm
  norm b := Diffeomorph.refl 𝓘(ℂ,ℂ) (C b).val.curve.N ω
  descent _ _ := rfl
  holNorm := h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Immerse
