import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic

noncomputable section
set_option maxHeartbeats 2000000
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection



/-- In a chart, the original smooth endomorphism of the tangent bundle has
jointly smooth coefficients in the axial parameter and point. -/
theorem corrected_complex_joint_smooth :
    ∀ (F : FloerCylinderInput) (a : F.target.M),
    ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => F.complexAt p.1 a p.2)
      (Set.univ ×ˢ (F.localChart a).target) := by
  intro F a
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  letI := F.target.σ.manifold
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  let E := F.target.E
  let M := F.target.M
  let I := F.target.I
  let φ := F.localChart a
  let S := φ.source
  let U := φ.target
  have hS : IsOpen S := isOpen_extChartAt_source a
  have hU : IsOpen U := isOpen_extChartAt_target a
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ φ S := by
    rw [show S = (chartAt F.target.B a).source from extChartAt_source I a]
    exact contMDiffOn_extChartAt
  have hinv : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm U := contMDiffOn_extChartAt_symm a
  have hT := hchart.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hS.uniqueMDiffOn
  have hTi := hinv.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hTU : IsOpen (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle 𝓘(ℝ, E) E)) :=
    hU.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))
  have hTS : IsOpen (Bundle.TotalSpace.proj ⁻¹' S : Set (TangentBundle I M)) :=
    hS.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  refine contDiffOn_clm_apply.2 fun v => ?_
  intro p hp
  have hpU : p.2 ∈ U := hp.2
  let X : ℝ × E → TangentBundle 𝓘(ℝ, E) E := fun z => ⟨z.2, v⟩
  have hX : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ X p := by
    refine (Bundle.contMDiffAt_totalSpace X p).2 ⟨contMDiffAt_snd, ?_⟩
    simp only [X, trivializationAt_model_space_apply]
    exact contMDiffAt_const
  let V : ℝ × E → TangentBundle I M := fun z => tangentMapWithin 𝓘(ℝ, E) I φ.symm U (X z)
  have hV : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I.tangent ∞ V p :=
    (hTi.contMDiffAt (hTU.mem_nhds (x := X p) hpU)).comp p hX
  let JV : ℝ × E → TangentBundle I M := fun z => ⟨(V z).proj, (F.path.J z.1).endo (V z).proj (V z).snd⟩
  have hJV : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I.tangent ∞ JV p :=
    (F.path.smoothJ (p.1, V p)).comp p (contMDiffAt_fst.prod_mk hV)
  have hjS : (JV p).proj ∈ S := φ.map_target hpU
  let W : ℝ × E → TangentBundle 𝓘(ℝ, E) E := fun z => tangentMapWithin I 𝓘(ℝ, E) φ S (JV z)
  have hW : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ W p :=
    (hT.contMDiffAt (hTS.mem_nhds (x := JV p) hjS)).comp p hJV
  have hvec := ((Bundle.contMDiffAt_totalSpace W p).1 hW).2
  simp only [trivializationAt_model_space_apply] at hvec
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × E => F.complexAt z.1 a z.2 v) p := by
    refine hvec.congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hpU] with z hz
    have hzs : φ.symm z.2 ∈ S := φ.map_target hz
    change F.complexAt z.1 a z.2 v =
      mfderivWithin I 𝓘(ℝ, E) φ S (φ.symm z.2)
        ((F.path.J z.1).endo (φ.symm z.2) (mfderivWithin 𝓘(ℝ, E) I φ.symm U z.2 v))
    rw [mfderivWithin_of_isOpen hS hzs, mfderivWithin_of_isOpen hU hz]
    rfl
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcoord
  exact hcoord.contDiffAt.contDiffWithinAt

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
