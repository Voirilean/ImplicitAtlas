import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Allowed

/-! Common parameter neighbourhoods exist even when the finite list is empty. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open Pad
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
variable {g n r : ℕ} (F : CurveFamilyData g n)


theorem choose_discs (a : F.B) (β : Fin n → F.B → F.T) (x : Fin r → F.T)
    (hβ : ∀ i, ∀ᶠ b in 𝓝 a, ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n)
      ω (β i) b ∧ F.F.proj (β i b) = b)
    (hx : ∀ i, F.F.proj (x i) = a ∧ x i ∈ Sm F)
    (hd : Function.Injective (Sum.elim (fun j => β j a) x))
    (S : Set F.B) (hS : S ∈ 𝓝 a) :
    ∃ (V : Opens F.B) (U : Opens (Coord r))
      (φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ)),
      a ∈ V ∧ (0 : Coord r) ∈ U ∧ (V : Set F.B) ⊆ S ∧
        (∀ i, disc F a (x i) (φ i)) ∧ compatible F V U a β φ := by
  choose φ hφ using fun i => get_disc F a (x i) (hx i).1 (hx i).2
  obtain ⟨V,hV,U,hU,h⟩ := mem_nhds_prod_iff.mp (allowed_near F a β φ x hβ hφ hd)
  obtain ⟨A,hA,ho,ha⟩ := mem_nhds_iff.mp (inter_mem hV hS)
  obtain ⟨B,hB,hb,h0⟩ := mem_nhds_iff.mp hU
  exact ⟨⟨A,ho⟩,⟨B,hb⟩,φ,ha,h0,fun _ ht => (hA ht).2,hφ,fun i => ⟨_,hφ i⟩,
    fun _ hu _ hw => h ⟨(hA hu).1,hB hw⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
