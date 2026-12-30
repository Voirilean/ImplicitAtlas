import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingKS
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MoveAside
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ChooseDiscs

/-! Background marks are displaced on the original components when necessary. -/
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

variable (hg : stableRange g n) (V : Opens F.B) (U : Opens (Coord r))
variable {a : F.B} {β : Fin n → F.B → F.T}
    {φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ)}
    (e : Fin n ⊕ Fin r ≃ Fin (n+r))
    (h : compatible F V U a β φ)

theorem stable_extension (hβ : ∀ b ∈ V, ∀ i, follows F i (β i) b) (t : B F hg V U) :
    IsStable (markedRelation g (n+r)) (curve F hg V U e h t) := by
  let b := loc F hg V U t
  apply shadow (F.obj b).val hg (F.obj b).property (curve F hg V U e h t).mark
    (curve F hg V U e h t).legal (embed e)
  intro i z w hz hw
  apply (hβ b (loc_mem F hg V U t) i).2.2 z w
  · exact (congrArg (fun q => (F.realise b q).val) hz).trans (F.mark b i)
  exact (congrArg (fun q => (F.realise b q).val) hw).trans
    (label_eq F hg V U e h t (.inl i))

theorem extension_window (a : F.B) (J : Set (Fin n)) (x : Fin r → F.T)
    (hp : ∀ i, F.F.proj (x i) = a ∧ x i ∈ Sm F)
    (hx : Function.Injective x) (hy : ∀ i, i ∉ J → ∀ j, F.F.mark i a ≠ x j) :
    ∃ (V : Opens F.B) (U : Opens (Coord r)) (β : Fin n → F.B → F.T)
      (φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ)),
      a ∈ V ∧ (0 : Coord r) ∈ U ∧ (∀ i, i ∉ J → β i = F.F.mark i) ∧
      (∀ b ∈ V, ∀ i, follows F i (β i) b) ∧
        (∀ i, disc F a (x i) (φ i)) ∧ compatible F V U a β φ := by
  obtain ⟨β,hfix,hβ,hd⟩ := move_aside F a J x hx hy
  have hh : ∀ i, ∀ᶠ b in 𝓝 a, ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n)
      ω (β i) b ∧ F.F.proj (β i b) = b := fun i => hβ.mono fun _ h' => ⟨(h' i).1,(h' i).2.1⟩
  obtain ⟨V,U,φ,ha,h0,hV,hφ,h⟩ := choose_discs F a β x hh hp hd _ hβ
  exact ⟨V,U,β,φ,ha,h0,hfix,fun _ hb => hV hb,hφ,h⟩

theorem plain_window (a : F.B) (x : Fin r → F.T)
    (hp : ∀ i, F.F.proj (x i) = a ∧ x i ∈ Sm F)
    (hx : Function.Injective x) (hy : ∀ i j, F.F.mark i a ≠ x j) :
    ∃ (V : Opens F.B) (U : Opens (Coord r))
      (φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ)),
      a ∈ V ∧ (0 : Coord r) ∈ U ∧
        (∀ i, disc F a (x i) (φ i)) ∧ compatible F V U a F.F.mark φ := by
  have hd : Function.Injective (Sum.elim (fun i => F.F.mark i a) x) := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (F.F.distinct a e)
    · exact (hy i j e).elim
    · exact (hy j i e.symm).elim
    exact congrArg Sum.inr (hx e)
  obtain ⟨V,U,φ,ha,h0,_,hφ,h⟩ := choose_discs F a F.F.mark x
    (fun i => Eventually.of_forall fun b => ⟨F.sections i b,F.F.mark_section i b⟩)
    hp hd univ univ_mem
  exact ⟨V,U,φ,ha,h0,hφ,h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
