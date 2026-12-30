import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MarkDiscs

/-! Shrink once for a finite list of moving points and background sections. -/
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

variable (a : F.B) (β : Fin n → F.B → F.T)
  (φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ))

def places (t : F.B × Coord r) : Fin n ⊕ Fin r → F.T :=
  Sum.elim (fun i => β i t.1) (fun i => point F a (φ i) t.1 (t.2 i))

def allowed (t : F.B × Coord r) : Prop :=
  (∀ i, ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n) ω (β i) t.1 ∧
    F.F.proj (β i t.1) = t.1) ∧
  (∀ i, ok F a (φ i) t.1 (t.2 i)) ∧ Function.Injective (places F a β φ t)

variable (x : Fin r → F.T)
    (hβ : ∀ i, ∀ᶠ b in 𝓝 a, ContMDiffAt 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n)
      ω (β i) b ∧ F.F.proj (β i b) = b)
    (hφ : ∀ i, disc F a (x i) (φ i))

include hβ hφ in
theorem places_cont (i : Fin n ⊕ Fin r) :
    Tendsto (fun t => places F a β φ t i) (𝓝 (a,0)) (𝓝 (Sum.elim (fun j => β j a) x i)) := by
  cases i with
  | inl j => exact (hβ j).self_of_nhds.1.continuousAt.tendsto.comp continuousAt_fst.tendsto
  | inr j =>
    have ht : Continuous (fun t : F.B × Coord r => (t.1,t.2 j)) :=
      continuous_fst.prod_mk ((continuous_apply _).comp continuous_snd)
    exact (point_cont F (hφ j)).comp (ht.tendsto (a,0))

include hβ hφ in
theorem allowed_near (hd : Function.Injective (Sum.elim (fun j => β j a) x)) :
    ∀ᶠ t in 𝓝 (a,0), allowed F a β φ t := by
  haveI := F.geom.total_hausdorff
  have h₁ : ∀ᶠ t in 𝓝 (a,(0 : Coord r)), ∀ i, ContMDiffAt 𝓘(ℂ,BaseModel g n)
      𝓘(ℂ,TotalModel g n) ω (β i) t.1 ∧ F.F.proj (β i t.1) = t.1 :=
    eventually_all.mpr fun i => (continuous_fst.tendsto (a,(0 : Coord r))).eventually (hβ i)
  have h₂ : ∀ᶠ t in 𝓝 (a,(0 : Coord r)), ∀ i, ok F a (φ i) t.1 (t.2 i) := by
    apply eventually_all.mpr
    intro i
    have ht : Continuous (fun t : F.B × Coord r => (t.1,t.2 i)) :=
      continuous_fst.prod_mk ((continuous_apply _).comp continuous_snd)
    exact (ht.tendsto (a,0)).eventually (ok_near F (hφ i))
  have h₃ : ∀ᶠ t in 𝓝 (a,(0 : Coord r)), ∀ i j,
      places F a β φ t i = places F a β φ t j → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    have hi := places_cont F a β φ x hβ hφ i
    have hj := places_cont F a β φ x hβ hφ j
    obtain ⟨V,W,hV,hW,hv,hw,hdis⟩ := t2_separation (hd.ne hij)
    filter_upwards [hi (hV.mem_nhds hv),hj (hW.mem_nhds hw)] with t ht ht'
    exact fun e => (Set.disjoint_left.mp hdis ht ((congrArg (fun z => z ∈ W) e).mpr ht')).elim
  exact h₁.and (h₂.and h₃)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
