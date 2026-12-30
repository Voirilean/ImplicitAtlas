import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Encode

/-! Continuously lift evaluation to the extended total space. -/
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
variable {X : Type} [TopologicalSpace X]
theorem encode_total (b : X → F.B) (S : Set X) (f : X → B F hg V U)
    (hz : S.Nonempty) (hcf : ContinuousOn f S)
    (hf : ∀ y ∈ S, loc F hg V U (f y) = b y) :
    ∃ q : X × F.T → T F hg V U,
      ContinuousOn q {p | p.1 ∈ S ∧ F.F.proj p.2 = b p.1} ∧
        ∀ y ∈ S, ∀ x, F.F.proj x = b y →
          Pad.proj (res F V) hg U (q (y,x)) = f y ∧ forget F hg V U (q (y,x)) = x := by
  obtain ⟨z,hz⟩ := hz
  let D := {p : X × F.T | p.1 ∈ S ∧ F.F.proj p.2 = b p.1}
  let R := restrictTotal F V V.isOpen
  obtain ⟨u⟩ := (F.geom.norm (loc F hg V U (f z))).surface.nonempty
  let x₀ := (F.geom.norm (loc F hg V U (f z))).ν u
  let t : R := ⟨x₀.val,show F.F.proj x₀.val ∈ V from
    (show F.F.proj x₀.val = loc F hg V U (f z) from x₀.property).symm ▸ loc_mem F hg V U (f z)⟩
  have hmap : MapsTo Prod.snd D R := by
    rintro ⟨y,x⟩ ⟨hy,hx⟩
    change F.F.proj x ∈ V
    rw [show F.F.proj x = b y from hx,← hf y hy]
    exact loc_mem F hg V U (f y)
  obtain ⟨d,hd,hde⟩ := restrict_map R t Prod.snd continuous_snd.continuousOn hmap
  let c : X → U := Pad.right (baseChange hg r) U ∘ f
  have hc : ContinuousOn c S := (right_hol (baseChange hg r) U).continuous.comp_continuousOn hcf
  refine ⟨fun p => join (totalChange hg r) U (d p) (c p.1),
    hd.prod (hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)),?_⟩
  intro y hy x hx
  have he : (d (y,x)).val = x := hde _ ⟨hy,hx⟩
  refine ⟨?_,he⟩
  have h : (res F V).F.proj (d (y,x)) = oldBase (res F V) hg U (f y) := by
    apply Subtype.ext
    change F.F.proj (d (y,x)).val = loc F hg V U (f y)
    rw [he,hx,hf _ hy]
  exact congrArg (fun t => join (baseChange hg r) U t (c y)) h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
