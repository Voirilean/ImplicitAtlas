import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Parameters

/-! Encode a continuous tuple of moving points in the extended base. -/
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


theorem restrict_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (V : Opens Y) (y : V) (f : X → Y)
    (hc : ContinuousOn f S) (hf : MapsTo f S V) :
    ∃ g : X → V, ContinuousOn g S ∧ ∀ x ∈ S, (g x).val = f x := by
  classical
  let g := fun x => if h : f x ∈ V then (⟨f x,h⟩ : V) else y
  have hg : ∀ x ∈ S, (g x).val = f x := by
    intro x hx
    have h : f x ∈ V := hf hx
    simp only [g,dif_pos h]
  refine ⟨g,?_,hg⟩
  have hc' : ContinuousOn (fun z => (g z).val) S := hc.congr hg
  intro x hx
  exact Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
    (hc' x hx)

variable (hg : stableRange g n) (V : Opens F.B) (U : Opens (Coord r))
variable {X : Type} [TopologicalSpace X] (b : X → F.B) (p : X → Fin r → F.T)
    (z : X) (φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ))

def center (a : F.B) (ha : a ∈ V) (h0 : (0 : Coord r) ∈ U) : B F hg V U :=
  join (baseChange hg r) U (show V from ⟨a,ha⟩) ⟨0,h0⟩

theorem encode (hb : Continuous b) (hp : ∀ i, Continuous (fun y => p y i))
    (hπ : ∀ y i, F.F.proj (p y i) = b y)
    (hφ : ∀ i, disc F (b z) (p z i) (φ i)) (ha : b z ∈ V) (h0 : (0 : Coord r) ∈ U) :
    ∃ (S : Set X) (f : X → B F hg V U), IsOpen S ∧ z ∈ S ∧ ContinuousOn f S ∧
      f z = center F hg V U (b z) ha h0 ∧
      ∀ y ∈ S, loc F hg V U (f y) = b y ∧
        ∀ i, point F (b z) (φ i) (b y) (coord F hg V U (f y) i) = p y i := by
  let D := {y | ∀ i, p y i ∈ (φ i).source}
  let w := fun y (i : Fin r) => (φ i (p y i)).2
  have hd : IsOpen D := by
    unfold D
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => (φ i).open_source.preimage (hp i)
  have hz : z ∈ D := fun i => (hφ i).1
  have hw : ContinuousOn w D := by
    apply continuousOn_pi.mpr
    intro i
    exact ((φ i).continuousOn.comp (hp i).continuousOn (show MapsTo (fun y => p y i) D (φ i).source from fun y hy => hy i)).snd
  have hzero : w z = 0 := funext fun i => congrArg Prod.snd (hφ i).2.1
  have hn : ∀ᶠ y in 𝓝 z, y ∈ D ∧ b y ∈ V ∧ w y ∈ U :=
    Filter.Eventually.and (hd.mem_nhds hz) (Filter.Eventually.and (hb.continuousAt.tendsto (V.isOpen.mem_nhds ha))
      ((hw.continuousAt (hd.mem_nhds hz)).tendsto (U.isOpen.mem_nhds (hzero.symm ▸ h0))))
  obtain ⟨S,hs,ho,hzS⟩ := mem_nhds_iff.mp hn
  obtain ⟨d,hdc,hde⟩ := restrict_map V ⟨b z,ha⟩ b hb.continuousOn (fun _ hy => (hs hy).2.1)
  obtain ⟨v,hvc,hve⟩ := restrict_map U ⟨0,h0⟩ w (hw.mono (fun _ hy => (hs hy).1))
    (fun _ hy => (hs hy).2.2)
  let f := fun y => (join (baseChange hg r) U (d y) (v y) : B F hg V U)
  refine ⟨S,f,ho,hzS,hdc.prod hvc,?_,?_⟩
  · exact congrArg₂ (fun (a : V) (u : U) => join (baseChange hg r) U a u)
      (Subtype.ext (hde z hzS)) (Subtype.ext ((hve z hzS).trans hzero))
  intro y hy
  refine ⟨hde y hy,fun i => ?_⟩
  change point F (b z) (φ i) (b y) ((v y).val i) = _
  have he := at_source F (hφ i) ((hs hy).1 i)
  rw [hπ] at he
  rw [hve y hy]
  exact he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
