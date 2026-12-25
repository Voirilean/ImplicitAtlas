import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic

/-!
# `PatchCore`: a holomorphic curve chart before fullness

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, Definition 9.2.1(iv): a point of the moduli space is presented by a
versal holomorphic chart with a finite group action.  Deligne–Mumford 1969 §1 Lemma (1.3), (1.4)
supplies the finite automorphism group of the central fibre and the local quotient description.

This file introduces the data of such a chart with a finite group acting holomorphically,
fixing the centre and acting faithfully on the central fibre (`PatchCore`), together with the
fullness condition `full` (`FullPatchCore`).  The main result
`fullPatchCore_of_full_on_open` restricts a patch core to a `G`-invariant open subset of the
base on which the action is full: all the curve-family data is transported by `restrictData`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set TopologicalSpace
open ImplicitAtlas.Full.DM.Impl.Deformation

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

variable {g n : ℕ}

/-- A holomorphic family of stable marked curves together with a finite group acting holomorphically
and equivariantly on base and total space, a fixed centre and a faithful action on the central
fibre.  This is the collection of data of `CurvePatch` without the fullness condition; the group is
not assumed to be the full automorphism group of the central fibre. -/
structure PatchCore (g n : ℕ) where
  /-- The underlying holomorphic family of stable curves. -/
  toCurveFamilyData : CurveFamilyData g n
  /-- The centre of the chart (the fibre whose automorphisms the group records). -/
  centre : toCurveFamilyData.B
  /-- The finite group acting on the chart. -/
  G : Type
  [grp : Group G]
  [fin : Finite G]
  [baseAction : MulAction G toCurveFamilyData.B]
  [totalAction : MulAction G toCurveFamilyData.T]
  /-- The action is holomorphic on the base. -/
  actB : ∀ γ : G, ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
    (fun b : toCurveFamilyData.B => γ • b)
  /-- The action is holomorphic on the total space. -/
  actT : ∀ γ : G, ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω
    (fun z : toCurveFamilyData.T => γ • z)
  /-- The action is compatible with the projection. -/
  equivariant : ∀ (γ : G) (z : toCurveFamilyData.T),
    toCurveFamilyData.F.proj (γ • z) = γ • toCurveFamilyData.F.proj z
  /-- The centre is fixed by the whole group. -/
  fix_centre : ∀ γ : G, γ • centre = centre
  /-- The action carries each fibre isomorphically to the fibre over the image point. -/
  lift : ∀ (γ : G) (b : toCurveFamilyData.B),
    MarkedCurve.Iso (toCurveFamilyData.obj b).val (toCurveFamilyData.obj (γ • b)).val
  /-- The lifted isomorphisms are compatible with the action on the total space. -/
  transport : ∀ (γ : G) (b : toCurveFamilyData.B)
    (x : (toCurveFamilyData.obj b).val.curve.C),
    γ • (toCurveFamilyData.realise b x).val =
      (toCurveFamilyData.realise (γ • b) ((lift γ b).hom x)).val
  /-- The action is faithful on the central fibre. -/
  faithful : ∀ γ : G,
    (∀ x : (toCurveFamilyData.obj centre).val.curve.C,
      γ • (toCurveFamilyData.realise centre x).val =
        (toCurveFamilyData.realise centre x).val) → γ = 1

attribute [instance] PatchCore.grp PatchCore.fin PatchCore.baseAction PatchCore.totalAction

/-! ## Projections of `PatchCore` to its underlying family -/

/-- The base of a patch core. -/
abbrev PatchCore.B (Pc : PatchCore g n) : Type := Pc.toCurveFamilyData.B

/-- The total space of a patch core. -/
abbrev PatchCore.T (Pc : PatchCore g n) : Type := Pc.toCurveFamilyData.T

/-- The underlying nodal curve family of a patch core. -/
abbrev PatchCore.F (Pc : PatchCore g n) := Pc.toCurveFamilyData.F

/-- The geometry of the underlying family. -/
abbrev PatchCore.geom (Pc : PatchCore g n) := Pc.toCurveFamilyData.geom

/-- The holomorphy of the projection. -/
abbrev PatchCore.hol (Pc : PatchCore g n) := Pc.toCurveFamilyData.hol

/-- Properness of the projection. -/
abbrev PatchCore.proper (Pc : PatchCore g n) := Pc.toCurveFamilyData.proper

/-- The holomorphic marked sections. -/
abbrev PatchCore.sections (Pc : PatchCore g n) := Pc.toCurveFamilyData.sections

/-- Holomorphy of the normalized sections. -/
abbrev PatchCore.holNorm (Pc : PatchCore g n) := Pc.toCurveFamilyData.holNorm

/-- The curve above a point of the base. -/
abbrev PatchCore.obj (Pc : PatchCore g n) : Pc.B → StableMarked g n := Pc.toCurveFamilyData.obj

/-- The realisation of the abstract fibres in the total space. -/
abbrev PatchCore.realise (Pc : PatchCore g n) (b : Pc.B) := Pc.toCurveFamilyData.realise b

/-- The marked sections of the family. -/
abbrev PatchCore.mark (Pc : PatchCore g n) (b : Pc.B) (i : Fin n) := Pc.toCurveFamilyData.mark b i

/-- The normalization of a fibre. -/
abbrev PatchCore.norm (Pc : PatchCore g n) (b : Pc.B) := Pc.toCurveFamilyData.norm b

/-- The descent of the normalization to the curve. -/
abbrev PatchCore.descent (Pc : PatchCore g n) (b : Pc.B) := Pc.toCurveFamilyData.descent b

/-- A patch core on whose base the action is full: every isomorphism between fibres is induced by
a unique group element. -/
structure FullPatchCore (g n : ℕ) where
  /-- The underlying patch core. -/
  toPatchCore : PatchCore g n
  /-- Fullness of the action on all fibres over the base. -/
  full : ∀ (b c : toPatchCore.B)
    (e : MarkedCurve.Iso (toPatchCore.obj b).val (toPatchCore.obj c).val),
    ∃! γ : toPatchCore.G, γ • b = c ∧
      ∀ x : (toPatchCore.obj b).val.curve.C,
        γ • (toPatchCore.realise b x).val = (toPatchCore.realise c (e.hom x)).val

/-! ## Projections of `FullPatchCore` -/

/-- The base of a full patch core. -/
abbrev FullPatchCore.B (Pc : FullPatchCore g n) : Type := Pc.toPatchCore.B

/-- The total space of a full patch core. -/
abbrev FullPatchCore.T (Pc : FullPatchCore g n) : Type := Pc.toPatchCore.T

/-- The group of a full patch core. -/
abbrev FullPatchCore.G (Pc : FullPatchCore g n) : Type := Pc.toPatchCore.G

/-- The centre of a full patch core. -/
abbrev FullPatchCore.centre (Pc : FullPatchCore g n) : Pc.B := Pc.toPatchCore.centre

/-- The curve above a point of the base of a full patch core. -/
abbrev FullPatchCore.obj (Pc : FullPatchCore g n) : Pc.B → StableMarked g n :=
  Pc.toPatchCore.obj

/-- The realisation of the abstract fibres of a full patch core. -/
abbrev FullPatchCore.realise (Pc : FullPatchCore g n) (b : Pc.B) := Pc.toPatchCore.realise b

/-- The underlying nodal curve family of a full patch core. -/
abbrev FullPatchCore.F (Pc : FullPatchCore g n) := Pc.toPatchCore.F

/-- The geometry of a full patch core. -/
abbrev FullPatchCore.geom (Pc : FullPatchCore g n) := Pc.toPatchCore.geom

/-! ## Restriction to an invariant open subset -/

/-- On the restricted base `↥V` the group acts through the given action on the ambient base. -/
private def restrictBaseAction (Pc : PatchCore g n) (V : Set Pc.B) (hV : IsOpen V)
    (hinv : ∀ γ : Pc.G, ∀ x ∈ V, γ • x ∈ V) :
    MulAction Pc.G ↥(restrictBase Pc.toCurveFamilyData V hV) where
  smul γ x := ⟨γ • (x : Pc.B), hinv γ x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul Pc.G (x : Pc.B))
  mul_smul γ δ x := Subtype.ext (mul_smul γ δ (x : Pc.B))

/-- On `proj ⁻¹' V` the group acts through the given action on the ambient total space. -/
private def restrictTotalAction (Pc : PatchCore g n) (V : Set Pc.B) (hV : IsOpen V)
    (hinv : ∀ γ : Pc.G, ∀ x ∈ V, γ • x ∈ V) :
    MulAction Pc.G ↥(restrictTotal Pc.toCurveFamilyData V hV) where
  smul γ z :=
    ⟨γ • (z : Pc.T), by
      show Pc.F.proj (γ • (z : Pc.T)) ∈ V
      rw [Pc.equivariant γ (z : Pc.T)]
      exact hinv γ _ z.2⟩
  one_smul z := Subtype.ext (one_smul Pc.G (z : Pc.T))
  mul_smul γ δ z := Subtype.ext (mul_smul γ δ (z : Pc.T))

/-- The restriction of a patch core to a `G`-invariant open subset of its base. -/
def PatchCore.restrict (Pc : PatchCore g n) (V : Set Pc.B) (hV : IsOpen V)
    (hVc : Pc.centre ∈ V) (hinv : ∀ γ : Pc.G, ∀ x ∈ V, γ • x ∈ V) : PatchCore g n :=
  let Vo : Opens Pc.B := restrictBase Pc.toCurveFamilyData V hV
  let Wo : Opens Pc.T := restrictTotal Pc.toCurveFamilyData V hV
  let R : CurveFamilyData g n := restrictData Pc.toCurveFamilyData V hV
  let baseAct : MulAction Pc.G ↥Vo := restrictBaseAction Pc V hV hinv
  let totalAct : MulAction Pc.G ↥Wo := restrictTotalAction Pc V hV hinv
  have hsubB : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (Subtype.val : ↥Vo → Pc.B) :=
    contMDiff_subtype_val (U := Vo)
  have hsubT : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω
      (Subtype.val : ↥Wo → Pc.T) :=
    contMDiff_subtype_val (U := Wo)
  letI : MulAction Pc.G ↥Vo := baseAct
  letI : MulAction Pc.G ↥Wo := totalAct
  { toCurveFamilyData := R
    centre := ⟨Pc.centre, hVc⟩
    G := Pc.G
    grp := Pc.grp
    fin := Pc.fin
    baseAction := baseAct
    totalAction := totalAct
    actB := fun γ x =>
      (contMDiffWithinAt_opens_iff Vo (fun b : ↥Vo => γ • b) univ x).2
        (((Pc.actB γ).comp hsubB) x)
    actT := fun γ z =>
      (contMDiffWithinAt_opens_iff Wo (fun ζ : ↥Wo => γ • ζ) univ z).2
        (((Pc.actT γ).comp hsubT) z)
    equivariant := fun γ z => Subtype.ext (Pc.equivariant γ z.1)
    fix_centre := fun γ => Subtype.ext (Pc.fix_centre γ)
    lift := fun γ b => Pc.lift γ b.1
    transport := fun γ b x =>
      Subtype.ext (Pc.transport γ b.1 (x : (Pc.obj b.1).val.curve.C))
    faithful := fun γ h =>
      Pc.faithful γ (fun x => congrArg Subtype.val (h x)) }

/-- **Restriction of a patch core to an invariant open subset on which the action is full.** -/
theorem fullPatchCore_of_full_on_open (g n : ℕ) (Pc : PatchCore g n) (V : Set Pc.B)
    (hV : IsOpen V) (hVc : Pc.centre ∈ V)
    (hinv : ∀ γ : Pc.G, ∀ x ∈ V, γ • x ∈ V)
    (hfull : ∀ b' ∈ V, ∀ c ∈ V,
      ∀ e : MarkedCurve.Iso (Pc.obj b').val (Pc.obj c).val,
        ∃! γ : Pc.G, γ • b' = c ∧
          ∀ x : (Pc.obj b').val.curve.C,
            γ • (Pc.realise b' x).val = (Pc.realise c (e.hom x)).val) :
    ∃ (Pc' : FullPatchCore g n),
      Pc'.toPatchCore.toCurveFamilyData =
        ImplicitAtlas.Full.DM.Impl.Deformation.restrictData Pc.toCurveFamilyData V hV ∧
      Pc'.G = Pc.G ∧
      ∃ y : Pc'.B, Nonempty (MarkedCurve.Iso (Pc'.obj y).val (Pc.obj Pc.centre).val) := by
  refine ⟨⟨Pc.restrict V hV hVc hinv, ?_⟩, rfl, rfl, ?_⟩
  · intro b c e
    obtain ⟨γ, ⟨hbc, hfib⟩, huniq⟩ := hfull b.1 b.2 c.1 c.2 e
    refine ⟨γ, ⟨Subtype.ext hbc, fun x => Subtype.ext (hfib x)⟩, ?_⟩
    intro δ hδ
    exact huniq δ ⟨congrArg Subtype.val hδ.1, fun x => congrArg Subtype.val (hδ.2 x)⟩
  · exact ⟨⟨Pc.centre, hVc⟩, ⟨MarkedCurve.Iso.refl _⟩⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore
