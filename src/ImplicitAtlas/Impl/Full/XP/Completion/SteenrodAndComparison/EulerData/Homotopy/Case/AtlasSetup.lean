import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic
import ImplicitAtlas.Impl.Full.GA.Restriction.Subatlas
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Chains

/-!
# Finite cylinder atlas `Ã` and clopen splitting of `∂Ã` into its two ends

* `CylIdx` / `cylPhi`: given finite covering subatlases `S₀` of `A`, `S₁` of `A'`, and `S_cyl`
  of all thickening data on the cylinder `B × [0,1]`, forms the finite index type
  `κ := S₀ ⊕ S₁ ⊕ S_cyl` and family `φ : κ → ThickeningDatum` on `B × [0,1]`.
* `cylPhi_valid` and `cylPhi_bdValid`: `Ã := boundaryAtlas S φ hv` and `∂Ã := GA.boundaryAtlas Ã hb`
  are valid atlases of dimensions `(n + 1) - r` and `((n + 1) - r) - 1 = n - r`.
* `endPre`, `endPre_valid`, `endPiece`: for either end `t₀ ∈ {0, 1}` where `S(·, t₀) = s₀`,
  the clopen `t = t₀` piece of `∂Ã` over `↥(VFC.zeros s₀)`.
* `splitsEnds`: `pieceBot` (`t = 0`) and `pieceTop` (`t = 1`) form a `Union.Splits` of `(∂Ã).toPre`.
-/

open CategoryTheory TopologicalSpace Topology Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

/-! ### Abstract clopen piece of a boundaryless atlas -/

section ClopenPiece

variable {X Y ι' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [DecidableEq ι'] {d : ℤ}

/-- Charts of a clopen subset `P` of a boundaryless atlas `A`. -/
def clopenCharts (A : GA.Atlas X ι' d) (P : ∀ I : Finset ι', Set (A.charts.space I))
    (hP_act : ∀ I g z, z ∈ P I → A.charts.act I g z ∈ P I) :
    GA.Charts.{0, 0, 0} A.lab where
  space I := {z : A.charts.space I // z ∈ P I}
  topology I := @instTopologicalSpaceSubtype (A.charts.space I) (fun z => z ∈ P I) (A.charts.topology I)
  hausdorff I := by
    letI := A.charts.topology I
    letI := A.charts.hausdorff I
    exact inferInstance
  act I g z := ⟨A.charts.act I g z.val, hP_act I g z.val z.property⟩
  act_continuous I g := by
    letI := A.charts.topology I
    exact ((A.charts.act_continuous I g).comp continuous_subtype_val).subtype_mk _
  act_one I z := Subtype.ext (A.charts.act_one I z.val)
  act_mul I g h z := Subtype.ext (A.charts.act_mul I g h z.val)
  coord I a z := A.charts.coord I a z.val
  continuous_coord I a := by
    letI := A.charts.topology I
    exact (A.charts.continuous_coord I a).comp continuous_subtype_val
  coord_act I a g z := A.charts.coord_act I a g z.val
  foot I J := Subtype.val ⁻¹' A.charts.foot I J
  foot_open I J h := by
    letI := A.charts.topology I
    exact (A.charts.foot_open I J h).preimage continuous_subtype_val
  foot_act I J h g x hx := A.charts.foot_act I J h g x.val hx
  reg I := Subtype.val ⁻¹' A.charts.reg I
  reg_act I g x hx := A.charts.reg_act I g x.val hx
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ hx := hx

/-- Footprint maps of a clopen subset `P` of a boundaryless atlas `A`. -/
def clopenTransitions (A : GA.Atlas X ι' d) (P : ∀ I : Finset ι', Set (A.charts.space I))
    (hP_act : ∀ I g z, z ∈ P I → A.charts.act I g z ∈ P I)
    (hP_psi : ∀ {I J : Finset ι'} (h : I ⊆ J) (y : ↥(GA.extraZero A.charts I J)),
      (A.transitions.psi I J h y).val ∈ P I ↔ y.val ∈ P J) :
    GA.Footprints (clopenCharts A P hP_act) where
  psi I J h y :=
    ⟨⟨(A.transitions.psi I J h ⟨y.val.val, y.property⟩).val,
      (hP_psi h ⟨y.val.val, y.property⟩).2 y.val.property⟩,
      (A.transitions.psi I J h ⟨y.val.val, y.property⟩).property⟩
  cont I J h := by
    letI := A.charts.topology I
    letI := A.charts.topology J
    have hemb : Continuous (fun y : ↥(GA.extraZero (clopenCharts A P hP_act) I J) =>
        (⟨y.val.val, y.property⟩ : ↥(GA.extraZero A.charts I J))) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have hc : Continuous (fun y : ↥(GA.extraZero (clopenCharts A P hP_act) I J) =>
        (A.transitions.psi I J h ⟨y.val.val, y.property⟩).val) :=
      continuous_subtype_val.comp ((A.transitions.cont I J h).comp hemb)
    exact Continuous.subtype_mk (Continuous.subtype_mk hc _) _
  opn I J h := by
    letI := A.charts.topology I
    letI := A.charts.topology J
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hO : IsOpen (A.transitions.psi I J h ''
        {y' : ↥(GA.extraZero A.charts I J) | y'.val ∈ W}) :=
      A.transitions.opn I J h _ (hW.preimage continuous_subtype_val)
    let f : ↥((clopenCharts A P hP_act).foot I J) → ↥(A.charts.foot I J) :=
      fun x => ⟨x.val.val, x.property⟩
    have hkey : (fun y : ↥(GA.extraZero (clopenCharts A P hP_act) I J) =>
        (⟨⟨(A.transitions.psi I J h ⟨y.val.val, y.property⟩).val,
            (hP_psi h ⟨y.val.val, y.property⟩).2 y.val.property⟩,
          (A.transitions.psi I J h ⟨y.val.val, y.property⟩).property⟩ :
          ↥((clopenCharts A P hP_act).foot I J))) ''
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' W)) =
        f ⁻¹' (A.transitions.psi I J h ''
          {y' : ↥(GA.extraZero A.charts I J) | y'.val ∈ W}) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y.val.val, y.property⟩, hy, rfl⟩
      · rintro ⟨y', hy', hxy⟩
        have hbase : y'.val ∈ P J :=
          (hP_psi h y').1 ((congrArg (fun p : ↥(A.charts.foot I J) => p.val) hxy).symm ▸ x.val.property)
        refine ⟨⟨⟨y'.val, hbase⟩, y'.property⟩, hy', ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun p : ↥(A.charts.foot I J) => p.val) hxy
    rw [hkey]
    exact hO.preimage (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
  surj I J h x := by
    obtain ⟨y', hy'⟩ := A.transitions.surj I J h ⟨x.val.val, x.property⟩
    have hbase : y'.val ∈ P J :=
      (hP_psi h y').1 ((congrArg (fun p : ↥(A.charts.foot I J) => p.val) hy').symm ▸ x.val.property)
    refine ⟨⟨⟨y'.val, hbase⟩, y'.property⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun p : ↥(A.charts.foot I J) => p.val) hy'
  orbit I J h y z := by
    constructor
    · intro hyz
      have h1 := (A.transitions.orbit I J h ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩).1
        (Subtype.ext (congrArg (fun p => p.val.val) hyz))
      obtain ⟨g, hg, hact⟩ := h1
      exact ⟨g, hg, Subtype.ext hact⟩
    · rintro ⟨g, hg, hact⟩
      have h1 := (A.transitions.orbit I J h ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩).2
        ⟨g, hg, congrArg Subtype.val hact⟩
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun p : ↥(A.charts.foot I J) => p.val) h1
  equivariant I J h g y := by
    apply Subtype.ext
    exact A.transitions.equivariant I J h g ⟨y.val.val, y.property⟩

theorem clopenFoot_iff (A : GA.Atlas X ι' d) (P : ∀ I : Finset ι', Set (A.charts.space I))
    (hP_act : ∀ I g z, z ∈ P I → A.charts.act I g z ∈ P I)
    (hP_psi : ∀ {I J : Finset ι'} (h : I ⊆ J) (y : ↥(GA.extraZero A.charts I J)),
      (A.transitions.psi I J h y).val ∈ P I ↔ y.val ∈ P J)
    (I J : Finset ι') (y : (clopenCharts A P hP_act).space J) (x : (clopenCharts A P hP_act).space I) :
    GA.Foot (clopenTransitions A P hP_act hP_psi) I J y x ↔
      GA.Foot A.transitions I J y.val x.val := by
  constructor
  · rintro ⟨h, z, hx⟩; exact ⟨h, z, congrArg Subtype.val hx⟩
  · rintro ⟨h, z, hx⟩; exact ⟨h, z, by apply Subtype.ext; exact hx⟩

/-- Homeomorphism onto the range of an open embedding. -/
private def openEmbToRange {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (f : U → V) (hf : IsOpenEmbedding f) : U ≃ₜ Set.range f where
  toEquiv := Equiv.ofInjective f hf.injective
  continuous_toFun := hf.continuous.subtype_mk _
  continuous_invFun := hf.isInducing.continuous_iff.2 (by
    show Continuous (f ∘ (Equiv.ofInjective f hf.injective).symm)
    have hcomp : f ∘ (Equiv.ofInjective f hf.injective).symm = Subtype.val := by
      ext ⟨_, u, rfl⟩
      exact congrArg f (Equiv.ofInjective_symm_apply hf.injective u)
    rw [hcomp]
    exact continuous_subtype_val)

/-- Base homeomorphism `Y ≃ₜ (clopenCharts A P).space ∅` induced by an open embedding `j : Y → X`. -/
def clopenBase (A : GA.Atlas X ι' d) (P : ∀ I : Finset ι', Set (A.charts.space I))
    (hP_act : ∀ I g z, z ∈ P I → A.charts.act I g z ∈ P I)
    (j : C(Y, X)) (hj : IsOpenEmbedding j)
    (hP_base : ∀ x : X, x ∈ Set.range j ↔ A.base x ∈ P ∅) :
    Y ≃ₜ (clopenCharts A P hP_act).space ∅ :=
  letI := A.charts.topology ∅
  (openEmbToRange j hj).trans (A.base.subtype hP_base)

/-- Abstract clopen `PreAtlas` of `A`. -/
def clopenPre (A : GA.Atlas X ι' d) (P : ∀ I : Finset ι', Set (A.charts.space I))
    (hP_act : ∀ I g z, z ∈ P I → A.charts.act I g z ∈ P I)
    (hP_psi : ∀ {I J : Finset ι'} (h : I ⊆ J) (y : ↥(GA.extraZero A.charts I J)),
      (A.transitions.psi I J h y).val ∈ P I ↔ y.val ∈ P J)
    (j : C(Y, X)) (hj : IsOpenEmbedding j)
    (hP_base : ∀ x : X, x ∈ Set.range j ↔ A.base x ∈ P ∅) :
    GA.PreAtlas Y A.lab where
  charts := clopenCharts A P hP_act
  transitions := clopenTransitions A P hP_act hP_psi
  base := clopenBase A P hP_act j hj hP_base

theorem clopenPre_valid (A : GA.Atlas X ι' d) (P : ∀ I : Finset ι', Set (A.charts.space I))
    (hbdA : ∀ I, A.charts.bd I = ∅)
    (hP_open : ∀ I, IsOpen (P I))
    (hP_act : ∀ I g z, z ∈ P I → A.charts.act I g z ∈ P I)
    (hP_psi : ∀ {I J : Finset ι'} (h : I ⊆ J) (y : ↥(GA.extraZero A.charts I J)),
      (A.transitions.psi I J h y).val ∈ P I ↔ y.val ∈ P J)
    (j : C(Y, X)) (hj : IsOpenEmbedding j)
    (hP_base : ∀ x : X, x ∈ Set.range j ↔ A.base x ∈ P ∅) :
    (clopenPre A P hP_act hP_psi j hj hP_base).Valid d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Compatible
    obtain ⟨c1, c2, c3, c4, c5, c6, _⟩ := A.compatible
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => Iff.rfl⟩
    · intro I x y
      dsimp only [clopenPre]
      rw [clopenFoot_iff, c1 I x.val y.val]
      exact ⟨Subtype.ext, congrArg Subtype.val⟩
    · intro I J K hIJ hJK z x
      dsimp only [clopenPre]
      rw [clopenFoot_iff, c2 I J K hIJ hJK z.val x.val]
      constructor
      · rintro ⟨y, hy1, hy2⟩
        have ⟨hJK', hz', hpsi⟩ := hy1
        have hyP : y ∈ P J := by
          rw [← hpsi]
          exact (hP_psi hJK' ⟨z.val, hz'⟩).2 z.property
        exact ⟨⟨y, hyP⟩, (clopenFoot_iff A P hP_act hP_psi J K z ⟨y, hyP⟩).2 hy1,
          (clopenFoot_iff A P hP_act hP_psi I J ⟨y, hyP⟩ x).2 hy2⟩
      · rintro ⟨y, hy1, hy2⟩
        exact ⟨y.val, (clopenFoot_iff A P hP_act hP_psi J K z y).1 hy1,
          (clopenFoot_iff A P hP_act hP_psi I J y x).1 hy2⟩
    · intro I J h y x hf a
      exact c3 I J h y.val x.val ((clopenFoot_iff A P hP_act hP_psi I J y x).1 hf) a
    · intro I
      ext x
      simp only [Set.mem_univ, iff_true]
      show x.val ∈ A.charts.foot I I
      rw [c4 I]; trivial
    · intro I J K hIJ hIK
      ext x
      exact Set.ext_iff.1 (c5 I J K hIJ hIK) x.val
    · intro I J K hJK y x hf
      exact c6 I J K hJK y.val x.val ((clopenFoot_iff A P hP_act hP_psi I J y x).1 hf)
  · -- reg_open
    intro I
    letI := A.charts.topology I
    exact (A.reg_open I).preimage continuous_subtype_val
  · -- lifts
    intro I J h y x hf hx
    letI := A.charts.topology J
    obtain ⟨hyreg, hproj, hfree⟩ := A.lifts I J h y.val x.val ((clopenFoot_iff A P hP_act hP_psi I J y x).1 hf) hx
    refine ⟨hyreg, ?_, fun g hg1 hg2 => hfree g hg1 (congrArg Subtype.val hg2)⟩
    rcases hproj with ⟨m, hm, e, hye, hze⟩ | ⟨_, _, _, _, hbd, _⟩
    · left
      refine ⟨m, hm, ?_⟩
      haveI : Nonempty {z : A.charts.space J // z ∈ P J} := ⟨y⟩
      have hoEmb : IsOpenEmbedding (Subtype.val : {z : A.charts.space J // z ∈ P J} → A.charts.space J) :=
        (hP_open J).isOpenEmbedding_subtypeVal
      let emb := hoEmb.toPartialHomeomorph _
      have hy_emb : emb y = y.val := congrFun (hoEmb.toPartialHomeomorph_apply) y
      refine ⟨emb.trans e, ⟨Set.mem_univ y, by show emb y ∈ e.source; rw [hy_emb]; exact hye⟩, fun z hz => ?_⟩
      have hz_emb : emb z = z.val := congrFun (hoEmb.toPartialHomeomorph_apply) z
      have hz2 : z.val ∈ e.source := hz_emb ▸ hz.2
      have hcoord := (hze z.val hz2).1
      change (e (emb z)).2 = _ ∧ _
      rw [hz_emb]
      exact ⟨hcoord, Set.not_mem_empty _⟩
    · exact absurd hbd (by rw [hbdA J]; exact Set.not_mem_empty _)
  · -- covering
    intro y
    obtain ⟨I, z, hzreg, hfoot⟩ := A.covering (j y)
    have ⟨h0I, hz', hpsi⟩ := hfoot
    have hzP : z ∈ P I := by
      have h0 : A.base (j y) ∈ P ∅ := (hP_base (j y)).1 ⟨y, rfl⟩
      rw [← hpsi] at h0
      exact (hP_psi h0I ⟨z, hz'⟩).1 h0
    exact ⟨I, ⟨z, hzP⟩, hzreg, (clopenFoot_iff A P hP_act hP_psi ∅ I ⟨z, hzP⟩ _).2 hfoot⟩

/-- Abstract clopen `Union.Piece` of `A.toPre`. -/
def clopenPiece [CompactSpace Y] (A : GA.Atlas X ι' d) (P : ∀ I : Finset ι', Set (A.charts.space I))
    (hbdA : ∀ I, A.charts.bd I = ∅)
    (hP_open : ∀ I, IsOpen (P I))
    (hP_act : ∀ I g z, z ∈ P I → A.charts.act I g z ∈ P I)
    (hP_psi : ∀ {I J : Finset ι'} (h : I ⊆ J) (y : ↥(GA.extraZero A.charts I J)),
      (A.transitions.psi I J h y).val ∈ P I ↔ y.val ∈ P J)
    (j : C(Y, X)) (hj : IsOpenEmbedding j)
    (hP_base : ∀ x : X, x ∈ Set.range j ↔ A.base x ∈ P ∅) :
    Union.Piece (clopenPre A P hP_act hP_psi j hj hP_base) A.toPre where
  E :=
    { f := fun _ => Subtype.val
      emb := fun I => by
        letI := A.charts.topology I
        exact (hP_open I).isOpenEmbedding_subtypeVal.toIsEmbedding
      opn := fun I => by
        letI := A.charts.topology I
        rw [Subtype.range_coe_subtype]
        exact hP_open I
      reg := fun _ _ => Iff.rfl
      coord := fun _ _ _ => rfl
      act := fun _ _ _ => rfl
      foot := fun I J z y' => by
        constructor
        · intro hf
          have ⟨hIJ', hz', hpsi⟩ := hf
          have hyP : y' ∈ P I := by
            rw [← hpsi]
            exact (hP_psi hIJ' ⟨z.val, hz'⟩).2 z.property
          exact ⟨⟨y', hyP⟩, rfl, (clopenFoot_iff A P hP_act hP_psi I J z ⟨y', hyP⟩).2 hf⟩
        · rintro ⟨y, rfl, hf⟩
          exact (clopenFoot_iff A P hP_act hP_psi I J z y).1 hf }
  j := j
  hj := hj
  base _ := rfl
  bd J _ := by show _ ∈ A.charts.bd J ↔ _ ∈ (∅ : Set _); rw [hbdA J]; simp

end ClopenPiece

section Setup

variable {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

local instance (priority := high) : T2Space ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨fun x y hxy => by
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (Subtype.coe_ne_coe.mpr hxy)
    exact ⟨Subtype.val ⁻¹' u, Subtype.val ⁻¹' v, hu.preimage continuous_subtype_val,
      hv.preimage continuous_subtype_val, hxu, hyv, huv.preimage Subtype.val⟩⟩

local instance (priority := high) : T2Space (B × Set.Icc (0 : ℝ) 1) := Prod.t2Space

/-- Dimension identity `dim (ℝ^n × ℝ^1) - r - 1 = n - r`. -/
theorem cylDim_sub_one (n r : ℕ) :
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1 = (n : ℤ) - r := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  omega

/-- The finite index type `S₀ ⊕ S₁ ⊕ S_cyl` for the cylinder atlas. -/
abbrev CylIdx {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    (S₀ : Finset ι) (S₁ : Finset ι')
    (S_cyl : Finset (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))) : Type :=
  ↥(↑S₀ : Set ι) ⊕ ↥(↑S₁ : Set ι') ⊕
    ↥(↑S_cyl : Set (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))))

/-- The thickening family on `B × [0,1]` combining `A|_{S₀}`, `A'|_{S₁}`, and `S_cyl`. -/
def cylPhi {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    {s : VFC.Sec n r E} (A : SectionDataAtlas s ι) (S₀ : Finset ι)
    {s' : VFC.Sec n r E} (A' : SectionDataAtlas s' ι') (S₁ : Finset ι')
    (S_cyl : Finset (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))) :
    CylIdx (E := E) (n := n) (r := r) S₀ S₁ S_cyl →
      ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
  | Sum.inl a => cylinderDatum 𝓘(ℝ, VFC.Rn n) (A.datum a.val)
  | Sum.inr (Sum.inl b) => cylinderDatum 𝓘(ℝ, VFC.Rn n) (A'.datum b.val)
  | Sum.inr (Sum.inr c) => c.val

/-- Existence of a finite covering set `S_cyl` of cylinder thickening data for `S`. -/
theorem exists_finite_cylData
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)] :
    ∃ S_cyl : Finset (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      ∀ x ∈ famZeros S, ∃ (I : Finset (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))), I ⊆ S_cyl ∧
        ∃ (h : (x, (0 : Obs (famDim id) I)) ∈ famSpace S id I),
          (⟨(x, 0), h⟩ : ↥(famSpace S id I)) ∈ famRegular S id I := by
  have hat := Atlas.proved B n r E S
  have hbm : IsBoundaryModel (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    isBoundaryModel_cylinder 𝓘(ℝ, VFC.Rn n) (by simp)
  have hv_all : (famPre S (id : ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) → _)).Valid
      ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) :=
    (hat.1 _ id).1 hbm hat.2.1
  let A_all := boundaryAtlas S id hv_all
  obtain ⟨S_cyl, hcov⟩ := GA.finiteSubatlasExists A_all
  refine ⟨S_cyl, fun x hx => ?_⟩
  obtain ⟨I, hIS, y, hyreg, hfoot⟩ := hcov ⟨x, hx⟩
  have hIS' : I ⊆ S_cyl := Finset.coe_subset.mp hIS
  letI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  letI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  obtain ⟨_, _, hyx⟩ := (Atlas.foot_iff S id ∅ I y (A_all.base ⟨x, hx⟩)).1 hfoot
  have hy1 : (show ↥(famSpace S id I) from y).val.1 = x := (congrArg Prod.fst hyx).symm
  have hy2 : (show ↥(famSpace S id I) from y).val.2 = 0 := by
    funext a
    exact (Atlas.foot_iff S id ∅ I y (A_all.base ⟨x, hx⟩)).1 hfoot |>.2.1 a (Finset.not_mem_empty _)
  have hmem : (x, (0 : Obs (famDim id) I)) ∈ famSpace S id I := by
    have hp := (show ↥(famSpace S id I) from y).property
    have hval : (show ↥(famSpace S id I) from y).val = (x, 0) := Prod.ext hy1 hy2
    rw [hval] at hp
    exact hp
  have hreg : (⟨(x, 0), hmem⟩ : ↥(famSpace S id I)) ∈ famRegular S id I := by
    have hval : (⟨(x, 0), hmem⟩ : ↥(famSpace S id I)) = y :=
      Subtype.ext (Prod.ext hy1.symm hy2.symm)
    rw [hval]
    exact hyreg
  exact ⟨I, hIS', hmem, hreg⟩

/-- `cylPhi` covers `famZeros S` regularly. -/
theorem cylPhi_regularCover {ι ι' : Type} [DecidableEq ι] [DecidableEq ι']
    {s : VFC.Sec n r E} (A : SectionDataAtlas s ι) (S₀ : Finset ι)
    {s' : VFC.Sec n r E} (A' : SectionDataAtlas s' ι') (S₁ : Finset ι')
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (S_cyl : Finset (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))))
    (hScyl : ∀ x ∈ famZeros S, ∃ (I : Finset (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))), I ⊆ S_cyl ∧
      ∃ (h : (x, (0 : Obs (famDim id) I)) ∈ famSpace S id I),
        (⟨(x, 0), h⟩ : ↥(famSpace S id I)) ∈ famRegular S id I) :
    FamRegularCover S (cylPhi A S₀ A' S₁ S_cyl) := by
  have hre := (Atlas.proved B n r E S).2.2.1
  intro x hx
  obtain ⟨I, hIS, hmem, hreg⟩ := hScyl x hx
  let T_cyl : Set (ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))) := ↑S_cyl
  let I' : Finset ↥T_cyl := I.subtype (· ∈ T_cyl)
  let f1 : ↥T_cyl ↪ ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) := Function.Embedding.subtype _
  let f2 : ↥T_cyl ↪ CylIdx (E := E) (n := n) (r := r) S₀ S₁ S_cyl :=
    ⟨fun c => Sum.inr (Sum.inr c), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  have hI'map : I'.map f1 = I := by
    ext d
    simp only [Finset.mem_map, I', Finset.mem_subtype, f1, T_cyl]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hd => ⟨⟨d, hIS hd⟩, hd, rfl⟩⟩
  have hmem1 : (x, (0 : Obs (famDim (fun c : ↥T_cyl => c.val)) I')) ∈
      famSpace S (fun c : ↥T_cyl => c.val) I' := by
    refine ⟨fun a ha => hmem.1 a.val (Finset.mem_subtype.1 ha), ?_⟩
    have h0 := hmem.2
    simp only [famEq] at h0 ⊢
    rw [Finset.sum_eq_zero (fun a _ => by rw [Pi.zero_apply, map_zero]), add_zero]
    rw [Finset.sum_eq_zero (fun a _ => by rw [Pi.zero_apply, map_zero]), add_zero] at h0
    exact h0
  have hreg1 : (⟨(x, 0), hmem1⟩ : ↥(famSpace S (fun c : ↥T_cyl => c.val) I')) ∈
      famRegular S (fun c : ↥T_cyl => c.val) I' := by
    change (⟨(x, 0), hmem1⟩ : ↥(famSpace S (fun a => id (f1 a)) I')) ∈
      famRegular S (fun a => id (f1 a)) I'
    rw [hre _ _ f1 id I' ⟨(x, 0), hmem1⟩]
    have heq : ∀ (K : Finset _) (hK : K = I)
        (z : ↥(famSpace S id K)), z.val = (x, 0) → z ∈ famRegular S id K := by
      rintro K rfl z hz
      have : z = ⟨(x, 0), hmem⟩ := Subtype.ext hz
      rw [this]; exact hreg
    refine heq (I'.map f1) hI'map _ (Prod.ext rfl ?_)
    funext a
    obtain ⟨b, rfl⟩ := (reindexEquiv f1 I').surjective a
    exact reindexSpace_coord f1 I' S id ⟨(x, 0), hmem1⟩ b
  have hmem2 : (x, (0 : Obs (famDim (cylPhi A S₀ A' S₁ S_cyl)) (I'.map f2))) ∈
      famSpace S (cylPhi A S₀ A' S₁ S_cyl) (I'.map f2) := by
    have h := (reindexSpace f2 I' S (cylPhi A S₀ A' S₁ S_cyl) ⟨(x, 0), hmem1⟩).property
    have hzero : reindexObs f2 I' (cylPhi A S₀ A' S₁ S_cyl) 0 = 0 := by
      funext a
      obtain ⟨b, rfl⟩ := (reindexEquiv f2 I').surjective a
      exact reindexObs_apply f2 I' (cylPhi A S₀ A' S₁ S_cyl) 0 b
    show (x, 0) ∈ famSpace S (cylPhi A S₀ A' S₁ S_cyl) (I'.map f2)
    rw [← hzero]
    exact h
  refine ⟨I'.map f2, hmem2, ?_⟩
  have hreg2 := (hre _ _ f2 (cylPhi A S₀ A' S₁ S_cyl) I' ⟨(x, 0), hmem1⟩).mp hreg1
  have heq2 : (⟨(x, 0), hmem2⟩ : ↥(famSpace S (cylPhi A S₀ A' S₁ S_cyl) (I'.map f2))) =
      reindexSpace f2 I' S (cylPhi A S₀ A' S₁ S_cyl) ⟨(x, 0), hmem1⟩ := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext a
    obtain ⟨b, rfl⟩ := (reindexEquiv f2 I').surjective a
    exact (reindexSpace_coord f2 I' S (cylPhi A S₀ A' S₁ S_cyl) ⟨(x, 0), hmem1⟩ b).symm
  rw [heq2]
  exact hreg2

theorem cylPhi_valid {ι : Type} [DecidableEq ι]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (hcov : FamRegularCover S φ) :
    (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) :=
  ((Atlas.proved B n r E S).1 ι φ).1 (isBoundaryModel_cylinder 𝓘(ℝ, VFC.Rn n) (by simp)) hcov

theorem cylPhi_bdValid {ι : Type} [DecidableEq ι]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)) :
    GA.BoundaryRestrictionValid (boundaryAtlas S φ hv) :=
  ((Atlas.proved B n r E S).1 ι φ).2 hv

/-! ## The two clopen end pieces of `∂(boundaryAtlas S φ hv)` -/

section EndPiece

variable {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
  (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))

include r E S in
private theorem mem_baseBoundary_iff (q : B × Set.Icc (0 : ℝ) 1) :
    q ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) ↔
      q.2 = cylBot ∨ q.2 = cylEndOne := by
  have h := (Atlas.proved B n r E S).2.2.2.2.2
  rw [h]
  simp only [Set.mem_setOf_eq, Subtype.ext_iff, cylBot, cylEndOne]

private theorem cylBot_ne_cylEndOne : cylBot ≠ cylEndOne := by
  intro h
  have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at hval

private theorem isOpen_end_in_bd (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
    (I : Finset ι) :
    IsOpen {z : (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.space I |
      (show ↥(famSpace S φ I) from z.val).val.1.2 = t₀} := by
  let projT : (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.space I → ℝ :=
    fun z => (show ↥(famSpace S φ I) from z.val).val.1.2.val
  have hcont : Continuous projT :=
    continuous_subtype_val.comp (continuous_snd.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
  rcases ht₀ with rfl | rfl
  · have heq : {z : (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.space I |
        (show ↥(famSpace S φ I) from z.val).val.1.2 = cylBot} =
        projT ⁻¹' Set.Iio (1 / 2 : ℝ) := by
      ext z
      have hbd := (mem_baseBoundary_iff S (show ↥(famSpace S φ I) from z.val).val.1).1 z.property
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iio, projT]
      rcases hbd with h0 | h1
      · rw [h0]; simp [cylBot]
      · rw [h1]; constructor
        · intro h; exact (cylBot_ne_cylEndOne h.symm).elim
        · intro h; exfalso; norm_num [cylEndOne] at h
    rw [heq]
    exact isOpen_Iio.preimage hcont
  · have heq : {z : (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.space I |
        (show ↥(famSpace S φ I) from z.val).val.1.2 = cylEndOne} =
        projT ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
      ext z
      have hbd := (mem_baseBoundary_iff S (show ↥(famSpace S φ I) from z.val).val.1).1 z.property
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, projT]
      rcases hbd with h0 | h1
      · rw [h0]; constructor
        · intro h; exact (cylBot_ne_cylEndOne h).elim
        · intro h; exfalso; norm_num [cylBot] at h
      · rw [h1]; simp [cylEndOne]; norm_num
    rw [heq]
    exact isOpen_Ioi.preimage hcont

variable (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
  (s₀ : VFC.Sec n r E) (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)

/-- The boundary inclusion `↥(VFC.zeros s₀) → ↥(boundaryAtlas S φ hv).boundary` at end `t₀`. -/
def endIncl : C(↥(VFC.zeros s₀), ↥(boundaryAtlas S φ hv).boundary) where
  toFun x :=
    ⟨⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩,
      (mem_baseBoundary_iff S (x.val, t₀)).2 ht₀⟩
  continuous_toFun :=
    ((continuous_subtype_val.prod_mk continuous_const).subtype_mk _).subtype_mk _

include hb in
theorem endIncl_isOpenEmbedding : IsOpenEmbedding (endIncl S φ hv t₀ ht₀ s₀ hs₀) := by
  let bdA := GA.boundaryAtlas (boundaryAtlas S φ hv) hb
  let f : ↥(VFC.zeros s₀) → ↥(boundaryAtlas S φ hv).boundary := endIncl S φ hv t₀ ht₀ s₀ hs₀
  have hcont : Continuous f := (endIncl S φ hv t₀ ht₀ s₀ hs₀).continuous
  have hinj : Function.Injective f := fun x y h =>
    Subtype.ext (congrArg (fun z : ↥(boundaryAtlas S φ hv).boundary => z.val.val.1) h)
  have hrange : Set.range f = {z : ↥(boundaryAtlas S φ hv).boundary | z.val.val.2 = t₀} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; rfl
    · intro hz
      have hx0 : s₀ z.val.val.1 = 0 := by
        rw [← hs₀ z.val.val.1, ← hz]
        exact z.val.property
      refine ⟨⟨z.val.val.1, hx0⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext rfl hz.symm
  have hopen : IsOpen (Set.range f) := by
    rw [hrange]
    have h0 := isOpen_end_in_bd S φ hv hb t₀ ht₀ ∅
    exact h0.preimage bdA.base.continuous
  let inv : Set.range f → ↥(VFC.zeros s₀) := fun z =>
    ⟨z.val.val.val.1, by
      obtain ⟨x, hx⟩ := z.property
      have h1 : z.val.val.val.1 = x.val := congrArg (fun w => w.val.val.1) hx.symm
      rw [h1]; exact x.property⟩
  have hinv : Continuous inv :=
    (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  let e : ↥(VFC.zeros s₀) ≃ₜ Set.range f :=
    { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
      invFun := inv
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun z => by
        obtain ⟨x, hx⟩ := z.property
        apply Subtype.ext
        have h1 : inv z = x := Subtype.ext (congrArg (fun w => w.val.val.1) hx.symm)
        dsimp only
        rw [h1]
        exact hx
      continuous_toFun := hcont.subtype_mk _
      continuous_invFun := hinv }
  refine ⟨⟨?_, hinj⟩, hopen⟩
  exact hopen.isOpenEmbedding_subtypeVal.isInducing.comp e.isInducing

private theorem bdPsi_val_general {X ι' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι'] {d : ℤ} (A : GA.Atlas X ι' d) (hb' : GA.BoundaryRestrictionValid A)
    (I J : Finset ι') (h : I ⊆ J)
    (y : ↥(GA.extraZero (GA.boundaryAtlas A hb').charts I J)) :
    GA.Foot A.transitions I J y.val.val
      ((GA.boundaryAtlas A hb').transitions.psi I J h y).val.val :=
  ⟨h, y.property, rfl⟩

/-- Projection of the boundary footprint map to the base coordinate `B × [0,1]` is the identity. -/
private theorem bdPsi_fst (I J : Finset ι) (h : I ⊆ J)
    (y : ↥(GA.extraZero (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts I J)) :
    (show ↥(famSpace S φ I) from
        ((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).transitions.psi I J h y).val.val).val.1 =
      (show ↥(famSpace S φ J) from y.val.val).val.1 := by
  letI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  letI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  exact congrArg Prod.fst ((Atlas.foot_iff S φ I J y.val.val
    ((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).transitions.psi I J h y).val.val).1
    (bdPsi_val_general (boundaryAtlas S φ hv) hb I J h y)).2.2

/-- The `t = t₀` predicate on charts of `∂(boundaryAtlas S φ hv)`. -/
abbrev endPred (I : Finset ι) :
    Set ((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.space I) :=
  {z | (show ↥(famSpace S φ I) from z.val).val.1.2 = t₀}

private theorem endPred_act (I : Finset ι)
    (g : GA.Gamma (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).lab I)
    (z : (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.space I)
    (hz : z ∈ endPred S φ hv hb t₀ I) :
    (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.act I g z ∈ endPred S φ hv hb t₀ I := by
  have hg : g = 1 := GA.Trivial.gamma_eq (famChartData S φ) I g
  rw [hg, (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts.act_one I z]
  exact hz

include S φ hv hb t₀ ht₀ hs₀ in
private theorem compactSpace_endZeros : CompactSpace ↥(VFC.zeros s₀) := by
  let f := endIncl S φ hv t₀ ht₀ s₀ hs₀
  have hcl : IsClosed (Set.range f) := by
    have hrange : Set.range f = {z : ↥(boundaryAtlas S φ hv).boundary | z.val.val.2 = t₀} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro hz
        have hx0 : s₀ z.val.val.1 = 0 := by rw [← hs₀ z.val.val.1, ← hz]; exact z.val.property
        refine ⟨⟨z.val.val.1, hx0⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl hz.symm
    rw [hrange]
    exact isClosed_singleton.preimage
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  haveI : CompactSpace ↥(Set.range f) := isCompact_iff_compactSpace.1 hcl.isCompact
  let e := openEmbToRange f (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
  refine ⟨?_⟩
  rw [← e.symm.surjective.range_eq, ← Set.image_univ]
  exact isCompact_univ.image e.symm.continuous

private theorem endPred_psi {I J : Finset ι} (h : I ⊆ J)
    (y : ↥(GA.extraZero (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).charts I J)) :
    ((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).transitions.psi I J h y).val ∈
      endPred S φ hv hb t₀ I ↔ y.val ∈ endPred S φ hv hb t₀ J := by
  show (show ↥(famSpace S φ I) from
      ((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).transitions.psi I J h y).val.val).val.1.2 = t₀ ↔
    (show ↥(famSpace S φ J) from y.val.val).val.1.2 = t₀
  rw [congrArg Prod.snd (bdPsi_fst S φ hv hb I J h y)]

private theorem endPred_base (x : ↥(boundaryAtlas S φ hv).boundary) :
    x ∈ Set.range (endIncl S φ hv t₀ ht₀ s₀ hs₀) ↔
      (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).base x ∈ endPred S φ hv hb t₀ ∅ := by
  have h1 : (show ↥(famSpace S φ ∅) from
      ((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).base x).val).val.1 = x.val.val := rfl
  constructor
  · rintro ⟨y, rfl⟩
    show (show ↥(famSpace S φ ∅) from
      ((GA.boundaryAtlas (boundaryAtlas S φ hv) hb).base (endIncl S φ hv t₀ ht₀ s₀ hs₀ y)).val).val.1.2 = t₀
    exact congrArg Prod.snd h1
  · intro hx
    have hx2 : x.val.val.2 = t₀ := (congrArg Prod.snd h1).symm.trans hx
    have hx0 : s₀ x.val.val.1 = 0 := by
      rw [← hs₀ x.val.val.1, ← hx2]
      exact x.val.property
    refine ⟨⟨x.val.val.1, hx0⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext rfl hx2.symm

/-- The charts of the `t = t₀` clopen piece of `∂(boundaryAtlas S φ hv)`. -/
abbrev endCharts : GA.Charts.{0, 0, 0} (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).lab :=
  clopenCharts (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) (endPred S φ hv hb t₀)
    (endPred_act S φ hv hb t₀)

/-- Footprint maps of the `t = t₀` clopen piece. -/
abbrev endTransitions : GA.Footprints (endCharts S φ hv hb t₀) :=
  clopenTransitions (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) (endPred S φ hv hb t₀)
    (endPred_act S φ hv hb t₀) (fun h y => endPred_psi S φ hv hb t₀ h y)

/-- Base homeomorphism `↥(VFC.zeros s₀) ≃ₜ endCharts.space ∅`. -/
abbrev endBase : ↥(VFC.zeros s₀) ≃ₜ (endCharts S φ hv hb t₀).space ∅ :=
  clopenBase (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) (endPred S φ hv hb t₀)
    (endPred_act S φ hv hb t₀) (endIncl S φ hv t₀ ht₀ s₀ hs₀)
    (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
    (endPred_base S φ hv hb t₀ ht₀ s₀ hs₀)

/-- The `PreAtlas` of the `t = t₀` clopen end of `∂(boundaryAtlas S φ hv)`. -/
def endPre :
    GA.PreAtlas ↥(VFC.zeros s₀) (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).lab :=
  clopenPre (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) (endPred S φ hv hb t₀)
    (endPred_act S φ hv hb t₀) (fun h y => endPred_psi S φ hv hb t₀ h y)
    (endIncl S φ hv t₀ ht₀ s₀ hs₀)
    (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
    (endPred_base S φ hv hb t₀ ht₀ s₀ hs₀)

theorem endFoot_iff (I J : Finset ι) (y : (endCharts S φ hv hb t₀).space J)
    (x : (endCharts S φ hv hb t₀).space I) :
    GA.Foot (endTransitions S φ hv hb t₀) I J y x ↔
      GA.Foot (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).transitions I J y.val x.val :=
  clopenFoot_iff (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) (endPred S φ hv hb t₀)
    (endPred_act S φ hv hb t₀) (fun h y => endPred_psi S φ hv hb t₀ h y) I J y x

theorem endPre_valid :
    (endPre S φ hv hb t₀ ht₀ s₀ hs₀).Valid
      (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1) :=
  clopenPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) (endPred S φ hv hb t₀)
    (fun _ => rfl) (isOpen_end_in_bd S φ hv hb t₀ ht₀)
    (endPred_act S φ hv hb t₀) (fun h y => endPred_psi S φ hv hb t₀ h y)
    (endIncl S φ hv t₀ ht₀ s₀ hs₀)
    (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
    (endPred_base S φ hv hb t₀ ht₀ s₀ hs₀)

/-- `endPre` as a `Union.Piece` of `(GA.boundaryAtlas (boundaryAtlas S φ hv) hb).toPre`. -/
def endPiece :
    letI := compactSpace_endZeros S φ hv hb t₀ ht₀ s₀ hs₀
    Union.Piece (endPre S φ hv hb t₀ ht₀ s₀ hs₀)
      (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).toPre :=
  letI := compactSpace_endZeros S φ hv hb t₀ ht₀ s₀ hs₀
  clopenPiece (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) (endPred S φ hv hb t₀)
    (fun _ => rfl) (isOpen_end_in_bd S φ hv hb t₀ ht₀)
    (endPred_act S φ hv hb t₀) (fun h y => endPred_psi S φ hv hb t₀ h y)
    (endIncl S φ hv t₀ ht₀ s₀ hs₀)
    (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
    (endPred_base S φ hv hb t₀ ht₀ s₀ hs₀)

/-- The bottom (`t = 0`) and top (`t = 1`) pieces split `(GA.boundaryAtlas (boundaryAtlas S φ hv) hb).toPre`. -/
theorem splitsEnds (s s' : VFC.Sec n r E)
    (hs0 : ∀ x : B, S (x, cylBot) = s x) (hs1 : ∀ x : B, S (x, cylEndOne) = s' x) :
    letI := compactSpace_endZeros S φ hv hb cylBot (Or.inl rfl) s hs0
    letI := compactSpace_endZeros S φ hv hb cylEndOne (Or.inr rfl) s' hs1
    Union.Splits
      (endPiece S φ hv hb cylBot (Or.inl rfl) s hs0)
      (endPiece S φ hv hb cylEndOne (Or.inr rfl) s' hs1) := by
  letI := compactSpace_endZeros S φ hv hb cylBot (Or.inl rfl) s hs0
  letI := compactSpace_endZeros S φ hv hb cylEndOne (Or.inr rfl) s' hs1
  exact
  { disj := fun J => by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨a, rfl⟩ ⟨b, hb'⟩
      have h0 : (show ↥(famSpace S φ J) from a.val.val).val.1.2 = cylBot := a.property
      have h1 : (show ↥(famSpace S φ J) from a.val.val).val.1.2 = cylEndOne := by
        have hba : b.val = a.val := hb'
        rw [← hba]; exact b.property
      exact cylBot_ne_cylEndOne (h0.symm.trans h1)
    cover := fun J => by
      ext z
      simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      rcases (mem_baseBoundary_iff S (show ↥(famSpace S φ J) from z.val).val.1).1 z.property with h0 | h1
      · exact Or.inl ⟨⟨z, h0⟩, by dsimp only [endPiece, clopenPiece]⟩
      · exact Or.inr ⟨⟨z, h1⟩, by dsimp only [endPiece, clopenPiece]⟩ }

end EndPiece

end Setup

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
