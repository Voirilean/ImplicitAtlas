import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchCoreStatements
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HF.MorseEquivariantSubatlas.Basic

/-!
# Existence of the Prop. 5.3.4 matching data

Pardon, arXiv:1309.2370v6, Proposition 5.3.4 (p. 45) and Definition 5.4.2.  For a general
Hausdorff manifold (neither compactness nor second countability is assumed), given the oriented
pair, the compact zero set and the perturbations condition, we assemble the admissible atlas
choice `l O θ e`, the units `h'`, a virtual input `I'` with `I'.e = e`, a virtual resolution `W`,
a relative virtual class `z_rel`, and an absolute lift `z_loc`.

The key point is that the boundary of a section atlas is empty
(`SectionDataAtlas.toGA.boundary = ∅`, Definition 5.3.1); hence the local Steenrod complex of
the boundary is acyclic, the connecting map of the pair sequence vanishes on every relative
class, and the exact sequence of the pair gives the required absolute lift.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data

set_option maxHeartbeats 600000

/-! ## Acyclicity of the local Steenrod complex on an empty space -/

section EmptySpace

variable {X : Type} [TopologicalSpace X] [IsEmpty X]

theorem isEmpty_nerveFaces (P : Pieces X) (p : ℕ) : IsEmpty (nerveFaces P p) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨x, _⟩ := T.2.2
  exact isEmptyElim x

theorem subsingleton_transportGroup {P : Pieces X} (F : NerveTransport ℚ P) (p : ℕ) :
    Subsingleton (transportGroup ℚ F p) := by
  haveI : IsEmpty (nerveFaces P p) := isEmpty_nerveFaces P p
  refine ⟨fun a b => ?_⟩
  ext S
  exact isEmptyElim S

theorem subsingleton_transportComplex {P : Pieces X} (F : NerveTransport ℚ P) (n : ℤ) :
    Subsingleton ((transportComplex ℚ F).X n) := by
  match n with
  | .ofNat k =>
    cases k with
    | zero =>
      change Subsingleton (transportGroup ℚ F 0)
      exact subsingleton_transportGroup F 0
    | succ k => exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  | .negSucc p =>
    change Subsingleton (transportGroup ℚ F (p + 1))
    exact subsingleton_transportGroup F (p + 1)

theorem subsingleton_localSteenrod (A : AdaptedPartition ℚ X) (n : ℤ) :
    Subsingleton ((localSteenrod ℚ A).X n) := by
  have hobj : ∀ (P : A.Refines) (m : ℤ),
      Subsingleton (((localNerveSystem ℚ A).obj P).X m) := by
    intro P m
    rw [localNerveSystem_obj]
    exact subsingleton_transportComplex (A.transport P) m
  change Subsingleton (InverseComplex.Total (localNerveSystem ℚ A) n)
  change Subsingleton ((q : ℕ) → (σ : Fin (q+1) →o A.Refines) →
    (((localNerveSystem ℚ A).obj (σ 0)).X (n - (q : ℤ))))
  exact inferInstanceAs (Subsingleton ((q : ℕ) → (σ : Fin (q+1) →o A.Refines) →
    (((localNerveSystem ℚ A).obj (σ 0)).X (n - (q : ℤ)))))

theorem subsingleton_homology (C : CochainComplex (ModuleCat.{0} ℚ) ℤ)
    (h : ∀ n, Subsingleton (C.X n)) (q : ℤ) : Subsingleton (C.homology q) := by
  haveI : ∀ n, Subsingleton (C.X n) := h
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q)).mp
    (inferInstance : Epi (C.homologyπ q)) x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q)).mp
    (inferInstance : Epi (C.homologyπ q)) y
  have hab : a = b :=
    ((ModuleCat.mono_iff_injective (C.iCycles q)).mp (inferInstance : Mono (C.iCycles q)))
      (Subsingleton.elim ((C.iCycles q) a) ((C.iCycles q) b))
  rw [hab]

theorem subsingleton_localSteenrod_homology (A : AdaptedPartition ℚ X) (q : ℤ) :
    Subsingleton ((localSteenrod ℚ A).homology q) :=
  subsingleton_homology (localSteenrod ℚ A) (subsingleton_localSteenrod A) q

end EmptySpace

/-! ## The section atlas has empty boundary -/

section SectionBoundary

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)]

/-- The boundary of a section atlas is empty (Definition 5.3.1). -/
theorem boundary_eq_empty (A : SectionDataAtlas s ι) : A.toGA.boundary = ∅ := by
  have hb : A.toGA.Boundaryless := GA.ofTrivial_boundaryless _
  show A.toGA.base ⁻¹' A.toGA.charts.bd ∅ = ∅
  rw [hb ∅, Set.preimage_empty]

end SectionBoundary

/-! ## Existence of the matching choice data -/

theorem proved : SectionMatchDataAll := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor hcompact hpert
  -- The shuffle Leibniz rule and the canonical atlas orientation.
  have hco := ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.proved
    (R := ℚ) (B := B) (n := n) (r := r) (E := E) (ι := ι) (s := s) (A := A)
  obtain ⟨hlo, hcan⟩ := hco
  let l : HA.RelativeShuffleLeibniz ℚ :=
    ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz ℚ
  obtain ⟨O, θ, e, hst, hcf, hci⟩ := hcan l
  -- Units and the virtual input with `I'.e = e`.
  let h' : GA.UnitsAt A.toGA.lab ℚ := ImplicitAtlas.Full.HF.unitsAt_rational A.toGA.lab
  obtain ⟨I', hI⟩ := (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.proved
    (R := ℚ) (X := ↥(VFC.zeros s)) (ι := ι) (d := (n : ℤ) - r) (A := A.toGA) (h := h') (O := O))
    hlo e hci
  -- A virtual resolution and its virtual class.
  obtain ⟨W⟩ := ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.exists_resolution
    (R := ℚ) (X := ↥(VFC.zeros s)) (ι := ι) (d := (n : ℤ) - r) (A := A.toGA) (h := h') (O := O)
    hlo I'
  obtain ⟨z_rel, hz_rel, _⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.exists_unique_class
      (R := ℚ) (X := ↥(VFC.zeros s)) (ι := ι) (d := (n : ℤ) - r) (A := A.toGA) (h := h') (O := O)
      W
  -- The boundary of the section atlas is empty, so the boundary local model is acyclic; the
  -- connecting map of the pair sequence vanishes on `z_rel` and the exact sequence lifts it.
  have hbd : A.toGA.boundary = ∅ := boundary_eq_empty A
  have hY : I'.pair.Y = ∅ := hbd
  haveI : IsEmpty ↥I'.pair.Y := by
    rw [hY]
    infer_instance
  haveI : Subsingleton ((localSteenrod ℚ W.T.sub.B).homology (-(((n : ℤ) - r) - 1))) :=
    subsingleton_localSteenrod_homology W.T.sub.B (-(((n : ℤ) - r) - 1))
  obtain ⟨hzero, hexact⟩ :=
    SA.steenrod_exact_relative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)
  have hconn : SA.steenrodConnecting ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_rel = 0 :=
    Subsingleton.elim _ _
  obtain ⟨z_loc, hz_loc⟩ := (ShortComplex.moduleCat_exact_iff _).mp hexact z_rel hconn
  exact ⟨{
    hor := hor
    hcompact := hcompact
    hpert := hpert
    l := l
    O := O
    θ := θ
    e := e
    hst := hst
    hcf := hcf
    hci := hci
    h' := h'
    I' := I'
    hI := hI
    W := W
    z_rel := z_rel
    hV := hz_rel
    z_loc := z_loc
    hlift := hz_loc }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data
