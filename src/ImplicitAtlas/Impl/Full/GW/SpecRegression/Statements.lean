import ImplicitAtlas.Specs.Full.WT.StableInput
import ImplicitAtlas.Specs.Full.DM.GeometricCurveAtlas

/-!
Regressions for the corrected Gromov--Witten statements.

* The empty manifold has complex frames over `ℝ` as model space, with first Chern pairing zero
  (`Chern.Frames.rank` is only demanded on a nonempty manifold).
* The premise `IsDMCoarseTarget` of the class statements is met by the coarse point itself and by
  constant maps; its second clause is `WT.HolomorphicPatch`.
* A versal chart through every point of every stable coarse space gives a holomorphic
  thickening atlas.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.AN.SingHom
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.SpecRegression

/-! ### Frames on the empty manifold -/

local instance : ChartedSpace ℝ Empty where
  atlas := ∅
  chartAt x := x.elim
  mem_chart_source x := x.elim
  chart_mem_atlas x := x.elim

local instance : IsManifold 𝓘(ℝ, ℝ) ∞ Empty where
  compatible he := he.elim

def emptyM : ClosedSymplectic ℝ Empty where
  compact := inferInstance
  hausdorff := inferInstance
  symp :=
    { manifold := inferInstance
      finite := inferInstance
      omega := fun x => x.elim
      skew := fun x => x.elim
      nondegenerate := fun x => x.elim
      smooth := fun x => x.elim
      closed := fun x => x.elim }

instance : IsEmpty (Simplex 1 Empty) :=
  ⟨fun e => (e (Chern.endpoint 0)).elim⟩

theorem noTriangle (σ : Simplex 2 Empty) : False :=
  (σ ⟨Pi.single 0 1, fun j => by simp [Pi.single_apply]; split <;> norm_num,
    by simp [Pi.single_apply]⟩).elim

def emptyFrames (A : TameJ emptyM) : Chern.Frames A where
  n := 0
  rank h := h.elim fun x => x.elim
  point x := x.elim
  edge e := isEmptyElim e
  edge_cont e := isEmptyElim e
  end_agree e := isEmptyElim e
  triangle σ := (noTriangle σ).elim
  triangle_cont σ := (noTriangle σ).elim
  logDet σ := (noTriangle σ).elim
  exp_logDet σ := (noTriangle σ).elim

theorem empty_pairing (A : TameJ emptyM) : IsFirstChernPairing A 0 := by
  refine ⟨⟨emptyFrames A⟩, fun F c hc => ?_⟩
  have h0 : c = 0 := Finsupp.ext fun σ => (noTriangle σ).elim
  simp [h0, Chern.onChain]

/-! ### The premise on `pt` -/

/-- The second clause of `IsDMCoarseTarget` is `WT.HolomorphicPatch`. -/
theorem isDMCoarseTarget_iff {g n : ℕ} {Dm : Type} [TopologicalSpace Dm]
    (pt : DM.StableMarked g n → Dm) :
    IsDMCoarseTarget pt ↔
      (∀ A B : DM.StableMarked g n, Nonempty (MarkedCurve.Iso A.val B.val) → pt A = pt B) ∧
      ∀ P : DM.CurvePatch g n, WT.HolomorphicPatch P → Continuous (fun b => pt (P.obj b)) :=
  Iff.rfl

theorem isDMCoarseTarget_dmPoint (g n : ℕ) :
    IsDMCoarseTarget (g := g) (n := n) (Dm := WT.DMspace g n) WT.dmPoint := by
  constructor
  · intro A B h
    exact congrArg (equivShrink (DM.StableClasses g n))
      ((DM.DMcoarsePoint_eq _ A B).mpr (markedIso_iff_nonemptyIso.mpr h))
  · intro P hP
    letI := WT.dmTopology g n
    have h1 : Continuous P.base :=
      continuous_iSup_rng (i := ⟨P, hP⟩) continuous_coinduced_rng
    have h2 : @Continuous _ (WT.DMspace g n) (WT.dmTopology g n) _
        (equivShrink (DM.StableClasses g n)) := continuous_coinduced_rng
    exact h2.comp h1

theorem isDMCoarseTarget_const (g n : ℕ) :
    IsDMCoarseTarget (g := g) (n := n) (Dm := PUnit) (fun _ => PUnit.unit) :=
  ⟨fun _ _ _ => rfl, fun _ _ => continuous_const⟩

/-! ### Holomorphic atlases -/

/-- A versal chart through every point of every stable coarse space suffices. -/
theorem exists_holomorphic_atlas
    (H : ∀ g k, stableRange g k → ∀ x : StableClasses g k,
      ∃ P : CurvePatch g k, VersalPatch P ∧ x ∈ Set.range P.base) :
    ∃ A : ThickeningAtlas, A.Holomorphic := by
  choose P hv hc using H
  exact ⟨⟨P, hc, fun g k h x y => (hv g k h x).2 _ (hv g k h y).1⟩,
    fun g k h x => (hv g k h x).1⟩

end ImplicitAtlas.Impl.Full.GW.SpecRegression
end
