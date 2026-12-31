import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue

/-!
# Auxiliary-Mark Extension, Rigid Patch Lifting, and Chart Transfer for Floer Trajectories

Adapts `GW.GromovBubbling.NoLoss.Step.{AddMarks, PatchLoc, BubbleCore}` to `FloerMarkedSeq D x`
and `floerActivityOn` / `chartActivityMeasure`:
1. `combine_floerAuxMarks` & `exists_extended_floerMarkedSeq`: adds `s` legal marks to a
   `FloerMarkedSeq` and extracts a convergent marked subsequence with continuous forgetful map `π`
   via `Genus0DM.exists_forget_last_s_genus0`.
2. `coarseProj_eq_of_concentration_pos` & `exists_rigid_patch_lift`: lifts a `FloerMarkedSeq` near
   a concentration point `q₀` into a holomorphic genus-0 `CurvePatch` with automatic trivial
   stabilizers (`Genus0DM.genus0_stable_rigid`).
3. `intoUniversal_injective_of_trivial_stab`, `disc_activity_measure_eq`, and
   `two_branches_activity_eq`: exact identification of `floerActivityOn` on injective holomorphic
   smooth charts (and persistent two-branch node neighbourhoods) with `chartActivityMeasure`.
4. `fibreTransfer`, `eventually_maps_into_source_open`, `transfer_chart_to_source`,
   `concentration_le_of_open_bound`, `eventually_activity_ge_of_open_nhds`, and
   `exists_ballActivity_upper_subseq`: shared patch-transfer glue for `BubbleSingle` and `BubbleNode`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter Metric MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.AddMarks
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.PatchLoc
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure

/-! ### Section 1: Combining auxiliary marks and extracting convergent extended sequences -/

section AddMarksFloer

private lemma eq_rec_markedCurve_g0 {a b : ℕ} (h : a = b)
    (A : MarkedCurve 0 a) (B : MarkedCurve 0 b)
    (hC : A.curve = B.curve)
    (hmark : ∀ i : Fin b, cast (congrArg (fun C : NodalCurve => C.C) hC)
      (A.mark (Fin.cast h.symm i)) = B.mark i) :
    (h ▸ A : MarkedCurve 0 b) = B := by
  subst h
  cases A with
  | mk cA mA lA =>
    cases B with
    | mk cB mB lB =>
      dsimp only at hC hmark
      subst hC
      have hm : mA = mB := funext fun i => hmark i
      subst hm
      rfl

private def castPointed0 {a b : ℕ} (h : a = b) :
    DM.PointedClasses 0 a → DM.PointedClasses 0 b :=
  h ▸ id

private lemma castPointed0_continuous {C : DM.CurveMetrics} {a b : ℕ} (h : a = b) :
    letI := C.points 0 a
    letI := C.points 0 b
    Continuous (castPointed0 h) := by
  subst h
  letI := C.points 0 a
  exact continuous_id

private lemma castPointed0_intoUniversal {a b : ℕ} (h : a = b)
    (A : DM.StableMarked 0 a) (x : A.val.curve.C)
    (hC : (h ▸ A : DM.StableMarked 0 b).val.curve = A.val.curve) :
    castPointed0 h (intoUniversal A x) =
      intoUniversal (h ▸ A) (cast (congrArg (fun C : NodalCurve => C.C) hC.symm) x) := by
  subst h
  rfl

private lemma tendsto_of_cast0 {C : DM.CurveMetrics} {a b : ℕ} (h : a = b)
    (c : ℕ → DM.StableMarked 0 a) (L : DM.StableMarked 0 a)
    (hc : letI := C.curves 0 b
      Tendsto (fun k => DMcoarsePoint (markedRelation 0 b) (h ▸ c k)) atTop
        (𝓝 (DMcoarsePoint (markedRelation 0 b) (h ▸ L)))) :
    letI := C.curves 0 a
    Tendsto (fun k => DMcoarsePoint (markedRelation 0 a) (c k)) atTop
      (𝓝 (DMcoarsePoint (markedRelation 0 a) L)) := by
  subst h
  exact hc

/-- Combine `L : FloerAuxMarks T r` with `s` new legal marks `z` into `FloerAuxMarks T (r + s)`
preserving `L.presentation` definitionally and matching both old and new marks as well as
`DM.addMarks L.markedCurve.val s z hz` under `2 + (r + s) = (2 + r) + s`. -/
def combine_floerAuxMarks {k r s : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r)
    (z : Fin s → L.presentation.marked.curve.C)
    (hz : GW.legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.markedCurve.val.mark z ∘ (finSumFinEquiv (m := 2 + r) (n := s)).symm)) :
    FloerAuxMarks T (r + s) := by
  let h_assoc : 2 + (r + s) = (2 + r) + s := (Nat.add_assoc 2 r s).symm
  let y' : Fin (r + s) → L.presentation.marked.curve.C :=
    Sum.elim L.y z ∘ (finSumFinEquiv (m := r) (n := s)).symm
  have h1 : ∀ j : Fin (2 + (r + s)),
      (Sum.elim L.presentation.marked.mark y' ∘ (finSumFinEquiv (m := 2) (n := r + s)).symm) j =
      (Sum.elim L.markedCurve.val.mark z ∘ (finSumFinEquiv (m := 2 + r) (n := s)).symm)
        (Fin.cast h_assoc j) := by
    intro j
    obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := 2) (n := r + s)).surjective j
    rcases u with p | qr
    · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inl p)) =
          finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl p))) := by
        ext; simp [finSumFinEquiv]
      rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      change L.presentation.marked.mark p = (Sum.elim L.presentation.marked.mark L.y ∘
        (finSumFinEquiv (m := 2) (n := r)).symm) (finSumFinEquiv (Sum.inl p))
      rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    · obtain ⟨v, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective qr
      rcases v with q | t
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        change (Sum.elim L.y z ∘ (finSumFinEquiv (m := r) (n := s)).symm)
          (finSumFinEquiv (Sum.inl q)) = _
        rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl q)))) =
            finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr q))) := by
          ext; simp [finSumFinEquiv]
        rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        change L.y q = (Sum.elim L.presentation.marked.mark L.y ∘
          (finSumFinEquiv (m := 2) (n := r)).symm) (finSumFinEquiv (Sum.inr q))
        rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        change (Sum.elim L.y z ∘ (finSumFinEquiv (m := r) (n := s)).symm)
          (finSumFinEquiv (Sum.inr t)) = _
        rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr t)))) =
            finSumFinEquiv (Sum.inr t) := by
          ext; simp [finSumFinEquiv]; omega
        rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  have hy' : GW.legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.presentation.marked.mark y' ∘ (finSumFinEquiv (m := 2) (n := r + s)).symm) := by
    refine ⟨fun i₁ i₂ h => ?_, fun i => ?_⟩
    · rw [h1 i₁, h1 i₂] at h
      exact Fin.cast_injective h_assoc (hz.1 h)
    · rw [h1 i]
      exact hz.2 (Fin.cast h_assoc i)
  have hmc_eq : (h_assoc ▸ DM.addMarks L.presentation.marked (r + s) y' hy' : MarkedCurve 0 ((2 + r) + s)) =
      DM.addMarks L.markedCurve.val s z hz :=
    eq_rec_markedCurve_g0 h_assoc _ _ rfl fun i => by
      change (Sum.elim L.presentation.marked.mark y' ∘ (finSumFinEquiv (m := 2) (n := r + s)).symm)
        (Fin.cast h_assoc.symm i) = _
      rw [h1 (Fin.cast h_assoc.symm i)]
      congr 1
  have hst' : DM.IsStable (DM.markedRelation 0 (2 + (r + s)))
      (DM.addMarks L.presentation.marked (r + s) y' hy') := by
    have hst := isStable_addMarks L.markedCurve.val L.markedCurve.property z hz
    have hgen : ∀ (m : ℕ) (hm : 2 + (r + s) = m) (A : MarkedCurve 0 (2 + (r + s))),
        DM.IsStable (DM.markedRelation 0 m) (hm ▸ A) →
        DM.IsStable (DM.markedRelation 0 (2 + (r + s))) A := by
      intro m hm A h; subst hm; exact h
    exact hgen ((2 + r) + s) h_assoc _ (hmc_eq ▸ hst)
  exact
    { positive := by have := L.positive; omega
      presentation := L.presentation
      y := y'
      legal := hy'
      stable := hst' }

lemma combine_floerAuxMarks_presentation {k r s : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r)
    (z : Fin s → L.presentation.marked.curve.C)
    (hz : GW.legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.markedCurve.val.mark z ∘ (finSumFinEquiv (m := 2 + r) (n := s)).symm)) :
    (combine_floerAuxMarks L z hz).presentation = L.presentation := rfl

lemma combine_floerAuxMarks_mark_eq {k r s : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r)
    (z : Fin s → L.presentation.marked.curve.C)
    (hz : GW.legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.markedCurve.val.mark z ∘ (finSumFinEquiv (m := 2 + r) (n := s)).symm))
    (j : Fin (2 + (r + s))) :
    (combine_floerAuxMarks L z hz).markedCurve.val.mark j =
      (Sum.elim L.markedCurve.val.mark z ∘ (finSumFinEquiv (m := 2 + r) (n := s)).symm)
        (Fin.cast (Nat.add_assoc 2 r s).symm j) := by
  let h_assoc : 2 + (r + s) = (2 + r) + s := (Nat.add_assoc 2 r s).symm
  change (Sum.elim L.presentation.marked.mark (Sum.elim L.y z ∘ (finSumFinEquiv (m := r) (n := s)).symm) ∘
    (finSumFinEquiv (m := 2) (n := r + s)).symm) j = _
  obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := 2) (n := r + s)).surjective j
  rcases u with p | qr
  · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inl p)) =
        finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl p))) := by
      ext; simp [finSumFinEquiv]
    rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    change L.presentation.marked.mark p = (Sum.elim L.presentation.marked.mark L.y ∘
      (finSumFinEquiv (m := 2) (n := r)).symm) (finSumFinEquiv (Sum.inl p))
    rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  · obtain ⟨v, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective qr
    rcases v with q | t
    · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl q)))) =
          finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr q))) := by
        ext; simp [finSumFinEquiv]
      rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      change L.y q = (Sum.elim L.presentation.marked.mark L.y ∘
        (finSumFinEquiv (m := 2) (n := r)).symm) (finSumFinEquiv (Sum.inr q))
      rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    · rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      have hcast : Fin.cast h_assoc (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr t)))) =
          finSumFinEquiv (Sum.inr t) := by
        ext; simp [finSumFinEquiv]; omega
      rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

lemma combine_floerAuxMarks_markedCurve {k r s : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r)
    (z : Fin s → L.presentation.marked.curve.C)
    (hz : GW.legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.markedCurve.val.mark z ∘ (finSumFinEquiv (m := 2 + r) (n := s)).symm))
    (h_eq : 2 + (r + s) = (2 + r) + s) :
    (h_eq ▸ (combine_floerAuxMarks L z hz).markedCurve : DM.StableMarked 0 ((2 + r) + s)) =
      ⟨DM.addMarks L.markedCurve.val s z hz,
        isStable_addMarks L.markedCurve.val L.markedCurve.property z hz⟩ := by
  apply Subtype.ext
  have hgen : ∀ (m : ℕ) (hm : 2 + (r + s) = m) (A : DM.StableMarked 0 (2 + (r + s))),
      (hm ▸ A : DM.StableMarked 0 m).val = (hm ▸ A.val : MarkedCurve 0 m) := by
    intro m hm A; subst hm; rfl
  rw [hgen ((2 + r) + s) h_eq (combine_floerAuxMarks L z hz).markedCurve]
  exact eq_rec_markedCurve_g0 h_eq _ _ rfl fun i => by
    rw [combine_floerAuxMarks_mark_eq L z hz (Fin.cast h_eq.symm i)]
    congr 1

lemma combine_floerAuxMarks_mark_new {k r s : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r)
    (z : Fin s → L.presentation.marked.curve.C)
    (hz : GW.legalMarks L.presentation.marked.curve.ν
      (Sum.elim L.markedCurve.val.mark z ∘ (finSumFinEquiv (m := 2 + r) (n := s)).symm))
    (j : Fin s) :
    (combine_floerAuxMarks L z hz).markedCurve.val.mark ⟨2 + r + j.val, by omega⟩ = z j := by
  rw [combine_floerAuxMarks_mark_eq L z hz ⟨2 + r + j.val, by omega⟩]
  have hcast : Fin.cast (Nat.add_assoc 2 r s).symm (⟨2 + r + j.val, by omega⟩ : Fin (2 + (r + s))) =
      finSumFinEquiv (Sum.inr j) := by ext; simp [finSumFinEquiv]
  rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}

omit [FiniteDimensional ℝ E] in
/-- Given a `FloerMarkedSeq D x`, a subsequence `φ`, and `s` legal extra marks `z k` on each
`(S.L (φ k)).presentation.marked.curve.C`, extract a further subsequence `θ` along which the
extended marked curves converge in `StableClasses 0 (2 + (S.r + s))`, together with the continuous
forgetful map `π : PointedClasses 0 (2 + (S.r + s)) → PointedClasses 0 (2 + S.r)`. -/
theorem exists_extended_floerMarkedSeq
    {A : DM.CurveCharts} (hData : Genus0DMData D.curves A)
    (S : FloerMarkedSeq D x) (s : ℕ)
    (φ : ℕ → ℕ)
    (z : ∀ k, Fin s → (S.L (φ k)).presentation.marked.curve.C)
    (hz : ∀ k, GW.legalMarks (S.L (φ k)).presentation.marked.curve.ν
      (Sum.elim (S.L (φ k)).markedCurve.val.mark (z k) ∘
        (finSumFinEquiv (m := 2 + S.r) (n := s)).symm)) :
    ∃ (θ : ℕ → ℕ) (_ : StrictMono θ)
      (L' : ∀ k, FloerAuxMarks (S.rep (φ (θ k))).1.2.tree (S.r + s))
      (C_lim' : DM.StableMarked 0 (2 + (S.r + s)))
      (_ : letI := D.curves.curves 0 (2 + (S.r + s))
        Tendsto (fun k => DMcoarsePoint (markedRelation 0 (2 + (S.r + s))) (L' k).markedCurve)
          atTop (𝓝 (DMcoarsePoint (markedRelation 0 (2 + (S.r + s))) C_lim')))
      (π : DM.PointedClasses 0 (2 + (S.r + s)) → DM.PointedClasses 0 (2 + S.r))
      (_ : letI := D.curves.points 0 (2 + (S.r + s)); letI := D.curves.points 0 (2 + S.r);
        Continuous π)
      (hpres : ∀ k, (L' k).presentation = (S.L (φ (θ k))).presentation),
      (∀ k (u : (S.L (φ (θ k))).presentation.marked.curve.C),
        π (intoUniversal (L' k).markedCurve
          (cast (congrArg (fun P : FloerCurvePresentation _ => P.marked.curve.C) (hpres k).symm) u)) =
          intoUniversal (S.L (φ (θ k))).markedCurve u) ∧
      (∀ k (p : (S.rep (φ (θ k))).1.2.tree.Preimage),
        π ((L' k).point p) = (S.L (φ (θ k))).point p) ∧
      (∀ k (j : Fin s),
        (L' k).markedCurve.val.mark ⟨2 + S.r + j.val, by omega⟩ =
          cast (congrArg (fun P : FloerCurvePresentation _ => P.marked.curve.C) (hpres k).symm)
            (z (θ k) j)) := by
  classical
  have hsr' : stableRange 0 (2 + (S.r + s)) := by unfold stableRange; have := S.r_pos; omega
  let L0 : ∀ k, FloerAuxMarks (S.rep (φ k)).1.2.tree (S.r + s) := fun k =>
    combine_floerAuxMarks (S.L (φ k)) (z k) (hz k)
  have hL0_pres : ∀ k, (L0 k).presentation = (S.L (φ k)).presentation := fun k =>
    combine_floerAuxMarks_presentation (S.L (φ k)) (z k) (hz k)
  have hL0_new : ∀ k (j : Fin s),
      (L0 k).markedCurve.val.mark ⟨2 + S.r + j.val, by omega⟩ = z k j := fun k j =>
    combine_floerAuxMarks_mark_new (S.L (φ k)) (z k) (hz k) j
  letI : MetricSpace (DM.StableClasses 0 (2 + (S.r + s))) := D.curves.curves 0 (2 + (S.r + s))
  haveI : CompactSpace (DM.StableClasses 0 (2 + (S.r + s))) := (hData.atlas (S.r + s) hsr').1
  let seq : ℕ → DM.StableClasses 0 (2 + (S.r + s)) := fun k =>
    DMcoarsePoint (markedRelation 0 (2 + (S.r + s))) (L0 k).markedCurve
  obtain ⟨x_lim, -, θ, hθ, hconv_x⟩ := isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (seq k))
  obtain ⟨C_lim', hC_lim'⟩ := Quotient.exists_rep x_lim
  have hconv : letI := D.curves.curves 0 (2 + (S.r + s))
      Tendsto (fun k => DMcoarsePoint (markedRelation 0 (2 + (S.r + s))) (L0 (θ k)).markedCurve)
        atTop (𝓝 (DMcoarsePoint (markedRelation 0 (2 + (S.r + s))) C_lim')) := by
    change Tendsto (fun k => DMcoarsePoint (markedRelation 0 (2 + (S.r + s))) (L0 (θ k)).markedCurve)
      atTop (𝓝 (⟦C_lim'⟧ : DM.StableClasses 0 (2 + (S.r + s))))
    rw [hC_lim']
    exact hconv_x
  obtain ⟨π, hπ_cont, hπ_eq⟩ := exists_forget_last_s_genus0 hData S.r s S.r_pos
  have hπ_u : ∀ k (u : (S.L (φ (θ k))).presentation.marked.curve.C),
      π (intoUniversal (L0 (θ k)).markedCurve u) =
        intoUniversal (S.L (φ (θ k))).markedCurve u := by
    intro k u
    refine hπ_eq (L0 (θ k)).markedCurve (S.L (φ (θ k))).markedCurve rfl ?_ u
    intro i
    rw [combine_floerAuxMarks_mark_eq (S.L (φ (θ k))) (z (θ k)) (hz (θ k)) ⟨i.val, by omega⟩]
    have hcast : Fin.cast (Nat.add_assoc 2 S.r s).symm (⟨i.val, by omega⟩ : Fin (2 + (S.r + s))) =
        finSumFinEquiv (Sum.inl i) := by ext; simp [finSumFinEquiv]
    rw [hcast, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    rfl
  have hπ_p : ∀ k (p : (S.rep (φ (θ k))).1.2.tree.Preimage),
      π ((L0 (θ k)).point p) = (S.L (φ (θ k))).point p := by
    intro k p
    exact hπ_u k ((S.L (φ (θ k))).presentation.curve.symm ((S.rep (φ (θ k))).1.2.tree.curveMk p))
  exact ⟨θ, hθ, fun k => L0 (θ k), C_lim', hconv, π, hπ_cont,
    fun k => hL0_pres (θ k), fun k u => hπ_u k u, hπ_p, fun k j => hL0_new (θ k) j⟩

end AddMarksFloer

/-! ### Section 2: Coarse projection and rigid patch lift -/

section RigidPatch

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}

/-- Any point with positive concentrating Floer activity lies in the fibre over `S.C_lim`. -/
theorem coarseProj_eq_of_concentration_pos
    {A : DM.CurveCharts} (hData : Genus0DMData D.curves A)
    (S : FloerMarkedSeq D x) {q : DM.PointedClasses 0 (2 + S.r)}
    (hq : 0 < concentration S q) :
    UniversalCurve.coarseProjQuot (markedRelation 0 (2 + S.r)) q =
      DMcoarsePoint (markedRelation 0 (2 + S.r)) S.C_lim := by
  classical
  letI := D.curves.points 0 (2 + S.r)
  letI := D.curves.curves 0 (2 + S.r)
  have hsr : stableRange 0 (2 + S.r) := by unfold stableRange; have := S.r_pos; omega
  obtain ⟨-, hT2S, -, -, hcoarse, -, -, -⟩ := hData.atlas S.r hsr
  have hpts : ∀ m : ℕ, ∃ᶠ k in atTop,
      ∃ p : (S.rep k).1.2.tree.Preimage,
        dist ((S.L k).point p) q < 1 / (m + 1 : ℝ) := by
    intro m
    have hm_pos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hli : 0 < liminf (ballActivity S q (1 / (m + 1 : ℝ))) atTop :=
      lt_of_lt_of_le hq (iInf_le_of_le _ (iInf_le_of_le hm_pos le_rfl))
    rw [Filter.frequently_iff]
    intro U hU
    by_contra hno
    push_neg at hno
    have hzero : ∀ᶠ k in atTop, ballActivity S q (1 / (m + 1 : ℝ)) k = 0 := by
      filter_upwards [hU] with k hk
      have hemp : {p : (S.rep k).1.2.tree.Preimage |
          dist ((S.L k).point p) q < 1 / (m + 1 : ℝ)} = ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hno k hk p
      unfold ballActivity
      rw [hemp]
      letI : MeasurableSpace (S.rep k).1.2.tree.Preimage := borel (S.rep k).1.2.tree.Preimage
      rw [← floerActivityMeasure_apply (S.rep k).1.2 MeasurableSet.empty, measure_empty]
    have hli0 : liminf (ballActivity S q (1 / (m + 1 : ℝ))) atTop = 0 := by
      rw [liminf_congr hzero]
      exact tendsto_const_nhds.liminf_eq
    exact hli.ne' hli0
  obtain ⟨k, hk, hp⟩ := extraction_forall_of_frequently hpts
  choose p hpd using hp
  have htend : Tendsto (fun m => (S.L (k m)).point (p m)) atTop (𝓝 q) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hpd m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (hcoarse.tendsto q).comp htend
  have h2 := S.conv.comp hk.tendsto_atTop
  exact tendsto_nhds_unique h1 h2

/-- Lift a genus-0 `FloerMarkedSeq D x` (on a subsequence) into a holomorphic `CurvePatch P` with
`b k → b0`, unique `y0 ∈ P.F.fibre b0` over `q₀`, automatic trivial stabilizers on `b0` and all
`b k` (via `Genus0DM.genus0_stable_rigid`), and curve isomorphisms
`e k : MarkedCurve.Iso (P.obj (b k)).val (S.L (φ k)).markedCurve.val`. -/
theorem exists_rigid_patch_lift
    {A : DM.CurveCharts} (hData : Genus0DMData D.curves A)
    (S : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S.r)} (hq₀ : 0 < concentration S q₀) :
    letI := D.curves.curves 0 (2 + S.r)
    letI := D.curves.points 0 (2 + S.r)
    ∃ (P : CurvePatch 0 (2 + S.r)) (_ : CurvePatchHolomorphic P)
      (_ : patchTopology D.curves P) (b0 : P.B) (y0 : P.T)
      (φ : ℕ → ℕ) (_ : StrictMono φ) (b : ℕ → P.B),
      P.base b0 = DMcoarsePoint (markedRelation 0 (2 + S.r)) S.C_lim ∧
      P.F.proj y0 = b0 ∧
      P.total y0 = q₀ ∧
      (∀ γ : P.G, γ • b0 = b0 → γ = 1) ∧
      Tendsto b atTop (𝓝 b0) ∧
      (∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1) ∧
      Nonempty (∀ k, MarkedCurve.Iso (P.obj (b k)).val (S.L (φ k)).markedCurve.val) := by
  classical
  letI := D.curves.curves 0 (2 + S.r)
  letI := D.curves.points 0 (2 + S.r)
  have hsr : stableRange 0 (2 + S.r) := by unfold stableRange; have := S.r_pos; omega
  set x0 : DM.StableClasses 0 (2 + S.r) :=
    DMcoarsePoint (markedRelation 0 (2 + S.r)) S.C_lim with hx0
  have hcp : UniversalCurve.coarseProjQuot (markedRelation 0 (2 + S.r)) q₀ = x0 :=
    coarseProj_eq_of_concentration_pos hData S hq₀
  set P := A 0 (2 + S.r) hsr x0 with hPdef
  have hPh : CurvePatchHolomorphic P := hData.holomorphic S.r hsr x0
  obtain ⟨-, -, -, -, -, hpatch, -, -⟩ := hData.atlas S.r hsr
  obtain ⟨⟨b0, hb0⟩, hptop⟩ := hpatch x0
  obtain ⟨hbc, hbo, htc, hto, hbg, htg⟩ := hptop
  haveI : T2Space P.B := P.geom.base_hausdorff
  letI : FirstCountableTopology (BaseModel 0 (2 + S.r)) :=
    UniformSpace.firstCountableTopology (BaseModel 0 (2 + S.r))
  haveI : FirstCountableTopology P.B := firstCountable_of_charts (BaseModel 0 (2 + S.r))
  obtain ⟨y0, hy0_fib, hy0_tot⟩ : ∃ y0 : P.T, P.F.proj y0 = b0 ∧ P.total y0 = q₀ := by
    obtain ⟨⟨A', x'⟩, hA'⟩ := Quotient.exists_rep q₀
    have h1 : DMcoarsePoint (markedRelation 0 (2 + S.r)) (P.obj b0) =
        DMcoarsePoint (markedRelation 0 (2 + S.r)) A' := by
      have h2 : DMcoarsePoint (markedRelation 0 (2 + S.r)) A' = x0 := by
        rw [← hcp, ← hA']
        rfl
      rw [h2]
      exact hb0
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    refine ⟨(P.realise b0 (f.symm x')).val, (P.realise b0 (f.symm x')).property, ?_⟩
    rw [total_realise, ← hA']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + S.r)))
      (a := ⟨P.obj b0, f.symm x'⟩) (b := ⟨A', x'⟩) ⟨f, hf, hfm, f.apply_symm_apply x'⟩
  have hrig : Subsingleton (automorphismGroup (markedRelation 0 (2 + S.r)) (P.obj b0).val) :=
    genus0_stable_rigid (P.obj b0)
  have hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1 := stabilizer_trivial P b0 hrig
  have hconv' : Tendsto (fun k => DMcoarsePoint (markedRelation 0 (2 + S.r)) (S.L k).markedCurve)
      atTop (𝓝 (P.base b0)) := hb0.symm ▸ S.conv
  obtain ⟨φ₁, hφ₁, b₁, hb₁, hb₁_eq⟩ := exists_lift_seq hbo hconv'
  have hstab_ev : ∀ᶠ k in atTop, ∀ γ : P.G, γ • b₁ k = b₁ k → γ = 1 := by
    rw [eventually_all]
    intro γ
    by_cases h1 : γ = 1
    · exact Eventually.of_forall fun _ _ => h1
    have h2 : γ • b0 ≠ b0 := fun h => h1 (hstab0 γ h)
    have h3 : Tendsto (fun k => γ • b₁ k) atTop (𝓝 (γ • b0)) :=
      ((P.actB γ).continuous.tendsto _).comp hb₁
    obtain ⟨U, V, hU, hV, hUm, hVm, hUV⟩ := t2_separation h2
    filter_upwards [h3 (hU.mem_nhds hUm), hb₁ (hV.mem_nhds hVm)] with k hk hk' h
    have hk2 : γ • b₁ k ∈ U := hk
    rw [h] at hk2
    exact absurd hk' (Set.disjoint_left.1 hUV hk2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstab_ev
  set φ : ℕ → ℕ := fun k => φ₁ (k + N) with hφ_def
  have hφ : StrictMono φ := hφ₁.comp (strictMono_id.add_const N)
  set b : ℕ → P.B := fun k => b₁ (k + N) with hb_def
  have hb : Tendsto b atTop (𝓝 b0) := hb₁.comp (tendsto_add_atTop_nat N)
  have hstab_b : ∀ k, ∀ γ : P.G, γ • b k = b k → γ = 1 := fun k => hN (k + N) (Nat.le_add_left N k)
  have he_ex : ∀ k, Nonempty (MarkedCurve.Iso (P.obj (b k)).val (S.L (φ k)).markedCurve.val) := by
    intro k
    have h1 : DMcoarsePoint (markedRelation 0 (2 + S.r)) (P.obj (b k)) =
        DMcoarsePoint (markedRelation 0 (2 + S.r)) (S.L (φ k)).markedCurve := hb₁_eq (k + N)
    obtain ⟨f, ⟨e, he⟩, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    exact ⟨e⟩
  exact ⟨P, hPh, ⟨hbc, hbo, htc, hto, hbg, htg⟩, b0, y0, φ, hφ, b, hb0, hy0_fib, hy0_tot,
    hstab0, hb, hstab_b, ⟨fun k => Classical.choice (he_ex k)⟩⟩

end RigidPatch

/-! ### Section 3: Exact chart activity measure and two-branch splitting -/

section ChartActivity

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- If `y` lies over `B_disj` and `b ∈ B_disj` with `P.total y = intoUniversal C u`,
then `P.F.proj y = b`. -/
lemma proj_eq_of_total_eq_intoUniversal {Cm : DM.CurveMetrics} {m : ℕ}
    (C : DM.StableMarked 0 m) (P : CurvePatch 0 m)
    (hP_top : patchTopology Cm P)
    {B_disj : Set P.B}
    (hdisj : ∀ b₁ ∈ B_disj, ∀ b₂ ∈ B_disj, ∀ γ : P.G, γ • b₁ = b₂ → γ = 1)
    {b : P.B} (hb : b ∈ B_disj)
    (e : MarkedCurve.Iso (P.obj b).val C.val)
    {y : P.T} (hy : P.F.proj y ∈ B_disj)
    {u : C.val.curve.C} (htot : P.total y = intoUniversal C u) :
    P.F.proj y = b := by
  have hbase_eq : P.base (P.F.proj y) = P.base b := by
    have h1 : UniversalCurve.coarseProjQuot (markedRelation 0 m) (P.total y) =
        P.base (P.F.proj y) := by
      rw [total_eq P y (P.F.proj y) rfl]
      rfl
    have h2 : UniversalCurve.coarseProjQuot (markedRelation 0 m) (intoUniversal C u) =
        DMcoarsePoint (markedRelation 0 m) C := rfl
    have h3 : P.base b = DMcoarsePoint (markedRelation 0 m) C :=
      Quotient.sound ⟨e.hom, iso_mem_iff.mpr ⟨e, rfl⟩, e.hom_mark⟩
    rw [← h1, htot, h2, h3]
  obtain ⟨γ, hγ⟩ := hP_top.2.2.2.2.1 (P.F.proj y) b |>.mp hbase_eq
  have hγ1 := hdisj (P.F.proj y) hy b hb γ hγ
  rwa [hγ1, one_smul] at hγ

/-- On a fibre with trivial stabilizer in `P.G`, `intoUniversal` is injective on `C.val.curve.C`. -/
theorem intoUniversal_injective_of_trivial_stab {m : ℕ}
    (C : DM.StableMarked 0 m) (P : CurvePatch 0 m) (b : P.B)
    (hstab : ∀ γ : P.G, γ • b = b → γ = 1)
    (e : MarkedCurve.Iso (P.obj b).val C.val) :
    Function.Injective (intoUniversal C) := by
  intro x y hxy
  obtain ⟨f, ⟨ef, hef⟩, hfm, hfxy⟩ := Quotient.exact hxy
  let e_aut : MarkedCurve.Iso (P.obj b).val (P.obj b).val :=
    (e.trans ef).trans e.symm
  have hid := automorphism_trivial P b hstab e_aut (e.symm.hom x)
  have h1 : e.hom (e_aut.hom (e.symm.hom x)) = e.hom (e.symm.hom x) := congrArg e.hom hid
  have h2 : ef.hom x = x := by
    simpa [e_aut, MarkedCurve.Iso.trans, MarkedCurve.Iso.symm] using h1
  have h3 : f x = x := by
    have := congrArg (fun (g : Equiv.Perm _) => g x) hef
    simpa [h2] using this.symm
  exact h3.symm.trans hfxy

/-- Any injective holomorphic map from an open subset `D_src ⊆ ℂ` into a Riemann surface `N`
restricts to a topological open embedding `D_src → N`. -/
lemma isOpenEmbedding_of_holo_injOn {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {D_src : Set ℂ} (hD : IsOpen D_src) {f : ℂ → N}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f D_src) (hinj : Set.InjOn f D_src) :
    Topology.IsOpenEmbedding (fun z : D_src => f z.1) := by
  have hcont : Continuous (fun z : D_src => f z.1) := hf.continuousOn.restrict
  have hinj' : Function.Injective (fun z : D_src => f z.1) := fun z₁ z₂ h =>
    Subtype.ext (hinj z₁.2 z₂.2 h)
  have hopen : IsOpenMap (fun z : D_src => f z.1) := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨⟨z₀, hz₀D⟩, hz₀U, rfl⟩
    obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.1 hU
    have hz₀U₀ : z₀ ∈ U₀ := by
      have : (⟨z₀, hz₀D⟩ : D_src) ∈ Subtype.val ⁻¹' U₀ := hU₀_eq ▸ hz₀U
      exact this
    let χ := chartAt ℂ (f z₀)
    have hfz₀ : f z₀ ∈ χ.source := mem_chart_source ℂ (f z₀)
    let W : Set ℂ := U₀ ∩ D_src ∩ f ⁻¹' χ.source
    have hW_open : IsOpen W := by
      have h1 : IsOpen (D_src ∩ f ⁻¹' χ.source) :=
        hf.continuousOn.isOpen_inter_preimage hD χ.open_source
      have hW_eq : W = U₀ ∩ (D_src ∩ f ⁻¹' χ.source) := Set.inter_assoc U₀ D_src (f ⁻¹' χ.source)
      exact hW_eq ▸ hU₀_open.inter h1
    have hz₀W : z₀ ∈ W := ⟨⟨hz₀U₀, hz₀D⟩, hfz₀⟩
    have hW_D : W ⊆ D_src := fun z hz => hz.1.2
    have hW_src : Set.MapsTo f W χ.source := fun z hz => hz.2
    have hχf_diff : DifferentiableOn ℂ (χ ∘ f) W := by
      intro z hz
      have h1 : ContMDiffWithinAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (χ ∘ f) W z :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := f z₀) (f z) (hW_src hz)).comp z
          ((hf z (hW_D hz)).mono hW_D) hW_src
      exact (h1.mdifferentiableWithinAt (by simp)).differentiableWithinAt
    have hχf_inj : Set.InjOn (χ ∘ f) W := fun z₁ hz₁ z₂ hz₂ h =>
      hinj (hW_D hz₁) (hW_D hz₂) (χ.injOn (hW_src hz₁) (hW_src hz₂) h)
    have himg_open_C : IsOpen ((χ ∘ f) '' W) :=
      isOpen_image_of_differentiableOn_injOn hW_open hχf_diff hχf_inj
    have himg_sub_t : (χ ∘ f) '' W ⊆ χ.target := by
      rintro _ ⟨z, hz, rfl⟩; exact χ.map_source (hW_src hz)
    let V_N : Set N := χ.source ∩ χ ⁻¹' ((χ ∘ f) '' W)
    have hVN_open : IsOpen V_N := χ.continuousOn.isOpen_inter_preimage χ.open_source himg_open_C
    have hVN_eq : V_N = f '' W := by
      ext q; constructor
      · rintro ⟨hq_s, z, hzW, hqz⟩
        have h1 : q = f z := χ.injOn hq_s (hW_src hzW) hqz.symm
        exact ⟨z, hzW, h1.symm⟩
      · rintro ⟨z, hzW, rfl⟩
        exact ⟨hW_src hzW, z, hzW, rfl⟩
    refine ⟨V_N, ?_, hVN_open, hVN_eq ▸ ⟨z₀, hz₀W, rfl⟩⟩
    rw [hVN_eq]
    rintro _ ⟨z, hzW, rfl⟩
    exact ⟨⟨z, hzW.1.2⟩, hU₀_eq.symm ▸ hzW.1.1, rfl⟩
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj' hopen

/-- Helper: `L.point p = intoUniversal L.markedCurve (L.presentation.marked.curve.ν (L.presentation.normal.symm p))`. -/
lemma floerAuxMarks_point_eq_intoUniversal {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (p : T.Preimage) :
    L.point p = intoUniversal L.markedCurve
      (L.presentation.marked.curve.ν (L.presentation.normal.symm p)) := by
  unfold FloerAuxMarks.point
  congr 1
  have h1 := L.presentation.commute (L.presentation.normal.symm p)
  rw [Homeomorph.apply_symm_apply] at h1
  rw [← h1, Homeomorph.symm_apply_apply]

/-- Given a holomorphic injective chart `Φ : D_src → P.T` in the smooth locus of a rigid fibre `b`
with `e : (P.obj b).val ≅ L.markedCurve.val`, lift `Φ` to a canonical open embedding
`σ_pre : D_src → a.tree.Preimage` whose `chartActivityMeasure a D_src σ_pre` equals
`floerActivityOn σ a.toData {p | ∃ t ∈ V, L.point p = P.total (Φ t)}` on every measurable `V ⊆ D_src`! -/
theorem disc_activity_measure_eq {k r : ℕ} {a : FloerTrajectory σ γm γp k}
    (L : FloerAuxMarks a.tree r) (P : CurvePatch 0 (2 + r)) (hP : CurvePatchHolomorphic P)
    (b : P.B) (hstab : ∀ γ : P.G, γ • b = b → γ = 1)
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    {D_src : Set ℂ} (hD : IsOpen D_src) {Φ : ℂ → P.T}
    (hΦ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + r)) ω Φ D_src) (hinj : Set.InjOn Φ D_src)
    (hb : ∀ t ∈ D_src, P.F.proj (Φ t) = b ∧ Φ t ∈ NodalSmooth P) :
    ∃ σ_pre : ℂ → a.tree.Preimage,
      Topology.IsOpenEmbedding (fun z : D_src => σ_pre z.1) ∧
      (∀ t ∈ D_src, L.point (σ_pre t) = P.total (Φ t)) ∧
      (∀ V : Set ℂ, V ⊆ D_src →
        {p : a.tree.Preimage | ∃ t ∈ V, L.point p = P.total (Φ t)} = σ_pre '' V) ∧
      (∀ V : Set ℂ, MeasurableSet V → V ⊆ D_src →
        chartActivityMeasure a D_src σ_pre V =
          floerActivityOn σ a.toData {p : a.tree.Preimage | ∃ t ∈ V, L.point p = P.total (Φ t)}) := by
  obtain ⟨σ_n, hσ_hol, hσ_inj, hσ_ν⟩ := exists_lift P hP b Φ D_src hD hΦ hinj hb
  let σ_pre : ℂ → a.tree.Preimage := fun t =>
    L.presentation.normal (e.lift ((P.norm b).symm (σ_n t)))
  have hσ_emb : Topology.IsOpenEmbedding (fun z : D_src => σ_n z.1) :=
    isOpenEmbedding_of_holo_injOn hD hσ_hol hσ_inj
  let hhomeo : (P.geom.norm b).surface.carrier ≃ₜ a.tree.Preimage :=
    ((P.norm b).symm.toHomeomorph.trans e.lift.toHomeomorph).trans L.presentation.normal
  have hpre_emb : Topology.IsOpenEmbedding (fun z : D_src => σ_pre z.1) :=
    hhomeo.isOpenEmbedding.comp hσ_emb
  have hpt : ∀ t ∈ D_src, ∀ h : P.F.proj (Φ t) = b,
      L.presentation.marked.curve.ν (L.presentation.normal.symm (σ_pre t)) =
        e.hom ((P.realise b).symm ⟨Φ t, h⟩) := by
    intro t ht h
    change L.presentation.marked.curve.ν (L.presentation.normal.symm
      (L.presentation.normal (e.lift ((P.norm b).symm (σ_n t))))) = _
    rw [Homeomorph.symm_apply_apply]
    have h1 : P.realise b ((P.obj b).val.curve.ν ((P.norm b).symm (σ_n t))) = ⟨Φ t, h⟩ := by
      rw [P.descent, (P.norm b).apply_symm_apply]
      exact Subtype.ext (hσ_ν t ht)
    have h2 : (P.obj b).val.curve.ν ((P.norm b).symm (σ_n t)) = (P.realise b).symm ⟨Φ t, h⟩ := by
      rw [← h1, (P.realise b).symm_apply_apply]
    rw [← h2]
    exact (e.hom_ν _).symm
  have htot_eq : ∀ t ∈ D_src, L.point (σ_pre t) = P.total (Φ t) := by
    intro t ht
    rw [floerAuxMarks_point_eq_intoUniversal, hpt t ht (hb t ht).1,
      total_eq P (Φ t) b (hb t ht).1]
    exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
      (a := ⟨P.obj b, (P.realise b).symm ⟨Φ t, (hb t ht).1⟩⟩)
      (b := ⟨L.markedCurve, e.hom ((P.realise b).symm ⟨Φ t, (hb t ht).1⟩)⟩)
      ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩).symm
  have hset_eq : ∀ V : Set ℂ, V ⊆ D_src →
      {p : a.tree.Preimage | ∃ t ∈ V, L.point p = P.total (Φ t)} = σ_pre '' V := by
    intro V hV
    ext p; constructor
    · rintro ⟨t, htV, hpt_tot⟩
      have htD : t ∈ D_src := hV htV
      have hC_eq : L.presentation.marked.curve.ν (L.presentation.normal.symm p) =
          L.presentation.marked.curve.ν (L.presentation.normal.symm (σ_pre t)) := by
        apply intoUniversal_injective_of_trivial_stab L.markedCurve P b hstab e
        rw [← floerAuxMarks_point_eq_intoUniversal, ← floerAuxMarks_point_eq_intoUniversal,
          hpt_tot, htot_eq t htD]
      have h1 : (P.geom.norm b).ν (P.norm b (e.lift.symm (L.presentation.normal.symm p))) =
          (P.geom.norm b).ν (σ_n t) := by
        rw [← P.descent, Subtype.ext_iff]
        have h2 : (P.obj b).val.curve.ν (e.lift.symm (L.presentation.normal.symm p)) =
            (P.realise b).symm ⟨Φ t, (hb t htD).1⟩ := by
          apply e.hom.injective
          rw [e.hom_ν, Diffeomorph.apply_symm_apply]
          change L.presentation.marked.curve.ν (L.presentation.normal.symm p) = _
          rw [hC_eq, hpt t htD (hb t htD).1]
        rw [h2, Homeomorph.apply_symm_apply]
        exact (hσ_ν t htD).symm
      have h3 : P.norm b (e.lift.symm (L.presentation.normal.symm p)) = σ_n t :=
        (P.geom.norm b).unique_lift _ (σ_n t)
          (show ((P.geom.norm b).ν (P.norm b (e.lift.symm (L.presentation.normal.symm p)))).val ∈
            NodalSmooth P by rw [h1, hσ_ν t htD]; exact (hb t htD).2)
          h1
      have h4 : e.lift.symm (L.presentation.normal.symm p) = (P.norm b).symm (σ_n t) := by
        rw [← h3, (P.norm b).symm_apply_apply]
      have h5 : L.presentation.normal.symm p = e.lift ((P.norm b).symm (σ_n t)) := by
        rw [← h4, Diffeomorph.apply_symm_apply]
      refine ⟨t, htV, ?_⟩
      show L.presentation.normal (e.lift ((P.norm b).symm (σ_n t))) = p
      rw [← h5, Homeomorph.apply_symm_apply]
    · rintro ⟨t, htV, rfl⟩
      exact ⟨t, htV, htot_eq t (hV htV)⟩
  refine ⟨σ_pre, hpre_emb, htot_eq, hset_eq, fun V hVm hVD => ?_⟩
  rw [chartActivityMeasure_apply a hD hpre_emb hVm, Set.inter_eq_left.2 hVD, hset_eq V hVD]

/-- On a persistent-node fibre `b` with trivial stabilizer, the activity of a set `E_set`
sandwiched between two disjoint smooth holomorphic branches `(Ψ₁ '' U₁) ∪ (Ψ₂ '' U₂)` and
`(Ψ₁ '' U₁) ∪ (Ψ₂ '' U₂) ∪ {y_nd}` equals the sum of the two branch activities! -/
theorem two_branches_activity_eq {k r : ℕ} {a : FloerTrajectory σ γm γp k}
    (L : FloerAuxMarks a.tree r) (P : CurvePatch 0 (2 + r)) (hP : CurvePatchHolomorphic P)
    (b : P.B) (hstab : ∀ γ : P.G, γ • b = b → γ = 1)
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (y_nd : P.T) (hy_nd_proj : P.F.proj y_nd = b)
    {Ψ₁ Ψ₂ : ℂ → P.T} {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hΨ₁_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + r)) ω Ψ₁ U₁)
    (hΨ₂_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + r)) ω Ψ₂ U₂)
    (hΨ₁_inj : Set.InjOn Ψ₁ U₁) (hΨ₂_inj : Set.InjOn Ψ₂ U₂)
    (hΨ₁_prop : ∀ z ∈ U₁, P.F.proj (Ψ₁ z) = b ∧ Ψ₁ z ∈ NodalSmooth P)
    (hΨ₂_prop : ∀ z ∈ U₂, P.F.proj (Ψ₂ z) = b ∧ Ψ₂ z ∈ NodalSmooth P)
    (hdisj_img : Disjoint (Ψ₁ '' U₁) (Ψ₂ '' U₂))
    {E_set : Set a.tree.Preimage}
    (hE_lo : {p | ∃ z ∈ U₁, L.point p = P.total (Ψ₁ z)} ∪
             {p | ∃ z ∈ U₂, L.point p = P.total (Ψ₂ z)} ⊆ E_set)
    (hE_hi : E_set ⊆
             {p | ∃ z ∈ U₁, L.point p = P.total (Ψ₁ z)} ∪
             {p | ∃ z ∈ U₂, L.point p = P.total (Ψ₂ z)} ∪
             {p | L.point p = P.total y_nd}) :
    floerActivityOn σ a.toData E_set =
      floerActivityOn σ a.toData {p | ∃ z ∈ U₁, L.point p = P.total (Ψ₁ z)} +
      floerActivityOn σ a.toData {p | ∃ z ∈ U₂, L.point p = P.total (Ψ₂ z)} := by
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  haveI : BorelSpace a.tree.Preimage := ⟨rfl⟩
  let E₁ : Set a.tree.Preimage := {p | ∃ z ∈ U₁, L.point p = P.total (Ψ₁ z)}
  let E₂ : Set a.tree.Preimage := {p | ∃ z ∈ U₂, L.point p = P.total (Ψ₂ z)}
  let F_nd : Set a.tree.Preimage := {p | L.point p = P.total y_nd}
  obtain ⟨σ₁, hσ₁_emb, _, hσ₁_set, _⟩ :=
    disc_activity_measure_eq L P hP b hstab e hU₁ hΨ₁_hol hΨ₁_inj hΨ₁_prop
  obtain ⟨σ₂, hσ₂_emb, _, hσ₂_set, _⟩ :=
    disc_activity_measure_eq L P hP b hstab e hU₂ hΨ₂_hol hΨ₂_inj hΨ₂_prop
  have hE₁_open : IsOpen E₁ := by
    dsimp only [E₁]
    rw [hσ₁_set U₁ Subset.rfl]
    have hrng : Set.range (fun z : U₁ => σ₁ z.1) = σ₁ '' U₁ := by ext p; simp
    rw [← hrng]
    exact hσ₁_emb.isOpen_range
  have hE₂_open : IsOpen E₂ := by
    dsimp only [E₂]
    rw [hσ₂_set U₂ Subset.rfl]
    have hrng : Set.range (fun z : U₂ => σ₂ z.1) = σ₂ '' U₂ := by ext p; simp
    rw [← hrng]
    exact hσ₂_emb.isOpen_range
  have hF_fin : F_nd.Finite := by
    let c₀ : L.presentation.marked.curve.C := e.hom ((P.realise b).symm ⟨y_nd, hy_nd_proj⟩)
    have hsub : F_nd ⊆ (L.presentation.normal.symm ⁻¹' (L.presentation.marked.curve.ν ⁻¹' {c₀})) := by
      intro p hp
      have htot_nd : P.total y_nd = intoUniversal L.markedCurve c₀ := by
        rw [total_eq P y_nd b hy_nd_proj]
        exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
          (a := ⟨P.obj b, (P.realise b).symm ⟨y_nd, hy_nd_proj⟩⟩)
          (b := ⟨L.markedCurve, c₀⟩)
          ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩
      have h1 := intoUniversal_injective_of_trivial_stab L.markedCurve P b hstab e
        ((floerAuxMarks_point_eq_intoUniversal L p).symm.trans (hp.trans htot_nd))
      exact h1
    have hfin_pre : (L.presentation.normal.symm ⁻¹' (L.presentation.marked.curve.ν ⁻¹' {c₀})).Finite :=
      (L.presentation.marked.curve.fibre_finite c₀).preimage L.presentation.normal.symm.injective.injOn
    exact hfin_pre.subset hsub
  have hF_zero : floerActivityMeasure a F_nd = 0 := by
    obtain ⟨s, hs⟩ := hF_fin.exists_finset_coe
    rw [← hs]
    have hunion : (s : Set a.tree.Preimage) = ⋃ p ∈ s, ({p} : Set a.tree.Preimage) := by
      ext p; simp
    rw [hunion]
    refine le_antisymm ((measure_biUnion_finset_le s fun p => {p}).trans ?_) (zero_le _)
    rw [Finset.sum_eq_zero fun p _ => floerActivityMeasure_singleton a p]
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro p ⟨z₁, hz₁, hp₁⟩ ⟨z₂, hz₂, hp₂⟩
    have htot : P.total (Ψ₁ z₁) = P.total (Ψ₂ z₂) := hp₁.symm.trans hp₂
    -- `Ψ₁ z₁` and `Ψ₂ z₂` both lie in fibre `b` with trivial stabilizer, so they are equal!
    have htot_eq1 := total_eq P (Ψ₁ z₁) b (hΨ₁_prop z₁ hz₁).1
    have htot_eq2 := total_eq P (Ψ₂ z₂) b (hΨ₂_prop z₂ hz₂).1
    have h1 : intoUniversal L.markedCurve (e.hom ((P.realise b).symm ⟨Ψ₁ z₁, (hΨ₁_prop z₁ hz₁).1⟩)) =
        intoUniversal L.markedCurve (e.hom ((P.realise b).symm ⟨Ψ₂ z₂, (hΨ₂_prop z₂ hz₂).1⟩)) := by
      have ha : P.total (Ψ₁ z₁) = intoUniversal L.markedCurve (e.hom ((P.realise b).symm ⟨Ψ₁ z₁, (hΨ₁_prop z₁ hz₁).1⟩)) := by
        rw [htot_eq1]
        exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
          ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩
      have hb' : P.total (Ψ₂ z₂) = intoUniversal L.markedCurve (e.hom ((P.realise b).symm ⟨Ψ₂ z₂, (hΨ₂_prop z₂ hz₂).1⟩)) := by
        rw [htot_eq2]
        exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
          ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩
      rw [← ha, ← hb', htot]
    have h2 := e.hom.injective (intoUniversal_injective_of_trivial_stab L.markedCurve P b hstab e h1)
    have h3 : Ψ₁ z₁ = Ψ₂ z₂ := congrArg Subtype.val ((P.realise b).symm.injective h2)
    exact Set.disjoint_left.1 hdisj_img ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, h3.symm⟩
  have hsum : floerActivityOn σ a.toData (E₁ ∪ E₂) =
      floerActivityOn σ a.toData E₁ + floerActivityOn σ a.toData E₂ := by
    rw [← floerActivityMeasure_apply a (hE₁_open.union hE₂_open).measurableSet,
      ← floerActivityMeasure_apply a hE₁_open.measurableSet,
      ← floerActivityMeasure_apply a hE₂_open.measurableSet,
      measure_union hdisj hE₂_open.measurableSet]
  have hhi : floerActivityOn σ a.toData (E₁ ∪ E₂ ∪ F_nd) ≤
      floerActivityOn σ a.toData E₁ + floerActivityOn σ a.toData E₂ := by
    rw [← floerActivityMeasure_apply a ((hE₁_open.union hE₂_open).measurableSet.union hF_fin.isClosed.measurableSet)]
    calc floerActivityMeasure a ((E₁ ∪ E₂) ∪ F_nd)
        ≤ floerActivityMeasure a (E₁ ∪ E₂) + floerActivityMeasure a F_nd := measure_union_le _ _
      _ = floerActivityMeasure a (E₁ ∪ E₂) := by rw [hF_zero, add_zero]
      _ = floerActivityOn σ a.toData (E₁ ∪ E₂) :=
          floerActivityMeasure_apply a (hE₁_open.union hE₂_open).measurableSet
      _ = floerActivityOn σ a.toData E₁ + floerActivityOn σ a.toData E₂ := hsum
  exact le_antisymm ((floerActivityOn_mono _ hE_hi).trans hhi)
    (hsum.symm.le.trans (floerActivityOn_mono _ hE_lo))

end ChartActivity

/-! ### Section 4: Fibre transfer, chart transfer, and open-neighborhood concentration bounds -/

section FibreTransfer

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}

/-- Canonical fibre transfer `P'.F.fibre b' → P.T` (landing in `P.F.fibre b`), induced by
curve isomorphisms `e' : (P'.obj b').val ≅ L'.markedCurve.val` and
`e : (P.obj b).val ≅ L.markedCurve.val` for two `FloerAuxMarks` sharing the same presentation. -/
def fibreTransfer {k r r' : ℕ} {T : AN.FloerCylinderTree k}
    {L : FloerAuxMarks T r} {L' : FloerAuxMarks T r'}
    (hpres : L'.presentation = L.presentation)
    {P : CurvePatch 0 (2 + r)} {P' : CurvePatch 0 (2 + r')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.markedCurve.val)
    (y' : P'.T) (hy' : P'.F.proj y' = b') : P.T :=
  (P.realise b (e.symm.hom (cast (congrArg (fun p : FloerCurvePresentation T => p.marked.curve.C) hpres)
    (e'.hom ((P'.realise b').symm ⟨y', hy'⟩))))).val

lemma fibreTransfer_proj {k r r' : ℕ} {T : AN.FloerCylinderTree k}
    {L : FloerAuxMarks T r} {L' : FloerAuxMarks T r'}
    (hpres : L'.presentation = L.presentation)
    {P : CurvePatch 0 (2 + r)} {P' : CurvePatch 0 (2 + r')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.markedCurve.val)
    (y' : P'.T) (hy' : P'.F.proj y' = b') :
    P.F.proj (fibreTransfer hpres e e' y' hy') = b :=
  (P.realise b _).property

lemma fibreTransfer_injective {k r r' : ℕ} {T : AN.FloerCylinderTree k}
    {L : FloerAuxMarks T r} {L' : FloerAuxMarks T r'}
    (hpres : L'.presentation = L.presentation)
    {P : CurvePatch 0 (2 + r)} {P' : CurvePatch 0 (2 + r')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.markedCurve.val)
    {y₁ y₂ : P'.T} (hy₁ : P'.F.proj y₁ = b') (hy₂ : P'.F.proj y₂ = b')
    (heq : fibreTransfer hpres e e' y₁ hy₁ = fibreTransfer hpres e e' y₂ hy₂) :
    y₁ = y₂ := by
  have h1 := (P.realise b).injective (Subtype.ext heq)
  have h2 := e.symm.hom.injective h1
  have hcast : ∀ {α β : Type} (h : α = β) {u v : α}, cast h u = cast h v → u = v := by
    rintro _ _ rfl _ _ h; exact h
  have h3 := e'.hom.injective (hcast _ h2)
  have h4 := (P'.realise b').symm.injective h3
  exact congrArg Subtype.val h4

lemma fibreTransfer_total {k r r' : ℕ} {T : AN.FloerCylinderTree k}
    {L : FloerAuxMarks T r} {L' : FloerAuxMarks T r'}
    (hpres : L'.presentation = L.presentation)
    {P : CurvePatch 0 (2 + r)} {P' : CurvePatch 0 (2 + r')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.markedCurve.val)
    (π : DM.PointedClasses 0 (2 + r') → DM.PointedClasses 0 (2 + r))
    (hπ : ∀ u : L'.presentation.marked.curve.C,
      π (intoUniversal L'.markedCurve u) =
        intoUniversal L.markedCurve (cast (congrArg (fun p : FloerCurvePresentation T => p.marked.curve.C) hpres) u))
    (y' : P'.T) (hy' : P'.F.proj y' = b') :
    P.total (fibreTransfer hpres e e' y' hy') = π (P'.total y') := by
  set u : L'.presentation.marked.curve.C := e'.hom ((P'.realise b').symm ⟨y', hy'⟩)
  set u₀ : L.presentation.marked.curve.C := cast (congrArg (fun p : FloerCurvePresentation T => p.marked.curve.C) hpres) u
  have hP'_tot : P'.total y' = intoUniversal L'.markedCurve u := by
    rw [total_eq P' y' b' hy']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r')))
      (a := ⟨P'.obj b', (P'.realise b').symm ⟨y', hy'⟩⟩) (b := ⟨L'.markedCurve, u⟩)
      ⟨e'.hom, ⟨e', rfl⟩, e'.hom_mark, rfl⟩
  have hP_tot : P.total (fibreTransfer hpres e e' y' hy') = intoUniversal L.markedCurve u₀ := by
    unfold fibreTransfer
    rw [total_realise]
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
      (a := ⟨P.obj b, e.symm.hom u₀⟩) (b := ⟨L.markedCurve, u₀⟩)
      ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, e.hom.apply_symm_apply u₀⟩
  rw [hP_tot, hP'_tot, hπ u]

lemma fibreTransfer_mark {k r r' : ℕ} {T : AN.FloerCylinderTree k}
    {L : FloerAuxMarks T r} {L' : FloerAuxMarks T r'}
    (hpres : L'.presentation = L.presentation)
    {P : CurvePatch 0 (2 + r)} {P' : CurvePatch 0 (2 + r')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.markedCurve.val)
    (i : Fin (2 + r')) (hproj : P'.F.proj (P'.F.mark i b') = b') :
    fibreTransfer hpres e e' (P'.F.mark i b') hproj =
      (P.realise b (e.symm.hom (cast (congrArg (fun p : FloerCurvePresentation T => p.marked.curve.C) hpres)
        (L'.markedCurve.val.mark i)))).val := by
  unfold fibreTransfer
  have h1 : (P'.realise b').symm ⟨P'.F.mark i b', hproj⟩ = (P'.obj b').val.mark i := by
    apply (P'.realise b').injective
    rw [(P'.realise b').apply_symm_apply]
    exact Subtype.ext (P'.mark b' i).symm
  rw [h1, e'.hom_mark i]

/-- `fibreTransfer` preserves `NodalSmooth`. -/
lemma fibreTransfer_mem_nodalSmooth_iff {k r r' : ℕ} {T : AN.FloerCylinderTree k}
    {L : FloerAuxMarks T r} {L' : FloerAuxMarks T r'}
    (hpres : L'.presentation = L.presentation)
    {P : CurvePatch 0 (2 + r)} {P' : CurvePatch 0 (2 + r')}
    {b : P.B} {b' : P'.B}
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.markedCurve.val)
    (y' : P'.T) (hy' : P'.F.proj y' = b') :
    fibreTransfer hpres e e' y' hy' ∈ NodalSmooth P ↔ y' ∈ NodalSmooth P' := by
  have hchar : ∀ {m : ℕ} (Q : CurvePatch 0 m) (c : Q.B) (z : Q.T) (hz : Q.F.proj z = c),
      z ∈ NodalSmooth Q ↔
        ∀ u v : (Q.obj c).val.curve.N,
          (Q.obj c).val.curve.ν u = (Q.realise c).symm ⟨z, hz⟩ →
          (Q.obj c).val.curve.ν v = (Q.realise c).symm ⟨z, hz⟩ → u = v := by
    intro m Q c z hz
    constructor
    · intro hsm u v hu hv
      have hu' : (Q.geom.norm c).ν (Q.norm c u) = ⟨z, hz⟩ := by
        rw [← Q.descent, hu, (Q.realise c).apply_symm_apply]
      have hv' : (Q.geom.norm c).ν (Q.norm c v) = ⟨z, hz⟩ := by
        rw [← Q.descent, hv, (Q.realise c).apply_symm_apply]
      have hsm' : ((Q.geom.norm c).ν (Q.norm c u)).val ∈ NodalSmooth Q := by
        rw [hu']; exact hsm
      exact (Q.norm c).injective ((Q.geom.norm c).unique_lift _ _ hsm' (hu'.trans hv'.symm))
    · intro huniq
      by_contra hnot
      obtain ⟨z₁, z₂, hne, hiff⟩ := (Q.geom.norm c).two_lifts ⟨z, hz⟩ hnot
      have h1 : (Q.obj c).val.curve.ν ((Q.norm c).symm z₁) = (Q.realise c).symm ⟨z, hz⟩ := by
        apply (Q.realise c).injective
        rw [Q.descent, (Q.norm c).apply_symm_apply, (hiff z₁).mpr (Or.inl rfl), (Q.realise c).apply_symm_apply]
      have h2 : (Q.obj c).val.curve.ν ((Q.norm c).symm z₂) = (Q.realise c).symm ⟨z, hz⟩ := by
        apply (Q.realise c).injective
        rw [Q.descent, (Q.norm c).apply_symm_apply, (hiff z₂).mpr (Or.inr rfl), (Q.realise c).apply_symm_apply]
      exact hne ((Q.norm c).symm.injective (huniq _ _ h1 h2))
  -- Reduce to the case `L'.presentation = L.presentation` by generalizing over presentations!
  cases L with
  | mk pos pres y leg st =>
    cases L' with
    | mk pos' pres' y'm leg' st' =>
      dsimp only at hpres
      subst hpres
      let L₀ : FloerAuxMarks T r := ⟨pos, pres', y, leg, st⟩
      let L₀' : FloerAuxMarks T r' := ⟨pos', pres', y'm, leg', st'⟩
      rw [hchar P b (fibreTransfer (L := L₀) (L' := L₀') rfl e e' y' hy')
            (fibreTransfer_proj (L := L₀) (L' := L₀') rfl e e' y' hy'),
          hchar P' b' y' hy']
      unfold fibreTransfer
      rw [(P.realise b).symm_apply_apply]
      constructor
      · intro h u v hu hv
        have hu' : (P.obj b).val.curve.ν (e.symm.lift (e'.lift u)) =
            e.symm.hom (e'.hom ((P'.realise b').symm ⟨y', hy'⟩)) := by
          rw [← e.symm.hom_ν]; erw [← e'.hom_ν]; rw [hu]
        have hv' : (P.obj b).val.curve.ν (e.symm.lift (e'.lift v)) =
            e.symm.hom (e'.hom ((P'.realise b').symm ⟨y', hy'⟩)) := by
          rw [← e.symm.hom_ν]; erw [← e'.hom_ν]; rw [hv]
        exact e'.lift.injective (e.symm.lift.injective (h _ _ hu' hv'))
      · intro h u v hu hv
        have hu' : (P'.obj b').val.curve.ν (e'.symm.lift (e.lift u)) =
            (P'.realise b').symm ⟨y', hy'⟩ := by
          rw [← e'.symm.hom_ν]; erw [← e.hom_ν]; rw [hu]
          exact (congrArg e'.symm.hom (e.hom.apply_symm_apply _)).trans (e'.hom.symm_apply_apply _)
        have hv' : (P'.obj b').val.curve.ν (e'.symm.lift (e.lift v)) =
            (P'.realise b').symm ⟨y', hy'⟩ := by
          rw [← e'.symm.hom_ν]; erw [← e.hom_ν]; rw [hv]
          exact (congrArg e'.symm.hom (e.hom.apply_symm_apply _)).trans (e'.hom.symm_apply_apply _)
        exact e.lift.injective (e'.symm.lift.injective (h _ _ hu' hv'))

omit [FiniteDimensional ℝ E] in
/-- Near `y'_0` over `p` with `π p = q₀`, `fibreTransfer` eventually maps an open neighborhood `O'`
of `y'_0` into any given open neighborhood `W` of `y0`. -/
theorem eventually_maps_into_source_open
    {r r' : ℕ} {rep : ℕ → StableTrajectory σ γm γp}
    {L : ∀ m, FloerAuxMarks (rep m).1.2.tree r}
    {L' : ∀ m, FloerAuxMarks (rep m).1.2.tree r'}
    (hpres : ∀ m, (L' m).presentation = (L m).presentation)
    {P : CurvePatch 0 (2 + r)} {P' : CurvePatch 0 (2 + r')}
    (hP_top : patchTopology D.curves P)
    (hP'_top : patchTopology D.curves P')
    {b0 : P.B} {y0 : P.T} (hy0_fib : P.F.proj y0 = b0)
    (hstab0 : ∀ γ : P.G, γ • b0 = b0 → γ = 1)
    {b : ℕ → P.B} (hb : Tendsto b atTop (𝓝 b0))
    {b' : ℕ → P'.B} {y'_0 : P'.T}
    (e : ∀ m, MarkedCurve.Iso (P.obj (b m)).val (L m).markedCurve.val)
    (e' : ∀ m, MarkedCurve.Iso (P'.obj (b' m)).val (L' m).markedCurve.val)
    (π : DM.PointedClasses 0 (2 + r') → DM.PointedClasses 0 (2 + r))
    (hπ_cont : letI := D.curves.points 0 (2 + r'); letI := D.curves.points 0 (2 + r);
      Continuous π)
    (hπ_eq : ∀ m (u : (L' m).presentation.marked.curve.C),
      π (intoUniversal (L' m).markedCurve u) =
        intoUniversal (L m).markedCurve
          (cast (congrArg (fun p => p.marked.curve.C) (hpres m)) u))
    (hπ_p : π (P'.total y'_0) = P.total y0)
    {W : Set P.T} (hW : IsOpen W) (hy0W : y0 ∈ W) :
    ∃ (O' : Set P'.T) (N : ℕ), IsOpen O' ∧ y'_0 ∈ O' ∧
      ∀ m ≥ N, ∀ y' ∈ O', ∀ hy' : P'.F.proj y' = b' m,
        fibreTransfer (hpres m) (e m) (e' m) y' hy' ∈ W := by
  letI := D.curves.curves 0 (2 + r)
  letI := D.curves.points 0 (2 + r)
  letI := D.curves.curves 0 (2 + r')
  letI := D.curves.points 0 (2 + r')
  obtain ⟨δ_q, B_W, hδq, hBW_open, hb0_mem, hsub⟩ :=
    total_preimage_subset_of_rigid P hP_top.2.2.1 hP_top.2.2.2.2.2 hy0_fib hstab0 hW hy0W
  let U_q : Set (DM.PointedClasses 0 (2 + r)) := Metric.ball (P.total y0) δ_q
  have hUq_open : IsOpen U_q := Metric.isOpen_ball
  have hq0_mem : P.total y0 ∈ U_q := Metric.mem_ball_self hδq
  let O' : Set P'.T := P'.total ⁻¹' (π ⁻¹' U_q)
  have hO'_open : IsOpen O' := (hUq_open.preimage hπ_cont).preimage hP'_top.2.2.1
  have hy'_mem : y'_0 ∈ O' := by
    show π (P'.total y'_0) ∈ U_q
    rw [hπ_p]
    exact hq0_mem
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb (hBW_open.mem_nhds hb0_mem))
  refine ⟨O', N, hO'_open, hy'_mem, fun m hm y' hy'O' hy' => ?_⟩
  have hproj : P.F.proj (fibreTransfer (hpres m) (e m) (e' m) y' hy') ∈ B_W := by
    rw [fibreTransfer_proj]
    exact hN m hm
  have htot : dist (P.total (fibreTransfer (hpres m) (e m) (e' m) y' hy')) (P.total y0) < δ_q := by
    rw [fibreTransfer_total (hpres m) (e m) (e' m) π (hπ_eq m) y' hy']
    exact hy'O'
  exact hsub _ hproj htot

omit [FiniteDimensional ℝ E] in
/-- Transfer an injective holomorphic chart `Φ' : D' → P'.T` into a source chart `(Ψ, τ)` on `P`:
produces an injective holomorphic map `f : D' → D_src ⊆ ℂ` with `Ψ (f w) = fibreTransfer (Φ' w)`,
preserving omitted marks and identifying `floerActivityOn` with `chartActivityMeasure`! -/
theorem transfer_chart_to_source
    {k r r' : ℕ} {a : FloerTrajectory σ γm γp k}
    {L : FloerAuxMarks a.tree r} {L' : FloerAuxMarks a.tree r'}
    (hpres : L'.presentation = L.presentation)
    {P : CurvePatch 0 (2 + r)} (hP : CurvePatchHolomorphic P)
    {P' : CurvePatch 0 (2 + r')} (hP' : CurvePatchHolomorphic P')
    {b : P.B} (hstab : ∀ γ : P.G, γ • b = b → γ = 1)
    {b' : P'.B} (hstab' : ∀ γ : P'.G, γ • b' = b' → γ = 1)
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (e' : MarkedCurve.Iso (P'.obj b').val L'.markedCurve.val)
    {D_src : Set ℂ} (_hD_src : IsOpen D_src)
    {W : Set P.T} {τ : P.T → ℂ}
    (hτ_hol : ContMDiffOn 𝓘(ℂ, TotalModel 0 (2 + r)) 𝓘(ℂ, ℂ) ω τ W)
    {Ψ : ℂ → P.T}
    (_hΨ_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + r)) ω Ψ D_src)
    (_hΨ_inj : Set.InjOn Ψ D_src)
    (hΨ_prop : ∀ z ∈ D_src, P.F.proj (Ψ z) = b ∧ Ψ z ∈ NodalSmooth P ∧ Ψ z ∈ W ∧ τ (Ψ z) = z)
    {σ_pre : ℂ → a.tree.Preimage}
    (hσ_eq : ∀ V : Set ℂ, MeasurableSet V → V ⊆ D_src →
      chartActivityMeasure a D_src σ_pre V =
        floerActivityOn σ a.toData {p : a.tree.Preimage | ∃ t ∈ V, L.point p = P.total (Ψ t)})
    {D' : Set ℂ} (hD' : IsOpen D')
    {Φ' : ℂ → P'.T}
    (hΦ'_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + r')) ω Φ' D')
    (hΦ'_inj : Set.InjOn Φ' D')
    (hΦ'_prop : ∀ w ∈ D', P'.F.proj (Φ' w) = b' ∧ Φ' w ∈ NodalSmooth P')
    (hmaps : ∀ w (hw : w ∈ D'),
      fibreTransfer hpres e e' (Φ' w) (hΦ'_prop w hw).1 ∈ Ψ '' D_src) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f D' ∧
      Set.InjOn f D' ∧
      f '' D' ⊆ D_src ∧
      (∀ w (hw : w ∈ D'), Ψ (f w) = fibreTransfer hpres e e' (Φ' w) (hΦ'_prop w hw).1) ∧
      (∀ (i : Fin (2 + r')) (z_m : ℂ), z_m ∈ D_src →
        P'.F.mark i b' ∉ Φ' '' D' →
        (P.realise b (e.symm.hom (cast (congrArg (fun p => p.marked.curve.C) hpres)
          (L'.markedCurve.val.mark i)))).val = Ψ z_m →
        z_m ∉ f '' D') ∧
      (∀ (U' : Set ℂ), IsOpen U' → U' ⊆ D' →
        floerActivityOn σ a.toData
          {p : a.tree.Preimage | ∃ w ∈ U', L'.point p = P'.total (Φ' w)} =
        chartActivityMeasure a D_src σ_pre (f '' U')) := by
  classical
  cases L with
  | mk pos pres y leg st =>
    cases L' with
    | mk pos' pres' y'm leg' st' =>
      dsimp only at hpres
      subst hpres
      let L₀ : FloerAuxMarks a.tree r := ⟨pos, pres', y, leg, st⟩
      let L₀' : FloerAuxMarks a.tree r' := ⟨pos', pres', y'm, leg', st'⟩
      obtain ⟨σ', hσ'_hol, hσ'_inj, hσ'_ν⟩ :=
        exists_lift P' hP' b' Φ' D' hD' hΦ'_hol hΦ'_inj hΦ'_prop
      let γ : (P'.geom.norm b').surface.carrier → (P.geom.norm b).surface.carrier :=
        fun u => P.norm b (e.symm.lift (e'.lift ((P'.norm b').symm u)))
      have hγ_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω γ :=
        (P.norm b).contMDiff.comp
          (e.symm.lift.contMDiff.comp (e'.lift.contMDiff.comp (P'.norm b').symm.contMDiff))
      let g_tot : ℂ → P.T := fun w => ((P.geom.norm b).ν (γ (σ' w))).val
      have hg_eq : ∀ w (hw : w ∈ D'), g_tot w = fibreTransfer (L := L₀) (L' := L₀') rfl e e' (Φ' w) (hΦ'_prop w hw).1 := by
        intro w hw
        have h1 : P'.realise b' ((P'.obj b').val.curve.ν ((P'.norm b').symm (σ' w))) =
            ⟨Φ' w, (hΦ'_prop w hw).1⟩ := by
          rw [P'.descent, (P'.norm b').apply_symm_apply]
          exact Subtype.ext (hσ'_ν w hw)
        have h2 : (P'.obj b').val.curve.ν ((P'.norm b').symm (σ' w)) =
            (P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hw).1⟩ := by
          rw [← h1, (P'.realise b').symm_apply_apply]
        have h3 : ((P.geom.norm b).ν (γ (σ' w))).val =
            (P.realise b ((P.obj b).val.curve.ν (e.symm.lift (e'.lift ((P'.norm b').symm (σ' w)))))).val := by
          change ((P.geom.norm b).ν (P.norm b _)).val = _
          rw [← P.descent]
        rw [show g_tot w = ((P.geom.norm b).ν (γ (σ' w))).val from rfl, h3, ← e.symm.hom_ν]
        erw [← e'.hom_ν]
        rw [h2]
        rfl
      let f : ℂ → ℂ := fun w => τ (g_tot w)
      have hf_img : ∀ w (hw : w ∈ D'), f w ∈ D_src ∧
          Ψ (f w) = fibreTransfer (L := L₀) (L' := L₀') rfl e e' (Φ' w) (hΦ'_prop w hw).1 := by
        intro w hw
        obtain ⟨z, hz, hΨz⟩ := hmaps w hw
        have hfw : f w = z := by
          simp only [f, hg_eq w hw, ← hΨz]
          exact (hΨ_prop z hz).2.2.2
        rw [hfw]
        exact ⟨hz, hΨz⟩
      have hf_sub : f '' D' ⊆ D_src := by
        rintro _ ⟨w, hw, rfl⟩
        exact (hf_img w hw).1
      have hg_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + r)) ω g_tot D' :=
        (hP b).comp_contMDiffOn (hγ_hol.comp_contMDiffOn hσ'_hol)
      have hg_W : Set.MapsTo g_tot D' W := by
        intro w hw
        rw [hg_eq w hw]
        obtain ⟨z, hz, hΨz⟩ := hmaps w hw
        rw [← hΨz]
        exact (hΨ_prop z hz).2.2.1
      have hf_mdiff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f D' :=
        hτ_hol.comp hg_hol hg_W
      have hf_diff : DifferentiableOn ℂ f D' := fun w hw =>
        ((hf_mdiff w hw).mdifferentiableWithinAt (by decide)).differentiableWithinAt
      have hf_inj : Set.InjOn f D' := by
        intro w₁ hw₁ w₂ hw₂ heq
        have h1 : fibreTransfer (L := L₀) (L' := L₀') rfl e e' (Φ' w₁) (hΦ'_prop w₁ hw₁).1 =
            fibreTransfer (L := L₀) (L' := L₀') rfl e e' (Φ' w₂) (hΦ'_prop w₂ hw₂).1 := by
          rw [← (hf_img w₁ hw₁).2, ← (hf_img w₂ hw₂).2, heq]
        exact hΦ'_inj hw₁ hw₂ (fibreTransfer_injective (L := L₀) (L' := L₀') rfl e e' _ _ h1)
      refine ⟨f, hf_diff, hf_inj, hf_sub, fun w hw => (hf_img w hw).2, ?_, ?_⟩
      · intro i z_m _ homit hmark hmem
        obtain ⟨w, hw, hfw⟩ := hmem
        have hproj_m : P'.F.proj (P'.F.mark i b') = b' := by
          rw [← P'.mark b' i]
          exact (P'.realise b' _).property
        have h1 : fibreTransfer (L := L₀) (L' := L₀') rfl e e' (Φ' w) (hΦ'_prop w hw).1 =
            fibreTransfer (L := L₀) (L' := L₀') rfl e e' (P'.F.mark i b') hproj_m := by
          rw [← (hf_img w hw).2, hfw, ← hmark, fibreTransfer_mark (L := L₀) (L' := L₀') rfl e e' i hproj_m]
        have h2 : Φ' w = P'.F.mark i b' :=
          fibreTransfer_injective (L := L₀) (L' := L₀') rfl e e' _ _ h1
        exact homit ⟨w, hw, h2⟩
      · intro U' hU' hU'sub
        have hfU'_open : IsOpen (f '' U') :=
          isOpen_image_of_differentiableOn_injOn hU' (hf_diff.mono hU'sub) (hf_inj.mono hU'sub)
        have hfU'_sub : f '' U' ⊆ D_src := (Set.image_mono hU'sub).trans hf_sub
        rw [hσ_eq (f '' U') hfU'_open.measurableSet hfU'_sub]
        congr 1
        ext p
        constructor
        · rintro ⟨w, hw, hpw⟩
          have hwD' : w ∈ D' := hU'sub hw
          refine ⟨f w, ⟨w, hw, rfl⟩, ?_⟩
          have htot' : P'.total (Φ' w) =
              intoUniversal L₀'.markedCurve (e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)) := by
            rw [total_eq P' (Φ' w) b' (hΦ'_prop w hwD').1]
            exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r')))
              ⟨e'.hom, ⟨e', rfl⟩, e'.hom_mark, rfl⟩
          have hC_eq : pres'.curve.symm (a.tree.curveMk p) =
              e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩) :=
            intoUniversal_injective_of_trivial_stab L₀'.markedCurve P' b' hstab' e' (hpw.trans htot')
          change intoUniversal L₀.markedCurve (pres'.curve.symm (a.tree.curveMk p)) = P.total (Ψ (f w))
          rw [hC_eq, (hf_img w hwD').2]
          unfold fibreTransfer
          rw [total_realise]
          symm
          exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
            ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, e.hom.apply_symm_apply _⟩
        · rintro ⟨z, ⟨w, hw, rfl⟩, hpw⟩
          have hwD' : w ∈ D' := hU'sub hw
          refine ⟨w, hw, ?_⟩
          have htot : P.total (Ψ (f w)) =
              intoUniversal L₀.markedCurve (e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩)) := by
            rw [(hf_img w hwD').2]
            unfold fibreTransfer
            rw [total_realise]
            exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
              ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, e.hom.apply_symm_apply _⟩
          have hC_eq : pres'.curve.symm (a.tree.curveMk p) =
              e'.hom ((P'.realise b').symm ⟨Φ' w, (hΦ'_prop w hwD').1⟩) :=
            intoUniversal_injective_of_trivial_stab L₀.markedCurve P b hstab e (hpw.trans htot)
          change intoUniversal L₀'.markedCurve (pres'.curve.symm (a.tree.curveMk p)) = P'.total (Φ' w)
          rw [hC_eq, total_eq P' (Φ' w) b' (hΦ'_prop w hwD').1]
          symm
          exact Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r')))
            ⟨e'.hom, ⟨e', rfl⟩, e'.hom_mark, rfl⟩

/-- If `O' ⊆ P'.T` is an open neighborhood of `y'_0` with `P'.total y'_0 = p` and the activity over
`P'.total '' O'` is eventually `≤ C` along a subsequence `φ'`, then `concentration S'' p ≤ C`. -/
lemma concentration_le_of_open_bound
    (S'' : FloerMarkedSeq D x)
    {P' : CurvePatch 0 (2 + S''.r)}
    (hto' : letI := D.curves.points 0 (2 + S''.r); IsOpenMap P'.total)
    {y'_0 : P'.T} {p : DM.PointedClasses 0 (2 + S''.r)} (hy'_tot : P'.total y'_0 = p)
    {O' : Set P'.T} (hO'_open : IsOpen O') (hy'_mem : y'_0 ∈ O')
    {φ' : ℕ → ℕ} (hφ' : StrictMono φ')
    {C : ℝ≥0∞}
    (hbound : ∀ᶠ m in atTop,
      floerActivityOn σ (S''.rep (φ' m)).1.2.toData
        {w : (S''.rep (φ' m)).1.2.tree.Preimage | (S''.L (φ' m)).point w ∈ P'.total '' O'} ≤ C) :
    concentration S'' p ≤ C := by
  letI : MetricSpace (DM.PointedClasses 0 (2 + S''.r)) := D.curves.points 0 (2 + S''.r)
  have hU_open : IsOpen (P'.total '' O') := hto' O' hO'_open
  have hp_mem : p ∈ P'.total '' O' := ⟨y'_0, hy'_mem, hy'_tot⟩
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hU_open p hp_mem
  have hle_base : concentration S'' p ≤
      liminf (ballActivity S'' p δ) atTop := iInf₂_le δ hδ
  refine hle_base.trans ?_
  refine liminf_le_of_frequently_le' ?_
  rw [Filter.frequently_atTop]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  intro M₀
  let m := max M₀ N
  refine ⟨φ' m, le_trans (le_max_left M₀ N) (hφ'.id_le m), ?_⟩
  exact (floerActivityOn_mono _ fun w hw => hball_sub hw).trans (hN m (le_max_right M₀ N))

/-- Any open neighborhood `U` of `y0` (with `P.total y0 = q₀`) eventually captures at least
`ENNReal.ofReal (m₀ - ε)` activity along any concentration-stabilized subsequence `φ`. -/
lemma eventually_activity_ge_of_open_nhds
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)}
    (hstab_q₀ : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ),
      concentration (subSeq S₀ ψ hψ) q₀ = concentration S₀ q₀)
    (hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    {P : CurvePatch 0 (2 + S₀.r)}
    (hto : letI := D.curves.points 0 (2 + S₀.r); IsOpenMap P.total)
    {y0 : P.T} (hy0_tot : P.total y0 = q₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {U : Set P.T} (hU : IsOpen U) (hy0U : y0 ∈ U)
    {ε : ℝ} (hε : 0 < ε) (hm₀_pos : 0 < (concentration S₀ q₀).toReal) :
    ∀ᶠ m in atTop,
      ENNReal.ofReal ((concentration S₀ q₀).toReal - ε) ≤
        floerActivityOn σ (S₀.rep (φ m)).1.2.toData
          {w : (S₀.rep (φ m)).1.2.tree.Preimage | (S₀.L (φ m)).point w ∈ P.total '' U} := by
  letI : MetricSpace (DM.PointedClasses 0 (2 + S₀.r)) := D.curves.points 0 (2 + S₀.r)
  have hopen : IsOpen (P.total '' U) := hto U hU
  have hmem : q₀ ∈ P.total '' U := ⟨y0, hy0U, hy0_tot⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen q₀ hmem
  have hlt : ENNReal.ofReal ((concentration S₀ q₀).toReal - ε) <
      concentration (subSeq S₀ φ hφ) q₀ := by
    rw [hstab_q₀ φ hφ]
    calc ENNReal.ofReal ((concentration S₀ q₀).toReal - ε)
        < ENNReal.ofReal (concentration S₀ q₀).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hm₀_pos).mpr (by linarith)
      _ = concentration S₀ q₀ := ENNReal.ofReal_toReal hq₀_lt_top
  have hlt_li : ENNReal.ofReal ((concentration S₀ q₀).toReal - ε) <
      liminf (ballActivity (subSeq S₀ φ hφ) q₀ δ) atTop :=
    lt_of_lt_of_le hlt (iInf₂_le δ hδ)
  have hev := Filter.eventually_lt_of_lt_liminf hlt_li
  filter_upwards [hev] with m hm
  exact hm.le.trans (floerActivityOn_mono _ fun w hw => hball hw)

omit [FiniteDimensional ℝ E] in
/-- Given `S₀`, `q₀`, and `ε > 0`, there exist `δ > 0` and a subsequence `φ` such that
`ballActivity S₀ q₀ δ (φ m) ≤ ENNReal.ofReal ((concentration S₀ q₀).toReal + ε)` for all `m`. -/
lemma exists_ballActivity_upper_subseq
    (S₀ : FloerMarkedSeq D x)
    {q₀ : DM.PointedClasses 0 (2 + S₀.r)} (hq₀_lt_top : concentration S₀ q₀ ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (φ : ℕ → ℕ), 0 < δ ∧ StrictMono φ ∧
      ∀ m, ballActivity S₀ q₀ δ (φ m) ≤
        ENNReal.ofReal ((concentration S₀ q₀).toReal + ε) := by
  have hlt : concentration S₀ q₀ < ENNReal.ofReal ((concentration S₀ q₀).toReal + ε) := by
    calc concentration S₀ q₀
        = ENNReal.ofReal (concentration S₀ q₀).toReal := (ENNReal.ofReal_toReal hq₀_lt_top).symm
      _ < ENNReal.ofReal ((concentration S₀ q₀).toReal + ε) :=
          (ENNReal.ofReal_lt_ofReal_iff
            (by linarith [ENNReal.toReal_nonneg (a := concentration S₀ q₀)])).mpr (by linarith)
  have hex : ∃ δ : ℝ, 0 < δ ∧ liminf (ballActivity S₀ q₀ δ) atTop <
      ENNReal.ofReal ((concentration S₀ q₀).toReal + ε) := by
    by_contra hno
    push_neg at hno
    have hge : ENNReal.ofReal ((concentration S₀ q₀).toReal + ε) ≤ concentration S₀ q₀ :=
      le_iInf fun δ => le_iInf fun hδ => hno δ hδ
    exact not_lt_of_ge hge hlt
  obtain ⟨δ, hδ, hli⟩ := hex
  have hfreq : ∃ᶠ m in atTop,
      ballActivity S₀ q₀ δ m < ENNReal.ofReal ((concentration S₀ q₀).toReal + ε) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hli
  obtain ⟨φ, hφ, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨δ, φ, hδ, hφ, fun m => (hφ_lt m).le⟩

end FibreTransfer

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.PatchLift
end
