import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceAddMark
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget

/-!
# Genus-0 universal curve forgetful, reordering, and add-mark maps

Specializes `ChoiceForget`, `GromovSeparated.Forget`, and `ChoiceAddMark` to genus `0` using
strictly the genus-0 hypotheses of `Genus0DMData C A` and `GW.ContinuousFibres C` (never requiring
higher-genus Deligne–Mumford metrics or charts, and never permuting the two Floer marked points
`0, 1`):
1. `forget_last_genus0`: continuous map `PointedClasses 0 (2 + r + 1) → PointedClasses 0 (2 + r)`
   realizing forgetting the last auxiliary mark (`0 < r`).
2. `reorder_aux_genus0`: continuous map `PointedClasses 0 (2 + r + s) → PointedClasses 0 (2 + r + s)`
   realizing permuting the last `s` auxiliary marks (`2 + r + s > 2`).
3. `exists_forget_first_aux_genus0`: continuous map
   `F : PointedClasses 0 ((2 + r) + r') → PointedClasses 0 (2 + r')` (`0 < r`, `0 < r'`)
   realizing `keepSecondAuxEmb r r' : Fin (2 + r') ↪ Fin ((2 + r) + r')` (keeping marks `0, 1`
   and the last `r'` marks, forgetting the `r` middle auxiliary marks).
4. `addMark_genus0`: given a rigid `(0, 2 + r)`-curve `P` (`0 < r`) and a smooth unmarked point
   `y`, approximating sequences `z j → y` are eventually smooth unmarked, and adding `z j`
   preserves convergence in `PointedClasses 0 (2 + r + 1)`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

open scoped Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

/-! ### 1. Local helpers mirroring `ChoiceForget` and `ChoiceAddMark` at `g = 0` -/

private def isoOfEq0 {n : ℕ} {A B : MarkedCurve 0 n} (h : A = B) : MarkedCurve.Iso A B :=
  h ▸ MarkedCurve.Iso.refl A

private theorem isoOfEq0_hom {n : ℕ} {A B : MarkedCurve 0 n} (h : A = B) (x : A.curve.C) :
    (isoOfEq0 h).hom x = cast (congrArg (fun M : MarkedCurve 0 n => M.curve.C) h) x := by
  cases h; rfl

private theorem contractionOfEq0 {n : ℕ} {A A' B : MarkedCurve 0 n}
    (h : A = A') {c : A'.curve.C → B.curve.C} (hc : Contraction A' B c) :
    Contraction A B (fun x => c (cast (congrArg (fun M : MarkedCurve 0 n => M.curve.C) h) x)) := by
  cases h; exact hc

private theorem lastSection_addMark0 {C : CurveMetrics} {n : ℕ} (hn : stableRange 0 n)
    (e : letI := C.curves 0 (n + 1); letI := C.points 0 n;
      StableClasses 0 (n + 1) ≃ₜ PointedClasses 0 n)
    (he : ∀ (A : StableMarked 0 (n + 1)) (s : Stabilization (n := n) (r := 1) A.val),
      e (DMcoarsePoint _ A) = Quotient.mk _ (lastImage A s) ∧
      UniversalCurve.coarseProjQuot _ (e (DMcoarsePoint _ A)) = DMcoarsePoint _ s.target)
    (Γ : StableMarked 0 n) (w : Γ.val.curve.C)
    (hw : w ∉ Γ.val.curve.nodes) (hwm : w ∉ Set.range Γ.val.mark) :
    e (DMcoarsePoint _ ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩) = intoUniversal Γ w := by
  let Γ' : StableMarked 0 (n + 1) := ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩
  have hdrop : dropAux (n := n) (r := 1) Γ'.val = Γ.val := Remark.dropAux_addMark Γ w hw hwm
  let s : Stabilization (n := n) (r := 1) Γ'.val :=
    { range_ok := hn
      target := Γ
      contract := (isoOfEq0 hdrop).hom
      contracts := Contraction.iso (isoOfEq0 hdrop) }
  rw [(he Γ' s).1]
  show intoUniversal Γ ((isoOfEq0 hdrop).hom (Γ'.val.mark (Fin.last n))) = intoUniversal Γ w
  rw [isoOfEq0_hom hdrop, Remark.addMark_mark_last Γ w hw hwm]
  rfl

/-! ### 2. Forgetting the last auxiliary mark and permuting auxiliary marks at `g = 0` -/

theorem forget_last_genus0 {C : CurveMetrics} {A : CurveCharts}
    (hData : Genus0DMData C A) (r : ℕ) (hr : stableRange 0 (2 + r)) :
    ∃ G : PointedClasses 0 ((2 + r) + 1) → PointedClasses 0 (2 + r),
      (letI := C.points 0 ((2 + r) + 1); letI := C.points 0 (2 + r); Continuous G) ∧
      ∀ (B : StableMarked 0 ((2 + r) + 1))
        (s : Stabilization (n := 2 + r) (r := 1) B.val) (w : B.val.curve.C),
        G (intoUniversal B w) = intoUniversal s.target (s.contract w) := by
  have hr1 : stableRange 0 (2 + (r + 1)) := by unfold stableRange at hr ⊢; omega
  have hr2 : stableRange 0 (2 + r + 2) := by unfold stableRange at hr ⊢; omega
  have hlsc_k : lastSectionComparison C 0 (2 + r) := hData.lastSection r hr
  have hlsc_k1 : lastSectionComparison C 0 ((2 + r) + 1) := hData.lastSection (r + 1) hr1
  have hatlas_k1 : atlasComparison C (A 0 ((2 + r) + 1) hr1) := hData.atlas (r + 1) hr1
  letI : MetricSpace (StableClasses 0 ((2 + r) + 1)) := C.curves 0 ((2 + r) + 1)
  letI : MetricSpace (StableClasses 0 ((2 + r) + 2)) := C.curves 0 ((2 + r) + 2)
  letI : MetricSpace (PointedClasses 0 (2 + r)) := C.points 0 (2 + r)
  letI : MetricSpace (PointedClasses 0 ((2 + r) + 1)) := C.points 0 ((2 + r) + 1)
  obtain ⟨ek, hek⟩ := hlsc_k
  obtain ⟨ek1, hek1⟩ := hlsc_k1
  have hproj_cont : Continuous (UniversalCurve.coarseProjQuot (markedRelation 0 ((2 + r) + 1))) :=
    hatlas_k1.2.2.2.2.1
  have hswap_cont :
      Continuous (reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1)) :=
    hData.reorder r 2 (Equiv.swap (0 : Fin 2) 1) hr2
  let G : PointedClasses 0 ((2 + r) + 1) → PointedClasses 0 (2 + r) := fun x =>
    ek (UniversalCurve.coarseProjQuot (markedRelation 0 ((2 + r) + 1))
      (ek1 (reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1) (ek1.symm x))))
  have hG_cont : Continuous G :=
    ek.continuous.comp (hproj_cont.comp (ek1.continuous.comp (hswap_cont.comp ek1.symm.continuous)))
  refine ⟨G, hG_cont, fun B s => ?_⟩
  have hu_cont : Continuous (fun w : B.val.curve.C => G (intoUniversal B w)) :=
    hG_cont.comp (hData.continuousFibres0 (r + 1) hr1 B)
  have hv_cont : Continuous (fun w : B.val.curve.C => intoUniversal s.target (s.contract w)) :=
    (hData.continuousFibres0 r hr s.target).comp (Collapse.contraction_isQuotientMap s.contracts).continuous
  have heq : (fun w : B.val.curve.C => G (intoUniversal B w)) =
      (fun w : B.val.curve.C => intoUniversal s.target (s.contract w)) := by
    apply Continuous.ext_on (Dense.proved 0 ((2 + r) + 1) B.val).1 hu_cont hv_cont
    intro w ⟨hw, hwm⟩
    let B' : StableMarked 0 ((2 + r) + 2) := ⟨addMark B w hw hwm, stable_addMark B w hw hwm⟩
    have hek1_B' : ek1 (DMcoarsePoint _ B') = intoUniversal B w :=
      lastSection_addMark0 hr1 ek1 hek1 B w hw hwm
    have hsymm : ek1.symm (intoUniversal B w) = DMcoarsePoint _ B' := by
      rw [← hek1_B', ek1.symm_apply_apply]
    let Bsw : StableMarked 0 ((2 + r) + 2) :=
      reindexStable (n := 2 + r) (r := 2) B' (Equiv.swap (0 : Fin 2) 1)
    have hG_eval : G (intoUniversal B w) =
        ek (UniversalCurve.coarseProjQuot (markedRelation 0 ((2 + r) + 1)) (ek1 (DMcoarsePoint _ Bsw))) := by
      show ek (UniversalCurve.coarseProjQuot (markedRelation 0 ((2 + r) + 1))
        (ek1 (reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1)
          (ek1.symm (intoUniversal B w))))) = _
      rw [hsymm]; rfl
    dsimp only
    rw [hG_eval]
    let hy : legalMarks B.val.curve.ν (newLabels (n := 2 + r) (ℓ := 1) (r := 1) B.val ![w]) :=
      Remark.remarkLegal B.val w hw hwm
    let R : MarkedCurve 0 ((2 + r) + 1) := remarkCurve (n := 2 + r) (ℓ := 1) (r := 1) B.val ![w] hy
    have hdrop_sw : dropAux (n := (2 + r) + 1) (r := 1) Bsw.val = R :=
      Remark.dropAux_reindex_swap_addMark B w hw hwm
    by_cases hst : IsStable (markedRelation 0 (2 + r)) (dropAux (n := 2 + r) (r := 1) B.val)
    · have hwm_drop : w ∉ Set.range (dropAux (n := 2 + r) (r := 1) B.val).mark :=
        fun ⟨a, ha⟩ => hwm ⟨Fin.castAdd 1 a, ha⟩
      have hR_eq : R = addMark ⟨dropAux (n := 2 + r) (r := 1) B.val, hst⟩ w hw hwm_drop :=
        Remark.remarkCurve_eq_addMark B.val hst w hw hwm_drop hy
      have hR_st : IsStable (markedRelation 0 ((2 + r) + 1)) R := by
        rw [hR_eq]
        exact stable_addMark ⟨dropAux (n := 2 + r) (r := 1) B.val, hst⟩ w hw hwm_drop
      let Rst : StableMarked 0 ((2 + r) + 1) := ⟨R, hR_st⟩
      let t : Stabilization (n := (2 + r) + 1) (r := 1) Bsw.val :=
        { range_ok := hr1
          target := Rst
          contract := (isoOfEq0 hdrop_sw).hom
          contracts := Contraction.iso (isoOfEq0 hdrop_sw) }
      rw [(hek1 Bsw t).2]
      have hdrop_R : dropAux (n := 2 + r) (r := 1) Rst.val = dropAux (n := 2 + r) (r := 1) B.val :=
        Remark.dropAux_remarkCurve B.val w hy
      let u : Stabilization (n := 2 + r) (r := 1) Rst.val :=
        { range_ok := hr
          target := s.target
          contract := fun x => s.contract
            (cast (congrArg (fun M : MarkedCurve 0 (2 + r) => M.curve.C) hdrop_R) x)
          contracts := contractionOfEq0 hdrop_R s.contracts }
      rw [(hek Rst u).1]
      show intoUniversal s.target
        (s.contract (cast (congrArg (fun M : MarkedCurve 0 (2 + r) => M.curve.C) hdrop_R)
          (Rst.val.mark (Fin.last (2 + r))))) = intoUniversal s.target (s.contract w)
      have hlast : Rst.val.mark (Fin.last (2 + r)) = w := Remark.remarkCurve_mark_last B.val w hy
      rw [hlast]; rfl
    · have hE : ElementaryCollapse (dropAux (n := 2 + r) (r := 1) B.val)
          s.target.val s.contract (lastBranch B) :=
        (singleForgetReduction 0 (2 + r) hr B s).2 hst
      by_cases hbranch : ∃ x : B.val.curve.N, B.val.curve.ν x = w ∧ x ∈ lastBranch B
      · have hK : unstableRational (dropAux (n := 2 + r) (r := 1) B.val)
            (ConnectedComponents.mk (lastLift B)) :=
          unstable_last B (noUnstableRational_of_isStable 0 ((2 + r) + 1) B.val B.property)
            s.target.property s.contracts hst
        obtain ⟨e_mob⟩ := Mobius.proved 0 (2 + r) B hK w hy hbranch
        have hR_st : IsStable (markedRelation 0 ((2 + r) + 1)) R :=
          IsStable.congr (markedRelation 0 ((2 + r) + 1))
            (markedIso_symm (markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)) B.property
        let Rst : StableMarked 0 ((2 + r) + 1) := ⟨R, hR_st⟩
        let t : Stabilization (n := (2 + r) + 1) (r := 1) Bsw.val :=
          { range_ok := hr1
            target := Rst
            contract := (isoOfEq0 hdrop_sw).hom
            contracts := Contraction.iso (isoOfEq0 hdrop_sw) }
        rw [(hek1 Bsw t).2]
        have hRB : DMcoarsePoint (markedRelation 0 ((2 + r) + 1)) Rst =
            DMcoarsePoint (markedRelation 0 ((2 + r) + 1)) B :=
          (DMcoarsePoint_eq (markedRelation 0 ((2 + r) + 1)) Rst B).2
            (markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)
        rw [hRB, (hek B s).1]
        obtain ⟨xw, hνw, hxw_br⟩ := hbranch
        have hsame : s.contract (B.val.mark (Fin.last (2 + r))) = s.contract w :=
          (hE.1 (B.val.mark (Fin.last (2 + r))) w).2
            (Or.inr ⟨⟨lastLift B, mem_connectedComponent, lastLift_ν B⟩,
              ⟨xw, hxw_br, hνw⟩⟩)
        show intoUniversal s.target (s.contract (B.val.mark (Fin.last (2 + r)))) =
          intoUniversal s.target (s.contract w)
        rw [hsame]
      · have hw_out : ∀ x : B.val.curve.N, B.val.curve.ν x = w → x ∉ lastBranch B :=
          fun x hx hmem => hbranch ⟨x, hx, hmem⟩
        obtain ⟨hn, hm, _, hcontr⟩ := Collapse.proved.2 0 (2 + r) B s w hE hw_out hy
        let T : StableMarked 0 ((2 + r) + 1) :=
          ⟨addMark s.target (s.contract w) hn hm, stable_addMark s.target (s.contract w) hn hm⟩
        have hC_sw : (dropAux (n := (2 + r) + 1) (r := 1) Bsw.val).curve.C = R.curve.C :=
          congrArg (fun M : MarkedCurve 0 ((2 + r) + 1) => M.curve.C) hdrop_sw
        let t : Stabilization (n := (2 + r) + 1) (r := 1) Bsw.val :=
          { range_ok := hr1
            target := T
            contract := fun x => s.contract (cast hC_sw x)
            contracts := contractionOfEq0 hdrop_sw hcontr }
        rw [(hek1 Bsw t).2]
        exact lastSection_addMark0 hr ek hek s.target (s.contract w) hn hm
  exact fun w => congrFun heq w

private theorem transport_nat {P : ℕ → Prop} {a b : ℕ} (h : a = b) (ha : P a) : P b :=
  h ▸ ha

theorem reorder_aux_genus0 {C : CurveMetrics} {A : CurveCharts}
    (hData : Genus0DMData C A) (r s : ℕ) (h : stableRange 0 (2 + r + s))
    (σ : Equiv.Perm (Fin s)) :
    ∃ P : PointedClasses 0 (2 + r + s) → PointedClasses 0 (2 + r + s),
      (letI := C.points 0 (2 + r + s); Continuous P) ∧
      ∀ (q : StableMarked 0 (2 + r + s)) (w : q.val.curve.C),
        P (intoUniversal q w) = intoUniversal (reindexStable (n := 2 + r) q σ) w := by
  have hrs : stableRange 0 (2 + (r + s)) := by
    rwa [← Nat.add_assoc]
  have hrs1 : stableRange 0 (2 + r + (s + 1)) := by unfold stableRange at h ⊢; omega
  have hlsc : lastSectionComparison C 0 (2 + r + s) := by
    simpa only [Nat.add_assoc] using hData.lastSection (r + s) hrs
  letI : MetricSpace (StableClasses 0 (2 + r + s + 1)) := C.curves 0 (2 + r + s + 1)
  letI : MetricSpace (StableClasses 0 (2 + r + (s + 1))) := C.curves 0 (2 + r + (s + 1))
  letI : MetricSpace (PointedClasses 0 (2 + r + s)) := C.points 0 (2 + r + s)
  obtain ⟨e, he⟩ := hlsc
  have hperm_cont := hData.reorder r (s + 1) (Remark.permSnoc s σ) hrs1
  let P : PointedClasses 0 (2 + r + s) → PointedClasses 0 (2 + r + s) := fun x =>
    e (reorderClass (g := 0) (n := 2 + r) (r := s + 1) (Remark.permSnoc s σ) (e.symm x))
  have hP_cont : Continuous P :=
    e.continuous.comp (hperm_cont.comp e.symm.continuous)
  refine ⟨P, hP_cont, fun q => ?_⟩
  have hfib : ∀ (M : StableMarked 0 (2 + r + s)), Continuous (intoUniversal M) :=
    transport_nat (P := fun m => ∀ (M : StableMarked 0 m), letI := C.points 0 m; Continuous (intoUniversal M))
      (Nat.add_assoc 2 r s).symm (hData.continuousFibres0 (r + s) hrs)
  have hu_cont : Continuous (fun w : q.val.curve.C => P (intoUniversal q w)) :=
    hP_cont.comp (hfib q)
  have hv_cont : Continuous (fun w : q.val.curve.C =>
      intoUniversal (reindexStable (n := 2 + r) q σ) w) :=
    hfib (reindexStable (n := 2 + r) q σ)
  have heq : (fun w : q.val.curve.C => P (intoUniversal q w)) =
      (fun w : q.val.curve.C => intoUniversal (reindexStable (n := 2 + r) q σ) w) := by
    apply Continuous.ext_on (Dense.proved 0 (2 + r + s) q.val).1 hu_cont hv_cont
    intro w ⟨hw, hwm⟩
    let q' : StableMarked 0 (2 + r + s + 1) := ⟨addMark q w hw hwm, stable_addMark q w hw hwm⟩
    have he_q' : e (DMcoarsePoint _ q') = intoUniversal q w :=
      lastSection_addMark0 h e he q w hw hwm
    have hsymm : e.symm (intoUniversal q w) = DMcoarsePoint _ q' := by
      rw [← he_q', e.symm_apply_apply]
    let q'' : StableMarked 0 (2 + r + s + 1) :=
      reindexStable (n := 2 + r) (r := s + 1) q' (Remark.permSnoc s σ)
    have hP_eval : P (intoUniversal q w) = e (DMcoarsePoint _ q'') := by
      show e (reorderClass (g := 0) (n := 2 + r) (r := s + 1) (Remark.permSnoc s σ)
        (e.symm (intoUniversal q w))) = _
      rw [hsymm]; rfl
    dsimp only
    rw [hP_eval]
    have hdrop : dropAux (n := 2 + r + s) (r := 1) q''.val =
        (reindexStable (n := 2 + r) (r := s) q σ).val :=
      Remark.dropAux_reindex_permSnoc_addMark q w hw hwm σ
    let s'' : Stabilization (n := 2 + r + s) (r := 1) q''.val :=
      { range_ok := h
        target := reindexStable (n := 2 + r) (r := s) q σ
        contract := (isoOfEq0 hdrop).hom
        contracts := Contraction.iso (isoOfEq0 hdrop) }
    rw [(he q'' s'').1]
    show intoUniversal (reindexStable (n := 2 + r) q σ)
      ((isoOfEq0 hdrop).hom (q''.val.mark (Fin.last (2 + r + s)))) =
      intoUniversal (reindexStable (n := 2 + r) q σ) w
    rw [isoOfEq0_hom hdrop, Remark.reindex_permSnoc_addMark_mark_last q w hw hwm σ]
    rfl
  exact fun w => congrFun heq w

/-! ### 3. Forgetting the first `r` auxiliary marks while keeping marks `0, 1` and the last `r'` marks -/

/-- Embedding keeping the two Floer marks `0, 1` and the last `r'` auxiliary marks, forgetting
the first `r` auxiliary marks. -/
def keepSecondAuxEmb (r r' : ℕ) : Fin (2 + r') ↪ Fin ((2 + r) + r') :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.sumMap (Fin.castAddEmb r) (Function.Embedding.refl (Fin r'))).trans
      finSumFinEquiv.toEmbedding)

private theorem contraction_trans' {g m : ℕ} {A B C : MarkedCurve g m}
    {p : A.curve.C → B.curve.C} {q : B.curve.C → C.curve.C}
    (hp : Contraction A B p) (hq : Contraction B C q) :
    Contraction A C (q ∘ p) := by
  induction hp with
  | iso e => exact contraction_comp_iso e hq
  | @step A' B' C' p₁ p₂ h1 _ ih =>
    change Contraction A' C ((q ∘ p₂) ∘ p₁)
    exact Contraction.step h1 (ih hq)

private theorem realizes_comp' {C : CurveMetrics} {n₁ n₂ n₃ : ℕ}
    {ι₁ : Fin n₂ ↪ Fin n₁} {ι₂ : Fin n₃ ↪ Fin n₂}
    {F₁ : PointedClasses 0 n₁ → PointedClasses 0 n₂}
    {F₂ : PointedClasses 0 n₂ → PointedClasses 0 n₃}
    (hF₁ : Realizes C ι₁ F₁) (hF₂ : Realizes C ι₂ F₂) :
    Realizes C (ι₂.trans ι₁) (F₂ ∘ F₁) := by
  letI := C.points 0 n₁
  letI := C.points 0 n₂
  letI := C.points 0 n₃
  refine ⟨hF₂.1.comp hF₁.1, fun B => ?_⟩
  obtain ⟨T₁, t₁, ht₁_contr, ht₁_eq⟩ := hF₁.2 B
  obtain ⟨T₂, t₂, ht₂_contr, ht₂_eq⟩ := hF₂.2 T₁
  refine ⟨T₂, t₂ ∘ t₁, ?_, fun z => by rw [Function.comp_apply, ht₁_eq z, ht₂_eq (t₁ z)]; rfl⟩
  exact contraction_trans' (contraction_restrict ht₁_contr ι₂) ht₂_contr

private theorem realizes_cast_dom {C : CurveMetrics} {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    {ι : Fin m ↪ Fin n₁} {F : PointedClasses 0 n₁ → PointedClasses 0 m}
    (hF : Realizes C ι F) :
    Realizes C (ι.trans (finCongr h).toEmbedding)
      (fun x => F (cast (congrArg (PointedClasses 0) h.symm) x)) := by
  subst h
  simpa using hF

private theorem realizes_cast_step {C : CurveMetrics} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (G : PointedClasses 0 (m₁ + 1) → PointedClasses 0 m₁)
    (hG : Realizes C (Fin.castAddEmb 1 : Fin m₁ ↪ Fin (m₁ + 1)) G) :
    ∃ G' : PointedClasses 0 (m₂ + 1) → PointedClasses 0 m₂,
      Realizes C (Fin.castAddEmb 1 : Fin m₂ ↪ Fin (m₂ + 1)) G' := by
  subst h
  exact ⟨G, hG⟩

private theorem realizes_reindex_aux {C : CurveMetrics} {A : CurveCharts}
    (hData : Genus0DMData C A) (r s : ℕ) (h : stableRange 0 (2 + r + s))
    (σ : Equiv.Perm (Fin s)) :
    ∃ P : PointedClasses 0 (2 + r + s) → PointedClasses 0 (2 + r + s),
      Realizes C (auxIndex (2 + r) σ).toEmbedding P := by
  obtain ⟨P, hP_cont, hP_eq⟩ := reorder_aux_genus0 hData r s h σ
  refine ⟨P, hP_cont, fun B => ?_⟩
  refine ⟨reindexStable (n := 2 + r) B σ, id, ?_, hP_eq B⟩
  exact Contraction.iso (identIso (X := restrictMarks B.val (auxIndex (2 + r) σ).toEmbedding)
    (reindexStable (n := 2 + r) B σ).val.legal (fun _ => rfl))

private theorem exists_forget_last_k_genus0 {C : CurveMetrics} {A : CurveCharts}
    (hData : Genus0DMData C A) (r' : ℕ) (hr' : stableRange 0 (2 + r')) :
    ∀ k : ℕ, ∃ F : PointedClasses 0 ((2 + r') + k) → PointedClasses 0 (2 + r'),
      Realizes C (Fin.castAddEmb k) F := by
  intro k
  induction k with
  | zero =>
    refine ⟨id, ?_, fun B => ⟨B, id, ?_, fun _ => rfl⟩⟩
    · letI := C.points 0 ((2 + r') + 0)
      exact continuous_id
    · exact Contraction.iso (identIso (X := restrictMarks B.val (Fin.castAddEmb 0)) B.val.legal
        (fun _ => rfl))
  | succ k ih =>
    obtain ⟨F₁, hF₁⟩ := ih
    have hk : stableRange 0 (2 + (r' + k)) := by unfold stableRange at hr' ⊢; omega
    obtain ⟨G, hG_cont, hG_eq⟩ := forget_last_genus0 hData (r' + k) hk
    have hlsc : lastSectionComparison C 0 (2 + (r' + k)) := hData.lastSection (r' + k) hk
    have hG_raw : Realizes C (Fin.castAddEmb 1 : Fin (2 + (r' + k)) ↪ Fin (2 + (r' + k) + 1)) G := by
      refine ⟨hG_cont, fun B => ?_⟩
      obtain ⟨s⟩ := exists_stabilization hk hlsc B
      exact ⟨s.target, s.contract, s.contracts, fun z => hG_eq B s z⟩
    obtain ⟨G', hG_real⟩ := realizes_cast_step (Nat.add_assoc 2 r' k).symm G hG_raw
    have hcomp := realizes_comp' hG_real hF₁
    have hemb : (Fin.castAddEmb (n := 2 + r') k).trans (Fin.castAddEmb 1) =
        Fin.castAddEmb (n := 2 + r') (k + 1) := by
      ext i; simp [Fin.castAddEmb]; rfl
    rw [hemb] at hcomp
    exact ⟨F₁ ∘ G', hcomp⟩

theorem exists_forget_first_aux_genus0 {C : CurveMetrics} {A : CurveCharts}
    (hData : Genus0DMData C A) (r r' : ℕ) (hr' : stableRange 0 (2 + r')) :
    ∃ F : PointedClasses 0 ((2 + r) + r') → PointedClasses 0 (2 + r'),
      Realizes C (keepSecondAuxEmb r r') F := by
  have h1 : (2 + r) + r' = 2 + 0 + (r + r') := by omega
  have h2 : (2 + r') + r = 2 + 0 + (r + r') := by omega
  let swapSum : Fin r ⊕ Fin r' ≃ Fin r' ⊕ Fin r := Equiv.sumComm (Fin r) (Fin r')
  let e_rr' : Fin (r + r') ≃ Fin (r' + r) :=
    finSumFinEquiv.symm.trans (swapSum.trans finSumFinEquiv)
  let σ : Equiv.Perm (Fin (r + r')) :=
    e_rr'.trans (finCongr (Nat.add_comm r' r))
  have hsr : stableRange 0 (2 + 0 + (r + r')) := by unfold stableRange at hr' ⊢; omega
  obtain ⟨P, hP_real⟩ := realizes_reindex_aux hData 0 (r + r') hsr σ
  obtain ⟨Fdrop, hFdrop⟩ := exists_forget_last_k_genus0 hData r' hr' r
  have hF1 := realizes_cast_dom h2 hFdrop
  have hF2 := realizes_comp' hP_real hF1
  have hF3 := realizes_cast_dom h1.symm hF2
  have hemb : (((Fin.castAddEmb r).trans (finCongr h2).toEmbedding).trans
      (auxIndex (2 + 0) σ).toEmbedding).trans (finCongr h1.symm).toEmbedding =
      keepSecondAuxEmb r r' := by
    ext i
    obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 2) (n := r')).surjective i
    cases s with
    | inl a =>
      change ((finCongr h1.symm) ((auxIndex (2 + 0) σ)
        ((finCongr h2) (Fin.castAddEmb r (finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin r')))))).val = _
      have harg : (finCongr h2 (Fin.castAddEmb r (finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin r')))) =
          finSumFinEquiv (Sum.inl (finCongr (by omega) a) : Fin (2 + 0) ⊕ Fin (r + r')) := by
        apply Fin.ext; simp [Fin.castAddEmb]
      rw [harg, auxIndex_apply]
      simp [keepSecondAuxEmb, Function.Embedding.sumMap]
    | inr b =>
      change ((finCongr h1.symm) ((auxIndex (2 + 0) σ)
        ((finCongr h2) (Fin.castAddEmb r (finSumFinEquiv (Sum.inr b : Fin 2 ⊕ Fin r')))))).val = _
      let j_in : Fin (r + r') :=
        finCongr (Nat.add_comm r' r) (finSumFinEquiv (Sum.inl b : Fin r' ⊕ Fin r))
      have harg : (finCongr h2 (Fin.castAddEmb r (finSumFinEquiv (Sum.inr b : Fin 2 ⊕ Fin r')))) =
          finSumFinEquiv (Sum.inr j_in : Fin (2 + 0) ⊕ Fin (r + r')) := by
        apply Fin.ext; simp [Fin.castAddEmb, j_in]
      rw [harg, auxIndex_apply]
      have hσ : σ.symm j_in = finSumFinEquiv (Sum.inr b : Fin r ⊕ Fin r') := by
        simp [σ, j_in, e_rr', swapSum]
      have haux_rhs : finSumFinEquiv
          (((Equiv.refl (Fin (2 + 0))).sumCongr σ.symm) (Sum.inr j_in)) =
          finSumFinEquiv (Sum.inr (σ.symm j_in) : Fin (2 + 0) ⊕ Fin (r + r')) := rfl
      rw [haux_rhs, hσ]
      simp [keepSecondAuxEmb, Function.Embedding.sumMap]
      omega
  rw [hemb] at hF3
  exact ⟨_, hF3⟩

/-! ### 4. Genus-0 `addMark` preservation (specializing `ChoiceAddMark.proved`) -/

private def addMarkStab0 {m : ℕ} (hm : stableRange 0 m)
    (Γ : StableMarked 0 m) (x : Γ.val.curve.C)
    (hx : x ∉ Γ.val.curve.nodes) (hxm : x ∉ Set.range Γ.val.mark) :
    Stabilization (n := m) (r := 1) (addMark Γ x hx hxm) :=
  let e : MarkedCurve.Iso (dropAux (n := m) (r := 1) (addMark Γ x hx hxm)) Γ.val :=
    { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) Γ.val.curve.N ω
      hom := Equiv.refl Γ.val.curve.C
      hom_ν := fun _ => rfl
      hom_mark := fun i => by
        change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x i.castSucc = Γ.val.mark i
        rw [Fin.snoc_castSucc] }
  { range_ok := hm
    target := Γ
    contract := ⇑(Equiv.refl Γ.val.curve.C)
    contracts := Contraction.iso e }

private theorem total_realise0 {m : ℕ} (P : CurvePatch 0 m) (b : P.B)
    (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val = intoUniversal (P.obj b) x := by
  have h : ∀ (b' : P.B) (_ : b' = b) (q : P.F.fibre b') (_ : q.val = (P.realise b x).val),
      Quotient.mk (UniversalCurve.setoid (markedRelation 0 m))
        ⟨P.obj b', (P.realise b').symm q⟩ = intoUniversal (P.obj b) x := by
    intro b' hb q hq
    subst hb
    have hq' : q = P.realise b' x := Subtype.ext hq
    rw [hq', (P.realise b').symm_apply_apply]; rfl
  exact h (P.F.proj (P.realise b x).val) (P.realise b x).property ⟨(P.realise b x).val, rfl⟩ rfl

theorem eventually_smooth_unmarked_genus0 {C : CurveMetrics} {A : CurveCharts}
    (hData : Genus0DMData C A) (r : ℕ) (hr : stableRange 0 (2 + r))
    (p : StableMarked 0 (2 + r)) (y : p.val.curve.C)
    (hy : y ∉ p.val.curve.nodes) (hym : y ∉ Set.range p.val.mark)
    (c : ℕ → StableMarked 0 (2 + r)) (z : ∀ j, (c j).val.curve.C)
    (hz_tend : letI := C.points 0 (2 + r);
      Tendsto (fun j => intoUniversal (c j) (z j)) atTop (𝓝 (intoUniversal p y))) :
    ∀ᶠ j in atTop, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark := by
  letI : MetricSpace (StableClasses 0 (2 + r)) := C.curves 0 (2 + r)
  letI : MetricSpace (PointedClasses 0 (2 + r)) := C.points 0 (2 + r)
  obtain ⟨_, _, _, _, _, hpatches, _, _⟩ := hData.atlas r hr
  let P := A 0 (2 + r) hr (DMcoarsePoint _ p)
  obtain ⟨⟨b₀, hb₀⟩, hpt⟩ := hpatches (DMcoarsePoint _ p)
  have hopen_total : IsOpenMap P.total := hpt.2.2.2.1
  letI : T2Space P.T := P.geom.total_hausdorff
  obtain ⟨e₀, he₀_iso, _⟩ := Quotient.exact hb₀
  obtain ⟨u₀, _⟩ := iso_mem_iff.mp he₀_iso
  let e : MarkedCurve.Iso p.val (P.obj b₀).val := u₀.symm
  let S : Set P.T :=
    P.F.smoothLocus 𝓘(ℝ, BaseModel 0 (2 + r)) 𝓘(ℝ, TotalModel 0 (2 + r)) ∩
    ⋂ i : Fin (2 + r), {t : P.T | t ≠ P.F.mark i (P.F.proj t)}
  have hS_open : IsOpen S := by
    refine P.geom.open_smooth.inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_ne_fun continuous_id ((P.F.mark_continuous i).comp P.F.proj_continuous)
  let q₀ : P.F.fibre b₀ := P.realise b₀ (e.hom y)
  have ht₀_mem : q₀.val ∈ S := by
    refine ⟨?_, Set.mem_iInter.mpr fun i => ?_⟩
    · by_contra hnot
      obtain ⟨a₁, a₂, hne, htwo⟩ := (P.geom.norm b₀).two_lifts q₀ hnot
      have ha₁ : (P.geom.norm b₀).ν a₁ = q₀ := (htwo a₁).mpr (Or.inl rfl)
      have ha₂ : (P.geom.norm b₀).ν a₂ = q₀ := (htwo a₂).mpr (Or.inr rfl)
      let u₁ : p.val.curve.N := e.lift.symm ((P.norm b₀).symm a₁)
      let u₂ : p.val.curve.N := e.lift.symm ((P.norm b₀).symm a₂)
      have hu_ne : u₁ ≠ u₂ := fun h => hne <| by
        have h1 := congrArg (fun x => P.norm b₀ (e.lift x)) h
        simpa [u₁, u₂] using h1
      have hν₁ : p.val.curve.ν u₁ = y := by
        apply e.hom.injective; apply (P.realise b₀).injective
        rw [e.hom_ν u₁, P.descent b₀ (e.lift u₁)]; simpa [u₁, q₀] using ha₁
      have hν₂ : p.val.curve.ν u₂ = y := by
        apply e.hom.injective; apply (P.realise b₀).injective
        rw [e.hom_ν u₂, P.descent b₀ (e.lift u₂)]; simpa [u₂, q₀] using ha₂
      exact hy ⟨u₁, u₂, hu_ne, hν₁, hν₂⟩
    · intro hEq
      have hproj : P.F.proj q₀.val = b₀ := q₀.property
      rw [hproj, ← P.mark b₀ i] at hEq
      have heq_y : e.hom y = (P.obj b₀).val.mark i := (P.realise b₀).injective (Subtype.ext hEq)
      rw [← e.hom_mark i] at heq_y
      exact hym ⟨i, (e.hom.injective heq_y).symm⟩
  have htot₀ : P.total q₀.val = intoUniversal p y := by
    rw [total_realise0 P b₀ (e.hom y)]
    exact Quotient.sound ⟨e.symm.hom, ⟨e.symm, rfl⟩, e.symm.hom_mark, e.hom.symm_apply_apply y⟩
  have hW_nhds : P.total '' S ∈ 𝓝 (intoUniversal p y) :=
    (hopen_total S hS_open).mem_nhds ⟨q₀.val, ht₀_mem, htot₀⟩
  filter_upwards [hz_tend hW_nhds] with j hj
  obtain ⟨t, htS, htot⟩ := hj
  let b : P.B := P.F.proj t
  let x₀ : (P.obj b).val.curve.C := (P.realise b).symm ⟨t, rfl⟩
  have hreal : (P.realise b x₀).val = t :=
    congrArg Subtype.val ((P.realise b).apply_symm_apply ⟨t, rfl⟩)
  obtain ⟨e₁, he₁_iso, _, he₁_pt⟩ := Quotient.exact htot
  obtain ⟨u₁, hu₁⟩ := iso_mem_iff.mp he₁_iso
  let e' : MarkedCurve.Iso (c j).val (P.obj b).val := u₁.symm
  have he'_z : e'.hom (z j) = x₀ := by
    show u₁.hom.symm (z j) = x₀
    have h1 : u₁.hom x₀ = z j := by rw [hu₁]; exact he₁_pt
    rw [← h1]; exact u₁.hom.symm_apply_apply x₀
  refine ⟨?_, ?_⟩
  · rintro ⟨a₁, a₂, hne, hν₁, hν₂⟩
    have hsmooth : (P.realise b x₀).val ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel 0 (2 + r))
        𝓘(ℝ, TotalModel 0 (2 + r)) := by rw [hreal]; exact htS.1
    have hν₁' : (P.geom.norm b).ν (P.norm b (e'.lift a₁)) = P.realise b x₀ := by
      rw [← P.descent b (e'.lift a₁), ← e'.hom_ν a₁, hν₁, he'_z]
    have hν₂' : (P.geom.norm b).ν (P.norm b (e'.lift a₂)) = P.realise b x₀ := by
      rw [← P.descent b (e'.lift a₂), ← e'.hom_ν a₂, hν₂, he'_z]
    have hsm' : ((P.geom.norm b).ν (P.norm b (e'.lift a₁))).val ∈
        P.F.smoothLocus 𝓘(ℝ, BaseModel 0 (2 + r)) 𝓘(ℝ, TotalModel 0 (2 + r)) := by
      rw [hν₁']; exact hsmooth
    have heq_n := (P.geom.norm b).unique_lift _ _ hsm' (hν₁'.trans hν₂'.symm)
    exact hne (e'.lift.injective ((P.norm b).injective heq_n))
  · rintro ⟨i, hi⟩
    have hmark_t := Set.mem_iInter.mp htS.2 i
    apply hmark_t
    show t = P.F.mark i (P.F.proj t)
    change t = P.F.mark i b
    rw [← hreal, ← P.mark b i]
    congr 1
    rw [← he'_z, ← hi, e'.hom_mark i]

theorem addMark_genus0 {C : CurveMetrics} {A : CurveCharts}
    (hData : Genus0DMData C A) (r : ℕ) (hr : stableRange 0 (2 + r))
    (p : StableMarked 0 (2 + r))
    (hRig : Subsingleton (automorphismGroup (markedRelation 0 (2 + r)) p.val))
    (y v : p.val.curve.C) (hy : y ∉ p.val.curve.nodes) (hym : y ∉ Set.range p.val.mark)
    (c : ℕ → StableMarked 0 (2 + r)) (z w : ∀ j, (c j).val.curve.C)
    (hz_tend : letI := C.points 0 (2 + r);
      Tendsto (fun j => intoUniversal (c j) (z j)) atTop (𝓝 (intoUniversal p y)))
    (hw_tend : letI := C.points 0 (2 + r);
      Tendsto (fun j => intoUniversal (c j) (w j)) atTop (𝓝 (intoUniversal p v))) :
    (∀ᶠ j in atTop, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark) ∧
    (∀ hz : ∀ j, z j ∉ (c j).val.curve.nodes ∧ z j ∉ Set.range (c j).val.mark,
      letI := C.points 0 ((2 + r) + 1)
      Tendsto (fun j => intoUniversal
        ⟨addMark (c j) (z j) (hz j).1 (hz j).2, stable_addMark (c j) (z j) (hz j).1 (hz j).2⟩
        (w j)) atTop
        (𝓝 (intoUniversal ⟨addMark p y hy hym, stable_addMark p y hy hym⟩ v))) := by
  refine ⟨eventually_smooth_unmarked_genus0 hData r hr p y hy hym c z hz_tend, ?_⟩
  intro hz
  have hr1 : stableRange 0 (2 + (r + 1)) := by unfold stableRange at hr ⊢; omega
  letI : MetricSpace (StableClasses 0 ((2 + r) + 1)) := C.curves 0 ((2 + r) + 1)
  letI : MetricSpace (PointedClasses 0 (2 + r)) := C.points 0 (2 + r)
  letI : MetricSpace (PointedClasses 0 ((2 + r) + 1)) := C.points 0 ((2 + r) + 1)
  have hproj1_cont : Continuous (UniversalCurve.coarseProjQuot (markedRelation 0 ((2 + r) + 1))) :=
    transport_nat
      (P := fun m => letI := C.curves 0 m; letI := C.points 0 m;
        Continuous (UniversalCurve.coarseProjQuot (markedRelation 0 m)))
      (Nat.add_assoc 2 r 1).symm (hData.atlas (r + 1) hr1).2.2.2.2.1
  have hComp_pm1 : CompactSpace (PointedClasses 0 ((2 + r) + 1)) :=
    transport_nat
      (P := fun m => letI := C.points 0 m; CompactSpace (PointedClasses 0 m))
      (Nat.add_assoc 2 r 1).symm (hData.atlas (r + 1) hr1).2.2.1
  haveI : CompactSpace (PointedClasses 0 ((2 + r) + 1)) := hComp_pm1
  obtain ⟨e, he⟩ := hData.lastSection r hr
  obtain ⟨G, hG_cont, hG_eq⟩ := forget_last_genus0 hData r hr
  let c' : ℕ → StableMarked 0 ((2 + r) + 1) := fun j =>
    ⟨addMark (c j) (z j) (hz j).1 (hz j).2, stable_addMark (c j) (z j) (hz j).1 (hz j).2⟩
  let p' : StableMarked 0 ((2 + r) + 1) :=
    ⟨addMark p y hy hym, stable_addMark p y hy hym⟩
  let F : ℕ → PointedClasses 0 ((2 + r) + 1) := fun j => intoUniversal (c' j) (w j)
  have hbase_tend : Tendsto (fun j => DMcoarsePoint _ (c' j)) atTop (𝓝 (DMcoarsePoint _ p')) := by
    have h1 := (e.symm.continuous.tendsto (intoUniversal p y)).comp hz_tend
    refine h1.congr' (Filter.Eventually.of_forall fun j => ?_) |>.trans ?_
    · show e.symm (intoUniversal (c j) (z j)) = DMcoarsePoint _ (c' j)
      rw [← lastSection_addMark0 hr e he (c j) (z j) (hz j).1 (hz j).2, e.symm_apply_apply]
    · rw [← lastSection_addMark0 hr e he p y hy hym, e.symm_apply_apply]
  have hGF : ∀ j, G (F j) = intoUniversal (c j) (w j) := fun j =>
    hG_eq (c' j) (addMarkStab0 hr (c j) (z j) (hz j).1 (hz j).2) (w j)
  have hGp : ∀ v' : p.val.curve.C, G (intoUniversal p' v') = intoUniversal p v' := fun v' =>
    hG_eq p' (addMarkStab0 hr p y hy hym) v'
  change Tendsto F atTop (𝓝 (intoUniversal p' v))
  rw [tendsto_nhds]
  intro U hU_open hU_mem
  by_contra hnot
  have hfreq : ∃ᶠ j in atTop, F j ∉ U := Filter.not_eventually.mp hnot
  haveI : NeBot (Filter.map F atTop ⊓ Filter.principal Uᶜ) := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    obtain ⟨j, hjU, hjs⟩ := (hfreq.and_eventually hs).exists
    exact ⟨F j, hjs, hjU⟩
  obtain ⟨q, hqU, hq_cl⟩ := hU_open.isClosed_compl.isCompact.exists_clusterPt
    (f := Filter.map F atTop ⊓ Filter.principal Uᶜ) inf_le_right
  have hq_map : ClusterPt q (Filter.map F atTop) := hq_cl.mono inf_le_left
  have hproj_cl : ClusterPt (UniversalCurve.coarseProjQuot (markedRelation 0 ((2 + r) + 1)) q)
      (Filter.map (fun j => DMcoarsePoint _ (c' j)) atTop) := by
    have h1 := hq_map.map hproj1_cont.continuousAt Filter.tendsto_map
    simpa [Filter.map_map, Function.comp_def, F] using h1
  have hproj_eq : UniversalCurve.coarseProjQuot (markedRelation 0 ((2 + r) + 1)) q =
      DMcoarsePoint _ p' :=
    eq_of_nhds_neBot (hproj_cl.mono hbase_tend)
  obtain ⟨⟨B, x⟩, rfl⟩ := Quotient.exists_rep q
  obtain ⟨eB, heB_iso, heB_mark⟩ := Quotient.exact hproj_eq
  let v' : p.val.curve.C := eB x
  have hq_eq : (Quotient.mk _ ⟨B, x⟩ : PointedClasses 0 ((2 + r) + 1)) = intoUniversal p' v' :=
    Quotient.sound ⟨eB, heB_iso, heB_mark, rfl⟩
  have hG_cl : ClusterPt (G (intoUniversal p' v'))
      (Filter.map (fun j => intoUniversal (c j) (w j)) atTop) := by
    have h1 := (hq_eq ▸ hq_map).map hG_cont.continuousAt Filter.tendsto_map
    simpa [Filter.map_map, Function.comp_def, hGF] using h1
  have hG_eq_lim : G (intoUniversal p' v') = intoUniversal p v :=
    eq_of_nhds_neBot (hG_cl.mono hw_tend)
  rw [hGp v'] at hG_eq_lim
  obtain ⟨e_auto, he_iso, he_mark, he_pt⟩ := Quotient.exact hG_eq_lim
  let u : automorphismGroup (markedRelation 0 (2 + r)) p.val := ⟨e_auto, he_iso, he_mark⟩
  have hu1 : u = 1 := Subsingleton.elim u 1
  have hv'_eq : v' = v := by
    have h1 : (u.val : Equiv.Perm p.val.curve.C) v' = v' := by rw [hu1]; rfl
    exact h1.symm.trans he_pt
  rw [hq_eq, hv'_eq] at hqU
  exact hqU hU_mem

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
