import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Dense
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Remark
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Mobius
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

/-!
Genus-zero forgetful maps between universal curves built from `Genus0DMData` only.
The one-step map is adapted from the shared note `XT3_HF_TRAJ_COMPACT_MARKS_NOLOSS/Genus0DM.lean`.
Every map here keeps the first two marks, so only permutations of auxiliary marks are used.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

/-! ### Section 2: Genus-0 continuous forgetful maps from `Genus0DMData` -/

private def isoOfEq {g n : ℕ} {A B : MarkedCurve g n} (h : A = B) :
    MarkedCurve.Iso A B :=
  h ▸ MarkedCurve.Iso.refl A

private theorem isoOfEq_hom {g n : ℕ} {A B : MarkedCurve g n} (h : A = B) (x : A.curve.C) :
    (isoOfEq h).hom x = cast (congrArg (fun M : MarkedCurve g n => M.curve.C) h) x := by
  cases h; rfl

private theorem contractionOfEq {g n : ℕ} {A A' B : MarkedCurve g n}
    (h : A = A') {c : A'.curve.C → B.curve.C} (hc : Contraction A' B c) :
    Contraction A B (fun x => c (cast (congrArg (fun M : MarkedCurve g n => M.curve.C) h) x)) := by
  cases h; exact hc

private theorem lastSection_addMark_genus0 {C : DM.CurveMetrics} {k : ℕ} (hk : DM.stableRange 0 k)
    (e : letI := C.curves 0 (k + 1); letI := C.points 0 k;
      DM.StableClasses 0 (k + 1) ≃ₜ DM.PointedClasses 0 k)
    (he : ∀ (A : DM.StableMarked 0 (k + 1)) (s : DM.Stabilization (n := k) (r := 1) A.val),
      e (DM.DMcoarsePoint _ A) = Quotient.mk _ (DM.lastImage A s) ∧
      DM.UniversalCurve.coarseProjQuot _ (e (DM.DMcoarsePoint _ A)) = DM.DMcoarsePoint _ s.target)
    (Γ : DM.StableMarked 0 k) (w : Γ.val.curve.C)
    (hw : w ∉ Γ.val.curve.nodes) (hwm : w ∉ Set.range Γ.val.mark) :
    e (DM.DMcoarsePoint _ ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩) = GW.intoUniversal Γ w := by
  let Γ' : DM.StableMarked 0 (k + 1) := ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩
  have hdrop : DM.dropAux (n := k) (r := 1) Γ'.val = Γ.val :=
    Remark.dropAux_addMark Γ w hw hwm
  let s : DM.Stabilization (n := k) (r := 1) Γ'.val :=
    { range_ok := hk
      target := Γ
      contract := (isoOfEq hdrop).hom
      contracts := Contraction.iso (isoOfEq hdrop) }
  have h1 := (he Γ' s).1
  rw [h1]
  show GW.intoUniversal Γ ((isoOfEq hdrop).hom (Γ'.val.mark (Fin.last k))) = GW.intoUniversal Γ w
  rw [isoOfEq_hom hdrop, Remark.addMark_mark_last Γ w hw hwm]
  rfl

/-- Continuous one-step forgetful map on genus-0 pointed universal curves
`PointedClasses 0 (2 + r + 1) → PointedClasses 0 (2 + r)` constructed strictly from
`Genus0DMData C A`. -/
private theorem forget_universal_genus0 {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (r : ℕ) (hr : 0 < r) :
    ∃ G : DM.PointedClasses 0 (2 + r + 1) → DM.PointedClasses 0 (2 + r),
      (letI := C.points 0 (2 + r + 1); letI := C.points 0 (2 + r); Continuous G) ∧
      ∀ (B : DM.StableMarked 0 (2 + r + 1))
        (s : DM.Stabilization (n := 2 + r) (r := 1) B.val) (w : B.val.curve.C),
        G (GW.intoUniversal B w) = GW.intoUniversal s.target (s.contract w) := by
  have hk : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
  have hk1 : DM.stableRange 0 (2 + (r + 1)) := by unfold DM.stableRange; omega
  have hk2 : DM.stableRange 0 (2 + r + 2) := by unfold DM.stableRange; omega
  have hlsc_k : DM.lastSectionComparison C 0 (2 + r) := hData.lastSection r hk
  have hlsc_k1 : DM.lastSectionComparison C 0 (2 + r + 1) := by
    simpa only [Nat.add_assoc] using hData.lastSection (r + 1) hk1
  have hatlas_k1 : DM.atlasComparison C (A 0 (2 + (r + 1)) hk1) := hData.atlas (r + 1) hk1
  letI : MetricSpace (DM.StableClasses 0 (2 + r + 1)) := C.curves 0 (2 + r + 1)
  letI : MetricSpace (DM.StableClasses 0 (2 + r + 2)) := C.curves 0 (2 + r + 2)
  letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := C.points 0 (2 + r)
  letI : MetricSpace (DM.PointedClasses 0 (2 + r + 1)) := C.points 0 (2 + r + 1)
  obtain ⟨ek, hek⟩ := hlsc_k
  obtain ⟨ek1, hek1⟩ := hlsc_k1
  have hproj_cont : Continuous (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1))) := by
    simpa only [Nat.add_assoc] using hatlas_k1.2.2.2.2.1
  have hswap_cont : Continuous (DM.reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1)) :=
    hData.reorder r 2 (Equiv.swap (0 : Fin 2) 1) hk2
  let G : DM.PointedClasses 0 (2 + r + 1) → DM.PointedClasses 0 (2 + r) := fun x =>
    ek (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1))
      (ek1 (DM.reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1) (ek1.symm x))))
  have hG_cont : Continuous G :=
    ek.continuous.comp (hproj_cont.comp (ek1.continuous.comp (hswap_cont.comp ek1.symm.continuous)))
  refine ⟨G, hG_cont, fun B s => ?_⟩
  have hFib_k : ∀ M : DM.StableMarked 0 (2 + r), Continuous (GW.intoUniversal M) :=
    hData.continuousFibres0 r hk
  have hFib_k1 : ∀ M : DM.StableMarked 0 (2 + r + 1), Continuous (GW.intoUniversal M) := by
    simpa only [Nat.add_assoc] using hData.continuousFibres0 (r + 1) hk1
  have hu_cont : Continuous (fun w : B.val.curve.C => G (GW.intoUniversal B w)) :=
    hG_cont.comp (hFib_k1 B)
  have hv_cont : Continuous (fun w : B.val.curve.C => GW.intoUniversal s.target (s.contract w)) :=
    (hFib_k s.target).comp (Collapse.contraction_isQuotientMap s.contracts).continuous
  have heq : (fun w : B.val.curve.C => G (GW.intoUniversal B w)) =
      (fun w : B.val.curve.C => GW.intoUniversal s.target (s.contract w)) := by
    apply Continuous.ext_on (Dense.proved 0 (2 + r + 1) B.val).1 hu_cont hv_cont
    intro w ⟨hw, hwm⟩
    let B' : DM.StableMarked 0 (2 + r + 2) := ⟨addMark B w hw hwm, stable_addMark B w hw hwm⟩
    have hek1_B' : ek1 (DM.DMcoarsePoint _ B') = GW.intoUniversal B w :=
      lastSection_addMark_genus0 (by unfold DM.stableRange; omega) ek1 hek1 B w hw hwm
    have hsymm : ek1.symm (GW.intoUniversal B w) = DM.DMcoarsePoint _ B' := by
      rw [← hek1_B', ek1.symm_apply_apply]
    let Bsw : DM.StableMarked 0 (2 + r + 2) :=
      DM.reindexStable (n := 2 + r) (r := 2) B' (Equiv.swap (0 : Fin 2) 1)
    have hG_eval : G (GW.intoUniversal B w) =
        ek (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1)) (ek1 (DM.DMcoarsePoint _ Bsw))) := by
      show ek (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1))
        (ek1 (DM.reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1)
          (ek1.symm (GW.intoUniversal B w))))) = _
      rw [hsymm]
      rfl
    dsimp only
    rw [hG_eval]
    let hy : GW.legalMarks B.val.curve.ν (DM.newLabels (n := 2 + r) (ℓ := 1) (r := 1) B.val ![w]) :=
      Remark.remarkLegal B.val w hw hwm
    let R : GW.MarkedCurve 0 (2 + r + 1) := DM.remarkCurve (n := 2 + r) (ℓ := 1) (r := 1) B.val ![w] hy
    have hdrop_sw : DM.dropAux (n := 2 + r + 1) (r := 1) Bsw.val = R :=
      Remark.dropAux_reindex_swap_addMark B w hw hwm
    by_cases hst : DM.IsStable (DM.markedRelation 0 (2 + r)) (DM.dropAux (n := 2 + r) (r := 1) B.val)
    · have hwm_drop : w ∉ Set.range (DM.dropAux (n := 2 + r) (r := 1) B.val).mark :=
        fun ⟨a, ha⟩ => hwm ⟨Fin.castAdd 1 a, ha⟩
      have hR_eq : R = addMark ⟨DM.dropAux (n := 2 + r) (r := 1) B.val, hst⟩ w hw hwm_drop :=
        Remark.remarkCurve_eq_addMark B.val hst w hw hwm_drop hy
      have hR_st : DM.IsStable (DM.markedRelation 0 (2 + r + 1)) R := by
        rw [hR_eq]
        exact stable_addMark ⟨DM.dropAux (n := 2 + r) (r := 1) B.val, hst⟩ w hw hwm_drop
      let Rst : DM.StableMarked 0 (2 + r + 1) := ⟨R, hR_st⟩
      let t : DM.Stabilization (n := 2 + r + 1) (r := 1) Bsw.val :=
        { range_ok := by unfold DM.stableRange; omega
          target := Rst
          contract := (isoOfEq hdrop_sw).hom
          contracts := Contraction.iso (isoOfEq hdrop_sw) }
      rw [(hek1 Bsw t).2]
      have hdrop_R : DM.dropAux (n := 2 + r) (r := 1) Rst.val = DM.dropAux (n := 2 + r) (r := 1) B.val :=
        Remark.dropAux_remarkCurve B.val w hy
      let u : DM.Stabilization (n := 2 + r) (r := 1) Rst.val :=
        { range_ok := hk
          target := s.target
          contract := fun x => s.contract
            (cast (congrArg (fun M : GW.MarkedCurve 0 (2 + r) => M.curve.C) hdrop_R) x)
          contracts := contractionOfEq hdrop_R s.contracts }
      rw [(hek Rst u).1]
      show GW.intoUniversal s.target
        (s.contract (cast (congrArg (fun M : GW.MarkedCurve 0 (2 + r) => M.curve.C) hdrop_R)
          (Rst.val.mark (Fin.last (2 + r))))) = GW.intoUniversal s.target (s.contract w)
      have hlast : Rst.val.mark (Fin.last (2 + r)) = w := Remark.remarkCurve_mark_last B.val w hy
      rw [hlast]
      rfl
    · have hE : ElementaryCollapse (DM.dropAux (n := 2 + r) (r := 1) B.val)
          s.target.val s.contract (lastBranch B) :=
        (singleForgetReduction 0 (2 + r) hk B s).2 hst
      by_cases hbranch : ∃ x : B.val.curve.N, B.val.curve.ν x = w ∧ x ∈ lastBranch B
      · have hK : unstableRational (DM.dropAux (n := 2 + r) (r := 1) B.val)
            (ConnectedComponents.mk (lastLift B)) :=
          unstable_last B (noUnstableRational_of_isStable 0 (2 + r + 1) B.val B.property)
            s.target.property s.contracts hst
        obtain ⟨e_mob⟩ := Mobius.proved 0 (2 + r) B hK w hy hbranch
        have hR_st : DM.IsStable (DM.markedRelation 0 (2 + r + 1)) R :=
          DM.IsStable.congr (DM.markedRelation 0 (2 + r + 1))
            (DM.markedIso_symm (DM.markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)) B.property
        let Rst : DM.StableMarked 0 (2 + r + 1) := ⟨R, hR_st⟩
        let t : DM.Stabilization (n := 2 + r + 1) (r := 1) Bsw.val :=
          { range_ok := by unfold DM.stableRange; omega
            target := Rst
            contract := (isoOfEq hdrop_sw).hom
            contracts := Contraction.iso (isoOfEq hdrop_sw) }
        rw [(hek1 Bsw t).2]
        have hRB : DM.DMcoarsePoint (DM.markedRelation 0 (2 + r + 1)) Rst =
            DM.DMcoarsePoint (DM.markedRelation 0 (2 + r + 1)) B :=
          (DM.DMcoarsePoint_eq (DM.markedRelation 0 (2 + r + 1)) Rst B).2
            (DM.markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)
        rw [hRB, (hek B s).1]
        obtain ⟨xw, hνw, hxw_br⟩ := hbranch
        have hsame : s.contract (B.val.mark (Fin.last (2 + r))) = s.contract w :=
          (hE.1 (B.val.mark (Fin.last (2 + r))) w).2
            (Or.inr ⟨⟨lastLift B, mem_connectedComponent, lastLift_ν B⟩,
              ⟨xw, hxw_br, hνw⟩⟩)
        show GW.intoUniversal s.target (s.contract (B.val.mark (Fin.last (2 + r)))) =
          GW.intoUniversal s.target (s.contract w)
        rw [hsame]
      · have hw_out : ∀ x : B.val.curve.N, B.val.curve.ν x = w → x ∉ lastBranch B :=
          fun x hx hmem => hbranch ⟨x, hx, hmem⟩
        obtain ⟨hn, hm, _, hcontr⟩ := Collapse.proved.2 0 (2 + r) B s w hE hw_out hy
        let T : DM.StableMarked 0 (2 + r + 1) :=
          ⟨addMark s.target (s.contract w) hn hm, stable_addMark s.target (s.contract w) hn hm⟩
        have hC_sw : (DM.dropAux (n := 2 + r + 1) (r := 1) Bsw.val).curve.C = R.curve.C :=
          congrArg (fun M : GW.MarkedCurve 0 (2 + r + 1) => M.curve.C) hdrop_sw
        let t : DM.Stabilization (n := 2 + r + 1) (r := 1) Bsw.val :=
          { range_ok := by unfold DM.stableRange; omega
            target := T
            contract := fun x => s.contract (cast hC_sw x)
            contracts := contractionOfEq hdrop_sw hcontr }
        rw [(hek1 Bsw t).2]
        exact lastSection_addMark_genus0 hk ek hek s.target (s.contract w) hn hm
  exact fun w => congrFun heq w


/-- Permutations of the auxiliary marks act continuously on the genus-zero universal curve. -/
private theorem reorder_genus0 {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (m : ℕ) (hm : 0 < m) (σ : Equiv.Perm (Fin m)) :
    ∃ P : DM.PointedClasses 0 (2 + m) → DM.PointedClasses 0 (2 + m),
      (letI := C.points 0 (2 + m); Continuous P) ∧
      ∀ (q : DM.StableMarked 0 (2 + m)) (w : q.val.curve.C),
        P (GW.intoUniversal q w) = GW.intoUniversal (DM.reindexStable (n := 2) (r := m) q σ) w := by
  have hk : DM.stableRange 0 (2 + m) := by unfold DM.stableRange; omega
  have hk1 : DM.stableRange 0 (2 + (m + 1)) := by unfold DM.stableRange; omega
  letI : MetricSpace (DM.StableClasses 0 (2 + m + 1)) := C.curves 0 (2 + m + 1)
  letI : MetricSpace (DM.PointedClasses 0 (2 + m)) := C.points 0 (2 + m)
  letI : MetricSpace (DM.StableClasses 0 (2 + (m + 1))) := C.curves 0 (2 + (m + 1))
  obtain ⟨e, he⟩ := hData.lastSection m hk
  have hperm_cont : Continuous
      (DM.reorderClass (g := 0) (n := 2) (r := m + 1) (Remark.permSnoc m σ)) :=
    hData.reorder 0 (m + 1) (Remark.permSnoc m σ) hk1
  let P : DM.PointedClasses 0 (2 + m) → DM.PointedClasses 0 (2 + m) := fun x =>
    e (DM.reorderClass (g := 0) (n := 2) (r := m + 1) (Remark.permSnoc m σ) (e.symm x))
  have hP_cont : Continuous P := e.continuous.comp (hperm_cont.comp e.symm.continuous)
  refine ⟨P, hP_cont, fun q => ?_⟩
  have hFib : ∀ M : DM.StableMarked 0 (2 + m), Continuous (GW.intoUniversal M) :=
    hData.continuousFibres0 m hk
  have hu_cont : Continuous (fun w : q.val.curve.C => P (GW.intoUniversal q w)) :=
    hP_cont.comp (hFib q)
  have hv_cont : Continuous (fun w : q.val.curve.C =>
      GW.intoUniversal (DM.reindexStable (n := 2) (r := m) q σ) w) :=
    hFib (DM.reindexStable (n := 2) (r := m) q σ)
  have heq : (fun w : q.val.curve.C => P (GW.intoUniversal q w)) =
      (fun w : q.val.curve.C => GW.intoUniversal (DM.reindexStable (n := 2) (r := m) q σ) w) := by
    apply Continuous.ext_on (Dense.proved 0 (2 + m) q.val).1 hu_cont hv_cont
    intro w ⟨hw, hwm⟩
    let q' : DM.StableMarked 0 (2 + m + 1) := ⟨addMark q w hw hwm, stable_addMark q w hw hwm⟩
    have he_q' : e (DM.DMcoarsePoint _ q') = GW.intoUniversal q w :=
      lastSection_addMark_genus0 hk e he q w hw hwm
    have hsymm : e.symm (GW.intoUniversal q w) = DM.DMcoarsePoint _ q' := by
      rw [← he_q', e.symm_apply_apply]
    let q'' : DM.StableMarked 0 (2 + m + 1) :=
      DM.reindexStable (n := 2) (r := m + 1) q' (Remark.permSnoc m σ)
    have hP_eval : P (GW.intoUniversal q w) = e (DM.DMcoarsePoint _ q'') := by
      show e (DM.reorderClass (g := 0) (n := 2) (r := m + 1) (Remark.permSnoc m σ)
        (e.symm (GW.intoUniversal q w))) = _
      rw [hsymm]
      rfl
    dsimp only
    rw [hP_eval]
    have hdrop : DM.dropAux (n := 2 + m) (r := 1) q''.val =
        (DM.reindexStable (n := 2) (r := m) q σ).val :=
      Remark.dropAux_reindex_permSnoc_addMark q w hw hwm σ
    let s'' : DM.Stabilization (n := 2 + m) (r := 1) q''.val :=
      { range_ok := hk
        target := DM.reindexStable (n := 2) (r := m) q σ
        contract := (isoOfEq hdrop).hom
        contracts := Contraction.iso (isoOfEq hdrop) }
    rw [(he q'' s'').1]
    show GW.intoUniversal (DM.reindexStable (n := 2) (r := m) q σ)
      ((isoOfEq hdrop).hom (q''.val.mark (Fin.last (2 + m)))) =
      GW.intoUniversal (DM.reindexStable (n := 2) (r := m) q σ) w
    rw [isoOfEq_hom hdrop, Remark.reindex_permSnoc_addMark_mark_last q w hw hwm σ]
    rfl
  exact fun w => congrFun heq w

/-- A permutation of the labels fixing the first two marks is realized by a continuous map. -/
private theorem realizes_perm {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (m : ℕ) (hm : 0 < m) (π : Equiv.Perm (Fin (2 + m)))
    (h2 : ∀ i : Fin 2, π (Fin.castAdd m i) = Fin.castAdd m i) :
    ∃ F : DM.PointedClasses 0 (2 + m) → DM.PointedClasses 0 (2 + m),
      Realizes C π.toEmbedding F := by
  have hnat : ∀ j : Fin m, ∃ k : Fin m, π (Fin.natAdd 2 j) = Fin.natAdd 2 k := by
    intro j
    have : 2 ≤ (π (Fin.natAdd 2 j)).val := by
      by_contra hc
      have h3 := h2 ⟨(π (Fin.natAdd 2 j)).val, by omega⟩
      have h4 : π (Fin.natAdd 2 j) = Fin.castAdd m ⟨(π (Fin.natAdd 2 j)).val, by omega⟩ :=
        Fin.ext rfl
      have h5 := congrArg Fin.val (π.injective (h4.trans h3.symm))
      simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h5
      omega
    have hlt := (π (Fin.natAdd 2 j)).isLt
    exact ⟨⟨(π (Fin.natAdd 2 j)).val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
  choose τ hτ using hnat
  have hτinj : Function.Injective τ := by
    intro a b h
    have : π (Fin.natAdd 2 a) = π (Fin.natAdd 2 b) := by rw [hτ a, hτ b, h]
    have h6 := congrArg Fin.val (π.injective this)
    simp only [Fin.coe_natAdd] at h6
    exact Fin.ext (by omega)
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
  let σ : Equiv.Perm (Fin m) := e.symm
  obtain ⟨P, hP, hPeq⟩ := reorder_genus0 hData m hm σ
  refine ⟨P, hP, fun Γ => ⟨DM.reindexStable (n := 2) (r := m) Γ σ, fun z => z, ?_,
    fun z => hPeq Γ z⟩⟩
  have hmarks : ∀ i, Γ.val.mark (π i) = Γ.val.mark (DM.auxIndex 2 σ i) := by
    intro i
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective i
    rw [DM.auxIndex_apply]
    congr 1
    rcases z with i | j
    · simpa using h2 i
    · simpa [σ, e] using hτ j
  exact Contraction.iso (identIso (X := restrictMarks Γ.val π.toEmbedding)
    (DM.reindexStable (n := 2) (r := m) Γ σ).val.legal hmarks)

/-- Forgetful maps along injections of labels which fix the first two marks. -/
theorem exists_forgetful_fix {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (l n : ℕ) (hl : 0 < l) (hln : l ≤ n)
    (ι : Fin (2 + l) ↪ Fin (2 + n))
    (h2 : ∀ i : Fin 2, ι (Fin.castAdd l i) = Fin.castAdd n i) :
    ∃ F : DM.PointedClasses 0 (2 + n) → DM.PointedClasses 0 (2 + l), Realizes C ι F := by
  induction n, hln using Nat.le_induction with
  | base =>
    have hbij : Function.Bijective (α := Fin (2 + l)) (β := Fin (2 + l)) ι :=
      Finite.injective_iff_bijective.mp ι.injective
    exact realizes_perm hData l hl (Equiv.ofBijective (α := Fin (2 + l)) (β := Fin (2 + l)) ι hbij)
      h2
  | succ n hn ih =>
    have hn0 : 0 < n := lt_of_lt_of_le hl hn
    have hk : DM.stableRange 0 (2 + n) := by unfold DM.stableRange; omega
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 + (n + 1)), ∀ i : Fin (2 + l), ι i ≠ j := by
      by_contra h
      push_neg at h
      have := Fintype.card_le_of_surjective (α := Fin (2 + l)) (β := Fin (2 + (n + 1))) ι h
      simp only [Fintype.card_fin] at this
      omega
    have hj2 : 2 ≤ j.val := by
      by_contra hc
      apply hj (Fin.castAdd l ⟨j.val, by omega⟩)
      rw [h2]
      exact Fin.ext rfl
    let σ : Equiv.Perm (Fin (2 + n + 1)) := Equiv.swap j (Fin.last (2 + n))
    have hσ2 : ∀ x : Fin (2 + n + 1), x.val < 2 → σ x = x := by
      intro x hx
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · intro h; rw [h] at hx; omega
      · intro h; rw [h] at hx; simp only [Fin.val_last] at hx; omega
    have hσι : ∀ i : Fin (2 + l), σ (ι i) ≠ Fin.last (2 + n) := by
      intro i h
      refine hj i (σ.injective ?_)
      rw [h]
      exact (Equiv.swap_apply_left _ _).symm
    let ι' : Fin (2 + l) ↪ Fin (2 + n) :=
      ⟨fun i => (σ (ι i)).castPred (hσι i), fun a b h => by
        have h' := congrArg Fin.castSucc h
        simp only [Fin.castSucc_castPred] at h'
        exact ι.injective (σ.injective h')⟩
    have hι'2 : ∀ i : Fin 2, ι' (Fin.castAdd l i) = Fin.castAdd n i := by
      intro i
      apply Fin.ext
      show (σ (ι (Fin.castAdd l i))).val = i.val
      rw [h2 i, hσ2 _ (by exact i.isLt)]
      rfl
    let κ : Fin (2 + l) ↪ Fin (2 + n + 1) :=
      ⟨fun i => σ (ι i), fun a b h => ι.injective (σ.injective h)⟩
    obtain ⟨P, hPc, hP⟩ := realizes_perm hData (n + 1) (by omega) σ
      (fun i => hσ2 _ (by exact i.isLt))
    obtain ⟨G, hGc, hG⟩ := forget_universal_genus0 hData n hn0
    obtain ⟨F, hFc, hF⟩ := ih ι' hι'2
    refine ⟨fun x => F (G (P x)), ?_, fun Γ => ?_⟩
    · letI := C.points 0 (2 + (n + 1)); letI := C.points 0 (2 + n + 1)
      letI := C.points 0 (2 + n); letI := C.points 0 (2 + l)
      exact hFc.comp (hGc.comp hPc)
    · obtain ⟨T1, t1, h1, heq1⟩ := hP Γ
      obtain ⟨s⟩ := exists_stabilization hk (hData.lastSection n hk) T1
      obtain ⟨T, t, ht, heq⟩ := hF s.target
      refine ⟨T, fun z => t (s.contract (t1 z)), ?_, fun z => by
        change F (G (P (GW.intoUniversal Γ z))) = _
        rw [heq1, hG T1 s, heq]⟩
      have hm1 : ∀ i, (restrictMarks Γ.val ι).mark i =
          (restrictMarks (restrictMarks Γ.val σ.toEmbedding) κ).mark i := by
        intro i
        change Γ.val.mark (ι i) = Γ.val.mark (σ (σ (ι i)))
        simp [σ, Equiv.swap_apply_self]
      have hm2 : ∀ i, (restrictMarks T1.val κ).mark i =
          (restrictMarks (DM.dropAux (n := 2 + n) (r := 1) T1.val) ι').mark i := by
        intro i
        change T1.val.mark (σ (ι i)) =
          T1.val.mark (Fin.castSucc ((σ (ι i)).castPred (hσι i)))
        rw [Fin.castSucc_castPred]
      have e1 := Contraction.iso (identIso (X := restrictMarks Γ.val ι)
        (restrictMarks (restrictMarks Γ.val σ.toEmbedding) κ).legal hm1)
      have e2 := Contraction.iso (identIso (X := restrictMarks T1.val κ)
        (restrictMarks (DM.dropAux (n := 2 + n) (r := 1) T1.val) ι').legal hm2)
      exact contraction_trans e1 (contraction_trans (contraction_restrict h1 κ)
        (contraction_trans e2 (contraction_trans (contraction_restrict s.contracts ι') ht)))

/-- Forgetful map keeping the two Floer marks and the auxiliary marks selected by `f`. -/
theorem exists_forgetful_aux {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) {l n : ℕ} (hl : 0 < l) (f : Fin l ↪ Fin n) :
    ∃ F : DM.PointedClasses 0 (2 + n) → DM.PointedClasses 0 (2 + l),
      Realizes C (sumEmb 2 f) F :=
  exists_forgetful_fix hData l n hl (by simpa using Fintype.card_le_of_embedding f)
    (sumEmb 2 f) (fun i => sumEmb_castAdd f i)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
