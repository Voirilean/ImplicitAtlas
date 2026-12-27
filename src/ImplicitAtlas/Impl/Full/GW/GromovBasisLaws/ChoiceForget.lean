import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Reduction
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Dense
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Remark
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Mobius
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse

/-!
# Forgetting the last mark and permuting marks on the universal curve (Pardon Def. 9.1.1, §9.2)

Given Deligne–Mumford comparison data (`atlasComparison`, `lastSectionComparison`, and
`ContinuousFibres`) together with continuity of `reorderClass`, we construct:
1. A continuous forgetful map `G : PointedClasses g (k+1) → PointedClasses g k` satisfying
   `G (intoUniversal B w) = intoUniversal s.target (s.contract w)` for every stabilization `s`.
2. For each permutation `σ : Equiv.Perm (Fin r)`, a continuous map
   `P : PointedClasses g (n+r) → PointedClasses g (n+r)` satisfying
   `P (intoUniversal q w) = intoUniversal (reindexStable q σ) w`.

Both maps are defined via `lastSectionComparison` homeomorphisms and `reorderClass`, verified on
the dense set of smooth unmarked points using `Remark`, `Mobius`, and `Collapse`, and extended to
all points by continuity (`ContinuousFibres` and `Dense`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.StableComponents

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget

/-- Marked isomorphism induced by an equality of marked curves. -/
private def isoOfEq {g n : ℕ} {A B : MarkedCurve g n} (h : A = B) :
    MarkedCurve.Iso A B :=
  h ▸ MarkedCurve.Iso.refl A

private theorem isoOfEq_hom {g n : ℕ} {A B : MarkedCurve g n} (h : A = B) (x : A.curve.C) :
    (isoOfEq h).hom x = cast (congrArg (fun M : MarkedCurve g n => M.curve.C) h) x := by
  cases h
  rfl

/-- Transport a contraction along an equality of source marked curves. -/
private theorem contractionOfEq {g n : ℕ} {A A' B : MarkedCurve g n}
    (h : A = A') {c : A'.curve.C → B.curve.C} (hc : Contraction A' B c) :
    Contraction A B (fun x => c (cast (congrArg (fun M : MarkedCurve g n => M.curve.C) h) x)) := by
  cases h
  exact hc

/-- Evaluation of `lastSectionComparison` on a curve obtained by adding one smooth unmarked point. -/
private theorem lastSection_addMark {D : CurveMetrics} {g n : ℕ} (hn : stableRange g n)
    (e : letI := D.curves g (n+1); letI := D.points g n;
      StableClasses g (n+1) ≃ₜ PointedClasses g n)
    (he : ∀ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      e (DMcoarsePoint _ A) = Quotient.mk _ (lastImage A s) ∧
      UniversalCurve.coarseProjQuot _ (e (DMcoarsePoint _ A)) = DMcoarsePoint _ s.target)
    (Γ : StableMarked g n) (w : Γ.val.curve.C)
    (hw : w ∉ Γ.val.curve.nodes) (hwm : w ∉ Set.range Γ.val.mark) :
    e (DMcoarsePoint _ ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩) = intoUniversal Γ w := by
  let Γ' : StableMarked g (n+1) := ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩
  have hdrop : dropAux (n := n) (r := 1) Γ'.val = Γ.val :=
    Remark.dropAux_addMark Γ w hw hwm
  let s : Stabilization (n := n) (r := 1) Γ'.val :=
    { range_ok := hn
      target := Γ
      contract := (isoOfEq hdrop).hom
      contracts := Contraction.iso (isoOfEq hdrop) }
  have h1 := (he Γ' s).1
  rw [h1]
  show intoUniversal Γ ((isoOfEq hdrop).hom (Γ'.val.mark (Fin.last n))) = intoUniversal Γ w
  rw [isoOfEq_hom hdrop, Remark.addMark_mark_last Γ w hw hwm]
  rfl

/-- Part 1: continuous forgetful map on the universal curve. -/
private theorem forget_universal
    (D : CurveMetrics)
    (hAtlas : ∃ A : CurveCharts,
      ∀ g k (h : stableRange g k),
        atlasComparison D (A g k h) ∧ lastSectionComparison D g k)
    (hFib : ContinuousFibres D)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves g (n+r)
      Continuous (reorderClass (g := g) (n := n) σ))
    (g k : ℕ) (hk : stableRange g k) :
    ∃ G : PointedClasses g (k+1) → PointedClasses g k,
      (letI := D.points g (k+1); letI := D.points g k; Continuous G) ∧
      ∀ (B : StableMarked g (k+1))
        (s : Stabilization (n := k) (r := 1) B.val) (w : B.val.curve.C),
        G (intoUniversal B w) = intoUniversal s.target (s.contract w) := by
  have hk1 : stableRange g (k+1) := by
    unfold stableRange at hk ⊢
    omega
  obtain ⟨A, hA⟩ := hAtlas
  obtain ⟨_, hlsc_k⟩ := hA g k hk
  obtain ⟨hatlas_k1, hlsc_k1⟩ := hA g (k+1) hk1
  letI : MetricSpace (StableClasses g (k+1)) := D.curves g (k+1)
  letI : MetricSpace (StableClasses g (k+2)) := D.curves g (k+2)
  letI : MetricSpace (PointedClasses g k) := D.points g k
  letI : MetricSpace (PointedClasses g (k+1)) := D.points g (k+1)
  obtain ⟨ek, hek⟩ := hlsc_k
  obtain ⟨ek1, hek1⟩ := hlsc_k1
  have hproj_cont : Continuous (UniversalCurve.coarseProjQuot (markedRelation g (k+1))) :=
    hatlas_k1.2.2.2.2.1
  have hswap_cont : Continuous (reorderClass (g := g) (n := k) (r := 2) (Equiv.swap (0 : Fin 2) 1)) :=
    hReord g k 2 (Equiv.swap (0 : Fin 2) 1)
  let G : PointedClasses g (k+1) → PointedClasses g k := fun x =>
    ek (UniversalCurve.coarseProjQuot (markedRelation g (k+1))
      (ek1 (reorderClass (g := g) (n := k) (r := 2) (Equiv.swap (0 : Fin 2) 1) (ek1.symm x))))
  have hG_cont : Continuous G :=
    ek.continuous.comp (hproj_cont.comp (ek1.continuous.comp (hswap_cont.comp ek1.symm.continuous)))
  refine ⟨G, hG_cont, fun B s => ?_⟩
  -- Extend from smooth unmarked points to all points of `B` by density and continuity.
  have hu_cont : Continuous (fun w : B.val.curve.C => G (intoUniversal B w)) :=
    hG_cont.comp (hFib g (k+1) B)
  have hv_cont : Continuous (fun w : B.val.curve.C => intoUniversal s.target (s.contract w)) :=
    (hFib g k s.target).comp (Collapse.contraction_isQuotientMap s.contracts).continuous
  have heq : (fun w : B.val.curve.C => G (intoUniversal B w)) =
      (fun w : B.val.curve.C => intoUniversal s.target (s.contract w)) := by
    apply Continuous.ext_on (Dense.proved g (k+1) B.val).1 hu_cont hv_cont
    intro w ⟨hw, hwm⟩
    -- Compute `ek1.symm (intoUniversal B w)` via `addMark`.
    let B' : StableMarked g (k+2) := ⟨addMark B w hw hwm, stable_addMark B w hw hwm⟩
    have hek1_B' : ek1 (DMcoarsePoint _ B') = intoUniversal B w :=
      lastSection_addMark hk1 ek1 hek1 B w hw hwm
    have hsymm : ek1.symm (intoUniversal B w) = DMcoarsePoint _ B' := by
      rw [← hek1_B', ek1.symm_apply_apply]
    let Bsw : StableMarked g (k+2) :=
      reindexStable (n := k) (r := 2) B' (Equiv.swap (0 : Fin 2) 1)
    have hG_eval : G (intoUniversal B w) =
        ek (UniversalCurve.coarseProjQuot (markedRelation g (k+1)) (ek1 (DMcoarsePoint _ Bsw))) := by
      show ek (UniversalCurve.coarseProjQuot (markedRelation g (k+1))
        (ek1 (reorderClass (g := g) (n := k) (r := 2) (Equiv.swap (0 : Fin 2) 1)
          (ek1.symm (intoUniversal B w))))) = _
      rw [hsymm]
      rfl
    dsimp only
    rw [hG_eval]
    let hy : legalMarks B.val.curve.ν (newLabels (n := k) (ℓ := 1) (r := 1) B.val ![w]) :=
      Remark.remarkLegal B.val w hw hwm
    let R : MarkedCurve g (k+1) := remarkCurve (n := k) (ℓ := 1) (r := 1) B.val ![w] hy
    have hdrop_sw : dropAux (n := k+1) (r := 1) Bsw.val = R :=
      Remark.dropAux_reindex_swap_addMark B w hw hwm
    by_cases hst : IsStable (markedRelation g k) (dropAux (n := k) (r := 1) B.val)
    · -- Case 1: `dropAux B` is already stable.
      have hwm_drop : w ∉ Set.range (dropAux (n := k) (r := 1) B.val).mark :=
        fun ⟨a, ha⟩ => hwm ⟨Fin.castAdd 1 a, ha⟩
      have hR_eq : R = addMark ⟨dropAux (n := k) (r := 1) B.val, hst⟩ w hw hwm_drop :=
        Remark.remarkCurve_eq_addMark B.val hst w hw hwm_drop hy
      have hR_st : IsStable (markedRelation g (k+1)) R := by
        rw [hR_eq]
        exact stable_addMark ⟨dropAux (n := k) (r := 1) B.val, hst⟩ w hw hwm_drop
      let Rst : StableMarked g (k+1) := ⟨R, hR_st⟩
      let t : Stabilization (n := k+1) (r := 1) Bsw.val :=
        { range_ok := hk1
          target := Rst
          contract := (isoOfEq hdrop_sw).hom
          contracts := Contraction.iso (isoOfEq hdrop_sw) }
      rw [(hek1 Bsw t).2]
      have hdrop_R : dropAux (n := k) (r := 1) Rst.val = dropAux (n := k) (r := 1) B.val :=
        Remark.dropAux_remarkCurve B.val w hy
      let u : Stabilization (n := k) (r := 1) Rst.val :=
        { range_ok := hk
          target := s.target
          contract := fun x => s.contract
            (cast (congrArg (fun M : MarkedCurve g k => M.curve.C) hdrop_R) x)
          contracts := contractionOfEq hdrop_R s.contracts }
      rw [(hek Rst u).1]
      show intoUniversal s.target
        (s.contract (cast (congrArg (fun M : MarkedCurve g k => M.curve.C) hdrop_R)
          (Rst.val.mark (Fin.last k)))) = intoUniversal s.target (s.contract w)
      have hlast : Rst.val.mark (Fin.last k) = w := Remark.remarkCurve_mark_last B.val w hy
      rw [hlast]
      rfl
    · -- Case 2: `dropAux B` is unstable; `s` collapses `lastBranch B`.
      have hE : ElementaryCollapse (dropAux (n := k) (r := 1) B.val)
          s.target.val s.contract (lastBranch B) :=
        (singleForgetReduction g k hk B s).2 hst
      by_cases hbranch : ∃ x : B.val.curve.N, B.val.curve.ν x = w ∧ x ∈ lastBranch B
      · -- Case 2a: `w` lies on the collapsed branch; use the Möbius isomorphism `R ≃ B`.
        have hK : unstableRational (dropAux (n := k) (r := 1) B.val)
            (ConnectedComponents.mk (lastLift B)) :=
          unstable_last B (noUnstableRational_of_isStable g (k+1) B.val B.property)
            s.target.property s.contracts hst
        obtain ⟨e_mob⟩ := Mobius.proved g k B hK w hy hbranch
        have hR_st : IsStable (markedRelation g (k+1)) R :=
          IsStable.congr (markedRelation g (k+1))
            (markedIso_symm (markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)) B.property
        let Rst : StableMarked g (k+1) := ⟨R, hR_st⟩
        let t : Stabilization (n := k+1) (r := 1) Bsw.val :=
          { range_ok := hk1
            target := Rst
            contract := (isoOfEq hdrop_sw).hom
            contracts := Contraction.iso (isoOfEq hdrop_sw) }
        rw [(hek1 Bsw t).2]
        have hRB : DMcoarsePoint (markedRelation g (k+1)) Rst =
            DMcoarsePoint (markedRelation g (k+1)) B :=
          (DMcoarsePoint_eq (markedRelation g (k+1)) Rst B).2
            (markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)
        rw [hRB, (hek B s).1]
        obtain ⟨xw, hνw, hxw_br⟩ := hbranch
        have hsame : s.contract (B.val.mark (Fin.last k)) = s.contract w :=
          (hE.1 (B.val.mark (Fin.last k)) w).2
            (Or.inr ⟨⟨lastLift B, mem_connectedComponent, lastLift_ν B⟩,
              ⟨xw, hxw_br, hνw⟩⟩)
        show intoUniversal s.target (s.contract (B.val.mark (Fin.last k))) =
          intoUniversal s.target (s.contract w)
        rw [hsame]
      · -- Case 2b: `w` lies outside the collapsed branch; `s.contract` contracts `R` to `addMark s.target (s.contract w)`.
        have hw_out : ∀ x : B.val.curve.N, B.val.curve.ν x = w → x ∉ lastBranch B :=
          fun x hx hmem => hbranch ⟨x, hx, hmem⟩
        obtain ⟨hn, hm, _, hcontr⟩ := Collapse.proved.2 g k B s w hE hw_out hy
        let T : StableMarked g (k+1) :=
          ⟨addMark s.target (s.contract w) hn hm, stable_addMark s.target (s.contract w) hn hm⟩
        have hC_sw : (dropAux (n := k+1) (r := 1) Bsw.val).curve.C = R.curve.C :=
          congrArg (fun M : MarkedCurve g (k+1) => M.curve.C) hdrop_sw
        let t : Stabilization (n := k+1) (r := 1) Bsw.val :=
          { range_ok := hk1
            target := T
            contract := fun x => s.contract (cast hC_sw x)
            contracts := contractionOfEq hdrop_sw hcontr }
        rw [(hek1 Bsw t).2]
        exact lastSection_addMark hk ek hek s.target (s.contract w) hn hm
  exact fun w => congrFun heq w

/-- Part 2: continuous mark-reordering map on the universal curve. -/
private theorem reorder_universal
    (D : CurveMetrics)
    (hAtlas : ∃ A : CurveCharts,
      ∀ g k (h : stableRange g k),
        atlasComparison D (A g k h) ∧ lastSectionComparison D g k)
    (hFib : ContinuousFibres D)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves g (n+r)
      Continuous (reorderClass (g := g) (n := n) σ))
    (g n r : ℕ) (h : stableRange g (n+r)) (σ : Equiv.Perm (Fin r)) :
    ∃ P : PointedClasses g (n+r) → PointedClasses g (n+r),
      (letI := D.points g (n+r); Continuous P) ∧
      ∀ (q : StableMarked g (n+r)) (w : q.val.curve.C),
        P (intoUniversal q w) = intoUniversal (reindexStable q σ) w := by
  obtain ⟨A, hA⟩ := hAtlas
  obtain ⟨_, hlsc⟩ := hA g (n+r) h
  letI : MetricSpace (StableClasses g (n+r+1)) := D.curves g (n+r+1)
  letI : MetricSpace (StableClasses g (n+(r+1))) := D.curves g (n+(r+1))
  letI : MetricSpace (PointedClasses g (n+r)) := D.points g (n+r)
  obtain ⟨e, he⟩ := hlsc
  have hperm_cont := hReord g n (r+1) (Remark.permSnoc r σ)
  let P : PointedClasses g (n+r) → PointedClasses g (n+r) := fun x =>
    e (reorderClass (g := g) (n := n) (r := r+1) (Remark.permSnoc r σ) (e.symm x))
  have hP_cont : Continuous P :=
    e.continuous.comp (hperm_cont.comp e.symm.continuous)
  refine ⟨P, hP_cont, fun q => ?_⟩
  have hu_cont : Continuous (fun w : q.val.curve.C => P (intoUniversal q w)) :=
    hP_cont.comp (hFib g (n+r) q)
  have hv_cont : Continuous (fun w : q.val.curve.C => intoUniversal (reindexStable q σ) w) :=
    hFib g (n+r) (reindexStable q σ)
  have heq : (fun w : q.val.curve.C => P (intoUniversal q w)) =
      (fun w : q.val.curve.C => intoUniversal (reindexStable q σ) w) := by
    apply Continuous.ext_on (Dense.proved g (n+r) q.val).1 hu_cont hv_cont
    intro w ⟨hw, hwm⟩
    let q' : StableMarked g (n+r+1) := ⟨addMark q w hw hwm, stable_addMark q w hw hwm⟩
    have he_q' : e (DMcoarsePoint _ q') = intoUniversal q w :=
      lastSection_addMark h e he q w hw hwm
    have hsymm : e.symm (intoUniversal q w) = DMcoarsePoint _ q' := by
      rw [← he_q', e.symm_apply_apply]
    let q'' : StableMarked g (n+r+1) :=
      reindexStable (n := n) (r := r+1) q' (Remark.permSnoc r σ)
    have hP_eval : P (intoUniversal q w) = e (DMcoarsePoint _ q'') := by
      show e (reorderClass (g := g) (n := n) (r := r+1) (Remark.permSnoc r σ)
        (e.symm (intoUniversal q w))) = _
      rw [hsymm]
      rfl
    dsimp only
    rw [hP_eval]
    have hdrop : dropAux (n := n+r) (r := 1) q''.val = (reindexStable (n := n) (r := r) q σ).val :=
      Remark.dropAux_reindex_permSnoc_addMark q w hw hwm σ
    let s'' : Stabilization (n := n+r) (r := 1) q''.val :=
      { range_ok := h
        target := reindexStable (n := n) (r := r) q σ
        contract := (isoOfEq hdrop).hom
        contracts := Contraction.iso (isoOfEq hdrop) }
    rw [(he q'' s'').1]
    show intoUniversal (reindexStable q σ)
      ((isoOfEq hdrop).hom (q''.val.mark (Fin.last (n+r)))) =
      intoUniversal (reindexStable q σ) w
    rw [isoOfEq_hom hdrop, Remark.reindex_permSnoc_addMark_mark_last q w hw hwm σ]
    rfl
  exact fun w => congrFun heq w

theorem proved :
    ∀ (D : ImplicitAtlas.Full.DM.CurveMetrics),
    ((∃ A : ImplicitAtlas.Full.DM.CurveCharts,
        ∀ g k (h : ImplicitAtlas.Full.DM.stableRange g k),
          ImplicitAtlas.Full.DM.atlasComparison D (A g k h) ∧
          ImplicitAtlas.Full.DM.lastSectionComparison D g k) ∧
      ContinuousFibres D) →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves g (n+r)
      Continuous (ImplicitAtlas.Full.DM.reorderClass (g := g) (n := n) σ)) →
    (∀ (g k : ℕ), ImplicitAtlas.Full.DM.stableRange g k →
      ∃ G : ImplicitAtlas.Full.DM.PointedClasses g (k+1) → ImplicitAtlas.Full.DM.PointedClasses g k,
        (letI := D.points g (k+1); letI := D.points g k; Continuous G) ∧
        ∀ (B : ImplicitAtlas.Full.DM.StableMarked g (k+1))
          (s : ImplicitAtlas.Full.DM.Stabilization (n := k) (r := 1) B.val) (w : B.val.curve.C),
          G (intoUniversal B w) = intoUniversal s.target (s.contract w)) ∧
    (∀ (g n r : ℕ), ImplicitAtlas.Full.DM.stableRange g (n+r) →
      ∀ σ : Equiv.Perm (Fin r),
        ∃ P : ImplicitAtlas.Full.DM.PointedClasses g (n+r) →
            ImplicitAtlas.Full.DM.PointedClasses g (n+r),
          (letI := D.points g (n+r); Continuous P) ∧
          ∀ (q : ImplicitAtlas.Full.DM.StableMarked g (n+r)) (w : q.val.curve.C),
            P (intoUniversal q w) = intoUniversal (ImplicitAtlas.Full.DM.reindexStable q σ) w) :=
  fun D ⟨hAtlas, hFib⟩ hReord =>
    ⟨fun g k hk => forget_universal D hAtlas hFib hReord g k hk,
     fun g n r h σ => reorder_universal D hAtlas hFib hReord g n r h σ⟩

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
