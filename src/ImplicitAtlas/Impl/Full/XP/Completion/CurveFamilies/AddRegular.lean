import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LabelDescent
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Last

/-! Local continuity of adding a smooth unmarked point. The ordered section
over one variable label produces the inverse of the coarse forgetful bijection. -/
noncomputable section
open scoped Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

variable {g n : ℕ} (hg : stableRange g n)
    (e : StableClasses g (n+1) ≃ PointedClasses g n)
    (he : ∀ (B : StableMarked g (n+1)) (t : Stabilization (n := n) (r := 1) B.val),
        e (DMcoarsePoint _ B) = Quotient.mk _ (lastImage B t))
    {P : CurvePatch g n} {Q : CurvePatch g (n+1)}
local notation "L" => LabelLift (n := n) (ℓ := 0) (r := 1) P Q
local notation "Y" => PatchLabels P 1

include hg he in
theorem add_value (a : L) :
    e.symm (P.total (P.realise a.b (a.y 0)).val) = Q.base a.c := by
  have h : a.order = 1 := Subsingleton.elim _ _
  have i := a.iso
  rw [h, reindex_one] at i
  let j : MarkedCurve.Iso (dropAux (n := n) (r := 1) (Q.obj a.c).val) (P.obj a.b).val :=
    { lift := i.lift.symm
      hom := i.hom.symm
      hom_ν := i.symm.hom_ν
      hom_mark := fun k => by
        have hm := i.hom_mark (finSumFinEquiv (Sum.inl k : Fin n ⊕ Fin 1))
        rw [remarkCurve_old] at hm
        exact (Equiv.symm_apply_eq _).mpr hm.symm }
  let t : Stabilization (n := n) (r := 1) (Q.obj a.c).val :=
    ⟨hg, P.obj a.b, j.hom, Contraction.iso j⟩
  have hx : t.contract ((Q.obj a.c).val.mark (Fin.last n)) = a.y 0 := by
    have hm := i.hom_mark (finSumFinEquiv (Sum.inr 0 : Fin n ⊕ Fin 1))
    rw [remarkCurve_new] at hm
    exact (Equiv.symm_apply_eq _).mpr hm.symm
  apply e.injective
  rw [e.apply_symm_apply, total_realise]
  change _ = e (DMcoarsePoint _ (Q.obj a.c))
  rw [he _ t]
  change Quotient.mk (UniversalCurve.setoid (markedRelation g n)) ⟨P.obj a.b, a.y 0⟩ =
    Quotient.mk _ ⟨P.obj a.b,t.contract ((Q.obj a.c).val.mark (Fin.last n))⟩
  rw [hx]

local instance : TopologicalSpace Y := labelTop (ℓ := 0) P 1

def oneLabel (P : CurvePatch g n) (t : P.T) : PatchLabels P 1 :=
  ⟨P.F.proj t, fun _ => (P.realise _).symm ⟨t,rfl⟩⟩

theorem oneLabel_cont : Continuous (oneLabel P) := by
  apply continuous_induced_rng.mpr
  exact P.F.proj_continuous.prod_mk (continuous_pi fun i =>
    continuous_id.congr (fun t => (congrArg Subtype.val
      ((P.realise _).apply_symm_apply (⟨t,rfl⟩ : P.F.fibre (P.F.proj t)))).symm))

include hg he in
theorem add_near (hq : WT.HolomorphicPatch Q) (a : L)
    {U : Set Y} {s : Y → L} (hs : sectionOn (n := n) (ℓ := 0) (r := 1) (P := P) (Q := Q) U s a.order)
    (hu : param a ∈ U) :
    letI := WT.dmTopology g (n+1)
    ContinuousAt (e.symm ∘ P.total) (P.realise a.b (a.y 0)).val := by
  letI := WT.dmTopology g (n+1)
  let t := (P.realise a.b (a.y 0)).val
  have ht : oneLabel P t = param a := by
    have haux : ∀ b (y : Fin 1 → (P.obj b).val.curve.C) (z : P.F.fibre b),
        (P.realise b (y 0)) = z → oneLabel P z.val = ⟨b,y⟩ := by
      intro b y z heq
      rcases z with ⟨z,hz⟩
      change P.F.proj z = b at hz
      subst b
      apply congrArg (fun v : Fin 1 → (P.obj (P.F.proj z)).val.curve.C =>
        (⟨P.F.proj z,v⟩ : Y))
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact (P.realise _).symm_apply_eq.mpr heq.symm
    exact haux a.b a.y _ rfl
  have htU : oneLabel P t ∈ U := ht.symm ▸ hu
  have hc := (hs.2.2.2.1.continuousAt (hs.1.mem_nhds htU)).comp
    (oneLabel_cont (P := P)).continuousAt
  have hcont := (continuous_dmTopology_base g (n+1) Q hq).continuousAt.comp hc
  have heq : ∀ᶠ z in 𝓝 t, (Q.base (s (oneLabel P z)).c) = e.symm (P.total z) := by
    filter_upwards [(oneLabel_cont (P := P)).continuousAt (hs.1.mem_nhds htU)] with z hz
    let u := s (oneLabel P z)
    have hv := add_value hg e he u
    let ψ := fun w : Y => (P.realise w.1 (w.2 0)).val
    have hψ : ψ (param u) = z := by
      rw [show param u = oneLabel P z from hs.2.1 _ hz]
      simp only [ψ,oneLabel,Homeomorph.apply_symm_apply]
    change e.symm (P.total (ψ (param u))) = Q.base u.c at hv
    rw [hψ] at hv
    exact hv.symm
  exact hcont.congr heq

open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint

include hg he in
theorem add_regular
    (hc : ∀ u : StableClasses g (n+1), ∃ Q : CurvePatch g (n+1), VersalPatch Q ∧ u ∈ range Q.base)
    (hr : ∀ Q : CurvePatch g (n+1), VersalPatch Q →
      ∀ a : LabelLift (n := n) (ℓ := 0) (r := 1) P Q,
        ∃ U s, sectionOn (n := n) (ℓ := 0) (r := 1) (P := P) (Q := Q) U s a.order ∧ param a ∈ U ∧ s (param a) = a)
    (b : P.B) (x : (P.obj b).val.curve.C)
    (hx : x ∉ (P.obj b).val.curve.nodes) (hm : x ∉ range (P.obj b).val.mark) :
    letI := WT.dmTopology g (n+1)
    ContinuousAt (e.symm ∘ P.total) (P.realise b x).val := by
  let B : StableMarked g (n+1) := ⟨addMark (P.obj b) x hx hm, stable_addMark _ _ hx hm⟩
  obtain ⟨Q,hQ,c,heq⟩ := hc (DMcoarsePoint _ B)
  obtain ⟨i⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ B (Q.obj c)).mp heq.symm)
  let y : Fin 1 → (P.obj b).val.curve.C := fun _ => x
  have he' : newLabels (n := n) (ℓ := 0) (P.obj b).val y = B.val.mark := by
    funext j
    obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective j
    simp only [newLabels, Function.comp_apply,Equiv.symm_apply_apply]
    rcases u with k | k
    · change (P.obj b).val.mark k =
        Fin.snoc (α := fun _ => (P.obj b).val.curve.C) (P.obj b).val.mark x k.castSucc
      rw [Fin.snoc_castSucc]
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      change x = Fin.snoc (α := fun _ => (P.obj b).val.curve.C)
        (P.obj b).val.mark x (Fin.last n)
      rw [Fin.snoc_last]
  have hl : legalMarks (P.obj b).val.curve.ν (newLabels (n := n) (ℓ := 0) (P.obj b).val y) := by
    rw [he']
    exact B.val.legal
  have hb : remarkCurve (n := n) (ℓ := 0) (P.obj b).val y hl = B.val := by
    unfold remarkCurve
    congr 1
  let a : LabelLift (n := n) (ℓ := 0) (r := 1) P Q :=
    ⟨b, y, hl, c, 1, by rw [hb,reindex_one]; exact i⟩
  obtain ⟨_,_,hs,hu,_⟩ := hr Q hQ a
  exact add_near hg e he hQ.1 a hs hu

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
