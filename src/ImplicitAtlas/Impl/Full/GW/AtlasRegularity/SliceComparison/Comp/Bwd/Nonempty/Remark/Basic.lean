import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdNonemptyStages
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Evaluation
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.DropSmooth

/-!
# Local Continuous Section of Remarking Isomorphisms (Pardon B.1.9)

Proves `ImplicitAtlas.Full.GW.SliceHomeoBwdNonemptyStages.LocalRemarkSection`:
given two holomorphic stable curve patches `P : CurvePatch g (n + ℓ)` and
`Q : CurvePatch g (n + r)` with a central remarking isomorphism `iso₀` from
`remarkCurve (P.obj b₀).val y₀ h₀` to `(Q.obj c₀).val`, constructs an open
neighborhood `U` of `(b₀, fun k => (P.realise b₀ (y₀ k)).val)` in
`P.B × (Fin r → P.T)` and continuous maps `c : P.B × (Fin r → P.T) → Q.B` and
`f : (P.B × (Fin r → P.T)) × P.T → Q.T` realizing remarking isomorphisms on
every fibre in `U` and matching `(c₀, iso₀)` at the center.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
open Pad

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Remark.Basic

set_option maxHeartbeats 1600000 in
/-- Local continuous section of remarking isomorphisms between holomorphic
stable curve patches `P` and `Q`. -/
theorem proved : ImplicitAtlas.Full.GW.SliceHomeoBwdNonemptyStages.LocalRemarkSection := by
  classical
  intro g n ℓ r hℓ hr P Q hP hQ b₀ c₀ y₀ h₀ iso₀
  let z₀ : PatchLabels P r := ⟨b₀, y₀⟩
  let pts₀ : Fin r → P.T := fun k => (P.realise b₀ (y₀ k)).val
  obtain ⟨Vb, U, β, φ, ha, h0, hβ, hf, hφ, hcompat⟩ := source P hP z₀ h₀
  let F := P.toData hP
  let G := extended P hP hℓ Vb U hcompat hf
  let t₀ : Move.B F hℓ Vb U := center F hℓ Vb U b₀ ha h0
  have hdec0 : decode P hP hℓ Vb U hcompat t₀ = z₀ :=
    read_tuple P hP hℓ Vb U hcompat t₀ z₀ rfl (fun i => at_zero F (hφ i))
  have hstable0 : IsStable (markedRelation g (n + r)) (Label.marked z₀ h₀) :=
    (IsStable.congr_iff (markedRelation g (n + r))
      (markedIso_iff_nonemptyIso.mpr ⟨iso₀⟩)).mpr (Q.obj c₀).property
  have hstable_cut : IsStable (markedRelation g (n + r)) (cut P hP hℓ Vb U hcompat t₀) :=
    cut_stable P hP hℓ Vb U hcompat hβ t₀ z₀ hdec0 h₀ hstable0
  obtain ⟨R, hR, S_cls, f_R, u_R, hS_cls, ht₀S, hf_R, hu_R, hi_R⟩ :=
    drop_locally_smooth (Move.count n ℓ r) hr G t₀ hstable_cut
  -- Central isomorphism from `marked z₀ h₀` to `R.obj (f_R t₀)`
  obtain ⟨i₀, hi₀⟩ := hi_R t₀ ht₀S
  let j₀ : MarkedCurve.Iso (Label.marked z₀ h₀) (R.obj (f_R t₀)).val :=
    { lift := i₀.lift
      hom := i₀.hom
      hom_ν := i₀.hom_ν
      hom_mark := fun k => by
        have hk : (Label.marked z₀ h₀).mark k = (cut P hP hℓ Vb U hcompat t₀).mark k := by
          have h1 : ∀ (z : PatchLabels P r) (hl : Label.valid z) (hz : z.1 = b₀),
              z = decode P hP hℓ Vb U hcompat t₀ →
              (hz ▸ (Label.marked z hl).mark k : (P.obj b₀).val.curve.C) =
                (cut P hP hℓ Vb U hcompat t₀).mark k := by
            rintro z hl hz rfl
            exact congrFun (decode_labels P hP hℓ Vb U hcompat hβ t₀) k
          exact h1 z₀ h₀ rfl hdec0.symm
        exact (congrArg i₀.hom hk).trans (i₀.hom_mark k) }
  -- Local transition from the versal patch `R` to `Q` matching `j₀.symm.trans iso₀`
  obtain ⟨f₁, u₁, hf₁_mem, hf₁_eq, hu₁_src, _, _, _, _, _, hu₁_mid, hu₁_fib⟩ :=
    hR.2 Q hQ (f_R t₀) c₀ (j₀.symm.trans iso₀)
  -- Open encoding domain in `P.B × (Fin r → P.T)`
  let w : (Fin r → P.T) → Coord r := fun t j => (φ j (t j)).2
  let D_enc : Set (P.B × (Fin r → P.T)) :=
    {p | p.1 ∈ Vb ∧ (∀ j, p.2 j ∈ (φ j).source) ∧ w p.2 ∈ U}
  have hD_open : IsOpen D_enc := by
    refine (Vb.isOpen.preimage continuous_fst).inter ?_
    have hsrc : IsOpen {p : P.B × (Fin r → P.T) | ∀ j, p.2 j ∈ (φ j).source} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j =>
        (φ j).open_source.preimage ((continuous_apply j).comp continuous_snd)
    have hw_cont : ContinuousOn (fun p : P.B × (Fin r → P.T) => w p.2)
        {p : P.B × (Fin r → P.T) | ∀ j, p.2 j ∈ (φ j).source} := by
      refine continuousOn_pi.mpr fun j => ?_
      have hφ_c : ContinuousOn (fun p : P.B × (Fin r → P.T) => φ j (p.2 j))
          {p : P.B × (Fin r → P.T) | ∀ k, p.2 k ∈ (φ k).source} :=
        (φ j).continuousOn.comp ((continuous_apply j).comp continuous_snd).continuousOn
          fun p hp => hp j
      exact continuous_snd.comp_continuousOn hφ_c
    exact hw_cont.isOpen_inter_preimage hsrc U.isOpen
  let f_base : P.B × (Fin r → P.T) → Move.B F hℓ Vb U := fun p =>
    if hp : p ∈ D_enc then
      Pad.join (baseChange hℓ r) U (⟨p.1, hp.1⟩ : Vb) ⟨w p.2, hp.2.2⟩
    else t₀
  have hf_base_cont : ContinuousOn f_base D_enc := by
    intro p hp
    have hV_c : ContinuousOn (fun q : P.B × (Fin r → P.T) =>
        if hq : q ∈ D_enc then (⟨q.1, hq.1⟩ : Vb) else ⟨b₀, ha⟩) D_enc := by
      intro q hq
      apply Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      exact continuous_fst.continuousWithinAt.congr
        (fun r hr => by simp [hr]) (by simp [hq])
    have hU_c : ContinuousOn (fun q : P.B × (Fin r → P.T) =>
        if hq : q ∈ D_enc then (⟨w q.2, hq.2.2⟩ : U) else ⟨0, h0⟩) D_enc := by
      intro q hq
      apply Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      have hw' : ContinuousOn (fun r : P.B × (Fin r → P.T) => w r.2) D_enc := by
        refine continuousOn_pi.mpr fun j => ?_
        exact ((φ j).continuousOn.comp ((continuous_apply j).comp continuous_snd).continuousOn
          (fun r hr => hr.2.1 j)).snd
      exact (hw' q hq).congr (fun r hr => by simp [hr]) (by simp [hq])
    have hprod := (hV_c p hp).prod (hU_c p hp)
    exact hprod.congr (fun q hq => by simp [f_base, hq, Pad.join]) (by simp [f_base, hp, Pad.join])
  -- Open neighborhood `dom` where `f_base`, `f_R`, `f₁` compose cleanly
  let dom : Set (P.B × (Fin r → P.T)) :=
    D_enc ∩ {p | f_base p ∈ S_cls ∧ f_R (f_base p) ∈ f₁.source}
  have hdom_open : IsOpen dom := by
    have h1 : IsOpen (D_enc ∩ f_base ⁻¹' S_cls) :=
      hf_base_cont.isOpen_inter_preimage hD_open hS_cls
    have hfR_c : ContinuousOn (f_R ∘ f_base) (D_enc ∩ f_base ⁻¹' S_cls) :=
      hf_R.continuousOn.comp (hf_base_cont.mono inter_subset_left) (fun _ hp => hp.2)
    have h2 : IsOpen ((D_enc ∩ f_base ⁻¹' S_cls) ∩ (f_R ∘ f_base) ⁻¹' f₁.source) :=
      hfR_c.isOpen_inter_preimage h1 f₁.open_source
    convert h2 using 1; ext p; simp [dom, and_assoc]
  -- Default point in `restrictTotal F Vb.carrier Vb.isOpen`
  obtain ⟨u_def⟩ := (F.geom.norm b₀).surface.nonempty
  let c_def : restrictTotal F Vb.carrier Vb.isOpen :=
    ⟨((F.geom.norm b₀).ν u_def).val, by
      change P.F.proj ((F.geom.norm b₀).ν u_def).val ∈ Vb
      rw [show P.F.proj ((F.geom.norm b₀).ν u_def).val = b₀ from ((F.geom.norm b₀).ν u_def).property]
      exact ha⟩
  -- Total-space encoding map
  let f_enc : (P.B × (Fin r → P.T)) × P.T → Move.T F hℓ Vb U := fun q =>
    if hq : (P.F.proj q.2, q.1.2) ∈ D_enc then
      Pad.join (totalChange hℓ r) U
        (⟨q.2, hq.1⟩ : restrictTotal F Vb.carrier Vb.isOpen) ⟨w q.1.2, hq.2.2⟩
    else Pad.join (totalChange hℓ r) U c_def ⟨0, h0⟩
  have hf_enc_proj : ∀ q, (P.F.proj q.2, q.1.2) ∈ D_enc →
      G.F.proj (f_enc q) = f_base (P.F.proj q.2, q.1.2) := fun q hq => by
    simp only [f_enc, f_base, dif_pos hq]; rfl
  have hf_enc_forget : ∀ q, (P.F.proj q.2, q.1.2) ∈ D_enc →
      Move.forget F hℓ Vb U (f_enc q) = q.2 := fun q hq => by
    simp only [f_enc, dif_pos hq, Move.forget, Pad.oldTotal]; rfl
  -- Output maps `c` and `f`
  let cMap : P.B × (Fin r → P.T) → Q.B := fun p => f₁ (f_R (f_base p))
  let fMap : (P.B × (Fin r → P.T)) × P.T → Q.T := fun q => u₁ (u_R (f_enc q))
  -- Continuity of `cMap` on `dom`
  have hc_cont : ContinuousOn cMap dom := by
    have hfR_c : ContinuousOn (f_R ∘ f_base) dom :=
      hf_R.continuousOn.comp (hf_base_cont.mono inter_subset_left) (fun _ hp => hp.2.1)
    exact f₁.continuousOn.comp hfR_c (fun _ hp => hp.2.2)
  -- Continuity of `fMap` on `F_dom := {z | z.1 ∈ dom ∧ P.F.proj z.2 = z.1.1}`
  let F_dom : Set ((P.B × (Fin r → P.T)) × P.T) :=
    {z | z.1 ∈ dom ∧ P.F.proj z.2 = z.1.1}
  have hf_enc_cont : ContinuousOn f_enc F_dom := by
    intro q hq
    have hqD : ∀ r ∈ F_dom, (P.F.proj r.2, r.1.2) ∈ D_enc := fun r hr => by
      have : (P.F.proj r.2, r.1.2) = r.1 := Prod.ext hr.2 rfl
      rw [this]; exact hr.1.1
    have hT_c : ContinuousOn (fun r : (P.B × (Fin r → P.T)) × P.T =>
        if hr : (P.F.proj r.2, r.1.2) ∈ D_enc then
          (⟨r.2, hr.1⟩ : restrictTotal F Vb.carrier Vb.isOpen)
        else c_def) F_dom := by
      intro r hr
      apply Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      exact continuous_snd.continuousWithinAt.congr
        (fun s hs => by simp [hqD s hs]) (by simp [hqD r hr])
    have hU_c : ContinuousOn (fun x : (P.B × (Fin r → P.T)) × P.T =>
        if hx : (P.F.proj x.2, x.1.2) ∈ D_enc then
          (⟨w x.1.2, hx.2.2⟩ : U)
        else ⟨0, h0⟩) F_dom := by
      intro x hx
      apply Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      have hw' : ContinuousOn (fun s : (P.B × (Fin r → P.T)) × P.T => w s.1.2) F_dom := by
        refine continuousOn_pi.mpr fun j => ?_
        have hcomp : ContinuousOn (fun s : (P.B × (Fin r → P.T)) × P.T => φ j (s.1.2 j)) F_dom :=
          (φ j).continuousOn.comp
            (((continuous_apply j).comp continuous_snd).comp continuous_fst).continuousOn
            (fun s hs => (hqD s hs).2.1 j)
        exact continuous_snd.comp_continuousOn hcomp
      exact (hw' x hx).congr (fun s hs => by simp [hqD s hs]) (by simp [hqD x hx])
    have hprod := (hT_c q hq).prod (hU_c q hq)
    exact hprod.congr
      (fun r hr => by simp [f_enc, hqD r hr, Pad.join])
      (by simp [f_enc, hqD q hq, Pad.join])
  have hf_cont : ContinuousOn fMap F_dom := by
    have hmap1 : MapsTo f_enc F_dom (G.F.proj ⁻¹' S_cls) := by
      intro q hq
      have hq1 : (P.F.proj q.2, q.1.2) = q.1 := Prod.ext hq.2 rfl
      change G.F.proj (f_enc q) ∈ S_cls
      rw [hf_enc_proj q (hq1.symm ▸ hq.1.1), hq1]
      exact hq.1.2.1
    have h1 : ContinuousOn (u_R ∘ f_enc) F_dom :=
      hu_R.continuousOn.comp hf_enc_cont hmap1
    have hmap2 : MapsTo (u_R ∘ f_enc) F_dom u₁.source := by
      intro q hq
      rw [hu₁_src, mem_preimage]
      have hq1 : (P.F.proj q.2, q.1.2) = q.1 := Prod.ext hq.2 rfl
      have hpr : G.F.proj (f_enc q) = f_base q.1 := by
        rw [hf_enc_proj q (hq1.symm ▸ hq.1.1), hq1]
      obtain ⟨i, hi⟩ := hi_R (f_base q.1) hq.1.2.1
      obtain ⟨x, hx⟩ := (G.realise (f_base q.1)).surjective ⟨f_enc q, hpr⟩
      have hxq : (G.realise (f_base q.1) x).val = f_enc q := congrArg Subtype.val hx
      change R.F.proj (u_R (f_enc q)) ∈ f₁.source
      rw [← hxq, hi x, (R.realise _ _).property]
      exact hq.1.2.2
    exact u₁.continuousOn.comp h1 hmap2
  -- Central membership and values
  have hD0 : (b₀, pts₀) ∈ D_enc :=
    ⟨ha, fun j => (hφ j).1, by
      rw [show w pts₀ = 0 from funext fun j => congrArg Prod.snd (hφ j).2.1]
      exact h0⟩
  have hf_base0 : f_base (b₀, pts₀) = t₀ := by
    simp only [f_base, dif_pos hD0, t₀, Move.center]
    exact congrArg _ (Subtype.ext (funext fun j => congrArg Prod.snd (hφ j).2.1))
  have hdom0 : (b₀, pts₀) ∈ dom :=
    ⟨hD0, by rwa [hf_base0], by rwa [hf_base0]⟩
  have hc0 : cMap (b₀, pts₀) = c₀ := by
    simp only [cMap, hf_base0, hf₁_eq]
  have hf0 : ∀ x, fMap ((b₀, pts₀), (P.realise b₀ x).val) = (Q.realise c₀ (iso₀.hom x)).val := by
    intro x
    show u₁ (u_R (f_enc ((b₀, pts₀), (P.realise b₀ x).val))) = _
    have h_enc0 : f_enc ((b₀, pts₀), (P.realise b₀ x).val) = (G.realise t₀ x).val := by
      have hpr : P.F.proj (P.realise b₀ x).val = b₀ := (P.realise b₀ x).property
      have hqD : (P.F.proj (P.realise b₀ x).val, pts₀) ∈ D_enc := hpr.symm ▸ hD0
      exact determined P hP hℓ Vb U (f_enc ((b₀, pts₀), (P.realise b₀ x).val))
        (G.realise t₀ x).val
        ((hf_enc_proj _ hqD).trans (by rw [hpr, hf_base0]; exact ((G.realise t₀ x).property).symm))
        ((hf_enc_forget _ hqD).trans rfl)
    rw [h_enc0, hi₀ x, hu₁_mid (i₀.hom x)]
    have hhom : (j₀.symm.trans iso₀).hom (i₀.hom x) = iso₀.hom x := by
      change iso₀.hom (j₀.hom.symm (j₀.hom x)) = iso₀.hom x
      rw [j₀.hom.symm_apply_apply]
    rw [hhom]
  -- Fibrewise remarking isomorphism for all `(b, y)` in `dom`
  have hfib : ∀ (b : P.B) (y : Fin r → (P.obj b).val.curve.C),
      (b, fun k => (P.realise b (y k)).val) ∈ dom →
      ∃ (h : legalMarks (P.obj b).val.curve.ν
          (newLabels (n := n) (ℓ := ℓ) (P.obj b).val y))
        (e : MarkedCurve.Iso
          (remarkCurve (n := n) (ℓ := ℓ) (P.obj b).val y h)
          (Q.obj (cMap (b, fun k => (P.realise b (y k)).val))).val),
        ∀ z, fMap ((b, fun k => (P.realise b (y k)).val), (P.realise b z).val) =
          (Q.realise (cMap (b, fun k => (P.realise b (y k)).val)) (e.hom z)).val := by
    intro b y hby
    let pts : Fin r → P.T := fun k => (P.realise b (y k)).val
    let t := f_base (b, pts)
    have hD : (b, pts) ∈ D_enc := hby.1
    have hdec : decode P hP hℓ Vb U hcompat t = ⟨b, y⟩ := by
      apply read_tuple P hP hℓ Vb U hcompat t ⟨b, y⟩
      · simp only [t, f_base, dif_pos hD, loc, Pad.oldBase, Pad.left, Pad.join]
      · intro j
        have hcoord : coord F hℓ Vb U t j = (φ j ((P.realise b (y j)).val)).2 := by
          simp only [t, f_base, dif_pos hD, coord, Pad.right, Pad.join, w, pts]
        rw [hcoord]
        have hsrc : (P.realise b (y j)).val ∈ (φ j).source := hby.1.2.1 j
        have hpt := at_source F (hφ j) hsrc
        have hpr : F.F.proj (P.realise b (y j)).val = b := (P.realise b (y j)).property
        rw [hpr] at hpt
        exact hpt
    obtain ⟨i_R, hi_Rt⟩ := hi_R t hby.2.1
    obtain ⟨h_val, j_R, hj_R⟩ := eval_descend P hP hℓ Vb U hcompat hβ hf t ⟨b, y⟩ hdec
      (fun x => f_enc ((b, pts), x))
      (fun x hx => ⟨(hf_enc_proj _ (hx.symm ▸ hby.1)).trans (by rw [hx]),
        hf_enc_forget _ (hx.symm ▸ hby.1)⟩)
      R (f_R t) u_R i_R hi_Rt
    obtain ⟨i₁, hi₁⟩ := hu₁_fib (f_R t) hby.2.2
    refine ⟨h_val, j_R.trans i₁, fun z => ?_⟩
    show u₁ (u_R (f_enc ((b, pts), (P.realise b z).val))) =
      (Q.realise (f₁ (f_R t)) (i₁.hom (j_R.hom z))).val
    rw [hj_R z, hi₁ (j_R.hom z)]
  exact ⟨dom, hdom_open, hdom0, cMap, fMap, hc_cont, hf_cont, hc0, hf0, hfib⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Remark.Basic
