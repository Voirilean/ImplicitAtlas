import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Evaluation
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.DropSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Cutoff

/-!
# Smooth relabelling maps for Pardon (B.1.9)

Constructs `Vertical.Relabelling P d` together with the central fibre agreement and openness of
the smoothness domain `{q | (P.F.proj q.2, q.1) ∈ L.domain}`.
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
open Pad

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

set_option maxHeartbeats 1600000 in
/-- Construct a smooth `Vertical.Relabelling P d` matching the prescribed central fibre
identification `e₀`, with smoothness on the open set `{q | (P.F.proj q.2, q.1) ∈ L.domain}`. -/
theorem build_relabelling
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {g n ℓ : ℕ}
    (hatlas : atlas.Holomorphic) (hg : stableRange g (n + ℓ))
    (P : CurvePatch g (n + ℓ)) (hP : WT.HolomorphicPatch P)
    (d : ThickeningDatum g n atlas J)
    (s : P.B) (y₀ : Fin d.r → (P.obj s).val.curve.C)
    (hlegal : Label.valid (n := n) (ℓ := ℓ) (⟨s, y₀⟩ : PatchLabels P d.r))
    (m₀ : d.M) (σ₀ : Equiv.Perm (Fin d.r))
    (e₀ : MarkedCurve.Iso
      (Label.marked (n := n) (ℓ := ℓ) (⟨s, y₀⟩ : PatchLabels P d.r) hlegal)
      (reindex (n := n) (d.family.obj m₀).val σ₀)) :
    ∃ L : Vertical.Relabelling P d,
      ((s, Vertical.listPoints P s y₀) ∈ L.domain ∧
       ∀ x, L.lift (Vertical.listPoints P s y₀) (P.realise s x).val =
         (d.family.realise m₀ (e₀.hom x)).val) ∧
      ContMDiffOn
        ((ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
          𝓘(ℝ, TotalModel g (n + ℓ)))
        𝓘(ℝ, TotalModel g (n + d.r)) ∞
        (fun q : (Fin d.r → P.T) × P.T => L.lift q.1 q.2)
        {q | (P.F.proj q.2, q.1) ∈ L.domain} := by
  classical
  have hr : stableRange g (n + d.r) := markedRange_iff.mp d.range_ok
  let z₀ : PatchLabels P d.r := ⟨s, y₀⟩
  obtain ⟨Vb, U, β, φ, ha, h0, hβ, hf, hφ, hcompat⟩ := source P hP z₀ hlegal
  let F := P.toData hP
  let G := extended P hP hg Vb U hcompat hf
  let t₀ : Move.B F hg Vb U := center F hg Vb U s ha h0
  have hdec0 : decode P hP hg Vb U hcompat t₀ = z₀ :=
    read_tuple P hP hg Vb U hcompat t₀ z₀ rfl (fun i => at_zero F (hφ i))
  have hstable0 : IsStable (markedRelation g (n + d.r)) (Label.marked z₀ hlegal) :=
    (IsStable.congr_iff (markedRelation g (n + d.r))
      (markedIso_iff_nonemptyIso.mpr ⟨e₀⟩)).mpr (stable_reindex _ _ (d.family.obj m₀).property)
  have hstable_cut : IsStable (markedRelation g (n + d.r)) (cut P hP hg Vb U hcompat t₀) :=
    cut_stable P hP hg Vb U hcompat hβ t₀ z₀ hdec0 hlegal hstable0
  obtain ⟨R, hR, S_cls, f_R, u_R, hS_cls, ht₀S, hf_R, hu_R, hi_R⟩ :=
    drop_locally_smooth (Move.count n ℓ d.r) hr G t₀ hstable_cut
  -- Central isomorphism from `marked z₀ hlegal` to `R.obj (f_R t₀)`
  obtain ⟨i₀, hi₀⟩ := hi_R t₀ ht₀S
  let j₀ : MarkedCurve.Iso (Label.marked z₀ hlegal) (R.obj (f_R t₀)).val :=
    { lift := i₀.lift
      hom := i₀.hom
      hom_ν := i₀.hom_ν
      hom_mark := fun k => by
        have hk : (Label.marked z₀ hlegal).mark k = (cut P hP hg Vb U hcompat t₀).mark k := by
          have h1 : ∀ (z : PatchLabels P d.r) (hl : Label.valid z) (hz : z.1 = s),
              z = decode P hP hg Vb U hcompat t₀ →
              (hz ▸ (Label.marked z hl).mark k : (P.obj s).val.curve.C) =
                (cut P hP hg Vb U hcompat t₀).mark k := by
            rintro z hl hz rfl
            exact congrFun (decode_labels P hP hg Vb U hcompat hβ t₀) k
          exact h1 z₀ hlegal rfl hdec0.symm
        exact (congrArg i₀.hom hk).trans (i₀.hom_mark k) }
  -- Atlas chart `Q` around `R.obj (f_R t₀)`
  let x_R : StableClasses g (n + d.r) := DMcoarsePoint (markedRelation g (n + d.r)) (R.obj (f_R t₀))
  let Q : CurvePatch g (n + d.r) := atlas.charts g (n + d.r) hr x_R
  obtain ⟨b_Q, hb_Q⟩ := atlas.covers g (n + d.r) hr x_R
  obtain ⟨e_RQ⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ _ _).mp hb_Q.symm)
  obtain ⟨f₁, u₁, hf₁_mem, hf₁_eq, hu₁_src, _, hf₁_hol, _, hu₁_hol, _, hu₁_mid, hu₁_fib⟩ :=
    hR.2 Q (hatlas g (n + d.r) hr x_R) (f_R t₀) b_Q e_RQ
  -- Local pullback from `d.family` to `Q`
  let e_mQ : AuxiliaryIso (n := n) (d.family.obj m₀) (Q.obj b_Q) σ₀⁻¹ :=
    (unreindexIso e₀).trans (reindexIso σ₀⁻¹ (j₀.trans e_RQ))
  obtain ⟨f₂, u₂, hf₂_mem, hf₂_eq, hu₂_src, hu₂_tgt, _, _, _, hu₂_symm_sm, hu₂_mid, hu₂_fib⟩ :=
    (d.presentation x_R).1 m₀ b_Q σ₀⁻¹ e_mQ
  -- Define the open domain in `P.B × (Fin d.r → P.T)` and the encoding maps
  let w : (Fin d.r → P.T) → Coord d.r := fun t j => (φ j (t j)).2
  let D_enc : Set (P.B × (Fin d.r → P.T)) :=
    {p | p.1 ∈ Vb ∧ (∀ j, p.2 j ∈ (φ j).source) ∧ w p.2 ∈ U}
  have hD_open : IsOpen D_enc := by
    refine (Vb.isOpen.preimage continuous_fst).inter ?_
    have hsrc : IsOpen {p : P.B × (Fin d.r → P.T) | ∀ j, p.2 j ∈ (φ j).source} := by
      rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun j =>
        (φ j).open_source.preimage ((continuous_apply j).comp continuous_snd)
    have hw_cont : ContinuousOn (fun p : P.B × (Fin d.r → P.T) => w p.2)
        {p : P.B × (Fin d.r → P.T) | ∀ j, p.2 j ∈ (φ j).source} := by
      refine continuousOn_pi.mpr fun j => ?_
      have hφ_c : ContinuousOn (fun p : P.B × (Fin d.r → P.T) => φ j (p.2 j))
          {p : P.B × (Fin d.r → P.T) | ∀ k, p.2 k ∈ (φ k).source} :=
        (φ j).continuousOn.comp ((continuous_apply j).comp continuous_snd).continuousOn
          fun p hp => hp j
      exact continuous_snd.comp_continuousOn hφ_c
    exact hw_cont.isOpen_inter_preimage hsrc U.isOpen
  let f_base : P.B × (Fin d.r → P.T) → Move.B F hg Vb U := fun p =>
    if hp : p ∈ D_enc then
      Pad.join (baseChange hg d.r) U (⟨p.1, hp.1⟩ : Vb) ⟨w p.2, hp.2.2⟩
    else t₀
  have hf_base_cont : ContinuousOn f_base D_enc := by
    intro p hp
    have hV_c : ContinuousOn (fun q : P.B × (Fin d.r → P.T) =>
        if hq : q ∈ D_enc then (⟨q.1, hq.1⟩ : Vb) else ⟨s, ha⟩) D_enc := by
      intro q hq
      apply Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      exact continuous_fst.continuousWithinAt.congr
        (fun r hr => by simp [hr]) (by simp [hq])
    have hU_c : ContinuousOn (fun q : P.B × (Fin d.r → P.T) =>
        if hq : q ∈ D_enc then (⟨w q.2, hq.2.2⟩ : U) else ⟨0, h0⟩) D_enc := by
      intro q hq
      apply Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      have hw' : ContinuousOn (fun r : P.B × (Fin d.r → P.T) => w r.2) D_enc := by
        refine continuousOn_pi.mpr fun j => ?_
        exact ((φ j).continuousOn.comp ((continuous_apply j).comp continuous_snd).continuousOn
          (fun r hr => hr.2.1 j)).snd
      exact (hw' q hq).congr (fun r hr => by simp [hr]) (by simp [hq])
    have hprod := (hV_c p hp).prod (hU_c p hp)
    exact hprod.congr (fun q hq => by simp [f_base, hq, Pad.join]) (by simp [f_base, hp, Pad.join])
  -- The domain where the full 4-step chain is defined
  let dom : Set (P.B × (Fin d.r → P.T)) :=
    D_enc ∩ {p | f_base p ∈ S_cls ∧ f_R (f_base p) ∈ f₁.source ∧ f₁ (f_R (f_base p)) ∈ f₂.target}
  have hdom_open : IsOpen dom := by
    have h1 : IsOpen (D_enc ∩ f_base ⁻¹' S_cls) :=
      hf_base_cont.isOpen_inter_preimage hD_open hS_cls
    have hfR_c : ContinuousOn (f_R ∘ f_base) (D_enc ∩ f_base ⁻¹' S_cls) :=
      hf_R.continuousOn.comp (hf_base_cont.mono inter_subset_left) (fun _ hp => hp.2)
    have h2 : IsOpen ((D_enc ∩ f_base ⁻¹' S_cls) ∩ (f_R ∘ f_base) ⁻¹' f₁.source) :=
      hfR_c.isOpen_inter_preimage h1 f₁.open_source
    have hf1_c : ContinuousOn (f₁ ∘ f_R ∘ f_base)
        ((D_enc ∩ f_base ⁻¹' S_cls) ∩ (f_R ∘ f_base) ⁻¹' f₁.source) :=
      f₁.continuousOn.comp (hfR_c.mono inter_subset_left) (fun _ hp => hp.2)
    have h3 := hf1_c.isOpen_inter_preimage h2 f₂.open_target
    convert h3 using 1; ext p; simp [dom, and_assoc]
  -- Pick a default point in `restrictTotal F Vb.carrier Vb.isOpen`
  obtain ⟨u_def⟩ := (F.geom.norm s).surface.nonempty
  let c_def : restrictTotal F Vb.carrier Vb.isOpen :=
    ⟨((F.geom.norm s).ν u_def).val, by
      change P.F.proj ((F.geom.norm s).ν u_def).val ∈ Vb
      rw [show P.F.proj ((F.geom.norm s).ν u_def).val = s from ((F.geom.norm s).ν u_def).property]
      exact ha⟩
  -- Encoding map on total space
  let f_enc : (Fin d.r → P.T) × P.T → Move.T F hg Vb U := fun q =>
    if hq : (P.F.proj q.2, q.1) ∈ D_enc then
      Pad.join (totalChange hg d.r) U (⟨q.2, hq.1⟩ : restrictTotal F Vb.carrier Vb.isOpen) ⟨w q.1, hq.2.2⟩
    else Pad.join (totalChange hg d.r) U c_def ⟨0, h0⟩
  have hf_enc_proj : ∀ q, (P.F.proj q.2, q.1) ∈ D_enc →
      G.F.proj (f_enc q) = f_base (P.F.proj q.2, q.1) := fun q hq => by
    simp only [f_enc, f_base, dif_pos hq]; rfl
  have hf_enc_forget : ∀ q, (P.F.proj q.2, q.1) ∈ D_enc →
      Move.forget F hg Vb U (f_enc q) = q.2 := fun q hq => by
    simp only [f_enc, dif_pos hq, Move.forget, Pad.oldTotal]; rfl
  -- Smoothness of `f_enc` on `W_open := {q | (P.F.proj q.2, q.1) ∈ dom}`
  let W_open : Set ((Fin d.r → P.T) × P.T) := {q | (P.F.proj q.2, q.1) ∈ dom}
  have hW_open : IsOpen W_open :=
    hdom_open.preimage ((P.F.proj_continuous.comp continuous_snd).prod_mk continuous_fst)
  have hf_enc_sm : ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + ℓ + d.r)) ∞ f_enc W_open := by
    let IP := (ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
      𝓘(ℝ, TotalModel g (n + ℓ))
    let q_total : (Fin d.r → P.T) × P.T → restrictTotal F Vb.carrier Vb.isOpen := fun q =>
      if hq : (P.F.proj q.2, q.1) ∈ D_enc then ⟨q.2, hq.1⟩ else c_def
    let q_coord : (Fin d.r → P.T) × P.T → U := fun q =>
      if hq : (P.F.proj q.2, q.1) ∈ D_enc then ⟨w q.1, hq.2.2⟩ else ⟨0, h0⟩
    have hqt : ContMDiffOn IP 𝓘(ℝ, TotalModel g (n + ℓ)) ∞ q_total W_open := by
      intro q hq
      have hsub : ContMDiffWithinAt IP 𝓘(ℝ, TotalModel g (n + ℓ)) ∞
          (fun r : (Fin d.r → P.T) × P.T => (q_total r).val) W_open q :=
        contMDiffWithinAt_snd.congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => by
            simp [q_total, hr.1]) (by simp [q_total, hq.1])
      exact (contMDiffWithinAt_opens_iff (restrictTotal F Vb.carrier Vb.isOpen) q_total W_open q).mpr hsub
    have hqc : ContMDiffOn IP 𝓘(ℝ, Coord d.r) ∞ q_coord W_open := by
      intro q hq
      have hw_sm : ContMDiffWithinAt IP 𝓘(ℝ, Coord d.r) ∞
          (fun r : (Fin d.r → P.T) × P.T => w r.1) W_open q := by
        rw [contMDiffWithinAt_pi_space]
        intro j
        have hφj : ContMDiffOn 𝓘(ℝ, TotalModel g (n + ℓ)) 𝓘(ℝ, BaseModel g (n + ℓ) × ℂ) ∞
            (φ j) (φ j).source := contMDiffOn_real_of_complex (hφ j).2.2.1
        have hev : ContMDiffWithinAt IP 𝓘(ℝ, TotalModel g (n + ℓ)) ∞
            (fun r : (Fin d.r → P.T) × P.T => r.1 j) W_open q := by
          letI := P.geom.total
          exact ((contMDiff_pi_eval (E := TotalModel g (n + ℓ)) (M := P.T) j).contMDiffAt).comp_contMDiffWithinAt
            q contMDiffWithinAt_fst
        have hcomp := (hφj (q.1 j) (hq.1.2.1 j)).comp q hev (fun r hr => hr.1.2.1 j)
        exact (ContinuousLinearMap.snd ℝ (BaseModel g (n + ℓ)) ℂ).contMDiff.contMDiffAt.comp_contMDiffWithinAt q hcomp
      have hsub : ContMDiffWithinAt IP 𝓘(ℝ, Coord d.r) ∞
          (fun r : (Fin d.r → P.T) × P.T => (q_coord r).val) W_open q :=
        hw_sm.congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => by
            simp [q_coord, hr.1]) (by simp [q_coord, hq.1])
      exact (contMDiffWithinAt_opens_iff U q_coord W_open q).mpr hsub
    have hjoin_hol : ContMDiff 𝓘(ℂ, TotalModel g (n + ℓ) × Coord d.r)
        𝓘(ℂ, TotalModel g (n + ℓ + d.r)) ω
        (fun p : restrictTotal F Vb.carrier Vb.isOpen × U => Pad.join (totalChange hg d.r) U p.1 p.2) :=
      Pad.join_hol (totalChange hg d.r) U
        (by rw [modelWithCornersSelf_prod]; exact contMDiff_fst)
        (by rw [modelWithCornersSelf_prod]; exact contMDiff_snd)
    have hjoin : ContMDiff (𝓘(ℝ, TotalModel g (n + ℓ)).prod 𝓘(ℝ, Coord d.r))
        𝓘(ℝ, TotalModel g (n + ℓ + d.r)) ∞
        (fun p : restrictTotal F Vb.carrier Vb.isOpen × U => Pad.join (totalChange hg d.r) U p.1 p.2) := by
      rw [← modelWithCornersSelf_prod]
      exact contMDiff_real_of_complex' hjoin_hol
    have hcomp := hjoin.comp_contMDiffOn (hqt.prod_mk hqc)
    exact hcomp.congr fun q hq => by simp [f_enc, q_total, q_coord, hq.1]
  -- Define `lift`
  let liftFn : (Fin d.r → P.T) → P.T → d.C := fun t c =>
    u₂.symm (u₁ (u_R (f_enc (t, c))))
  -- Smoothness of `liftFn` on `W_open`
  have hlift_open : ContMDiffOn
      ((ModelWithCorners.pi (fun _ : Fin d.r => 𝓘(ℝ, TotalModel g (n + ℓ)))).prod
        𝓘(ℝ, TotalModel g (n + ℓ)))
      𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (fun q : (Fin d.r → P.T) × P.T => liftFn q.1 q.2) W_open := by
    have hmap1 : MapsTo f_enc W_open (G.F.proj ⁻¹' S_cls) := by
      intro q hq
      change G.F.proj (f_enc q) ∈ S_cls
      rw [hf_enc_proj q hq.1]
      exact hq.2.1
    have h1 := hu_R.comp hf_enc_sm hmap1
    have hmap2 : MapsTo (u_R ∘ f_enc) W_open u₁.source := by
      intro q hq
      rw [hu₁_src, mem_preimage]
      have hpr : G.F.proj (f_enc q) = f_base (P.F.proj q.2, q.1) := hf_enc_proj q hq.1
      obtain ⟨i, hi⟩ := hi_R (f_base (P.F.proj q.2, q.1)) hq.2.1
      obtain ⟨x, hx⟩ := (G.realise (f_base (P.F.proj q.2, q.1))).surjective ⟨f_enc q, hpr⟩
      have hxq : (G.realise (f_base (P.F.proj q.2, q.1)) x).val = f_enc q := congrArg Subtype.val hx
      change R.F.proj (u_R (f_enc q)) ∈ f₁.source
      rw [← hxq, hi x, (R.realise _ _).property]
      exact hq.2.2.1
    have h2 := (contMDiffOn_real_of_complex hu₁_hol).comp h1 hmap2
    have hmap3 : MapsTo (u₁ ∘ u_R ∘ f_enc) W_open u₂.target := by
      intro q hq
      rw [hu₂_tgt, mem_preimage]
      have hpr : G.F.proj (f_enc q) = f_base (P.F.proj q.2, q.1) := hf_enc_proj q hq.1
      obtain ⟨i, hi⟩ := hi_R (f_base (P.F.proj q.2, q.1)) hq.2.1
      obtain ⟨x, hx⟩ := (G.realise (f_base (P.F.proj q.2, q.1))).surjective ⟨f_enc q, hpr⟩
      have hxq : (G.realise (f_base (P.F.proj q.2, q.1)) x).val = f_enc q := congrArg Subtype.val hx
      obtain ⟨i₁, hi₁⟩ := hu₁_fib (f_R (f_base (P.F.proj q.2, q.1))) hq.2.2.1
      change Q.F.proj (u₁ (u_R (f_enc q))) ∈ f₂.target
      rw [← hxq, hi x, hi₁ (i.hom x), (Q.realise _ _).property]
      exact hq.2.2.2
    exact hu₂_symm_sm.comp h2 hmap3
  -- Classifies property on `dom`
  have hclassifies : ∀ (b : P.B) (y : Fin d.r → (P.obj b).val.curve.C),
      (b, Vertical.listPoints P b y) ∈ dom →
      Vertical.Classifies P d b y (liftFn (Vertical.listPoints P b y)) := by
    intro b y hby
    let t := f_base (b, Vertical.listPoints P b y)
    have hdec : decode P hP hg Vb U hcompat t = ⟨b, y⟩ := by
      apply read_tuple P hP hg Vb U hcompat t ⟨b, y⟩
      · simp only [t, f_base, dif_pos hby.1, loc, Pad.oldBase, Pad.left, Pad.join]
      · intro j
        have hloc : loc F hg Vb U t = b := by
          simp only [t, f_base, dif_pos hby.1, loc, Pad.oldBase, Pad.left, Pad.join]
        have hcoord : coord F hg Vb U t j = (φ j ((P.realise b (y j)).val)).2 := by
          simp only [t, f_base, dif_pos hby.1, coord, Pad.right, Pad.join, w, Vertical.listPoints]
        rw [hcoord]
        have hsrc : (P.realise b (y j)).val ∈ (φ j).source := hby.1.2.1 j
        have hpt := at_source F (hφ j) hsrc
        have hpr : F.F.proj (P.realise b (y j)).val = b := (P.realise b (y j)).property
        rw [hpr] at hpt
        exact hpt
    obtain ⟨i_R, hi_Rt⟩ := hi_R t hby.2.1
    obtain ⟨h_val, j_R, hj_R⟩ := eval_descend P hP hg Vb U hcompat hβ hf t ⟨b, y⟩ hdec
      (fun c => f_enc (Vertical.listPoints P b y, c))
      (fun c hc => ⟨(hf_enc_proj _ (hc.symm ▸ hby.1)).trans (by rw [hc]),
        hf_enc_forget _ (hc.symm ▸ hby.1)⟩)
      R (f_R t) u_R i_R hi_Rt
    obtain ⟨i₁, hi₁⟩ := hu₁_fib (f_R t) hby.2.2.1
    let m := f₂.symm (f₁ (f_R t))
    have hm_src : m ∈ f₂.source := f₂.map_target hby.2.2.2
    have hfm : f₂ m = f₁ (f_R t) := f₂.right_inv hby.2.2.2
    obtain ⟨τ, i₂, hi₂⟩ := hu₂_fib m hm_src
    have hi₂_cast : ∃ i₂' : AuxiliaryIso (n := n) (d.family.obj m) (Q.obj (f₁ (f_R t))) τ,
        ∀ x, u₂ (d.family.realise m x).val = (Q.realise (f₁ (f_R t)) (i₂'.hom x)).val := by
      have hsub : ∀ q : Q.B, f₂ m = q →
          ∃ i₂' : AuxiliaryIso (n := n) (d.family.obj m) (Q.obj q) τ,
            ∀ x, u₂ (d.family.realise m x).val = (Q.realise q (i₂'.hom x)).val := by
        rintro q rfl
        exact ⟨i₂, hi₂⟩
      exact hsub (f₁ (f_R t)) hfm
    obtain ⟨i₂', hi₂'⟩ := hi₂_cast
    let e_fin : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) (P.obj b).val y h_val)
        (reindex (n := n) (d.family.obj m).val τ⁻¹) :=
      j_R.trans (i₁.trans (unreindexIso i₂'))
    refine ⟨h_val, m, τ⁻¹, e_fin, fun x => ?_⟩
    show u₂.symm (u₁ (u_R (f_enc (Vertical.listPoints P b y, (P.realise b x).val)))) =
      (d.family.realise m (i₂'.hom.symm (i₁.hom (j_R.hom x)))).val
    rw [hj_R x, hi₁ (j_R.hom x)]
    have hinv := hi₂' (i₂'.hom.symm (i₁.hom (j_R.hom x)))
    rw [i₂'.hom.apply_symm_apply] at hinv
    rw [← hinv]
    exact u₂.left_inv (by rw [hu₂_src, mem_preimage, (d.family.realise m _).property]; exact hm_src)
  -- Central membership and central fibre agreement
  have hD0 : (s, Vertical.listPoints P s y₀) ∈ D_enc :=
    ⟨ha, fun j => (hφ j).1, by
      rw [show w (Vertical.listPoints P s y₀) = 0 from funext fun j => congrArg Prod.snd (hφ j).2.1]
      exact h0⟩
  have hf_base0 : f_base (s, Vertical.listPoints P s y₀) = t₀ := by
    simp only [f_base, dif_pos hD0, t₀, Move.center]
    exact congrArg _ (Subtype.ext (funext fun j => congrArg Prod.snd (hφ j).2.1))
  have hdom0 : (s, Vertical.listPoints P s y₀) ∈ dom :=
    ⟨hD0, by rwa [hf_base0], by rwa [hf_base0], by
      rw [hf_base0, hf₁_eq, ← hf₂_eq]; exact f₂.map_source hf₂_mem⟩
  have hcentral : ∀ x, liftFn (Vertical.listPoints P s y₀) (P.realise s x).val =
      (d.family.realise m₀ (e₀.hom x)).val := by
    intro x
    show u₂.symm (u₁ (u_R (f_enc (Vertical.listPoints P s y₀, (P.realise s x).val)))) = _
    have h_enc0 : f_enc (Vertical.listPoints P s y₀, (P.realise s x).val) = (G.realise t₀ x).val := by
      have hpr : P.F.proj (P.realise s x).val = s := (P.realise s x).property
      have hqD : (P.F.proj (P.realise s x).val, Vertical.listPoints P s y₀) ∈ D_enc := hpr.symm ▸ hD0
      exact determined P hP hg Vb U (f_enc (Vertical.listPoints P s y₀, (P.realise s x).val))
        (G.realise t₀ x).val
        ((hf_enc_proj _ hqD).trans (by rw [hpr, hf_base0]; exact ((G.realise t₀ x).property).symm))
        ((hf_enc_forget _ hqD).trans rfl)
    rw [h_enc0, hi₀ x, hu₁_mid (i₀.hom x)]
    have hmid := hu₂_mid (e₀.hom x)
    have hhom : e_mQ.hom (e₀.hom x) = e_RQ.hom (i₀.hom x) := by
      show e_RQ.hom (j₀.hom (e₀.hom.symm (e₀.hom x))) = e_RQ.hom (i₀.hom x)
      rw [e₀.hom.symm_apply_apply]; rfl
    rw [hhom] at hmid
    rw [← hmid]
    exact u₂.left_inv (by rw [hu₂_src, mem_preimage, (d.family.realise m₀ _).property]; exact hf₂_mem)
  exact ⟨⟨liftFn, dom, hdom_open, hclassifies, hlift_open.mono (fun _ h => h.1)⟩,
    ⟨hdom0, hcentral⟩, hlift_open⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
