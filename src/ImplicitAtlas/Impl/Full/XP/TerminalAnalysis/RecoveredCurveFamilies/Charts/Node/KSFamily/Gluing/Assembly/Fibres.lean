import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Data
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Norm.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Fibre.Basic

/-!
# The fibres of the plumbed family and their normalizations
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N] {m δ : ℕ} (S : Setup N m)

lemma nodeChart_hol (t : S.B) (x : N) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M := Fib S t) (nodeChart S x) (nodeChart S x).source := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  have h := S.psi_contMDiffAt (𝕜 := ℂ) (n := ω) t (.inl x) (z := y) hy
  have e : (nodeChart S x : Fib S t → ℂ) =
      (fun w : ℂ => w - chartAt ℂ x x) ∘ (S.psi t (.inl x) : Fib S t → ℂ) := by
    funext y'
    exact nodeChart_apply S x y'
  rw [e]
  exact (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp y h

lemma nodeChart_symm_hol (t : S.B) (x : N) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M' := Fib S t) (nodeChart S x).symm
      (nodeChart S x).target := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  have h := S.psi_symm_contMDiffAt (𝕜 := ℂ) (n := ω) t (.inl x) (w := z + chartAt ℂ x x)
    ((nodeChart_target_iff S x z).1 hz)
  have e : ((nodeChart S x).symm : ℂ → Fib S t) =
      ((S.psi t (.inl x)).symm : ℂ → Fib S t) ∘ fun w : ℂ => w + chartAt ℂ x x := by
    funext w
    exact nodeChart_symm S x w
  rw [e]
  exact ContMDiffAt.comp (M' := ℂ) (M'' := Fib S t) (g := (S.psi t (.inl x)).symm)
    (f := fun w : ℂ => w + chartAt ℂ x x) z h
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt

variable (br : Fin δ × Bool → N) (ρ : ℝ)

/-- The open node disc. -/
def disc (k : Fin δ × Bool) : Set N :=
  {x | x ∈ (nodeChart S (br k)).source ∧ ‖nodeChart S (br k) x‖ < ρ}

/-- The closed half disc. -/
def half (k : Fin δ × Bool) : Set N := (nodeChart S (br k)).symm '' Metric.closedBall 0 (ρ / 2)

lemma disc_open (k : Fin δ × Bool) : IsOpen (disc S br ρ k) := by
  have h := (nodeChart S (br k)).isOpen_inter_preimage
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ))
  have e : disc S br ρ k =
      (nodeChart S (br k)).source ∩ nodeChart S (br k) ⁻¹' Metric.ball 0 ρ := by
    ext x
    simp only [disc, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
  rw [e]
  exact h

/-- The disc data needed from the choice of radius. -/
structure Discs : Prop where
  pos : 0 < ρ
  cap : ∀ k, Metric.closedBall 0 ρ ⊆ (nodeChart S (br k)).target
  disj : Pairwise (fun k k' => Disjoint ((nodeChart S (br k)).symm '' Metric.closedBall 0 ρ)
    ((nodeChart S (br k')).symm '' Metric.closedBall 0 ρ))
  mem : ∀ k, br k ∈ S.O

variable {S br ρ}

namespace Discs

variable (H : Discs S br ρ)
include H

lemma symm_mem (k : Fin δ × Bool) {z : ℂ} (hz : ‖z‖ ≤ ρ) : z ∈ (nodeChart S (br k)).target :=
  H.cap k (mem_closedBall_zero_iff.2 hz)

lemma symm_disc (k : Fin δ × Bool) {z : ℂ} (hz : ‖z‖ < ρ) :
    (nodeChart S (br k)).symm z ∈ disc S br ρ k ∧
      nodeChart S (br k) ((nodeChart S (br k)).symm z) = z := by
  have h := H.symm_mem k hz.le
  refine ⟨⟨(nodeChart S (br k)).map_target h, ?_⟩, (nodeChart S (br k)).right_inv h⟩
  rw [(nodeChart S (br k)).right_inv h]
  exact hz

lemma disc_sub (k : Fin δ × Bool) {x : N} (hx : x ∈ disc S br ρ k) :
    x ∈ (nodeChart S (br k)).symm '' Metric.closedBall 0 ρ :=
  ⟨nodeChart S (br k) x, mem_closedBall_zero_iff.2 hx.2.le, (nodeChart S (br k)).left_inv hx.1⟩

lemma half_sub (k : Fin δ × Bool) :
    half S br ρ k ⊆ (nodeChart S (br k)).symm '' Metric.closedBall 0 ρ :=
  image_subset _ (Metric.closedBall_subset_closedBall (by linarith [H.pos]))

lemma half_disc (k : Fin δ × Bool) {x : N} (hx : x ∈ half S br ρ k) :
    x ∈ disc S br ρ k ∧ ‖nodeChart S (br k) x‖ ≤ ρ / 2 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' := mem_closedBall_zero_iff.1 hz
  have h := H.symm_disc k (lt_of_le_of_lt hz' (half_lt_self H.pos))
  exact ⟨h.1, by rw [h.2]; exact hz'⟩

lemma not_half {k : Fin δ × Bool} {x : N} (h : ρ / 2 < ‖nodeChart S (br k) x‖) :
    x ∉ half S br ρ k := fun hx => absurd (H.half_disc k hx).2 (not_le.2 h)

lemma uniq {k k' : Fin δ × Bool} {x : N} (hx : x ∈ disc S br ρ k) (hx' : x ∈ disc S br ρ k') :
    k = k' := by
  by_contra h
  exact Set.disjoint_left.1 (H.disj h) (H.disc_sub k hx) (H.disc_sub k' hx')

lemma br_disc (k : Fin δ × Bool) :
    br k ∈ disc S br ρ k ∧ nodeChart S (br k) (br k) = 0 := by
  have h := nodeChart_self S (H.mem k)
  exact ⟨⟨h.1, by rw [h.2, norm_zero]; exact H.pos⟩, h.2⟩

lemma symm_zero (k : Fin δ × Bool) : (nodeChart S (br k)).symm 0 = br k := by
  have h := nodeChart_self S (H.mem k)
  have := (nodeChart S (br k)).left_inv h.1
  rwa [h.2] at this

end Discs

variable (S br ρ)

/-- The normalization of the fibre over `(t, σ)`. -/
structure Nrm (t : S.B) (σ : Fin δ → ℂ) where
  Y : Type
  [topY : TopologicalSpace Y]
  [t2Y : T2Space Y]
  [compactY : CompactSpace Y]
  [chartsY : ChartedSpace ℂ Y]
  [mfdY : IsManifold 𝓘(ℂ, ℂ) ω Y]
  f : PartialHomeomorph (Fib S t) Y
  h : {e : Fin δ // σ e ≠ 0} → PartialHomeomorph ℂ Y
  f_source : f.source =
    (⋃ k : {e : Fin δ // σ e ≠ 0} × Bool, half S br ρ (k.1.1, k.2) : Set N)ᶜ
  h_source : ∀ e, (h e).source = {x : ℂ | ‖σ e.1‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}
  f_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f f.source
  f_symm_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f.symm f.target
  h_hol : ∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) (h e).source
  h_symm_hol : ∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e).symm (h e).target
  h_true : ∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ →
    h e x = f ((nodeChart S (br (e.1, true))).symm x)
  h_false : ∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ →
    h e (σ e.1 / x) = f ((nodeChart S (br (e.1, false))).symm x)
  cover : f.target ∪ (⋃ e, (h e).target) = univ
  middle : ∀ e x, ‖σ e.1‖ / ρ < ‖x‖ → ‖x‖ ≤ ρ / 2 → ‖σ e.1 / x‖ ≤ ρ / 2 → h e x ∉ f.target
  h_disj : Pairwise (fun e e' => Disjoint (h e).target (h e').target)

attribute [instance] Nrm.topY Nrm.t2Y Nrm.compactY Nrm.chartsY Nrm.mfdY

theorem exists_nrm (H : Discs S br ρ) (t : S.B) (σ : Fin δ → ℂ)
    (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) : Nonempty (Nrm S br ρ t σ) := by
  classical
  obtain ⟨Y, i1, i2, i3, i4, i5, f, h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    plumbingNormalization (Fib S t) {e : Fin δ // σ e ≠ 0}
      (fun k => show PartialHomeomorph (Fib S t) ℂ from nodeChart (N := N) S (br (k.1.1, k.2))) ρ
      (fun e => σ e.1) H.pos (fun k => nodeChart_hol S t _) (fun k => nodeChart_symm_hol S t _)
      (fun k => H.cap _) (fun k k' hkk => by
        have hne : ((k.1.1, k.2) : Fin δ × Bool) ≠ (k'.1.1, k'.2) := by
          intro h
          apply hkk
          have h1 : k.1 = k'.1 := Subtype.ext (congrArg Prod.fst h)
          have h2 : k.2 = k'.2 := congrArg (fun q : Fin δ × Bool => q.2) h
          exact Prod.ext h1 h2
        exact H.disj hne) (fun e => e.2) (fun e => hσ e.1)
  exact ⟨⟨Y, f, h, h1, h2, h3, h4, fun e => (h5 e).1, fun e => (h5 e).2, h6, h7, h8, h9, h10⟩⟩

variable {S br ρ}

/-- Coordinates on the neck. -/
abbrev neckPt (e : Fin δ) (β : Bool) (t : Fin m → ℂ) (z : ℂ) (σ : Fin δ → ℂ) :
    plumbTotalNeckModel m e := plumbTotalFwd e β t z σ

lemma neck_contDiffAt (e : Fin δ) (β : Bool) (t : Fin m → ℂ) (σ : Fin δ → ℂ) {w : ℂ}
    (hw : σ e = 0 ∨ w ≠ 0) : ContDiffAt ℂ ω (fun z => neckPt e β t z σ) w := by
  have h1 : ContDiffAt ℂ ω (fun z : ℂ => σ e / z) w := by
    rcases hw with hw | hw
    · have e0 : (fun z : ℂ => σ e / z) = fun _ => 0 := by
        funext z
        rw [hw, zero_div]
      rw [e0]
      exact contDiffAt_const
    · exact contDiffAt_const.div contDiffAt_id hw
  unfold neckPt plumbTotalFwd
  cases β
  · exact h1.prod (contDiffAt_id.prod (contDiffAt_const.prod contDiffAt_const))
  · exact contDiffAt_id.prod (h1.prod (contDiffAt_const.prod contDiffAt_const))

lemma extend_eq (e : Fin δ) (σ : Fin δ → ℂ) (c : ℂ) (hc : c = σ e) :
    Function.extend Subtype.val (fun e' : {e' : Fin δ // e' ≠ e} => σ e'.1) (fun _ => c) = σ := by
  funext e'
  by_cases h : e' = e
  · rw [Function.extend_apply']
    · rw [hc, h]
    · rintro ⟨⟨a, ha⟩, h'⟩
      exact ha (h'.trans h)
  · exact Subtype.val_injective.extend_apply _ _ (⟨e', h⟩ : {e' : Fin δ // e' ≠ e})

namespace Nrm

variable {t : S.B} {σ : Fin δ → ℂ} (Q : Nrm S br ρ t σ) (G : Plumb S br ρ)

open Classical in
/-- The normalization map into the total space. -/
def nu (y : Q.Y) : G.T :=
  if y ∈ Q.f.target then
    if hk : ∃ k : Fin δ × Bool, σ k.1 = 0 ∧ (show N from Q.f.symm y) ∈ disc S br ρ k then
      G.b (Classical.choose hk).1 (neckPt (Classical.choose hk).1 (Classical.choose hk).2 t.1
        (nodeChart S (br (Classical.choose hk)) (show N from Q.f.symm y)) σ)
    else G.a ((show Tot S from (t, (show N from Q.f.symm y))), σ)
  else if he : ∃ e : {e : Fin δ // σ e ≠ 0}, y ∈ (Q.h e).target then
    G.b (Classical.choose he).1 (neckPt (Classical.choose he).1 true t.1
      ((Q.h (Classical.choose he)).symm y) σ)
  else G.a ((show Tot S from (t, (show N from Q.f.symm y))), σ)

variable (H : Discs S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4)
include H

lemma mem_source {x : N}
    (hx : ∀ k : Fin δ × Bool, σ k.1 ≠ 0 → x ∉ half S br ρ k) : (show Fib S t from x) ∈ Q.f.source := by
  rw [Q.f_source]
  intro h
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  exact hx (k.1.1, k.2) k.1.2 hk

omit H in
lemma not_half_of_mem {x : N} (hx : (show Fib S t from x) ∈ Q.f.source) (k : Fin δ × Bool)
    (hk : σ k.1 ≠ 0) : x ∉ half S br ρ k := by
  rw [Q.f_source] at hx
  intro h
  exact hx (mem_iUnion.2 ⟨(⟨k.1, hk⟩, k.2), h⟩)

/-- A point of a node disc with vanishing parameter lies in the outer part. -/
lemma mem_source_disc {x : N} {k : Fin δ × Bool} (hk : σ k.1 = 0) (hx : x ∈ disc S br ρ k) :
    (show Fib S t from x) ∈ Q.f.source := by
  refine Q.mem_source H fun k' hk' h => ?_
  have := H.uniq (H.half_disc k' h).1 hx
  exact hk' (this ▸ hk)

lemma nu_disc {x : N} {k : Fin δ × Bool} (hk : σ k.1 = 0) (hx : x ∈ disc S br ρ k) :
    Q.nu G (Q.f (show Fib S t from x)) =
      G.b k.1 (neckPt k.1 k.2 t.1 (nodeChart S (br k) x) σ) := by
  have hs := Q.mem_source_disc H hk hx
  have hex : ∃ k' : Fin δ × Bool, σ k'.1 = 0 ∧
      (show N from Q.f.symm (Q.f (show Fib S t from x))) ∈ disc S br ρ k' := by
    rw [Q.f.left_inv hs]
    exact ⟨k, hk, hx⟩
  unfold nu
  rw [if_pos (Q.f.map_source hs), dif_pos hex]
  have hc := (Classical.choose_spec hex).2
  generalize Classical.choose hex = k0 at hc ⊢
  rw [Q.f.left_inv hs] at hc
  have e : k0 = k := H.uniq hc hx
  rw [Q.f.left_inv hs, e]

omit H in
lemma a_mem (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {x : N}
    (hx : (show Fib S t from x) ∈ Q.f.source)
    (h0 : ∀ k : Fin δ × Bool, σ k.1 = 0 → x ∉ half S br ρ k) :
    ((show Tot S from (t, x)), σ) ∈ G.a.source := by
  rw [G.a_source]
  refine ⟨hσ, fun k => ?_⟩
  by_cases hk : σ k.1 = 0
  · exact h0 k hk
  · exact Q.not_half_of_mem hx k hk

lemma b_mem (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) (e : Fin δ) (β : Bool) {z : ℂ}
    (hz : ‖z‖ < ρ) (hz' : ‖σ e / z‖ < ρ) : neckPt e β t.1 z σ ∈ (G.b e).source := by
  have hprod : ‖z * (σ e / z)‖ < ρ ^ 2 / 4 := by
    by_cases h : z = 0
    · rw [h, zero_mul, norm_zero]
      have := H.pos
      positivity
    · rw [mul_div_cancel₀ _ h]
      exact hσ e
  rw [G.b_source]
  cases β
  · refine ⟨hz', hz, ?_, t.2, fun e' => hσ e'.1⟩
    show ‖σ e / z * z‖ < ρ ^ 2 / 4
    rw [mul_comm]
    exact hprod
  · exact ⟨hz, hz', hprod, t.2, fun e' => hσ e'.1⟩

lemma b_mem0 (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {e : Fin δ} (he : σ e = 0)
    (β : Bool) {z : ℂ} (hz : ‖z‖ < ρ) : neckPt e β t.1 z σ ∈ (G.b e).source :=
  b_mem (t := t) H G hσ e β hz (by rw [he, zero_div, norm_zero]; exact H.pos)

/-- The overlap identity on a node annulus. -/
lemma a_eq_b (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) (e : Fin δ) (β : Bool) {z : ℂ}
    (hz1 : ρ / 2 < ‖z‖) (hz2 : ‖z‖ < ρ)
    (hx : (show Fib S t from (nodeChart S (br (e, β))).symm z) ∈ Q.f.source) :
    G.a ((show Tot S from (t, (nodeChart S (br (e, β))).symm z)), σ) =
      G.b e (neckPt e β t.1 z σ) := by
  have hz0 : 0 < ‖z‖ := lt_trans (half_pos H.pos) hz1
  have hx' := H.symm_disc (e, β) hz2
  have ha : ((show Tot S from (t, (nodeChart S (br (e, β))).symm z)), σ) ∈ G.a.source := by
    refine Q.a_mem G hσ hx fun k hk h => ?_
    have hk' := H.uniq (H.half_disc k h).1 hx'.1
    subst hk'
    have h2 := (H.half_disc _ h).2
    rw [hx'.2] at h2
    linarith
  have hw : ‖σ e / z‖ < ρ := by
    rw [norm_div, div_lt_iff₀ hz0]
    have h1 := hσ e
    have h2 : ρ * (ρ / 2) < ρ * ‖z‖ := mul_lt_mul_of_pos_left hz1 H.pos
    nlinarith
  have hb := b_mem (t := t) H G hσ e β hz2 hw
  exact (G.glue _ ha e _ hb).2 ⟨β, z, hz1, hz2, rfl, rfl⟩

lemma nu_out (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {x : N}
    (hx : (show Fib S t from x) ∈ Q.f.source)
    (h0 : ∀ k : Fin δ × Bool, σ k.1 = 0 → x ∉ half S br ρ k) :
    Q.nu G (Q.f (show Fib S t from x)) = G.a ((show Tot S from (t, x)), σ) := by
  by_cases hex : ∃ k : Fin δ × Bool, σ k.1 = 0 ∧ x ∈ disc S br ρ k
  · obtain ⟨k, hk, hxk⟩ := hex
    rw [Q.nu_disc G H hk hxk]
    have hlt : ρ / 2 < ‖nodeChart S (br k) x‖ := by
      by_contra hc
      refine h0 k hk ⟨nodeChart S (br k) x, mem_closedBall_zero_iff.2 (not_lt.1 hc), ?_⟩
      exact (nodeChart S (br k)).left_inv hxk.1
    have e : (nodeChart S (br (k.1, k.2))).symm (nodeChart S (br k) x) = x :=
      (nodeChart S (br k)).left_inv hxk.1
    have h := Q.a_eq_b H G hσ k.1 k.2 hlt hxk.2 (by rw [e]; exact hx)
    rw [e] at h
    exact h.symm
  · have hex' : ¬ ∃ k : Fin δ × Bool, σ k.1 = 0 ∧
        (show N from Q.f.symm (Q.f (show Fib S t from x))) ∈ disc S br ρ k := by
      rw [Q.f.left_inv hx]
      exact hex
    unfold nu
    rw [if_pos (Q.f.map_source hx), dif_neg hex', Q.f.left_inv hx]

omit H in
lemma h_mem (e : {e : Fin δ // σ e ≠ 0}) {z : ℂ} (hz1 : ‖σ e.1‖ / ρ < ‖z‖) (hz2 : ‖z‖ < ρ) :
    z ∈ (Q.h e).source := by
  rw [Q.h_source]
  exact ⟨hz1, hz2⟩

lemma flip_lt (e : {e : Fin δ // σ e ≠ 0}) {z : ℂ} (hz1 : ‖σ e.1‖ / ρ < ‖z‖) :
    z ≠ 0 ∧ ‖σ e.1 / z‖ < ρ := by
  have h0 : 0 < ‖z‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) H.pos.le) hz1
  refine ⟨norm_pos_iff.1 h0, ?_⟩
  rw [norm_div, div_lt_iff₀ h0]
  rw [div_lt_iff₀ H.pos] at hz1
  linarith [mul_comm ‖z‖ ρ]

lemma outer_true (e : {e : Fin δ // σ e ≠ 0}) {z : ℂ} (hz1 : ρ / 2 < ‖z‖) (hz2 : ‖z‖ < ρ)
    (β : Bool) : (show Fib S t from (nodeChart S (br (e.1, β))).symm z) ∈ Q.f.source := by
  refine Q.mem_source H fun k _ h => ?_
  have hx' := H.symm_disc (e.1, β) hz2
  have hk' := H.uniq (H.half_disc k h).1 hx'.1
  subst hk'
  have h2 := (H.half_disc _ h).2
  rw [hx'.2] at h2
  linarith

lemma nu_neck (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) (e : {e : Fin δ // σ e ≠ 0})
    {z : ℂ} (hz1 : ‖σ e.1‖ / ρ < ‖z‖) (hz2 : ‖z‖ < ρ) :
    Q.nu G (Q.h e z) = G.b e.1 (neckPt e.1 true t.1 z σ) := by
  have hzs := Q.h_mem e hz1 hz2
  obtain ⟨hz0, hw⟩ := flip_lt H e hz1
  by_cases hf : Q.h e z ∈ Q.f.target
  · have key : ∀ (β : Bool) (w : ℂ), ρ / 2 < ‖w‖ → ‖w‖ < ρ →
        Q.h e z = Q.f (show Fib S t from (nodeChart S (br (e.1, β))).symm w) →
        neckPt e.1 β t.1 w σ = neckPt e.1 true t.1 z σ →
        Q.nu G (Q.h e z) = G.b e.1 (neckPt e.1 true t.1 z σ) := by
      intro β w hw1 hw2 he hn
      have hs := Q.outer_true H e hw1 hw2 β
      have hx' := H.symm_disc (e.1, β) hw2
      rw [he, Q.nu_out H G hσ hs, Q.a_eq_b H G hσ e.1 β hw1 hw2 hs, hn]
      intro k hk h
      have hk' := H.uniq (H.half_disc k h).1 hx'.1
      subst hk'
      exact e.2 hk
    by_cases h1 : ρ / 2 < ‖z‖
    · exact key true z h1 hz2 (Q.h_true e z h1 hz2) rfl
    by_cases h2 : ρ / 2 < ‖σ e.1 / z‖
    · have hback : σ e.1 / (σ e.1 / z) = z := by
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ e.2]
      refine key false (σ e.1 / z) h2 hw ?_ ?_
      · rw [← Q.h_false e _ h2 hw, hback]
      · show (σ e.1 / (σ e.1 / z), σ e.1 / z, _) = (z, σ e.1 / z, _)
        rw [hback]
    exact absurd hf (Q.middle e z hz1 (not_lt.1 h1) (not_lt.1 h2))
  · have ht : Q.h e z ∈ (Q.h e).target := (Q.h e).map_source hzs
    have hex : ∃ e' : {e : Fin δ // σ e ≠ 0}, Q.h e z ∈ (Q.h e').target := ⟨e, ht⟩
    have he' : Classical.choose hex = e := by
      by_contra hne
      exact Set.disjoint_left.1 (Q.h_disj hne) (Classical.choose_spec hex) ht
    unfold nu
    rw [if_neg hf, dif_pos hex, he', (Q.h e).left_inv hzs]

/-- Every point of the normalization is of one of three kinds. -/
lemma cases (y : Q.Y) :
    (∃ x : N, (show Fib S t from x) ∈ Q.f.source ∧ y = Q.f (show Fib S t from x) ∧
      ∀ k : Fin δ × Bool, σ k.1 = 0 → x ∉ half S br ρ k) ∨
    (∃ (k : Fin δ × Bool) (x : N), σ k.1 = 0 ∧ x ∈ disc S br ρ k ∧
      y = Q.f (show Fib S t from x)) ∨
    (∃ (e : {e : Fin δ // σ e ≠ 0}) (z : ℂ), ‖σ e.1‖ / ρ < ‖z‖ ∧ ‖z‖ < ρ ∧ y = Q.h e z) := by
  have hy : y ∈ Q.f.target ∪ (⋃ e, (Q.h e).target) := by
    rw [Q.cover]
    exact mem_univ _
  rcases hy with hy | hy
  · have hs : Q.f.symm y ∈ Q.f.source := Q.f.map_target hy
    have he : y = Q.f (Q.f.symm y) := (Q.f.right_inv hy).symm
    by_cases hex : ∃ k : Fin δ × Bool, σ k.1 = 0 ∧ (show N from Q.f.symm y) ∈ disc S br ρ k
    · obtain ⟨k, hk, hx⟩ := hex
      exact Or.inr (Or.inl ⟨k, _, hk, hx, he⟩)
    · refine Or.inl ⟨show N from Q.f.symm y, hs, he, fun k hk h => ?_⟩
      exact hex ⟨k, hk, (H.half_disc k h).1⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hy
    have hs := (Q.h e).map_target he
    rw [Q.h_source] at hs
    exact Or.inr (Or.inr ⟨e, _, hs.1, hs.2, ((Q.h e).right_inv he).symm⟩)

lemma proj_nu (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) (y : Q.Y) :
    G.proj (Q.nu G y) = (t.1, σ) := by
  rcases Q.cases H y with ⟨x, hx, rfl, h0⟩ | ⟨k, x, hk, hx, rfl⟩ | ⟨e, z, hz1, hz2, rfl⟩
  · rw [Q.nu_out H G hσ hx h0, G.proj_a _ (Q.a_mem G hσ hx h0)]
  · rw [Q.nu_disc G H hk hx, G.proj_b _ _ (b_mem0 (t := t) H G hσ hk k.2 hx.2)]
    refine Prod.ext rfl (extend_eq k.1 σ _ ?_)
    rcases k with ⟨e, β⟩
    change σ e = 0 at hk
    cases β <;> simp [neckPt, plumbTotalFwd, hk]
  · obtain ⟨hz0, hw⟩ := flip_lt H e hz1
    rw [Q.nu_neck H G hσ e hz1 hz2, G.proj_b _ _ (b_mem (t := t) H G hσ e.1 true hz2 hw)]
    refine Prod.ext rfl (extend_eq e.1 σ _ ?_)
    exact mul_div_cancel₀ _ hz0

lemma nu_hol (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ)) ω (Q.nu G) := by
  intro y
  have hfsymm : y ∈ Q.f.target → ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Q.f.symm y := fun hy =>
    Q.f_symm_hol.contMDiffAt (Q.f.open_target.mem_nhds hy)
  have hb : ∀ (e : Fin δ) (β : Bool) (g : Q.Y → ℂ), ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g y →
      (σ e = 0 ∨ g y ≠ 0) → neckPt e β t.1 (g y) σ ∈ (G.b e).source →
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ)) ω
        (fun y' => G.b e (neckPt e β t.1 (g y') σ)) y := by
    intro e β g hg h0 hm
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : Fin δ // e' ≠ e} → ℂ)) ω
        (fun y' => neckPt e β t.1 (g y') σ) y :=
      (neck_contDiffAt e β t.1 σ h0).contMDiffAt.comp y hg
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : Fin δ // e' ≠ e} → ℂ))
        𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ)) ω (G.b e) (neckPt e β t.1 (g y) σ) :=
      (G.b_hol e).contMDiffAt ((G.b e).open_source.mem_nhds hm)
    exact ContMDiffAt.comp (g := G.b e) (f := fun y' => neckPt e β t.1 (g y') σ) y h2 h1
  rcases Q.cases H y with ⟨x, hx, rfl, h0⟩ | ⟨k, x, hk, hx, rfl⟩ | ⟨e, z, hz1, hz2, rfl⟩
  · have hy := Q.f.map_source hx
    have hxs : Q.f.symm (Q.f (show Fib S t from x)) = x := Q.f.left_inv hx
    have hcl : IsClosed (⋃ k ∈ {k : Fin δ × Bool | σ k.1 = 0}, half S br ρ k) := by
      refine (Set.toFinite _).isClosed_biUnion fun k _ => ?_
      exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((nodeChart S (br k)).continuousOn_symm.mono fun z hz =>
          H.symm_mem k (le_trans (mem_closedBall_zero_iff.1 hz)
            (half_le_self H.pos.le)))).isClosed
    have hev : ∀ᶠ y' in 𝓝 (Q.f (show Fib S t from x)), y' ∈ Q.f.target ∧
        ∀ k : Fin δ × Bool, σ k.1 = 0 → (show N from Q.f.symm y') ∉ half S br ρ k := by
      have hc : ContinuousAt (fun y' => (show N from Q.f.symm y'))
          (Q.f (show Fib S t from x)) := Q.f.continuousAt_symm hy
      have hmem : (show N from Q.f.symm (Q.f (show Fib S t from x))) ∈
          (⋃ k ∈ {k : Fin δ × Bool | σ k.1 = 0}, half S br ρ k)ᶜ := by
        rw [hxs]
        intro h
        obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
        exact h0 k hk h
      filter_upwards [Q.f.open_target.mem_nhds hy, hc.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds hmem)] with y' h1 h2
      exact ⟨h1, fun k hk h => h2 (mem_iUnion₂.2 ⟨k, hk, h⟩)⟩
    have he : Q.nu G =ᶠ[𝓝 (Q.f (show Fib S t from x))]
        fun y' => G.a (S.nu t (Q.f.symm y'), σ) := by
      filter_upwards [hev] with y' ⟨h1, h2⟩
      have h := Q.nu_out H G hσ (x := show N from Q.f.symm y') (Q.f.map_target h1) h2
      rw [show Q.f (show Fib S t from (show N from Q.f.symm y')) = y' from Q.f.right_inv h1] at h
      exact h
    refine ContMDiffAt.congr_of_eventuallyEq ?_ he
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, Fin δ → ℂ)) ω
        (fun y' => (S.nu t (Q.f.symm y'), σ)) (Q.f (show Fib S t from x)) :=
      ((S.contMDiff_nu (𝕜 := ℂ) (n := ω) t).contMDiffAt.comp _ (hfsymm hy)).prod_mk
        contMDiffAt_const
    have hm : (S.nu t (Q.f.symm (Q.f (show Fib S t from x))), σ) ∈ G.a.source := by
      rw [hxs]
      exact Q.a_mem G hσ hx h0
    have h2 : ContMDiffAt (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, Fin δ → ℂ))
        𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ)) ω G.a
        (S.nu t (Q.f.symm (Q.f (show Fib S t from x))), σ) :=
      G.a_hol.contMDiffAt (G.a.open_source.mem_nhds hm)
    exact ContMDiffAt.comp (g := G.a) (f := fun y' => (S.nu t (Q.f.symm y'), σ)) _ h2 h1
  · have hs := Q.mem_source_disc H hk hx
    have hy := Q.f.map_source hs
    have hxs : Q.f.symm (Q.f (show Fib S t from x)) = x := Q.f.left_inv hs
    have hc : ContinuousAt (fun y' => (show N from Q.f.symm y'))
        (Q.f (show Fib S t from x)) := Q.f.continuousAt_symm hy
    have hmem : (show N from Q.f.symm (Q.f (show Fib S t from x))) ∈ disc S br ρ k := by
      rw [hxs]
      exact hx
    have he : Q.nu G =ᶠ[𝓝 (Q.f (show Fib S t from x))] fun y' => G.b k.1
        (neckPt k.1 k.2 t.1 (nodeChart S (br k) (show N from Q.f.symm y')) σ) := by
      filter_upwards [Q.f.open_target.mem_nhds hy, hc.preimage_mem_nhds
        ((disc_open S br ρ k).mem_nhds hmem)] with y' h1 h2
      have h := Q.nu_disc G H hk h2
      rw [show Q.f (show Fib S t from (show N from Q.f.symm y')) = y' from Q.f.right_inv h1] at h
      exact h
    refine ContMDiffAt.congr_of_eventuallyEq ?_ he
    have hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun y' => nodeChart S (br k) (show N from Q.f.symm y'))
        (Q.f (show Fib S t from x)) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M := Fib S t) (nodeChart S (br k))
          (Q.f.symm (Q.f (show Fib S t from x))) :=
        (nodeChart_hol S t (br k)).contMDiffAt
          ((nodeChart S (br k)).open_source.mem_nhds hmem.1)
      exact ContMDiffAt.comp (M' := Fib S t) (g := nodeChart S (br k)) (f := Q.f.symm) _ h1
        (hfsymm hy)
    refine hb k.1 k.2 _ hg (Or.inl hk) ?_
    exact b_mem0 (t := t) H G hσ hk k.2 hmem.2
  · have hzs := Q.h_mem e hz1 hz2
    have hy := (Q.h e).map_source hzs
    obtain ⟨hz0, hw⟩ := flip_lt H e hz1
    have he : Q.nu G =ᶠ[𝓝 (Q.h e z)]
        fun y' => G.b e.1 (neckPt e.1 true t.1 ((Q.h e).symm y') σ) := by
      filter_upwards [(Q.h e).open_target.mem_nhds hy] with y' h1
      have hs := (Q.h e).map_target h1
      rw [Q.h_source] at hs
      have h := Q.nu_neck H G hσ e hs.1 hs.2
      rwa [(Q.h e).right_inv h1] at h
    refine ContMDiffAt.congr_of_eventuallyEq ?_ he
    have hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Q.h e).symm (Q.h e z) :=
      (Q.h_symm_hol e).contMDiffAt ((Q.h e).open_target.mem_nhds hy)
    have hzz : (Q.h e).symm (Q.h e z) = z := (Q.h e).left_inv hzs
    refine hb e.1 true _ hg (Or.inr (by rw [hzz]; exact hz0)) ?_
    rw [hzz]
    exact b_mem (t := t) H G hσ e.1 true hz2 hw

/-- A point over the overlap with the outer chart of the total space. -/
lemma of_a (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {y : Q.Y}
    {c : Tot S × (Fin δ → ℂ)} (hc : c ∈ G.a.source) (h : Q.nu G y = G.a c) :
    y = Q.f (show Fib S t from (show S.B × N from c.1).2) := by
  have hpr := Q.proj_nu H G hσ y
  rw [h, G.proj_a c hc, Prod.mk.injEq] at hpr
  obtain ⟨ht, hs⟩ := hpr
  rcases Q.cases H y with ⟨x, hx, rfl, h0⟩ | ⟨k, x, hk, hx, rfl⟩ | ⟨e, z, hz1, hz2, rfl⟩
  · rw [Q.nu_out H G hσ hx h0] at h
    have e := G.a.injOn (Q.a_mem G hσ hx h0) hc h
    rw [← e]
  · rw [Q.nu_disc G H hk hx] at h
    obtain ⟨β, w, hw1, hw2, hx', hd⟩ :=
      (G.glue c hc k.1 _ (b_mem0 (t := t) H G hσ hk k.2 hx.2)).1 h.symm
    have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos H.pos) hw1)
    rw [ht, hs] at hd
    have h1 := congrArg Prod.fst hd
    have h2 := congrArg (fun d => d.2.1) hd
    obtain ⟨e, β'⟩ := k
    change σ e = 0 at hk
    have key : β = β' ∧ w = nodeChart S (br (e, β')) x := by
      cases β <;> cases β' <;> simp [neckPt, plumbTotalFwd, hk] at h1 h2
      · exact ⟨rfl, h2.symm⟩
      · exact absurd h2.symm hw0
      · exact absurd h1.symm hw0
      · exact ⟨rfl, h1.symm⟩
    obtain ⟨rfl, rfl⟩ := key
    rw [hx', (nodeChart S (br (e, β))).left_inv hx.1]
  · obtain ⟨hz0, hw⟩ := flip_lt H e hz1
    rw [Q.nu_neck H G hσ e hz1 hz2] at h
    obtain ⟨β, w, hw1, hw2, hx', hd⟩ :=
      (G.glue c hc e.1 _ (b_mem (t := t) H G hσ e.1 true hz2 hw)).1 h.symm
    rw [ht, hs] at hd
    have h1 := congrArg Prod.fst hd
    rw [hx']
    cases β
    · change z = σ e.1 / w at h1
      rw [h1]
      exact Q.h_false e w hw1 hw2
    · change z = w at h1
      rw [h1]
      exact Q.h_true e w hw1 hw2

lemma of_b (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {y : Q.Y} {e : Fin δ}
    (he : σ e ≠ 0) {d : plumbTotalNeckModel m e} (hd : d ∈ (G.b e).source)
    (h : Q.nu G y = G.b e d) : y = Q.h ⟨e, he⟩ d.1 := by
  rcases Q.cases H y with ⟨x, hx, rfl, h0⟩ | ⟨k, x, hk, hx, rfl⟩ | ⟨e', z, hz1, hz2, rfl⟩
  · rw [Q.nu_out H G hσ hx h0] at h
    obtain ⟨β, w, hw1, hw2, hx', hd'⟩ :=
      (G.glue _ (Q.a_mem G hσ hx h0) e d hd).1 h
    change x = (nodeChart S (br (e, β))).symm w at hx'
    have h1 := congrArg Prod.fst hd'
    cases β
    · change d.1 = σ e / w at h1
      rw [h1, hx']
      exact (Q.h_false ⟨e, he⟩ w hw1 hw2).symm
    · change d.1 = w at h1
      rw [h1, hx']
      exact (Q.h_true ⟨e, he⟩ w hw1 hw2).symm
  · rw [Q.nu_disc G H hk hx] at h
    have hne : k.1 ≠ e := fun hke => he (hke ▸ hk)
    have m1 := (G.b k.1).map_source (b_mem0 (t := t) H G hσ hk k.2 hx.2)
    rw [h] at m1
    exact absurd ((G.b e).map_source hd) (Set.disjoint_left.1 (G.b_disj hne) m1)
  · obtain ⟨hz0, hw⟩ := flip_lt H e' hz1
    rw [Q.nu_neck H G hσ e' hz1 hz2] at h
    have hm := b_mem (t := t) H G hσ e'.1 true hz2 hw
    have hee : e'.1 = e := by
      by_contra hne
      have m1 := (G.b e'.1).map_source hm
      rw [h] at m1
      exact Set.disjoint_left.1 (G.b_disj hne) m1 ((G.b e).map_source hd)
    obtain ⟨e', he'⟩ := e'
    change e' = e at hee
    subst hee
    have := (G.b e').injOn hm hd h
    rw [← this]
    rfl

lemma of_b0 (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {y : Q.Y} {e : Fin δ}
    (he : σ e = 0) {d : plumbTotalNeckModel m e} (hd : d ∈ (G.b e).source)
    (h : Q.nu G y = G.b e d) : ∃ (β : Bool) (w : ℂ), ‖w‖ < ρ ∧
      y = Q.f (show Fib S t from (nodeChart S (br (e, β))).symm w) ∧
      d.1 = (if β then w else 0) ∧ d.2.1 = (if β then 0 else w) := by
  have form : ∀ (β : Bool) (w : ℂ), d = neckPt e β t.1 w σ →
      d.1 = (if β then w else 0) ∧ d.2.1 = (if β then 0 else w) := by
    intro β w hdw
    rw [hdw]
    cases β <;> simp [neckPt, plumbTotalFwd, he]
  rcases Q.cases H y with ⟨x, hx, rfl, h0⟩ | ⟨k, x, hk, hx, rfl⟩ | ⟨e', z, hz1, hz2, rfl⟩
  · rw [Q.nu_out H G hσ hx h0] at h
    obtain ⟨β, w, hw1, hw2, hx', hd'⟩ :=
      (G.glue _ (Q.a_mem G hσ hx h0) e d hd).1 h
    change x = (nodeChart S (br (e, β))).symm w at hx'
    exact ⟨β, w, hw2, by rw [hx'], form β w hd'⟩
  · rw [Q.nu_disc G H hk hx] at h
    have hm := b_mem0 (t := t) H G hσ hk k.2 hx.2
    have hee : k.1 = e := by
      by_contra hne
      have m1 := (G.b k.1).map_source hm
      rw [h] at m1
      exact Set.disjoint_left.1 (G.b_disj hne) m1 ((G.b e).map_source hd)
    obtain ⟨e', β⟩ := k
    change e' = e at hee
    subst hee
    have hd' := (G.b e').injOn hm hd h
    refine ⟨β, nodeChart S (br (e', β)) x, hx.2, ?_, form β _ hd'.symm⟩
    rw [(nodeChart S (br (e', β))).left_inv hx.1]
  · obtain ⟨hz0, hw⟩ := flip_lt H e' hz1
    rw [Q.nu_neck H G hσ e' hz1 hz2] at h
    have hm := b_mem (t := t) H G hσ e'.1 true hz2 hw
    have hne : e'.1 ≠ e := fun hee => e'.2 (hee ▸ he)
    have m1 := (G.b e'.1).map_source hm
    rw [h] at m1
    exact absurd ((G.b e).map_source hd) (Set.disjoint_left.1 (G.b_disj hne) m1)

/-- The branch point over a node that is not smoothed. -/
lemma nu_br (G : Plumb S br ρ) {e : Fin δ} (he : σ e = 0) (β : Bool) :
    Q.nu G (Q.f (show Fib S t from br (e, β))) = G.b e (0, 0, t.1, fun e' => σ e'.1) := by
  have h := H.br_disc (e, β)
  rw [Q.nu_disc G H (k := (e, β)) he h.1, h.2]
  congr 1
  cases β <;> simp [neckPt, plumbTotalFwd, he]

/-- The normalization map identifies only the two branches of each remaining node. -/
lemma nu_eq (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {y y' : Q.Y}
    (h : Q.nu G y = Q.nu G y') : y = y' ∨ ∃ (e : Fin δ) (β : Bool), σ e = 0 ∧
      y = Q.f (show Fib S t from br (e, β)) ∧ y' = Q.f (show Fib S t from br (e, !β)) := by
  have hc : Q.nu G y ∈ G.a.target ∪ (⋃ e, (G.b e).target) := by
    rw [G.cover]
    exact mem_univ _
  rcases hc with hc | hc
  · have hs := G.a.map_target hc
    have e1 := (G.a.right_inv hc).symm
    refine Or.inl ((Q.of_a H G hσ hs e1).trans (Q.of_a H G hσ hs ?_).symm)
    rw [← h]
    exact e1
  · obtain ⟨e, hc⟩ := mem_iUnion.1 hc
    have hs := (G.b e).map_target hc
    have e1 := ((G.b e).right_inv hc).symm
    have e2 : Q.nu G y' = G.b e ((G.b e).symm (Q.nu G y)) := by
      rw [← h]
      exact e1
    by_cases he : σ e = 0
    swap
    · exact Or.inl ((Q.of_b H G hσ he hs e1).trans (Q.of_b H G hσ he hs e2).symm)
    obtain ⟨β, w, -, hy, h1, h2⟩ := Q.of_b0 H G hσ he hs e1
    obtain ⟨β', w', -, hy', h1', h2'⟩ := Q.of_b0 H G hσ he hs e2
    have k1 := h1.symm.trans h1'
    have k2 := h2.symm.trans h2'
    cases β <;> cases β' <;> simp at k1 k2
    · exact Or.inl (by rw [hy, hy', k2])
    · refine Or.inr ⟨e, false, he, ?_, ?_⟩
      · rw [hy, k2, H.symm_zero]
      · rw [hy', ← k1, H.symm_zero]
        rfl
    · refine Or.inr ⟨e, true, he, ?_, ?_⟩
      · rw [hy, k1, H.symm_zero]
      · rw [hy', ← k2, H.symm_zero]
        rfl
    · exact Or.inl (by rw [hy, hy', k1])

lemma br_source {e : Fin δ} (he : σ e = 0) (β : Bool) :
    (show Fib S t from br (e, β)) ∈ Q.f.source :=
  Q.mem_source_disc H (k := (e, β)) he (H.br_disc (e, β)).1

lemma nu_surj (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4) {p : G.T}
    (hp : G.proj p = (t.1, σ)) : ∃ y, Q.nu G y = p := by
  have hc : p ∈ G.a.target ∪ (⋃ e, (G.b e).target) := by
    rw [G.cover]
    exact mem_univ _
  rcases hc with hc | hc
  · have hs := G.a.map_target hc
    have e1 := G.a.right_inv hc
    generalize G.a.symm p = c at hs e1
    obtain ⟨c1, c2⟩ := c
    rw [← e1, G.proj_a _ hs, Prod.mk.injEq] at hp
    obtain ⟨ht, hs2⟩ := hp
    change c2 = σ at hs2
    subst hs2
    have hs' := hs
    rw [G.a_source] at hs'
    have hx : (show Fib S t from (show S.B × N from c1).2) ∈ Q.f.source :=
      Q.mem_source H fun k _ => hs'.2 k
    have e0 : c1 = (show Tot S from (t, (show S.B × N from c1).2)) :=
      Prod.ext (Subtype.ext ht) rfl
    refine ⟨Q.f (show Fib S t from (show S.B × N from c1).2), ?_⟩
    rw [Q.nu_out H G hσ hx (fun k _ => hs'.2 k), ← e0]
    exact e1
  · obtain ⟨e, hc⟩ := mem_iUnion.1 hc
    have hs := (G.b e).map_target hc
    have e1 := (G.b e).right_inv hc
    generalize (G.b e).symm p = d at hs e1
    obtain ⟨z1, z2, τ, s'⟩ := d
    rw [← e1, G.proj_b _ _ hs, Prod.mk.injEq] at hp
    obtain ⟨ht, hs2⟩ := hp
    change τ = t.1 at ht
    have h1 : z1 * z2 = σ e := by
      rw [← hs2, Function.extend_apply']
      rintro ⟨⟨a, ha⟩, h'⟩
      exact ha h'
    have h2 : s' = fun e' : {e' : Fin δ // e' ≠ e} => σ e'.1 := by
      funext e'
      rw [← hs2]
      exact (Subtype.val_injective.extend_apply _ _ e').symm
    have hs' := hs
    rw [G.b_source] at hs'
    have hz1 : ‖z1‖ < ρ := hs'.1
    have hz2 : ‖z2‖ < ρ := hs'.2.1
    rw [ht, h2] at e1
    by_cases he : σ e = 0
    · rcases mul_eq_zero.1 (h1.trans he) with h | h
      · have hx := H.symm_disc (e, false) hz2
        refine ⟨Q.f (show Fib S t from (nodeChart S (br (e, false))).symm z2), ?_⟩
        rw [Q.nu_disc G H (k := (e, false)) he hx.1, hx.2, ← e1, h]
        congr 1
        simp [neckPt, plumbTotalFwd, he]
      · have hx := H.symm_disc (e, true) hz1
        refine ⟨Q.f (show Fib S t from (nodeChart S (br (e, true))).symm z1), ?_⟩
        rw [Q.nu_disc G H (k := (e, true)) he hx.1, hx.2, ← e1, h]
        congr 1
        simp [neckPt, plumbTotalFwd, he]
    · have hz0 : z1 ≠ 0 := by
        rintro rfl
        rw [zero_mul] at h1
        exact he h1.symm
      have hn : 0 < ‖z1‖ := norm_pos_iff.2 hz0
      have hlow : ‖σ e‖ / ρ < ‖z1‖ := by
        rw [div_lt_iff₀ H.pos, ← h1, norm_mul]
        exact mul_lt_mul_of_pos_left hz2 hn
      refine ⟨Q.h ⟨e, he⟩ z1, ?_⟩
      rw [Q.nu_neck H G hσ ⟨e, he⟩ hlow hz1, ← e1]
      congr 1
      have h3 : σ e / z1 = z2 := by
        rw [← h1, mul_div_cancel_left₀ _ hz0]
      show (z1, σ e / z1, _) = (z1, z2, _)
      rw [h3]

/-- The fibre of the total space over `(t, σ)`. -/
abbrev fib (G : Plumb S br ρ) (t : S.B) (σ : Fin δ → ℂ) : Set G.T := G.proj ⁻¹' {(t.1, σ)}

include Q in
/-- The fibre is connected as soon as the central nodal curve is. -/
lemma fib_connected [Nonempty N] (G : Plumb S br ρ) (hσ : ∀ e, ‖σ e‖ < ρ ^ 2 / 4)
    (hconn : ∀ W : Set N, IsClopen W → (∀ e, br (e, true) ∈ W ↔ br (e, false) ∈ W) →
      W = ∅ ∨ W = univ) : ConnectedSpace (fib G t σ) := by
  classical
  let ν : Q.Y → fib G t σ := fun y => ⟨Q.nu G y, Q.proj_nu H G hσ y⟩
  have hνc : Continuous ν := (Q.nu_hol H G hσ).continuous.subtype_mk _
  have hνs : Function.Surjective ν := by
    rintro ⟨p, hp⟩
    obtain ⟨y, hy⟩ := Q.nu_surj H G hσ hp
    exact ⟨y, Subtype.ext hy⟩
  let ann : {e : Fin δ // σ e ≠ 0} → Set ℂ := fun e => {x : ℂ | ‖σ e.1‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}
  let neck : {e : Fin δ // σ e ≠ 0} → Set (fib G t σ) := fun e => ν '' (Q.h e '' ann e)
  have hneck : ∀ e, IsPreconnected (neck e) := by
    intro e
    refine ((plumbFibre_annulus_preconnected _ _ (div_nonneg (norm_nonneg _) H.pos.le)).image _
      ?_).image _ hνc.continuousOn
    refine (Q.h e).continuousOn.mono ?_
    rw [Q.h_source]
  have hmid : ∀ e : {e : Fin δ // σ e ≠ 0}, (((3 * ρ / 4 : ℝ) : ℂ)) ∈ ann e := by
    intro e
    have hn : ‖(((3 * ρ / 4 : ℝ) : ℂ))‖ = 3 * ρ / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [H.pos])]
    refine ⟨?_, by rw [hn]; linarith [H.pos]⟩
    rw [hn, div_lt_iff₀ H.pos]
    have := hσ e.1
    nlinarith [H.pos]
  have hnne : ∀ e, (neck e).Nonempty := fun e => (Set.Nonempty.image _ ⟨_, hmid e⟩).image _
  have hdich : ∀ (U : Set (fib G t σ)), IsClopen U → ∀ e, neck e ⊆ U ∨ neck e ⊆ Uᶜ := by
    intro U hU e
    by_cases h : (neck e ∩ U).Nonempty
    · exact Or.inl ((hneck e).subset_isClopen hU h)
    · exact Or.inr fun p hp hpU => h ⟨p, hp, hpU⟩
  have hann : ∀ (e : {e : Fin δ // σ e ≠ 0}) (β : Bool) (x : N),
      (show Fib S t from x) ∈ Q.f.source → x ∈ disc S br ρ (e.1, β) →
      ν (Q.f (show Fib S t from x)) ∈ neck e := by
    intro e β x hx hd
    set w := nodeChart S (br (e.1, β)) x with hw
    have hxw : (nodeChart S (br (e.1, β))).symm w = x :=
      (nodeChart S (br (e.1, β))).left_inv hd.1
    have hw2 : ‖w‖ < ρ := hd.2
    have hw1 : ρ / 2 < ‖w‖ := by
      by_contra hc
      exact Q.not_half_of_mem hx (e.1, β) e.2
        ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 hc), hxw⟩
    have hsmall : ‖σ e.1‖ / ρ < ρ / 4 := by
      rw [div_lt_iff₀ H.pos]
      nlinarith [hσ e.1]
    cases β
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_trans (half_pos H.pos) hw1)
      have hz : σ e.1 / w ∈ ann e := by
        constructor
        · rw [norm_div]
          exact div_lt_div_of_pos_left (norm_pos_iff.2 e.2)
            (lt_trans (half_pos H.pos) hw1) hw2
        · rw [norm_div, div_lt_iff₀ (lt_trans (half_pos H.pos) hw1)]
          have := mul_lt_mul_of_pos_left hw1 H.pos
          nlinarith [hσ e.1]
      refine ⟨_, ⟨σ e.1 / w, hz, rfl⟩, ?_⟩
      rw [Q.h_false e w hw1 hw2, hxw]
    · have hz : w ∈ ann e := ⟨lt_trans hsmall (lt_trans (by linarith [H.pos]) hw1), hw2⟩
      refine ⟨_, ⟨w, hz, rfl⟩, ?_⟩
      rw [Q.h_true e w hw1 hw2, hxw]
  let W : Set (fib G t σ) → Set N := fun U =>
    {x | (show Fib S t from x) ∈ Q.f.source ∧ ν (Q.f (show Fib S t from x)) ∈ U} ∪
      ⋃ (e : {e : Fin δ // σ e ≠ 0}) (β : Bool) (_ : neck e ⊆ U), disc S br ρ (e.1, β)
  have hWd : ∀ (U : Set (fib G t σ)), IsClopen U → ∀ (e : {e : Fin δ // σ e ≠ 0}) (β : Bool)
      (x : N), x ∈ disc S br ρ (e.1, β) → (x ∈ W U ↔ neck e ⊆ U) := by
    intro U hU e β x hx
    constructor
    · rintro (⟨hs, hm⟩ | hm)
      · rcases hdich U hU e with h | h
        · exact h
        · exact absurd hm (h (hann e β x hs hx))
      · obtain ⟨e', β', hsub, hx'⟩ := by
          simpa only [mem_iUnion] using hm
        have hk := H.uniq hx' hx
        rw [Prod.mk.injEq] at hk
        have hee : e' = e := Subtype.ext hk.1
        rwa [hee] at hsub
    · intro h
      refine Or.inr ?_
      simp only [mem_iUnion]
      exact ⟨e, β, h, hx⟩
  have hout : ∀ x : N, (∀ (e : {e : Fin δ // σ e ≠ 0}) (β : Bool), x ∉ disc S br ρ (e.1, β)) →
      (show Fib S t from x) ∈ Q.f.source ∧
        ∀ U : Set (fib G t σ), x ∈ W U ↔ ν (Q.f (show Fib S t from x)) ∈ U := by
    intro x hx
    have hs : (show Fib S t from x) ∈ Q.f.source :=
      Q.mem_source H fun k hk h => hx ⟨k.1, hk⟩ k.2 (H.half_disc k h).1
    refine ⟨hs, fun U => ⟨?_, fun h => Or.inl ⟨hs, h⟩⟩⟩
    rintro (⟨-, hm⟩ | hm)
    · exact hm
    · obtain ⟨e, β, -, hx'⟩ := by
        simpa only [mem_iUnion] using hm
      exact absurd hx' (hx e β)
  have hWc : ∀ U : Set (fib G t σ), IsClopen U → (W U)ᶜ = W Uᶜ := by
    intro U hU
    ext x
    rw [mem_compl_iff]
    by_cases hx : ∃ (e : {e : Fin δ // σ e ≠ 0}) (β : Bool), x ∈ disc S br ρ (e.1, β)
    · obtain ⟨e, β, hx⟩ := hx
      rw [hWd U hU e β x hx, hWd Uᶜ hU.compl e β x hx]
      constructor
      · intro h
        exact (hdich U hU e).resolve_left h
      · intro h h'
        obtain ⟨p, hp⟩ := hnne e
        exact h hp (h' hp)
    · have h := hout x fun e β h => hx ⟨e, β, h⟩
      rw [h.2 U, h.2 Uᶜ]
      rfl
  have hWo : ∀ U : Set (fib G t σ), IsOpen U → IsOpen (W U) := by
    intro U hU
    refine IsOpen.union ?_ (isOpen_iUnion fun e => isOpen_iUnion fun β =>
      isOpen_iUnion fun _ => disc_open S br ρ _)
    exact (Q.f.continuousOn.isOpen_inter_preimage Q.f.open_source (hU.preimage hνc) :
      IsOpen (Q.f.source ∩ Q.f ⁻¹' (ν ⁻¹' U)))
  have hsat : ∀ U : Set (fib G t σ), IsClopen U → ∀ e, br (e, true) ∈ W U ↔ br (e, false) ∈ W U := by
    intro U hU e
    by_cases he : σ e = 0
    · have hno : ∀ β : Bool, ∀ (e' : {e : Fin δ // σ e ≠ 0}) (β' : Bool),
          br (e, β) ∉ disc S br ρ (e'.1, β') := by
        intro β e' β' h
        have hk := H.uniq h (H.br_disc (e, β)).1
        rw [Prod.mk.injEq] at hk
        exact e'.2 (hk.1 ▸ he)
      rw [(hout _ (hno true)).2 U, (hout _ (hno false)).2 U]
      have e1 : ν (Q.f (show Fib S t from br (e, true))) =
          ν (Q.f (show Fib S t from br (e, false))) := by
        refine Subtype.ext ?_
        show Q.nu G (Q.f (show Fib S t from br (e, true))) =
          Q.nu G (Q.f (show Fib S t from br (e, false)))
        rw [Q.nu_br H G he true, Q.nu_br H G he false]
      rw [e1]
    · rw [hWd U hU ⟨e, he⟩ true _ (H.br_disc (e, true)).1,
        hWd U hU ⟨e, he⟩ false _ (H.br_disc (e, false)).1]
  have hne : Nonempty Q.Y := by
    obtain ⟨x⟩ := ‹Nonempty N›
    by_cases hx : (show Fib S t from x) ∈ Q.f.source
    · exact ⟨Q.f (show Fib S t from x)⟩
    · rw [Q.f_source, not_mem_compl_iff] at hx
      obtain ⟨k, -⟩ := mem_iUnion.1 hx
      exact ⟨Q.h k.1 (((3 * ρ / 4 : ℝ) : ℂ))⟩
  suffices key : ∀ U : Set (fib G t σ), IsClopen U → U = ∅ ∨ U = univ by
    refine { toPreconnectedSpace := ⟨fun u v hu hv huv hu0 hv0 => ?_⟩, toNonempty := hne.map ν }
    by_contra hc
    have huc : u = vᶜ := by
      ext x
      exact ⟨fun hx hx' => hc ⟨x, mem_univ _, hx, hx'⟩,
        fun hx => (huv (mem_univ x)).resolve_right hx⟩
    have hcl : IsClopen u := ⟨huc ▸ hv.isClosed_compl, hu⟩
    rcases key u hcl with h | h
    · obtain ⟨x, -, hx⟩ := hu0
      rw [h] at hx
      exact hx
    · obtain ⟨x, -, hx⟩ := hv0
      have h' : x ∈ u := h ▸ mem_univ x
      rw [huc] at h'
      exact h' hx
  intro U hU
  have hclopen : IsClopen (W U) := by
    refine ⟨⟨?_⟩, hWo U hU.isOpen⟩
    rw [hWc U hU]
    exact hWo Uᶜ hU.compl.isOpen
  rcases hconn (W U) hclopen (hsat U hU) with h0 | h1
  · refine Or.inl (Set.eq_empty_of_forall_not_mem fun p hp => ?_)
    obtain ⟨y, rfl⟩ := hνs p
    have key : ∀ x : N, x ∉ W U := fun x => by
      rw [h0]
      exact not_mem_empty x
    have hf : y ∈ Q.f.target → False := by
      intro hy
      refine key (show N from Q.f.symm y) (Or.inl ⟨Q.f.map_target hy, ?_⟩)
      show ν (Q.f (Q.f.symm y)) ∈ U
      rw [Q.f.right_inv hy]
      exact hp
    have hy : y ∈ Q.f.target ∪ (⋃ e, (Q.h e).target) := by
      rw [Q.cover]
      exact mem_univ _
    rcases hy with hy | hy
    · exact hf hy
    · obtain ⟨e, hy⟩ := mem_iUnion.1 hy
      have hs := (Q.h e).map_target hy
      rw [Q.h_source] at hs
      have hm : ν y ∈ neck e := ⟨y, ⟨_, hs, (Q.h e).right_inv hy⟩, rfl⟩
      have hsub : neck e ⊆ U := (hneck e).subset_isClopen hU ⟨_, hm, hp⟩
      exact key _ ((hWd U hU e true _ (H.br_disc (e.1, true)).1).2 hsub)
  · refine Or.inr (eq_univ_of_forall fun p => ?_)
    obtain ⟨y, rfl⟩ := hνs p
    have key : ∀ x : N, x ∈ W U := fun x => by
      rw [h1]
      exact mem_univ x
    have hsub : ∀ e, neck e ⊆ U := fun e =>
      (hWd U hU e true _ (H.br_disc (e.1, true)).1).1 (key _)
    have hy : y ∈ Q.f.target ∪ (⋃ e, (Q.h e).target) := by
      rw [Q.cover]
      exact mem_univ _
    rcases hy with hy | hy
    · have hs := Q.f.map_target hy
      have e1 : Q.f (Q.f.symm y) = y := Q.f.right_inv hy
      rcases key (show N from Q.f.symm y) with ⟨-, hm⟩ | hm
      · change ν (Q.f (Q.f.symm y)) ∈ U at hm
        rwa [e1] at hm
      · obtain ⟨e, β, -, hx'⟩ := by
          simpa only [mem_iUnion] using hm
        have h := hsub e (hann e β _ hs hx')
        change ν (Q.f (Q.f.symm y)) ∈ U at h
        rwa [e1] at h
    · obtain ⟨e, hy⟩ := mem_iUnion.1 hy
      have hs := (Q.h e).map_target hy
      rw [Q.h_source] at hs
      exact hsub e ⟨y, ⟨_, hs, (Q.h e).right_inv hy⟩, rfl⟩

end Nrm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
