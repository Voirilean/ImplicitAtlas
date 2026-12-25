import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Total.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Basic

/-!
# Central data for the plumbing–Schiffer family

The Schiffer family of the normalization `Ñ`, with node coordinates at the branch points, is fed
into the plumbing construction of the total space.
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

/-- The node coordinate centred at `x`, restricted to the outer region. -/
def nodeChart (x : N) : PartialHomeomorph N ℂ :=
  ((chartAt ℂ x).restrOpen S.O S.O_open).transHomeomorph (Homeomorph.addRight (-(chartAt ℂ x x)))

lemma nodeChart_apply (x y : N) : nodeChart S x y = chartAt ℂ x y - chartAt ℂ x x :=
  (sub_eq_add_neg _ _).symm

lemma nodeChart_symm (x : N) (z : ℂ) :
    (nodeChart S x).symm z = (chartAt ℂ x).symm (z + chartAt ℂ x x) := by
  show (chartAt ℂ x).symm (z + -(-(chartAt ℂ x x))) = _
  rw [neg_neg]

lemma nodeChart_source (x : N) : (nodeChart S x).source = (chartAt ℂ x).source ∩ S.O := rfl

lemma nodeChart_target_iff (x : N) (z : ℂ) :
    z ∈ (nodeChart S x).target ↔
      z + chartAt ℂ x x ∈ ((chartAt ℂ x).restrOpen S.O S.O_open).target := by
  show z + -(-(chartAt ℂ x x)) ∈ ((chartAt ℂ x).restrOpen S.O S.O_open).target ↔ _
  rw [neg_neg]

lemma nodeChart_self {x : N} (hx : x ∈ S.O) :
    x ∈ (nodeChart S x).source ∧ nodeChart S x x = 0 :=
  ⟨⟨mem_chart_source ℂ x, hx⟩, by rw [nodeChart_apply, sub_self]⟩

/-- A uniform radius for disjoint node discs inside the outer region, avoiding a finite set. -/
lemma exists_radius {K : Type} [Finite K] (br : K → N) (hbr : Function.Injective br)
    (hO : ∀ k, br k ∈ S.O) (Q : Set N) (hQ : Q.Finite) (hbrQ : ∀ k, br k ∉ Q) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ k, Metric.closedBall 0 ρ ⊆ (nodeChart S (br k)).target) ∧
      Pairwise (fun k k' => Disjoint ((nodeChart S (br k)).symm '' Metric.closedBall 0 ρ)
        ((nodeChart S (br k')).symm '' Metric.closedBall 0 ρ)) ∧
      ∀ a ∈ Q, ∀ k, a ∉ (nodeChart S (br k)).symm '' Metric.closedBall 0 ρ := by
  obtain ⟨U, hU, hd⟩ := ((finite_range br).union hQ).t2_separation
  set V : K → Set N := fun k => U (br k) ∩ (nodeChart S (br k)).source with hV
  have hVo : ∀ k, IsOpen (V k) := fun k => (hU (br k)).2.inter (nodeChart S (br k)).open_source
  have hbrV : ∀ k, br k ∈ V k := fun k => ⟨(hU (br k)).1, (nodeChart_self S (hO k)).1⟩
  have hev : ∀ k, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Metric.closedBall (0 : ℂ) ρ ⊆ nodeChart S (br k) '' V k := by
    intro k
    have ho : IsOpen (nodeChart S (br k) '' V k) :=
      (nodeChart S (br k)).isOpen_image_of_subset_source (hVo k) inter_subset_right
    have h0 : (0 : ℂ) ∈ nodeChart S (br k) '' V k :=
      ⟨br k, hbrV k, (nodeChart_self S (hO k)).2⟩
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ho 0 h0
    filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0 : ℝ) ∈ Ico 0 r from ⟨le_rfl, hr⟩)] with ρ hρ
    exact (Metric.closedBall_subset_ball hρ.2).trans h
  obtain ⟨ρ, hρ, hpos⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
  have hsymm : ∀ k, (nodeChart S (br k)).symm '' Metric.closedBall (0 : ℂ) ρ ⊆ V k := by
    rintro k _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hρ k hz
    rw [(nodeChart S (br k)).left_inv hy.2]
    exact hy
  refine ⟨ρ, hpos, fun k z hz => ?_, fun k k' hkk => ?_, fun a ha k hk => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hρ k hz
    exact (nodeChart S (br k)).map_source hy.2
  · exact (hd (Or.inl (mem_range_self k)) (Or.inl (mem_range_self k'))
      (fun h => hkk (hbr h))).mono ((hsymm k).trans inter_subset_left)
      ((hsymm k').trans inter_subset_left)
  · have h1 : a ∈ U (br k) := (hsymm k hk).1
    have h2 := hd (Or.inl (mem_range_self k)) (Or.inr ha) (fun h => hbrQ k (h ▸ ha))
    exact disjoint_left.1 h2 h1 (hU a).1

/-- The node chart of the central Schiffer family, with the Schiffer parameters. -/
def nodeFam (x : N) : PartialHomeomorph ((Fin m → ℂ) × ℂ) (Tot S) :=
  S.cB.symm.prod (nodeChart S x).symm

lemma nodeFam_source (x : N) :
    (nodeFam S x).source = (S.B : Set (Fin m → ℂ)) ×ˢ (nodeChart S x).target := by
  show S.cB.target ×ˢ (nodeChart S x).target = _
  have e : S.cB.target = (S.B : Set (Fin m → ℂ)) := by
    simp [Setup.cB]
  rw [e]

lemma nodeFam_apply (x : N) (c : (Fin m → ℂ) × ℂ) :
    nodeFam S x c = (show Tot S from (S.cB.symm c.1, (nodeChart S x).symm c.2)) := rfl

lemma cB_symm_val (s : S.B) : S.cB.symm s.1 = s := Subtype.ext (S.cB_symm s.2)

lemma nodeFam_fst (x : N) {c : (Fin m → ℂ) × ℂ} (hc : c ∈ (nodeFam S x).source) :
    (show S.B × N from nodeFam S x c).1.1 = c.1 := by
  rw [nodeFam_source] at hc
  exact S.cB_symm hc.1

lemma nodeFam_eq_iff (x : N) {t : Fin m → ℂ} (ht : t ∈ S.B) (z : ℂ) (w : Tot S) :
    w = nodeFam S x (t, z) ↔
      (show S.B × N from w).1.1 = t ∧ (show S.B × N from w).2 = (nodeChart S x).symm z := by
  have hc : S.cB.symm t = ⟨t, ht⟩ := Subtype.ext (S.cB_symm ht)
  constructor
  · rintro rfl
    refine ⟨?_, rfl⟩
    show (S.cB.symm t).1 = t
    exact S.cB_symm ht
  · rintro ⟨h1, h2⟩
    show w = (show Tot S from (S.cB.symm t, (nodeChart S x).symm z))
    rw [hc]
    exact Prod.ext (Subtype.ext h1) h2

lemma nodeFam_hol (x : N) :
    ContMDiffOn 𝓘(ℂ, (Fin m → ℂ) × ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω (nodeFam S x)
      (nodeFam S x).source := by
  intro c hc
  apply ContMDiffAt.contMDiffWithinAt
  have e : (nodeFam S x : (Fin m → ℂ) × ℂ → Tot S) =
      fun c => (S.Th (.inl x)).symm (Setup.L m (c.1, c.2 + chartAt ℂ x x)) := by
    funext c'
    rw [S.Th_symm_inl, nodeFam_apply, nodeChart_symm]
  rw [e]
  rw [nodeFam_source] at hc
  have ht : Setup.L m (c.1, c.2 + chartAt ℂ x x) ∈ (S.Th (.inl x)).target :=
    (S.mem_Th_target (.inl x) ⟨c.1, hc.1⟩ _).2 ((nodeChart_target_iff S x c.2).1 hc.2)
  have h1 : ContDiff ℂ ω (fun c : (Fin m → ℂ) × ℂ => Setup.L m (c.1, c.2 + chartAt ℂ x x)) :=
    (Setup.L m).contDiff.comp (contDiff_fst.prod (contDiff_snd.add contDiff_const))
  exact ContMDiffAt.comp (g := (S.Th (.inl x)).symm)
    (f := fun c : (Fin m → ℂ) × ℂ => Setup.L m (c.1, c.2 + chartAt ℂ x x)) c
    (S.Th_symm_contMDiffAt _ ht) h1.contMDiff.contMDiffAt

lemma nodeFam_symm_hol (x : N) :
    ContMDiffOn 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, (Fin m → ℂ) × ℂ) ω (nodeFam S x).symm
      (nodeFam S x).target := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  have e : ((nodeFam S x).symm : Tot S → (Fin m → ℂ) × ℂ) =
      (fun v => (((Setup.L m).symm v).1, ((Setup.L m).symm v).2 - chartAt ℂ x x)) ∘
        S.Th (.inl x) := by
    funext y'
    have h := S.Th_apply (.inl x) (show S.B × N from y').1 (show S.B × N from y').2
    show ((show S.B × N from y').1.1, nodeChart S x (show S.B × N from y').2) = _
    rw [Function.comp_apply, show S.Th (.inl x) y' = _ from h, (Setup.L m).symm_apply_apply,
      nodeChart_apply]
    rfl
  rw [e]
  have hs : y ∈ (S.Th (.inl x)).source :=
    (S.mem_Th_source (.inl x) (show S.B × N from y).1 (show S.B × N from y).2).2 hy.2
  have h1 : ContDiff ℂ ω (fun v : Fin (m + 1) → ℂ =>
      (((Setup.L m).symm v).1, ((Setup.L m).symm v).2 - chartAt ℂ x x)) :=
    (Setup.L m).symm.contDiff.fst.prod ((Setup.L m).symm.contDiff.snd.sub contDiff_const)
  exact h1.contMDiff.contMDiffAt.comp y (S.Th_contMDiffAt _ hs)

/-- The plumbed total space over the Schiffer parameters and the node parameters. -/
structure Plumb (br : Fin δ × Bool → N) (ρ : ℝ) where
  T : Type
  [topT : TopologicalSpace T]
  [t2T : T2Space T]
  [chartsT : ChartedSpace ((Fin (m + 1) → ℂ) × (Fin δ → ℂ)) T]
  [mfdT : IsManifold 𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ)) ω T]
  proj : T → (Fin m → ℂ) × (Fin δ → ℂ)
  a : PartialHomeomorph (Tot S × (Fin δ → ℂ)) T
  b : (e : Fin δ) → PartialHomeomorph (ℂ × ℂ × (Fin m → ℂ) × ({e' : Fin δ // e' ≠ e} → ℂ)) T
  a_source : a.source = {c | (∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) ∧
    ∀ k, (show S.B × N from c.1).2 ∉ (nodeChart S (br k)).symm '' Metric.closedBall 0 (ρ / 2)}
  b_source : ∀ e, (b e).source = {d | ‖d.1‖ < ρ ∧ ‖d.2.1‖ < ρ ∧ ‖d.1 * d.2.1‖ < ρ ^ 2 / 4 ∧
    d.2.2.1 ∈ S.B ∧ ∀ e', ‖d.2.2.2 e'‖ < ρ ^ 2 / 4}
  proj_hol : ContMDiff 𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ))
    𝓘(ℂ, (Fin m → ℂ) × (Fin δ → ℂ)) ω proj
  proj_mem : ∀ x, (proj x).1 ∈ S.B ∧ ∀ e, ‖(proj x).2 e‖ < ρ ^ 2 / 4
  proper : ∀ K, IsCompact K → (∀ c ∈ K, c.1 ∈ S.B ∧ ∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) →
    IsCompact (proj ⁻¹' K)
  a_hol : ContMDiffOn (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, Fin δ → ℂ))
    𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ)) ω a a.source
  a_symm_hol : ContMDiffOn 𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ))
    (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, Fin δ → ℂ)) ω a.symm a.target
  b_hol : ∀ e, ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : Fin δ // e' ≠ e} → ℂ))
    𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ)) ω (b e) (b e).source
  b_symm_hol : ∀ e, ContMDiffOn 𝓘(ℂ, (Fin (m + 1) → ℂ) × (Fin δ → ℂ))
    𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : Fin δ // e' ≠ e} → ℂ)) ω (b e).symm (b e).target
  proj_a : ∀ c ∈ a.source, proj (a c) = ((show S.B × N from c.1).1.1, c.2)
  proj_b : ∀ e, ∀ d ∈ (b e).source,
    proj (b e d) = (d.2.2.1, Function.extend Subtype.val d.2.2.2 (fun _ => d.1 * d.2.1))
  cover : a.target ∪ (⋃ e, (b e).target) = univ
  b_disj : Pairwise (fun e e' => Disjoint (b e).target (b e').target)
  glue : ∀ c ∈ a.source, ∀ e, ∀ d ∈ (b e).source, a c = b e d ↔
    ∃ (β : Bool) (z : ℂ), ρ / 2 < ‖z‖ ∧ ‖z‖ < ρ ∧
      (show S.B × N from c.1).2 = (nodeChart S (br (e, β))).symm z ∧
      d = plumbTotalFwd e β (show S.B × N from c.1).1.1 z c.2

attribute [instance] Plumb.topT Plumb.t2T Plumb.chartsT Plumb.mfdT

theorem exists_plumb [Nonempty N] (br : Fin δ × Bool → N) (ρ : ℝ) (hρ : 0 < ρ)
    (hcap : ∀ k, Metric.closedBall 0 ρ ⊆ (nodeChart S (br k)).target)
    (hdisj : Pairwise (fun k k' => Disjoint ((nodeChart S (br k)).symm '' Metric.closedBall 0 ρ)
      ((nodeChart S (br k')).symm '' Metric.closedBall 0 ρ))) :
    Nonempty (Plumb S br ρ) := by
  classical
  have hne : Nonempty (Tot S) := by
    obtain ⟨x⟩ := ‹Nonempty N›
    exact ⟨show Tot S from (S.centre, x)⟩
  have hsrc : ∀ k, (S.B : Set (Fin m → ℂ)) ×ˢ Metric.closedBall 0 ρ ⊆ (nodeFam S (br k)).source := by
    intro k c hc
    rw [nodeFam_source]
    exact ⟨hc.1, hcap k hc.2⟩
  have hprop : ∀ K : Set (Fin m → ℂ), IsCompact K → K ⊆ (S.B : Set (Fin m → ℂ)) →
      IsCompact ((fun x : Tot S => (show S.B × N from x).1.1) ⁻¹' K) := by
    intro K hK hKP
    have h1 : IsCompact (Subtype.val ⁻¹' K : Set S.B) := by
      rw [Subtype.isCompact_iff]
      have e : Subtype.val '' (Subtype.val ⁻¹' K : Set S.B) = K := by
        rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
        exact inter_eq_left.2 hKP
      rwa [e]
    have e : ((fun x : Tot S => (show S.B × N from x).1.1) ⁻¹' K) =
        (show Set (Tot S) from ((Subtype.val ⁻¹' K) ×ˢ (univ : Set N) : Set (S.B × N))) := by
      ext c
      exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
    rw [e]
    exact h1.prod isCompact_univ
  have hjdisj : Pairwise (fun k k' => Disjoint
      (nodeFam S (br k) '' ((S.B : Set (Fin m → ℂ)) ×ˢ Metric.closedBall 0 ρ))
      (nodeFam S (br k') '' ((S.B : Set (Fin m → ℂ)) ×ˢ Metric.closedBall 0 ρ))) := by
    intro k k' hkk
    rw [Set.disjoint_left]
    rintro w ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
    have h2 : (nodeChart S (br k')).symm c'.2 = (nodeChart S (br k)).symm c.2 :=
      congrArg (fun w : Tot S => (show S.B × N from w).2) h
    exact Set.disjoint_left.1 (hdisj hkk) ⟨c.2, hc.2, rfl⟩ ⟨c'.2, hc'.2, h2⟩
  obtain ⟨T, i1, i2, i3, i4, proj, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    plumbingTotalSpace m (Fin δ) (Tot S) (S.B : Set (Fin m → ℂ))
      (fun x : Tot S => (show S.B × N from x).1.1) ρ (fun k => nodeFam S (br k)) S.B.isOpen
      ⟨0, S.zero_mem_B⟩ hρ S.contMDiff_base (fun x => (show S.B × N from x).1.2) hprop
      (fun k => nodeFam_hol S (br k)) (fun k => nodeFam_symm_hol S (br k)) hsrc
      (fun k c hc => nodeFam_fst S (br k) hc) hjdisj
  have hmem : ∀ (k : Fin δ × Bool) (w : Tot S),
      w ∈ nodeFam S (br k) '' ((S.B : Set (Fin m → ℂ)) ×ˢ Metric.closedBall 0 (ρ / 2)) ↔
        (show S.B × N from w).2 ∈ (nodeChart S (br k)).symm '' Metric.closedBall 0 (ρ / 2) := by
    intro k w
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.2, hc.2, rfl⟩
    · rintro ⟨z, hz, h⟩
      have ht := (show S.B × N from w).1.2
      refine ⟨((show S.B × N from w).1.1, z), ⟨ht, hz⟩, ?_⟩
      exact ((nodeFam_eq_iff S (br k) ht z w).2 ⟨rfl, h.symm⟩).symm
  refine ⟨⟨T, proj, a, b, ?_, h2, h3, h4, h5, h6, h7, fun e => (h8 e).1, fun e => (h8 e).2,
    h9, h10, h11, h12, ?_⟩⟩
  · rw [h1]
    ext c
    exact and_congr_right fun _ => forall_congr' fun k => not_congr (hmem k c.1)
  · intro c hc e d hd
    rw [h13 c hc e d hd]
    have htc := (show S.B × N from c.1).1.2
    constructor
    · rintro ⟨t, z, hz1, hz2, ht, h | h⟩
      · obtain ⟨hw, rfl⟩ := h
        obtain ⟨ht1, hx⟩ := (nodeFam_eq_iff S _ ht z c.1).1 hw
        subst ht1
        exact ⟨true, z, hz1, hz2, hx, rfl⟩
      · obtain ⟨hw, rfl⟩ := h
        obtain ⟨ht1, hx⟩ := (nodeFam_eq_iff S _ ht z c.1).1 hw
        subst ht1
        exact ⟨false, z, hz1, hz2, hx, rfl⟩
    · rintro ⟨β, z, hz1, hz2, hx, rfl⟩
      refine ⟨(show S.B × N from c.1).1.1, z, hz1, hz2, htc, ?_⟩
      cases β
      · exact Or.inr ⟨(nodeFam_eq_iff S _ htc z c.1).2 ⟨rfl, hx⟩, rfl⟩
      · exact Or.inl ⟨(nodeFam_eq_iff S _ htc z c.1).2 ⟨rfl, hx⟩, rfl⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
