import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Family
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Stable
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Local.Basic
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# The Schiffer family of a smooth stable curve

Pardon, arXiv:1309.2370v6, §9.2 and Appendix B.1: plumbing at chosen smooth points.  The family is
topologically the product of the parameter polydisc with the normalization; only the complex
structure inside the discs varies, `w + tᵢ / w = z − z(pᵢ)` on the collar.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

namespace Model

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N] {m : ℕ}

omit [CompactSpace N] [IsManifold 𝓘(ℂ, ℂ) ω N] in
/-- Disjoint coordinate discs at distinct points, avoiding a finite set. -/
lemma exists_setup (p : Fin m → N) (hp : Function.Injective p) (Q : Set N) (hQ : Q.Finite)
    (hpQ : ∀ i, p i ∉ Q) : ∃ S : Setup N m, S.p = p ∧ Q ⊆ S.O := by
  obtain ⟨U, hU, hd⟩ := ((finite_range p).union hQ).t2_separation
  set V : Fin m → Set N := fun i => U (p i) ∩ (chartAt ℂ (p i)).source with hV
  set c : Fin m → ℂ := fun i => chartAt ℂ (p i) (p i) with hc
  have hVo : ∀ i, IsOpen (V i) := fun i => (hU (p i)).2.inter (chartAt ℂ (p i)).open_source
  have hpV : ∀ i, p i ∈ V i := fun i => ⟨(hU (p i)).1, mem_chart_source ℂ (p i)⟩
  have hev : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Metric.closedBall (c i) ρ ⊆ chartAt ℂ (p i) '' V i := by
    intro i
    have ho : IsOpen (chartAt ℂ (p i) '' V i) :=
      (chartAt ℂ (p i)).isOpen_image_of_subset_source (hVo i) inter_subset_right
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 ho (c i) (mem_image_of_mem _ (hpV i))
    filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0 : ℝ) ∈ Ico 0 r from ⟨le_rfl, hr⟩)] with ρ hρ
    exact (Metric.closedBall_subset_ball hρ.2).trans h
  obtain ⟨ρ, hρ, hpos⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
  have hsymm : ∀ i, (chartAt ℂ (p i)).symm '' Metric.closedBall (c i) ρ ⊆ V i := by
    rintro i _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hρ i hz
    rw [(chartAt ℂ (p i)).left_inv hy.2]
    exact hy
  refine ⟨⟨p, ρ, hpos, fun i => ?_, fun i j hij => ?_⟩, rfl, fun y hy => ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := hρ i hz
    exact (chartAt ℂ (p i)).map_source hy.2
  · exact (hd (Or.inl (mem_range_self i)) (Or.inl (mem_range_self j))
      (fun h => hij (hp h))).mono ((hsymm i).trans inter_subset_left)
      ((hsymm j).trans inter_subset_left)
  · intro hK
    obtain ⟨i, hi⟩ := mem_iUnion.1 hK
    have h1 : y ∈ U (p i) :=
      (hsymm i (image_subset _ (Metric.closedBall_subset_closedBall (by linarith)) hi)).1
    have h2 := hd (Or.inl (mem_range_self i)) (Or.inr hy) (fun h => hpQ i (h ▸ hy))
    exact disjoint_left.1 h2 h1 (hU y).1

namespace Setup

variable [ConnectedSpace N] (S : Setup N m) {n g : ℕ} (q : Fin n → N)
  (hq : ∀ j, q j ∈ S.O) (hqi : Function.Injective q)

/-- The marked projection. -/
def fam : NodalCurveFamily S.B (Tot S) n where
  proj := S.pr
  mark j s := show Tot S from (s, q j)
  mark_section _ _ := rfl
  distinct s i j h := hqi (congrArg (fun c : S.B × N => c.2) h)
  proj_continuous := show Continuous (fun c : S.B × N => c.1) from continuous_fst
  mark_continuous j := show Continuous (fun s : S.B => ((s, q j) : S.B × N)) from
    continuous_id.prod_mk continuous_const

/-- The fibre as a compact Riemann surface. -/
def surf (s : S.B) : NormalizingSurface where
  carrier := Fib S s
  nonempty := show Nonempty N from inferInstance

lemma smooth_all (c : Tot S) : c ∈ (S.fam q hqi).smoothLocus 𝓘(ℝ, Fin m → ℂ)
    𝓘(ℝ, Fin (m + 1) → ℂ) := S.pr_surj c

/-- Each fibre is its own normalization. -/
def fnorm (s : S.B) : FibreNormalization (S.fam q hqi) 𝓘(ℝ, Fin m → ℂ)
    𝓘(ℝ, Fin (m + 1) → ℂ) s where
  surface := S.surf s
  ν z := ⟨S.nu s z, rfl⟩
  continuous := (show Continuous (fun z : N => ((s, z) : S.B × N)) from
    continuous_const.prod_mk continuous_id).subtype_mk _
  onto := by
    rintro ⟨c, hc⟩
    refine ⟨show N from (show S.B × N from c).2, Subtype.ext ?_⟩
    exact Prod.ext (show s = (show S.B × N from c).1 from hc.symm) rfl
  unique_lift _ _ _ h := congrArg (fun c : (S.fam q hqi).fibre s => (show S.B × N from c.1).2) h
  two_lifts _ h := (h (S.smooth_all q hqi _)).elim
  smooth := S.contMDiff_nu s
  vertical z v := LinearMap.mem_ker.2 (S.pr_nu s z v)
  immersion z := S.nu_injective_deriv s z
  spans z _ v hv := S.nu_spans s z v (LinearMap.mem_ker.1 hv)

/-- Multiplication by `i` on the vertical spaces. -/
def jmap (c : Tot S) :
    (S.fam q hqi).vertical 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) c →ₗ[ℝ]
      (S.fam q hqi).vertical 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) c where
  toFun v := ⟨show Fin (m + 1) → ℂ from Complex.I • (show Fin (m + 1) → ℂ from v.1),
    LinearMap.mem_ker.2 (S.pr_I c v.1 (LinearMap.mem_ker.1 v.2))⟩
  map_add' v w := Subtype.ext (smul_add Complex.I (show Fin (m + 1) → ℂ from v.1) w.1)
  map_smul' r v := Subtype.ext (smul_comm Complex.I r (show Fin (m + 1) → ℂ from v.1))

/-- The differential geometry of the family. -/
def geom : NodalGeometry (S.fam q hqi) 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) where
  base := inferInstanceAs (IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ S.B)
  total := inferInstanceAs (IsManifold 𝓘(ℝ, Fin (m + 1) → ℂ) ∞ (Tot S))
  base_finite := inferInstance
  total_finite := inferInstance
  base_hausdorff := inferInstanceAs (T2Space S.B)
  total_hausdorff := inferInstanceAs (T2Space (Tot S))
  projection := S.contMDiff_proj
  sections j := S.contMDiff_mark (q j) (hq j)
  marked_smooth _ _ := S.smooth_all q hqi _
  open_smooth := by
    have e : (S.fam q hqi).smoothLocus 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) = univ :=
      eq_univ_of_forall (S.smooth_all q hqi)
    rw [e]
    exact isOpen_univ
  nodes c h := (h (S.smooth_all q hqi c)).elim
  norm := S.fnorm q hqi
  j c _ := S.jmap q hqi c
  sq c _ v := Subtype.ext (by
    show Complex.I • (Complex.I • (show Fin (m + 1) → ℂ from v.1)) =
      -(show Fin (m + 1) → ℂ from v.1)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul])
  smooth_j := ⟨S.Jbundle, S.contMDiff_Jbundle.contMDiffOn, fun _ _ _ => rfl⟩
  compatible s z _ v := Subtype.ext (S.nu_I s z v).symm

/-- The fibre as a nodal curve without nodes. -/
def curve (s : S.B) : NodalCurve where
  N := Fib S s
  C := Fib S s
  ν := id
  isQuotientMap := Topology.IsQuotientMap.id
  fibre_le_two _ _ _ h _ := Or.inl h
  nodes_finite := by
    refine finite_empty.subset ?_
    rintro c ⟨a, b, h, ha, hb⟩
    exact (h (ha.trans hb.symm)).elim
  connected := inferInstanceAs (ConnectedSpace (Fib S s))

lemma curve_nodes (s : S.B) : (S.curve s).nodes = ∅ :=
  eq_empty_of_forall_not_mem fun _ ⟨_, _, h, ha, hb⟩ => h (ha.trans hb.symm)

/-- The marked fibre. -/
def marked (hgen : ((Module.finrank ℚ (VFC.HQ 1 N) / 2 : ℕ) : ℤ) = g) (s : S.B) :
    MarkedCurve g n where
  curve := S.curve s
  mark := q
  legal := ⟨hqi, fun _ ⟨_, _, h, ha, hb⟩ => h (ha.trans hb.symm)⟩
  genus_eq := by
    haveI : ConnectedSpace (S.curve s).N := inferInstanceAs (ConnectedSpace (Fib S s))
    exact (genus_smooth (S.curve s) (S.curve_nodes s)).trans hgen

lemma stable (hgen : ((Module.finrank ℚ (VFC.HQ 1 N) / 2 : ℕ) : ℤ) = g)
    (hst : 2 < 2 * (Module.finrank ℚ (VFC.HQ 1 N) / 2) + n) (s : S.B) :
    IsStable (markedRelation g n) (S.marked q hqi hgen s) := by
  classical
  have hfin := finite_fixing (Fib S s) (Finset.univ.image (show Fin n → Fib S s from q)) (by
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (show Fin n → Fib S s from q) from hqi), Finset.card_univ, Fintype.card_fin]
    exact hst)
  haveI := hfin.to_subtype
  unfold IsStable
  have hl : ∀ σ : automorphismGroup (markedRelation g n) (S.marked q hqi hgen s),
      ∃ e : MarkedCurve.Iso (S.marked q hqi hgen s) (S.marked q hqi hgen s), e.hom = σ.1 :=
    fun σ => σ.2.1
  choose e he using hl
  refine Finite.of_injective (β := {d : Fib S s ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Fib S s |
      ∀ x ∈ Finset.univ.image (show Fin n → Fib S s from q), d x = x})
    (fun σ => ⟨(e σ).lift, fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact ((e σ).hom_ν (q i)).symm.trans ((e σ).hom_mark i)⟩) fun σ τ h => ?_
  have hlift : (e σ).lift = (e τ).lift := congrArg Subtype.val h
  apply Subtype.ext
  rw [← he σ, ← he τ]
  refine Equiv.ext fun x => ?_
  refine ((e σ).hom_ν x).trans (Eq.trans ?_ ((e τ).hom_ν x).symm)
  rw [hlift]

/-- The holomorphic family of stable curves. -/
def data {S : Setup N (3 * g + n - 3)} (q : Fin n → N) (hq : ∀ j, q j ∈ S.O)
    (hqi : Function.Injective q)
    (hgen : ((Module.finrank ℚ (VFC.HQ 1 N) / 2 : ℕ) : ℤ) = g)
    (hst : 2 < 2 * (Module.finrank ℚ (VFC.HQ 1 N) / 2) + n) : CurveFamilyData g n where
  B := S.B
  T := Tot S
  F := S.fam q hqi
  geom := S.geom q hq hqi
  hol := S.contMDiff_proj
  proper K hK := by
    have e : (S.fam q hqi).proj ⁻¹' K =
        (show Set (Tot S) from (K ×ˢ (univ : Set N) : Set (S.B × N))) := by
      ext c
      exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
    rw [e]
    exact hK.prod isCompact_univ
  sections j := S.contMDiff_mark (q j) (hq j)
  obj s := ⟨S.marked q hqi hgen s, S.stable q hqi hgen hst s⟩
  realise s :=
    { toFun := fun z => ⟨S.nu s z, rfl⟩
      invFun := fun c => show N from (show S.B × N from c.1).2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨c, hc⟩
        exact Subtype.ext (Prod.ext (show s = (show S.B × N from c).1 from hc.symm) rfl)
      continuous_toFun := (show Continuous (fun z : N => ((s, z) : S.B × N)) from
        continuous_const.prod_mk continuous_id).subtype_mk _
      continuous_invFun := (show Continuous (fun c : S.B × N => c.2) from
        continuous_snd).comp continuous_subtype_val }
  mark _ _ := rfl
  norm s := Diffeomorph.refl 𝓘(ℂ, ℂ) (Fib S s) ω
  descent _ _ := rfl
  holNorm s := S.contMDiff_nu s

/-- The central parameter. -/
def centre : S.B := ⟨0, S.zero_mem_B⟩

lemma psi_zero_apply (i : Fin m) (y : N) :
    S.psi S.centre (.inr i) y = chartAt ℂ (S.p i) y - chartAt ℂ (S.p i) (S.p i) := by
  show W S.a 0 (S.uc i y) = _
  rw [W_zero, S.uc_apply]

lemma psi_zero_symm (i : Fin m) (w : ℂ) :
    (S.psi S.centre (.inr i)).symm w =
      (chartAt ℂ (S.p i)).symm (w + chartAt ℂ (S.p i) (S.p i)) := by
  show (S.uc i).symm (w + 0 * kap S.a w) = _
  rw [zero_mul, add_zero, S.uc_symm_apply]

/-- The central fibre has the complex structure of `N`. -/
def centreDiffeo : Fib S S.centre ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N where
  toEquiv := show N ≃ N from Equiv.refl N
  contMDiff_toFun := by
    intro y0
    set k := S.idx y0 with hk
    have hy : (show N from y0) ∈ (S.psi S.centre k).source := S.mem_psi_idx _ _
    have hys : (show N from y0) ∈ (chartAt ℂ (show N from y0)).source := mem_chart_source ℂ _
    have hT : ContDiffAt ℂ ω (fun v => chartAt ℂ (show N from y0) ((S.psi S.centre k).symm v))
        (S.psi S.centre k y0) := by
      have hl := (S.psi S.centre k).left_inv hy
      have hm := (S.psi S.centre k).map_source hy
      rcases k with x | i
      · refine contDiffAt_trans x (show N from y0) hm.1 ?_
        have e : (chartAt ℂ x).symm (S.psi S.centre (.inl x) y0) = (show N from y0) := hl
        rw [e]
        exact hys
      · rw [S.psi_zero_symm i] at hl
        rw [S.psi_zero_apply i] at hl ⊢
        rw [sub_add_cancel] at hl
        have h1 := contDiffAt_trans (S.p i) (show N from y0)
          ((chartAt ℂ (S.p i)).map_source hy.1) (by rw [hl]; exact hys)
        have h2 : ContDiffAt ℂ ω (fun v : ℂ => v + chartAt ℂ (S.p i) (S.p i))
            (chartAt ℂ (S.p i) y0 - chartAt ℂ (S.p i) (S.p i)) :=
          contDiffAt_id.add contDiffAt_const
        have h3 := ContDiffAt.comp
          (g := fun v => chartAt ℂ (show N from y0) ((chartAt ℂ (S.p i)).symm v))
          (f := fun v : ℂ => v + chartAt ℂ (S.p i) (S.p i))
          (chartAt ℂ (S.p i) y0 - chartAt ℂ (S.p i) (S.p i)) (by
            show ContDiffAt ℂ ω _ (chartAt ℂ (S.p i) y0 - chartAt ℂ (S.p i) (S.p i) +
              chartAt ℂ (S.p i) (S.p i))
            rw [sub_add_cancel]
            exact h1) h2
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
        show chartAt ℂ (show N from y0) ((S.psi S.centre (.inr i)).symm v) = _
        rw [S.psi_zero_symm i]
        rfl
    have e : (fun z : Fib S S.centre => (show N from z)) =ᶠ[𝓝 y0] fun z =>
        (chartAt ℂ (show N from y0)).symm
          (chartAt ℂ (show N from y0) ((S.psi S.centre k).symm (S.psi S.centre k z))) := by
      have ho : IsOpen ((S.psi S.centre k).source ∩ (chartAt ℂ (show N from y0)).source :
          Set (Fib S S.centre)) :=
        (show IsOpen ((S.psi S.centre k).source ∩ (chartAt ℂ (show N from y0)).source : Set N) from
          (S.psi S.centre k).open_source.inter (chartAt ℂ (show N from y0)).open_source)
      filter_upwards [ho.mem_nhds ⟨hy, hys⟩] with z hz
      rw [(S.psi S.centre k).left_inv hz.1, (chartAt ℂ (show N from y0)).left_inv hz.2]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ e
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : Fib S S.centre => S.psi S.centre k z) y0 := S.psi_contMDiffAt S.centre k hy
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : Fib S S.centre =>
        chartAt ℂ (show N from y0) ((S.psi S.centre k).symm (S.psi S.centre k z))) y0 :=
      ContMDiffAt.comp (g := fun v => chartAt ℂ (show N from y0) ((S.psi S.centre k).symm v))
        (f := fun z : Fib S S.centre => S.psi S.centre k z) y0
        (contMDiffAt_iff_contDiffAt.2 hT) h1
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ (show N from y0)).symm
        (chartAt ℂ (show N from y0) ((S.psi S.centre k).symm (S.psi S.centre k y0))) := by
      rw [(S.psi S.centre k).left_inv hy]
      exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := (show N from y0))).contMDiffAt
        ((chartAt ℂ _).open_target.mem_nhds ((chartAt ℂ _).map_source hys))
    exact ContMDiffAt.comp (g := (chartAt ℂ (show N from y0)).symm) (f := fun z : Fib S S.centre =>
      chartAt ℂ (show N from y0) ((S.psi S.centre k).symm (S.psi S.centre k z))) y0 h3 h2
  contMDiff_invFun := by
    intro y0
    set k := S.idx y0 with hk
    have hy : y0 ∈ (S.psi S.centre k).source := S.mem_psi_idx _ _
    have hys : y0 ∈ (chartAt ℂ y0).source := mem_chart_source ℂ _
    have hT : ContDiffAt ℂ ω (fun v => S.psi S.centre k ((chartAt ℂ y0).symm v))
        (chartAt ℂ y0 y0) := by
      have hm := (chartAt ℂ y0).map_source hys
      have hl := (chartAt ℂ y0).left_inv hys
      rcases k with x | i
      · refine contDiffAt_trans y0 x hm ?_
        rw [hl]
        exact hy.1
      · have h1 := contDiffAt_trans y0 (S.p i) hm (by rw [hl]; exact hy.1)
        refine (h1.sub (contDiffAt_const (c := chartAt ℂ (S.p i) (S.p i)))).congr_of_eventuallyEq
          (Eventually.of_forall fun v => ?_)
        exact S.psi_zero_apply i _
    have e : (fun z : N => (show Fib S S.centre from z)) =ᶠ[𝓝 y0] fun z =>
        (S.psi S.centre k).symm (S.psi S.centre k ((chartAt ℂ y0).symm (chartAt ℂ y0 z))) := by
      filter_upwards [(chartAt ℂ y0).open_source.mem_nhds hys,
        (S.psi S.centre k).open_source.mem_nhds hy] with z h1 h2
      rw [(chartAt ℂ y0).left_inv h1, (S.psi S.centre k).left_inv h2]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ e
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ y0) y0 :=
      (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := y0)).contMDiffAt
        ((chartAt ℂ y0).open_source.mem_nhds hys)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : N => S.psi S.centre k ((chartAt ℂ y0).symm (chartAt ℂ y0 z))) y0 :=
      ContMDiffAt.comp (g := fun v => S.psi S.centre k ((chartAt ℂ y0).symm v))
        (f := chartAt ℂ y0) y0 (contMDiffAt_iff_contDiffAt.2 hT) h1
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M' := Fib S S.centre) (S.psi S.centre k).symm
        (S.psi S.centre k ((chartAt ℂ y0).symm (chartAt ℂ y0 y0))) := by
      rw [(chartAt ℂ y0).left_inv hys]
      exact S.psi_symm_contMDiffAt S.centre k ((S.psi S.centre k).map_source hy)
    exact ContMDiffAt.comp (M' := ℂ) (M'' := Fib S S.centre) (g := (S.psi S.centre k).symm)
      (f := fun z : N => S.psi S.centre k ((chartAt ℂ y0).symm (chartAt ℂ y0 z))) y0 h3 h2

end Setup

end Model

open Model Model.Setup

theorem existsSchifferAtlas :
    ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
      ∀ p : Fin (3 * g + n - 3) → A.val.curve.N, Function.Injective p →
        (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) →
      ∃ (F : CurveFamilyData g n) (b : F.B) (e : MarkedCurve.Iso (F.obj b).val A.val),
        (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) ∧ Nonempty (SchifferAtlas A p F b e) := by
  intro g n hg A hA p hp hmark
  have hνinj : Function.Injective A.val.curve.ν := fun a b h => by
    by_contra hne
    have : A.val.curve.ν a ∈ A.val.curve.nodes := ⟨a, b, hne, rfl, h.symm⟩
    rw [hA] at this
    exact this
  let eν : A.val.curve.N ≃ A.val.curve.C :=
    Equiv.ofBijective A.val.curve.ν ⟨hνinj, A.val.curve.ν_surjective⟩
  have hinv : Continuous eν.symm := by
    refine A.val.curve.isQuotientMap.continuous_iff.2 ?_
    have e : eν.symm ∘ A.val.curve.ν = id := funext eν.symm_apply_apply
    rw [e]
    exact continuous_id
  haveI : ConnectedSpace A.val.curve.C := A.val.curve.connected
  haveI : ConnectedSpace A.val.curve.N :=
    eν.symm.surjective.connectedSpace hinv
  let q : Fin n → A.val.curve.N := fun j => eν.symm (A.val.mark j)
  have hq : ∀ j, A.val.curve.ν (q j) = A.val.mark j := fun j => eν.apply_symm_apply _
  have hqi : Function.Injective q := fun i j h => A.val.legal.1 (by rw [← hq i, ← hq j, h])
  obtain ⟨S, hSp, hSQ⟩ := exists_setup p hp (range q) (finite_range q) (fun i ⟨j, hj⟩ =>
    hmark i j (by rw [← hj, hq]))
  subst hSp
  have hqO : ∀ j, q j ∈ S.O := fun j => hSQ (mem_range_self j)
  have hgen : ((Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2 : ℕ) : ℤ) = g :=
    (genus_smooth A.val.curve hA).symm.trans A.val.genus_eq
  have hst : 2 < 2 * (Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2) + n := by
    have e : Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2 = g := by exact_mod_cast hgen
    rw [e]
    exact hg
  let F : CurveFamilyData g n := Setup.data q hqO hqi hgen hst
  let e : MarkedCurve.Iso (F.obj S.centre).val A.val :=
    { lift := S.centreDiffeo
      hom := eν
      hom_ν := fun _ => rfl
      hom_mark := hq }
  refine ⟨F, S.centre, e, fun x => S.curve_nodes x, ⟨?_⟩⟩
  exact
    { outerDomain := S.O
      innerDomain := S.D
      outer_open := S.O_open
      inner_open := fun i => by
        have e : S.D i = (S.uc i).source ∩ S.uc i ⁻¹' Metric.ball 0 S.ρ := by
          ext y
          simp only [Setup.D, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
          rfl
        rw [e]
        exact (S.uc i).isOpen_inter_preimage Metric.isOpen_ball
      center_mem := fun i => ⟨mem_chart_source ℂ _, by
        rw [S.uc_apply, sub_self, norm_zero]
        exact S.pos⟩
      center_not_outer := fun i h => h (mem_iUnion.2 ⟨i, S.mem_K_iff.2 ⟨mem_chart_source ℂ _, by
        rw [S.uc_apply, sub_self, norm_zero]
        linarith [S.pos]⟩⟩)
      inner_pairwise := fun i j hij => disjoint_left.2 fun y hi hj => hij (S.D_disjoint hi hj)
      inner_chart_source := fun _ _ h => h.1
      cover := fun x => by
        by_cases h : x ∈ S.O
        · exact Or.inl h
        · obtain ⟨i, hi⟩ := S.mem_K_of_not_mem_O h
          exact Or.inr ⟨i, S.K_sub_D i hi⟩
      marked_outer := fun x j h => by
        have e : x = q j := hνinj (h.trans (hq j).symm)
        rw [e]
        exact hqO j
      outerOpen := show Set (Tot S) from {c : S.B × A.val.curve.N | c.2 ∈ S.O}
      innerOpen := fun i => show Set (Tot S) from {c : S.B × A.val.curve.N | c.2 ∈ S.D i}
      outerOpen_open := show IsOpen {c : S.B × A.val.curve.N | c.2 ∈ S.O} from
        S.O_open.preimage continuous_snd
      innerOpen_open := fun i => show IsOpen {c : S.B × A.val.curve.N | c.2 ∈ S.D i} by
        have e : S.D i = (S.uc i).source ∩ S.uc i ⁻¹' Metric.ball 0 S.ρ := by
          ext y
          simp only [Setup.D, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
          rfl
        have ho : IsOpen (S.D i) := by
          rw [e]
          exact (S.uc i).isOpen_inter_preimage Metric.isOpen_ball
        exact ho.preimage continuous_snd
      outerMap := fun c => (show S.B × A.val.curve.N from c).2
      innerMap := fun i c => W S.a ((show S.B × A.val.curve.N from c).1.1 i)
        (S.uc i (show S.B × A.val.curve.N from c).2)
      outer_hol := by
        intro c hc
        refine ContMDiffAt.contMDiffWithinAt ?_
        set y : A.val.curve.N := (show S.B × A.val.curve.N from c).2 with hy
        have hys : c ∈ (S.Th (.inl y)).source :=
          (S.mem_Th_source _ (show S.B × A.val.curve.N from c).1 y).2
            ⟨mem_chart_source ℂ y, hc⟩
        have e : (fun c : Tot S => (show S.B × A.val.curve.N from c).2) =ᶠ[𝓝 c]
            fun c' => (chartAt ℂ y).symm ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c')).2 := by
          filter_upwards [(S.Th (.inl y)).open_source.mem_nhds hys] with c' hc'
          have h' := (S.mem_Th_source (.inl y) (show S.B × A.val.curve.N from c').1
            (show S.B × A.val.curve.N from c').2).1 hc'
          have e' : S.Th (.inl y) c' = Setup.L (3 * g + n - 3)
              ((show S.B × A.val.curve.N from c').1.1,
                chartAt ℂ y (show S.B × A.val.curve.N from c').2) :=
            S.Th_apply (.inl y) (show S.B × A.val.curve.N from c').1
              (show S.B × A.val.curve.N from c').2
          rw [e', ContinuousLinearEquiv.symm_apply_apply]
          exact ((chartAt ℂ y).left_inv h'.1).symm
        refine ContMDiffAt.congr_of_eventuallyEq ?_ e
        have h1 : ContDiff ℂ ω (fun z : Fin (3 * g + n - 3 + 1) → ℂ =>
            ((Setup.L (3 * g + n - 3)).symm z).2) := Setup.contDiff_Lsymm.snd
        have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
            (fun c' : Tot S => ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c')).2) c :=
          h1.contMDiff.contMDiffAt.comp c (S.Th_contMDiffAt _ hys)
        have e' : ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c)).2 = chartAt ℂ y y := by
          have e'' : S.Th (.inl y) c = Setup.L (3 * g + n - 3)
              ((show S.B × A.val.curve.N from c).1.1, chartAt ℂ y y) :=
            S.Th_apply (.inl y) (show S.B × A.val.curve.N from c).1 y
          rw [e'', ContinuousLinearEquiv.symm_apply_apply]
        have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ y).symm
            ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c)).2 := by
          rw [e']
          exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := y)).contMDiffAt
            ((chartAt ℂ y).open_target.mem_nhds
              ((chartAt ℂ y).map_source (mem_chart_source ℂ y)))
        exact ContMDiffAt.comp (g := (chartAt ℂ y).symm)
          (f := fun c' : Tot S => ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c')).2) c h3 h2
      inner_hol := fun i c hc => by
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hys : c ∈ (S.Th (.inr i)).source :=
          (S.mem_Th_source _ (show S.B × A.val.curve.N from c).1
            (show S.B × A.val.curve.N from c).2).2 hc
        have e : (fun c : Tot S => W S.a ((show S.B × A.val.curve.N from c).1.1 i)
              (S.uc i (show S.B × A.val.curve.N from c).2)) =
            fun c' => ((Setup.L (3 * g + n - 3)).symm (S.Th (.inr i) c')).2 := by
          funext c'
          have e' : S.Th (.inr i) c' = Setup.L (3 * g + n - 3)
              ((show S.B × A.val.curve.N from c').1.1, W S.a
                ((show S.B × A.val.curve.N from c').1.1 i)
                (S.uc i (show S.B × A.val.curve.N from c').2)) :=
            S.Th_apply (.inr i) (show S.B × A.val.curve.N from c').1
              (show S.B × A.val.curve.N from c').2
          rw [e', ContinuousLinearEquiv.symm_apply_apply]
        show ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
          (fun c : Tot S => W S.a ((show S.B × A.val.curve.N from c).1.1 i)
            (S.uc i (show S.B × A.val.curve.N from c).2)) c
        rw [e]
        have h1 : ContDiff ℂ ω (fun z : Fin (3 * g + n - 3 + 1) → ℂ =>
            ((Setup.L (3 * g + n - 3)).symm z).2) := Setup.contDiff_Lsymm.snd
        exact h1.contMDiff.contMDiffAt.comp c (S.Th_contMDiffAt _ hys)
      outer_central := fun x hx => ⟨hx, rfl⟩
      inner_central := fun i x hx => ⟨hx, S.psi_zero_apply i x⟩
      paramOpen := univ
      param_open := isOpen_univ
      param_mem := mem_univ _
      parameter := fun s => (show S.B from s).1
      param_hol := (contMDiff_subtype_val (I := 𝓘(ℂ, BaseModel g n))).contMDiffOn
      param_zero := rfl
      param_deriv := mfderiv_opens_val S.B S.centre
      overlap_chart := fun _ _ _ h => h.1
      overlap_nonzero := fun i y ho hi => by
        set c : S.B × A.val.curve.N := y with hc
        exact norm_pos_iff.1 (S.a_pos.trans (S.large (c.1.2 i) (S.outer_norm ho hi.1)
          (W_spec S.a_pos (S.small (c.1.2 i)) _)))
      transition := fun i y ho hi => by
        set c : S.B × A.val.curve.N := y with hc
        have h := W_spec S.a_pos (S.small (c.1.2 i)) (S.uc i c.2)
        have hw := S.large (c.1.2 i) (S.outer_norm ho hi.1) h
        rw [kap_eq_inv hw.le, ← div_eq_mul_inv] at h
        exact (S.uc_apply i c.2).symm.trans h.symm
      marks_fixed := fun _ => Eventually.of_forall fun _ => rfl }

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily
