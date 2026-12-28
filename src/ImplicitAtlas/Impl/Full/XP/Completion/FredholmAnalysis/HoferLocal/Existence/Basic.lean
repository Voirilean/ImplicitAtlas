import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.InterpHJ
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.SmoothHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.Weight
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Path.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open scoped Manifold ContDiff

private theorem exists_modelledDatum {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (s : FloerStage T p q k δ R) :
    ∃ m : FloerModelledDatum T p q k δ, m.stage.path = s.path ∧ m.stage.map = s.map := by
  obtain ⟨W, Y, hW1, hW2, hY1, hY2, op, hW, hY, src, tgt, hop⟩ :=
    FloerDerivative.existence s.includeData.1
  letI := hW1
  letI := hW2
  letI := hY1
  letI := hY2
  letI := hW
  letI := hY
  exact ⟨⟨R, s, W, Y, hW, hY, op, src, tgt, hop,
    FloerOperatorFredholm.proved s.includeData.1 W Y src tgt op hop⟩, rfl, rfl⟩

private theorem discrete_of_subsingleton {T : FloerTarget} (hsub : Subsingleton T.E) :
    DiscreteTopology T.M := by
  have hsing : ∀ x : T.M, IsOpen ({x} : Set T.M) := by
    intro x
    have heq : ({x} : Set T.M) = (extChartAt T.I x).source := by
      ext y
      constructor
      · rintro rfl
        exact mem_extChartAt_source y
      · intro hy
        have h1 : extChartAt T.I x y = extChartAt T.I x x := Subsingleton.elim _ _
        exact (extChartAt T.I x).injOn hy (mem_extChartAt_source x) h1
    rw [heq]
    exact isOpen_extChartAt_source x
  refine ⟨TopologicalSpace.ext_iff.2 fun s => iff_true_intro ?_⟩
  rw [← Set.biUnion_of_singleton s]
  exact isOpen_biUnion fun x _ => hsing x

private theorem const_of_continuous_real_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] {f : ℝ → X} (hf : Continuous f) (a b : ℝ) : f a = f b := by
  have hcl : IsClopen {r : ℝ | f r = f b} :=
    ⟨(isClosed_discrete ({f b} : Set X)).preimage hf,
      (isOpen_discrete ({f b} : Set X)).preimage hf⟩
  rcases isClopen_iff.1 hcl with h0 | h1
  · exfalso
    have hb : b ∈ ({r : ℝ | f r = f b} : Set ℝ) := rfl
    rw [h0] at hb
    exact hb
  · have ha : a ∈ ({r : ℝ | f r = f b} : Set ℝ) := by rw [h1]; trivial
    exact ha

private theorem map_eq_of_subsingleton {T : FloerTarget} {p q : FloerEnd T}
    (hsub : Subsingleton T.E) (u v : FloerCylinderMap T p q) : u = v := by
  haveI : DiscreteTopology T.M := discrete_of_subsingleton hsub
  have hloop : ∀ t : FloerTime, p.loop t = p.loop 0 := by
    intro t
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact const_of_continuous_real_discrete p.smooth.continuous θ 0
  have hconst : ∀ (w : FloerCylinderMap T p q) (z : FloerTime × ℝ), w.u z = p.loop 0 := by
    intro w z
    have hO : IsOpen (({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle)) :=
      (isOpen_discrete _).prod isOpen_univ
    have hmem : ∀ t : AngleCircle, (p.loop (unitCircleToAngle.symm t), t) ∈
        ({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle) := by
      intro t
      exact ⟨hloop _, mem_univ _⟩
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (w.positive _ hO hmem)
    have hs₀' : w.u (z.1, s₀) = p.loop 0 := by
      have h1 := (hs₀ s₀ le_rfl (unitCircleToAngle z.1)).1
      simpa using h1
    have hcont_s : Continuous (fun s : ℝ => w.u (z.1, s)) :=
      w.u.continuous.comp (continuous_const.prod_mk continuous_id)
    exact (const_of_continuous_real_discrete hcont_s z.2 s₀).trans hs₀'
  have hu : u.u = v.u := ContinuousMap.ext fun z => (hconst u z).trans (hconst v z).symm
  cases u
  cases v
  cases hu
  rfl

private theorem transport_same_map
    (hConcat : ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m₁ m₂ m₃ : FloerModelledDatum T p q k δ),
        FloerTransport m₁ m₂ → FloerTransport m₂ m₃ → Nonempty (FloerTransport m₁ m₃))
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₂ : FloerModelledDatum T p q k δ)
    (hmap : m₁.stage.map = m₂.stage.map) :
    Nonempty (FloerTransport m₁ m₂) := by
  let P₀ := m₁.stage.path
  let P₁ := m₂.stage.path
  let U := m₁.stage.map
  have hUw : U.weighted k δ := m₁.stage.weighted
  obtain ⟨δ', hδ'_pos, hδ'_le, hsmall'⟩ := exists_uniform_admissible_weight P₀ P₁ m₁.stage.small
  let R : ℕ := max m₁.R m₂.R
  have hleft₀' : ∀ s : ℝ, s ≤ -(R : ℝ) → P₀.H s = q.H ∧ P₀.J s = P₀.minus := fun s hs =>
    m₁.stage.left s (le_trans hs (neg_le_neg (Nat.cast_le.2 (le_max_left m₁.R m₂.R))))
  have hright₀' : ∀ s : ℝ, (R : ℝ) ≤ s → P₀.H s = p.H ∧ P₀.J s = P₀.plus := fun s hs =>
    m₁.stage.right s (le_trans (Nat.cast_le.2 (le_max_left m₁.R m₂.R)) hs)
  have hleft₁' : ∀ s : ℝ, s ≤ -(R : ℝ) → P₁.H s = q.H ∧ P₁.J s = P₁.minus := fun s hs =>
    m₂.stage.left s (le_trans hs (neg_le_neg (Nat.cast_le.2 (le_max_right m₁.R m₂.R))))
  have hright₁' : ∀ s : ℝ, (R : ℝ) ≤ s → P₁.H s = p.H ∧ P₁.J s = P₁.plus := fun s hs =>
    m₂.stage.right s (le_trans (Nat.cast_le.2 (le_max_right m₁.R m₂.R)) hs)
  have hUw' : U.weighted k δ' := weighted_shrink hUw hδ'_le
  let γ : unitInterval → FloerStage T p q k δ' R := fun t =>
    FloerStage.mk (interpPath P₀ P₁ t.1) (hsmall' t.1 t.2) U hUw'
      (interpPath_left P₀ P₁ hleft₀' hleft₁' t.1)
      (interpPath_right P₀ P₁ hright₀' hright₁' t.1)
  have hγ : @Continuous unitInterval (FloerStage T p q k δ' R) inferInstance
      (FloerStage.standard T p q k δ' R) γ :=
    continuous_stage_of_interpPath P₀ P₁ hleft₀' hright₀' hleft₁' hright₁' hsmall' U hUw'
  obtain ⟨m₁', hm₁'P, hm₁'U⟩ := exists_modelledDatum (γ 0)
  obtain ⟨m₂', hm₂'P, hm₂'U⟩ := exists_modelledDatum (γ 1)
  obtain ⟨tr'⟩ := Path.proved hConcat T p q k δ' R γ hγ m₁' m₂' hm₁'P hm₁'U hm₂'P hm₂'U
  have h0P : m₁'.stage.path = m₁.stage.path := by
    rw [hm₁'P]
    exact interpPath_zero P₀ P₁
  have h0U : m₁'.stage.map = m₁.stage.map := hm₁'U
  have h1P : m₂'.stage.path = m₂.stage.path := by
    rw [hm₂'P]
    exact interpPath_one P₀ P₁
  have h1U : m₂'.stage.map = m₂.stage.map := hm₂'U.trans hmap
  exact Weight.proved T p q k δ δ' hδ'_pos hδ'_le m₁ m₂ m₁' m₂' h0P h0U h1P h1U tr'

theorem proved :
    (∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m₁ m₂ m₃ : FloerModelledDatum T p q k δ),
        FloerTransport m₁ m₂ → FloerTransport m₂ m₃ → Nonempty (FloerTransport m₁ m₃)) →
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (base m : FloerModelledDatum T p q k δ),
      floerRelativeClass m.stage.map = floerRelativeClass base.stage.map →
        Nonempty (FloerTransport m base) := by
  intro hConcat T p q k δ base m hclass
  rcases subsingleton_or_nontrivial T.E with hsub | hnt
  · exact transport_same_map hConcat m base (map_eq_of_subsingleton hsub m.stage.map base.stage.map)
  · obtain ⟨Um, hUmw, γm, hγm_cont, hγm0P, hγm0U, hγm1P, hγm1U, hUm_class, hUm_sm, hUm_const⟩ :=
      Smooth.proved T p q k δ m.R m.stage hnt
    obtain ⟨Ub, hUbw, γb, hγb_cont, hγb0P, hγb0U, hγb1P, hγb1U, hUb_class, hUb_sm, hUb_const⟩ :=
      Smooth.proved T p q k δ base.R base.stage hnt
    obtain ⟨m_sm, hm_smP, hm_smU⟩ := exists_modelledDatum (γm 1)
    obtain ⟨b_sm, hb_smP, hb_smU⟩ := exists_modelledDatum (γb 1)
    obtain ⟨tr1⟩ :=
      Path.proved hConcat T p q k δ m.R γm hγm_cont m m_sm hγm0P.symm hγm0U.symm hm_smP hm_smU
    letI : TopologicalSpace (FloerStage T p q k δ base.R) :=
      FloerStage.standard T p q k δ base.R
    let rev : unitInterval → unitInterval := fun t =>
      ⟨1 - t.1, sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
    have hrev_cont : Continuous rev :=
      Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
    let γb_rev : unitInterval → FloerStage T p q k δ base.R := fun t => γb (rev t)
    have hγb_rev_cont : @Continuous unitInterval (FloerStage T p q k δ base.R) inferInstance
        (FloerStage.standard T p q k δ base.R) γb_rev :=
      hγb_cont.comp hrev_cont
    have hrev0 : rev 0 = 1 := Subtype.ext (by norm_num [rev])
    have hrev1 : rev 1 = 0 := Subtype.ext (by norm_num [rev])
    obtain ⟨tr4⟩ := Path.proved hConcat T p q k δ base.R γb_rev hγb_rev_cont b_sm base
      (by simpa [γb_rev, hrev0] using hb_smP)
      (by simpa [γb_rev, hrev0] using hb_smU)
      (by simpa [γb_rev, hrev1] using hγb0P.symm)
      (by simpa [γb_rev, hrev1] using hγb0U.symm)
    let s_mid : FloerStage T p q k δ base.R :=
      FloerStage.mk base.stage.path base.stage.small Um hUmw base.stage.left base.stage.right
    obtain ⟨m_mid, hm_midP, hm_midU⟩ := exists_modelledDatum s_mid
    obtain ⟨tr2⟩ := transport_same_map hConcat m_sm m_mid (by rw [hm_smU, hγm1U, hm_midU])
    have hclass_U : floerRelativeClass Um = floerRelativeClass Ub :=
      hUm_class.trans (hclass.trans hUb_class.symm)
    obtain ⟨W, S₀, hS₀, hW0, hW1, hWw, hWsm, hWconst⟩ :=
      smooth_homotopy_of_class Um Ub hUmw hUm_sm hUb_sm hUm_const hUb_const hclass_U
    have hWstage_cont : @Continuous ℝ (FloerStage T p q k δ base.R) inferInstance
        (FloerStage.standard T p q k δ base.R)
        (fun τ : ℝ => FloerStage.mk base.stage.path base.stage.small (W τ) (hWw τ)
          base.stage.left base.stage.right) :=
      continuous_stage_of_smooth_maps base.stage.path base.stage.small base.stage.left
        base.stage.right W hWw S₀ hS₀ hWsm hWconst
    let γ_hom : unitInterval → FloerStage T p q k δ base.R := fun t =>
      FloerStage.mk base.stage.path base.stage.small (W t.1) (hWw t.1)
        base.stage.left base.stage.right
    have hγ_hom_cont : @Continuous unitInterval (FloerStage T p q k δ base.R) inferInstance
        (FloerStage.standard T p q k δ base.R) γ_hom :=
      hWstage_cont.comp continuous_subtype_val
    obtain ⟨tr3⟩ := Path.proved hConcat T p q k δ base.R γ_hom hγ_hom_cont m_mid b_sm
      hm_midP (by rw [hm_midU]; exact hW0.symm)
      (by rw [hb_smP, hγb1P]) (by rw [hb_smU, hγb1U]; exact hW1.symm)
    obtain ⟨tr12⟩ := hConcat T p q k δ m m_sm m_mid tr1 tr2
    obtain ⟨tr123⟩ := hConcat T p q k δ m m_mid b_sm tr12 tr3
    exact hConcat T p q k δ m b_sm base tr123 tr4

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence
end
