/- Draft for XT3_GW_REG_FAMILY_FREDHOLM_CENTER. Not yet compiled. -/
import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.NeckAux

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {I : Context} {g : G I}

/-- Every point of the normalization of the central fibre lies in a core patch,
in an open half cylinder, or over a node. -/
lemma cover_cases (hg : g.Good) (z₀ : g.D.Riem 0) :
    (∃ i, ∃ y₀ ∈ disk 1, z₀ = g.c.patch 0 i y₀) ∨
    (∃ j b, ∃ y₀ : PlaneCoord, 1 / 4 < y₀ 1 ∧ z₀ = g.c.cyl 0 j b y₀) ∨
    (∃ j, (g.D.norm 0).ν z₀ = g.c.pair 0 j 0) := by
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcore := hg.2.1.2 0 h0Ω
  have hn := hg.2.2.1.2 0 h0Ω
  by_cases hd : (g.D.norm 0).ν z₀ ∈ g.c.disks 0 1
  · obtain ⟨i, y₀, hy₀, e⟩ := hd
    refine Or.inl ⟨i, y₀, hy₀, ?_⟩
    have hreg : (g.c.pos 0 i y₀).val ∈ g.D.reg :=
      ((hcore.2.2.2.1 i).2 y₀ (ball_subset_ball (by norm_num) hy₀)).1
    exact ((g.D.norm 0).unique_lift (g.c.patch 0 i y₀) z₀ hreg e).symm
  · have hm : (g.D.norm 0).ν z₀ ∈ g.c.middle 0 (Real.exp (-1 / 4)) := by
      by_contra h
      exact hd (hcore.2.1 h)
    obtain ⟨j, z, ⟨hz, h1, h2⟩, e⟩ := hm
    have ha : (0 : g.D.P).1 j = 0 := rfl
    rw [ha] at hz
    by_cases hz0 : z = 0
    · exact Or.inr (Or.inr ⟨j, by rw [← e, hz0]⟩)
    have key : ∀ (b : Bool) (t : ℂ), t ≠ 0 → ‖t‖ < Real.exp (-1 / 4) →
        z = (if b then (t, 0) else (0, t)) →
        ∃ y₀ : PlaneCoord, 1 / 4 < y₀ 1 ∧ z₀ = g.c.cyl 0 j b y₀ := by
      intro b t ht ht1 hzt
      obtain ⟨y, hy1, hyt⟩ := disc_eq_of_ne_zero ht
      have hpos : 1 / 4 < y 1 := by
        have : Real.log ‖t‖ < -1 / 4 := by
          have h := Real.log_lt_log (norm_pos_iff.2 ht) ht1
          rwa [Real.log_exp] at h
        rw [hy1]
        linarith
      have hbox : box ((0 : g.D.P).1 j) b y = z := by
        rw [ha, hzt]
        cases b <;> simp [box, hyt]
      have hyw : y ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl ha⟩
      have hend := ((hn.2.2 j).2.2.2 b).2 y hyw
      have e' : (g.D.norm 0).ν (g.c.cyl 0 j b y) = (g.D.norm 0).ν z₀ := by
        rw [← e, ← hbox]
        exact hend.1
      exact ⟨y, hpos, ((g.D.norm 0).unique_lift (g.c.cyl 0 j b y) z₀ hend.2.1 e').symm⟩
    refine Or.inr (Or.inl ⟨j, ?_⟩)
    by_cases h1' : z.1 = 0
    · have h2' : z.2 ≠ 0 := fun h => hz0 (Prod.ext h1' h)
      exact ⟨false, key false z.2 h2' h2 (by
        rw [if_neg Bool.false_ne_true]
        exact Prod.ext h1' rfl)⟩
    · have h2' : z.2 = 0 := (mul_eq_zero.1 hz).resolve_left h1'
      exact ⟨true, key true z.1 h1' h1 (by
        rw [if_pos rfl]
        exact Prod.ext rfl h2')⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
