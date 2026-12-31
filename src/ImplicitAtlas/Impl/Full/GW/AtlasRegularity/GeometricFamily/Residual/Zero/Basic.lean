import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Disk
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound

/-!
Zero residual bound for the preglued map (Pardon, Lemma B.6.1): the core disks contribute
`O(‖p‖)` and each neck contributes `O(exp (-(1-δ) S))`; both are controlled by the gluing rate.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Basic

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z := paramTopology (FinFam I.data (I.B \ I.A))

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyResidual.ZeroResidualBound := by
  intro I g w σ hg hw hi
  choose A hA0 hA using fun i : Fin g.c.m =>
    Disk.core_bound (w := w) (σ := σ) hg hw hi i
  choose B hB0 hB using fun j : Fin g.D.N => NeckBound.neck_bound (w := w) hg hw j
  obtain ⟨Csq, hCsq⟩ : ∃ Csq : ℝ, Csq = (∑ i, A i) + ∑ j, B j := ⟨_, rfl⟩
  have hCsq0 : 0 ≤ Csq := by
    rw [hCsq]
    exact add_nonneg (Finset.sum_nonneg fun i _ => hA0 i) (Finset.sum_nonneg fun j _ => hB0 j)
  refine ⟨Real.sqrt Csq + 1, add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos, ?_⟩
  filter_upwards [omega_nhds hg, hw.2.2.2.2.2, eventually_all.mpr hA, eventually_all.mpr hB]
    with p hpΩ hsp hpA hpB
  have ht := hsp.1.2.2.2.1 ((w.f p).F 0)
  obtain ⟨_, a, b, ha, hb, hr⟩ := ht
  obtain ⟨r, hrdef⟩ : ∃ r : Fin g.D.N → ℝ, r = fun j =>
      if p.1 j = 0 then (0 : ℝ) else Real.exp (-(1 - g.D.δ) * length (p.1 j)) := ⟨_, rfl⟩
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    rw [hrdef]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hrate : (family I g w σ).rate p = ‖p.2‖ + ∑ j, r j := by
    rw [hrdef]
    rfl
  have hpn : ‖p‖ ≤ (family I g w σ).rate p := norm_le_rate hg σ hpΩ
  have hrj : ∀ j, r j ≤ (family I g w σ).rate p := by
    intro j
    rw [hrate]
    have h := Finset.single_le_sum (f := r) (fun j _ => hr0 j) (Finset.mem_univ j)
    linarith [norm_nonneg p.2]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (family I g w σ).rate p := ⟨_, rfl⟩
  rw [← hR] at hpn hrj ⊢
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hpn
  have hsum : (∑ i, a i) + ∑ j, b j ≤ Csq * R ^ 2 := by
    rw [hCsq, add_mul, Finset.sum_mul, Finset.sum_mul]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
    · exact (hpA i _ (ha i)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left (norm_nonneg _) hpn 2) (hA0 i))
    · have h := hpB j _ (hb j)
      have e : (if p.1 j = 0 then (0 : ℝ) else
          Real.exp (-(1 - g.D.δ) * length (p.1 j))) = r j := by rw [hrdef]
      rw [e] at h
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left (hr0 j) (hrj j) 2) (hB0 j))
  rw [← hr] at hsum
  have h2 : ‖(w.f p).F 0‖ ^ 2 ≤ (Real.sqrt Csq * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCsq0]
    exact hsum
  have h3 : ‖(w.f p).F 0‖ ≤ Real.sqrt Csq * R :=
    le_of_pow_le_pow_left two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hR0) h2
  exact h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR0)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Basic
