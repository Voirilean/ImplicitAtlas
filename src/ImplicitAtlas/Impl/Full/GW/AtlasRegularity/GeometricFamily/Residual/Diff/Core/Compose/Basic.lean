import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Outer
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Regular

/-!
# Core superposition: the nonlinear first-order substitution on the compact core

The Hilbert-valued `C²` map is built on `disk 1` from finite-order uniform data around the
compact centre set. The pointwise statements on all of `disk 2` only use smoothness of each
`A i` at the actual argument.
-/

noncomputable section
set_option maxHeartbeats 1600000

open MeasureTheory Filter Metric Set Topology
open scoped ContDiff BigOperators ENNReal
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Basic

private lemma disk_one_subset_two : disk 1 ⊆ disk 2 :=
  Metric.ball_subset_ball (by norm_num)

/-- A representative on `disk 1` is a representative on `disk 2` once a weak jet exists there. -/
private lemma rep_upgrade {ι : Type} [Fintype ι] {k : ℕ} {f : Raw ι}
    {v : Hilbert ι k (volume.restrict (disk 1))}
    (h2 : ∃ J, HasCovJet (disk 2) 0 k f J)
    (h1 : Rep (disk 1) 0 (fun _ => 0) f v) :
    Rep (disk 2) 0 (fun _ => 0) f v := by
  obtain ⟨J, hJ⟩ := h2
  obtain ⟨K, hK, hKv⟩ := h1
  refine ⟨J, hJ, ?_⟩
  have hJ1 : HasCovJet (disk 1) 0 k f J :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.hasCovJet_mono
      disk_one_subset_two Metric.isOpen_ball.measurableSet hJ
  have hall : ∀ᵐ x ∂volume.restrict (disk 1), ∀ (j : Fin (k + 1)) (a : Fin j.val → Fin 2),
      K (List.ofFn a) x = J (List.ofFn a) x := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun a => ?_
    have ha : (List.ofFn a).length ≤ k := by
      rw [List.length_ofFn]; exact Nat.le_of_lt_succ j.isLt
    exact wordUnique Metric.isOpen_ball _ (hK _ ha) (hJ1 _ ha)
  filter_upwards [hKv, hall] with x hx hn
  rw [hx]
  exact PiLp.ext fun j => PiLp.ext fun a => PiLp.ext fun i =>
    congrArg (fun u : ι → ℝ => Real.exp (0 * (0 : ℝ)) * u i) (hn j a)

theorem proved : Superposition := by
  intro P E _ _ _ _ _ _ q n m k hk A hA R B hR hB
  obtain ⟨ρ, C, hρ, hC, hdata⟩ :=
    Regular.uniformData (P := P) (E := E) (q := q) (n := n) m k A hA
  refine ⟨min (min R 1) (ρ / (2 * B)), InnerCtx.M_bound n k C B,
    lt_min (lt_min hR one_pos) (div_pos hρ (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), InnerCtx.M_bound_pos n k hC hB, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : P) hρ] with p hp
  intro i X _ _ e t u he ht hu_sq hu_cd hu_bd hpoint
  have hAi := (hdata i).1
  let ctx : InnerCtx P E X q n k :=
    { hk := hk, A := A i, ρ := ρ, C := C, R := R, B := B
      hρ := hρ, hC := hC, hR := hR, hB := hB
      hA_cd := hAi
      hA_aesm := fun m' g hg hgρ v hv =>
        Regular.aesm_iteratedFDeriv (A i) _ hAi.continuousOn m' g hg hgρ v hv
      hA_bd := (hdata i).2
      p := p, hp := mem_ball_zero_iff.1 hp
      e := e, he := he, t := t, ht := ht, u := u
      hu_sq := hu_sq, hu_cd := hu_cd, hu_bd := hu_bd }
  let V : Set (Args P E q n) := Regular.regSet (k + 3) (A i)
  have hVo : IsOpen V := Regular.isOpen_regSet _ _
  have hAV : ContDiffOn ℝ ((k + 3 : ℕ) : WithTop ℕ∞) (A i) V := Regular.contDiffOn_regSet _ _
  have h1le : (1 : WithTop ℕ∞) ≤ ((k + 3 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ k + 3)
  let Y := Hilbert (Fin 2 × Fin n) (k - 1) (volume.restrict (disk 1))
  let S : Submodule ℝ ((PlaneCoord → Out n) × Y) :=
    { carrier := {y | ContinuousOn y.1 (disk 2) ∧ Rep (disk 2) 0 (fun _ => 0) y.1 y.2}
      add_mem' := fun {a b} ha hb =>
        ⟨ha.1.add hb.1, Rep.add Metric.isOpen_ball ha.2 hb.2⟩
      zero_mem' := ⟨continuousOn_const, Rep.zero⟩
      smul_mem' := fun c {a} ha =>
        ⟨show ContinuousOn (fun z => c • a.1 z) (disk 2) from ha.1.const_smul c,
         Rep.smul c ha.2⟩ }
  refine ⟨Y, inferInstance, inferInstance, S, ctx.F, ctx.D, ?_, ?_⟩
  · intro y hy
    refine ⟨‖y.2‖ ^ 2, ⟨hy.1, ?_⟩, le_rfl⟩
    exact (rep_iff Metric.isOpen_ball hy.1 continuous_const
      (Measure.restrict_mono disk_one_subset_two le_rfl) (‖y.2‖ ^ 2)).mpr
      ⟨y.2, hy.2, rfl⟩
  · intro x hx
    have hxr : x ∈ ball (0 : X) ctx.rad := hx
    have hxR : x ∈ ball (0 : X) R :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    have hgV : ∀ z ∈ disk 2, ctx.gArg x z ∈ V := fun z hz =>
      Regular.mem_regSet _ (hpoint x hxR z hz)
    have hContF : ContinuousOn (fun z => A i (arg p e t u x z)) (disk 2) :=
      hAV.continuousOn.comp (ctx.gArg_contDiffOn x).continuousOn (fun z hz => hgV z hz)
    have hJetF : ∃ J, HasCovJet (disk 2) 0 (k - 1) (fun z => A i (arg p e t u x z)) J :=
      ⟨_, hasCovJet_jetSumF (ctx.disk_isOpen 2) hVo ctx.hk hAV (ctx.gArg_contDiffOn x) hgV
        (fun d z hz => ctx.fderiv_gArg x d hz) (ctx.jetArgReg2_dgArg x)⟩
    refine ⟨ctx.hasFDerivAt_F hxr, ⟨ctx.H x, ctx.hasFDerivAt_D hxr, ctx.norm_H_le x⟩,
      ⟨hContF, rep_upgrade hJetF (ctx.rep_F hxr)⟩, ?_⟩
    intro h
    have hContD : ContinuousOn (dirDeriv (A i) p e t u x h) (disk 2) :=
      ((hAV.continuousOn_fderiv_of_isOpen hVo h1le).comp
        (ctx.gArg_contDiffOn x).continuousOn (fun z hz => hgV z hz)).clm_apply
        (ctx.h0Arg_contDiffOn x h).continuousOn
    have hJetD : ∃ J, HasCovJet (disk 2) 0 (k - 1) (dirDeriv (A i) p e t u x h) J :=
      ⟨_, hasCovJet_jetSumD (ctx.disk_isOpen 2) hVo ctx.hk hAV (ctx.gArg_contDiffOn x) hgV
        (fun d z hz => ctx.fderiv_gArg x d hz) (ctx.jetArgReg2_dgArg x)
        (ctx.h0Arg_contDiffOn x h) (fun d z hz => ctx.fderiv_h0Arg x h d hz)
        (ctx.jetArgReg2_dhArg h)⟩
    refine ⟨dirDeriv (A i) p e t u x h, ⟨hContD, rep_upgrade hJetD (ctx.rep_D hxr h)⟩, ?_⟩
    intro z hz
    have hcd : ∀ y : X, ContDiffOn ℝ 2 (u y) (disk 2) := fun y => hu_cd y 2 (by omega)
    have hdu : ∀ y : X, DifferentiableAt ℝ (u y) z := fun y =>
      (((hcd y).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt le_rfl
    have h3 : HasDerivAt (fun s : ℝ => e (x + s • h)) (e h) 0 := e.hasFDerivAt.hasLineDerivAt h
    have h4 : HasDerivAt (fun s : ℝ => fun j => t j (x + s • h))
        (fun j => fderiv ℝ (t j) x h) 0 := by
      refine hasDerivAt_pi.2 fun j => ?_
      exact ((((ht j).1.contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).hasFDerivAt).hasLineDerivAt h
    have hlin : ∀ s : ℝ, u (x + s • h) = u x + s • u h := fun s => by
      rw [_root_.map_add, _root_.map_smul]
    have h5 : HasDerivAt (fun s : ℝ => u (x + s • h) z) (u h z) 0 := by
      have heq : (fun s : ℝ => u (x + s • h) z) = fun s => u x z + s • u h z := by
        funext s; rw [hlin s]; rfl
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u h z)).const_add (u x z)
    have h6 : HasDerivAt (fun s : ℝ => fderiv ℝ (u (x + s • h)) z) (fderiv ℝ (u h) z) 0 := by
      have heq : (fun s : ℝ => fderiv ℝ (u (x + s • h)) z) =
          fun s => fderiv ℝ (u x) z + s • fderiv ℝ (u h) z := by
        funext s
        have hs : DifferentiableAt ℝ (fun y => s • u h y) z := (hdu h).const_smul s
        rw [hlin s]
        change fderiv ℝ (fun y => u x y + s • u h y) z = _
        rw [fderiv_add (hdu x) hs, fderiv_const_smul (hdu h) s]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ (u h) z)).const_add
        (fderiv ℝ (u x) z)
    have hγ : HasDerivAt (fun s : ℝ => arg p e t u (x + s • h) z) (darg e t u x h z) 0 :=
      (hasDerivAt_const (0 : ℝ) p).prod
        ((hasDerivAt_const (0 : ℝ) z).prod (h3.prod (h4.prod (h5.prod h6))))
    have hAd : HasFDerivAt (A i) (fderiv ℝ (A i) (arg p e t u x z))
        (arg p e t u (x + (0 : ℝ) • h) z) := by
      rw [zero_smul, add_zero]
      exact ((hAV.contDiffAt (hVo.mem_nhds (hgV z hz))).differentiableAt h1le).hasFDerivAt
    exact hAd.comp_hasDerivAt (0 : ℝ) hγ

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Basic
