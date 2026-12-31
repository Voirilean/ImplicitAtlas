import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Perturb

/-!
# Pardon B.8.2 · First-order coordinate formula for moving marks and the core residual

Assembles the smooth coordinate formula `A i` on `Args g.D.P g.D.S.E I.r (finrank ℝ I.V)`
from the `∂̄` differential terms (`dExpTX`, `jCoord`, `I.J.ac.endo`) and the perturbation term
(`perturbCoord`), proves `CentreSmooth (A i)`, and verifies `ContDiffAt` and exact agreement with
`g.coreForm p (w.form p ((w.f p).F x)) i z` at every actual solution point.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

set_option maxHeartbeats 1400000

variable {I : Context} (g : G I)

/-- Tangent map of `expMap g i` applied to `(a, L a)` at `(z, v)`. -/
def dExpTX (i : Fin g.c.m) (z : PlaneCoord) (v : I.R)
    (L : PlaneCoord →L[ℝ] I.R) (a : PlaneCoord) : I.TX :=
  tangentMap 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expMap g i) ⟨(z, v), (a, L a)⟩

lemma dExpTX_contMDiffAt (hg : g.Good) (i : Fin g.c.m)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E → PlaneCoord} {v : E → I.R} {L : E → (PlaneCoord →L[ℝ] I.R)} {a : E → PlaneCoord}
    {x₀ : E}
    (hz : ContDiffAt ℝ ∞ z x₀) (hv : ContDiffAt ℝ ∞ v x₀)
    (hL : ContDiffAt ℝ ∞ L x₀) (ha : ContDiffAt ℝ ∞ a x₀)
    (hz2 : z x₀ ∈ disk 2) (hsrc : frameInvTX g i (z x₀, v x₀) ∈ g.tube.source) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
      (fun x => dExpTX g i (z x) (v x) (L x) (a x)) x₀ := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  set U : Set (PlaneCoord × I.R) :=
    {q | q.1 ∈ disk 2 ∧ frameInvTX g i q ∈ g.tube.source}
  have hU_open : IsOpen U := by
    have hpre_cont : ContinuousOn (frameInvTX g i) (disk 2 ×ˢ univ) :=
      (hg.2.2.2.2.1.2.1 i).continuousOn
    have hpre_open : IsOpen (disk 2 ×ˢ (univ : Set I.R)) := Metric.isOpen_ball.prod isOpen_univ
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq1, hq2⟩
    have hcont : ContinuousAt (frameInvTX g i) q :=
      hpre_cont.continuousAt (hpre_open.mem_nhds ⟨hq1, trivial⟩)
    exact Filter.inter_mem (Metric.isOpen_ball.preimage continuous_fst |>.mem_nhds hq1)
      (hcont.eventually (htube.1.mem_nhds hq2))
  have hexp_on : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ (expMap g i) U := by
    intro q hq
    exact (expMap_contMDiffAt g hg i hq.1 hq.2).contMDiffWithinAt
  have htm_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R).tangent 𝓘(ℝ, I.V).tangent ∞
      (tangentMap 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expMap g i))
      ⟨(z x₀, v x₀), (a x₀, L x₀ (a x₀))⟩ :=
    contMDiffAt_tangentMap_of_contMDiffOn hU_open hexp_on ⟨hz2, hsrc⟩
  have hsec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, PlaneCoord × I.R).tangent ∞
      (fun x => (⟨(z x, v x), (a x, L x (a x))⟩ :
        TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) x₀ :=
    contMDiffAt_tangentBundle_self (hz.prod hv) (ha.prod (hL.clm_apply ha))
  exact htm_at.comp x₀ hsec

/-- First `∂̄` term: `g.frame i z (g.tube.pt (expMap ...) (basePt ...) (dExpTX ... (planeDir l.1)).2) l.2`. -/
def dbarTerm1 (i : Fin g.c.m) (l : Fin 2 × Fin (Module.finrank ℝ I.V))
    (q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V)) : ℝ :=
  g.frame i q.2.1
    (g.tube.pt (expMap g i (q.2.1, q.2.2.2.2.1)) (basePt g i q.2.1)
      (dExpTX g i q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 (planeDir l.1)).2) l.2

/-- Second `∂̄` term: `g.frame i z (g.tube.pt ... (I.J.ac.endo ... (dExpTX ... (jCoord ...)).2)) l.2`. -/
def dbarTerm2 (i : Fin g.c.m) (l : Fin 2 × Fin (Module.finrank ℝ I.V))
    (q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V)) : ℝ :=
  g.frame i q.2.1
    (g.tube.pt (expMap g i (q.2.1, q.2.2.2.2.1)) (basePt g i q.2.1)
      (I.J.ac.endo (expMap g i (q.2.1, q.2.2.2.2.1))
        (dExpTX g i q.2.1 q.2.2.2.2.1 q.2.2.2.2.2
          (jCoord g i (q.1, q.2.1) (planeDir l.1))).2)) l.2

/-- Complete first-order coordinate formula `A i` on core disk `i`. -/
def coreFormula (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m)
    (q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V)) :
    Out (Module.finrank ℝ I.V) :=
  fun l =>
    (1 / 2 : ℝ) * (dbarTerm1 g i l q + dbarTerm2 g i l q) +
      perturbCoord g idx i (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1) l

lemma coreFormula_contDiffAt (hg : g.Good) (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2)
    (e : g.D.S.E) {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2)
    {v : I.R} (hsrc : frameInvTX g i (z, v) ∈ g.tube.source)
    (L : PlaneCoord →L[ℝ] I.R) :
    ContDiffAt ℝ ∞ (coreFormula g idx i) (p, z, e, t, v, L) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  set q₀ : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) := (p, z, e, t, v, L)
  have htarget : (expMap g i (z, v), basePt g i z) ∈ g.tube.target :=
    (htube.2.2.2.2.2.2.2 _ _ (htube.2.2.2.2.2.2.1 _ hsrc).1).1
  -- Coordinate projections on `Args`:
  have hp_cd : ContDiffAt ℝ ∞
      (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => q.1) q₀ := contDiffAt_fst
  have hz_cd : ContDiffAt ℝ ∞
      (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => q.2.1) q₀ :=
    contDiffAt_fst.comp q₀ contDiffAt_snd
  have he_cd : ContDiffAt ℝ ∞
      (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => q.2.2.1) q₀ :=
    contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)
  have ht_cd : ContDiffAt ℝ ∞
      (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => q.2.2.2.1) q₀ :=
    contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd))
  have hv_cd : ContDiffAt ℝ ∞
      (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => q.2.2.2.2.1) q₀ :=
    contDiffAt_fst.comp q₀
      (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)))
  have hL_cd : ContDiffAt ℝ ∞
      (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => q.2.2.2.2.2) q₀ :=
    contDiffAt_snd.comp q₀
      (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)))
  have hbase_at : ContMDiffAt 𝓘(ℝ, Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V))
      𝓘(ℝ, I.V) ∞ (fun q => basePt g i q.2.1) q₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) (g := basePt g i)
      (f := fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => q.2.1)
      q₀ (basePt_contMDiffAt g hg i hz) hz_cd.contMDiffAt
  rw [contDiffAt_pi]
  intro l
  -- Term 1:
  have ht1 : ContDiffAt ℝ ∞ (dbarTerm1 g i l) q₀ := by
    have hd1 := dExpTX_contMDiffAt g hg i hz_cd hv_cd hL_cd
      (contDiffAt_const (c := planeDir l.1)) hz hsrc
    have hpt1 := tube_pt_contMDiffAt g hg hd1 hbase_at htarget
    have hfr1 := frame_apply_contDiffAt g hg i hz_cd hz hpt1
    exact (ContinuousLinearMap.proj (R := ℝ) l.2).contDiff.contDiffAt.comp q₀ hfr1
  -- Term 2:
  have ht2 : ContDiffAt ℝ ∞ (dbarTerm2 g i l) q₀ := by
    have hj_cd : ContDiffAt ℝ ∞
        (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) =>
          jCoord g i (q.1, q.2.1) (planeDir l.1)) q₀ :=
      ContDiffAt.comp (g := fun r : g.D.P × PlaneCoord => jCoord g i r (planeDir l.1))
        (f := fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) => (q.1, q.2.1))
        q₀ (jCoord_contDiffAt g hg i (planeDir l.1) hp hz) (hp_cd.prod hz_cd)
    have hd2 := dExpTX_contMDiffAt g hg i hz_cd hv_cd hL_cd hj_cd hz hsrc
    have hendo := endo_contMDiffAt g hg hd2
    have hpt2 := tube_pt_contMDiffAt g hg hendo hbase_at htarget
    have hfr2 := frame_apply_contDiffAt g hg i hz_cd hz hpt2
    exact (ContinuousLinearMap.proj (R := ℝ) l.2).contDiff.contDiffAt.comp q₀ hfr2
  -- Term 3 (perturbation):
  have ht3 : ContDiffAt ℝ ∞
      (fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) =>
        perturbCoord g idx i (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1) l) q₀ :=
    ContDiffAt.comp (g := fun r => perturbCoord g idx i r l)
      (f := fun q : Args g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) =>
        (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1))
      q₀ (perturbCoord_contDiffAt g hg idx i hp hz e ht hsrc l)
      (hp_cd.prod (hz_cd.prod (he_cd.prod (ht_cd.prod hv_cd))))
  exact (contDiffAt_const.mul (ht1.add ht2)).add ht3

lemma coreFormula_centreSmooth (hg : g.Good) (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m) :
    CentreSmooth (coreFormula g idx i) := by
  intro z hz t ht
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz2 : z ∈ disk 2 := by
    rw [disk, Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    linarith
  have ht2 : ∀ j, t j ∈ disk 2 := by
    intro j
    rw [disk, Metric.mem_ball, dist_zero_right]
    have htj := ht j
    rw [Metric.mem_closedBall, dist_zero_right] at htj
    linarith
  have hsrc : frameInvTX g i (z, 0) ∈ g.tube.source := by
    simpa [frameInvTX] using (hg.2.2.2.1.2.2.2.2.2.1 (basePt g i z)).1
  exact coreFormula_contDiffAt g hg idx i h0Ω hz2 0 ht2 hsrc 0

lemma coreFormula_eq_coreForm (hg : g.Good) (idx : Fin I.r → Fin g.c.m)
    (w : W g) (p : g.D.P) (heq : w.EquationAt p)
    (t : Fin I.r → (w.f p).X → PlaneCoord) (x : (w.f p).X) (hx : x ∈ w.dom p)
    (ht : ∀ j, t j x ∈ disk 1 ∧ w.pts p x j = g.c.pos p (idx j) (t j x))
    (i : Fin g.c.m) (hdiff : DifferentiableOn ℝ (field w p i x) (disk 2))
    (z : PlaneCoord) (hz : z ∈ disk 2) :
    coreFormula g idx i (arg p (w.coeff p) t (field w p i) x z) =
      g.coreForm p (w.form p ((w.f p).F x)) i z := by
  letI := I.J.ac.manifold
  have hp : p ∈ g.D.Ω := hx.1
  have hres := heq.1 x hx
  obtain ⟨hx_reg, _, hform⟩ := hres
  have hreg_i : ((g.D.norm p).ν (g.c.patch p i z)).val ∈ g.D.reg :=
    (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
  have hpre_u : g.u p (g.c.pos p i z) = basePt g i z :=
    (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
  have hmap_eq : (w.tuple p x).map (g.c.pos p i z) = expMap g i (z, field w p i x z) := by
    simp only [W.tuple, expMap, field, LinearMap.coe_mk, AddHom.coe_mk, G.coreField,
      LinearEquiv.symm_apply_apply, hpre_u]
  have ht2 : ∀ j, t j x ∈ disk 2 := by
    intro j
    have h1 := (ht j).1
    rw [disk, Metric.mem_ball, dist_zero_right] at h1 ⊢
    linarith
  have hpts_val : (fun j => (w.pts p x j).val) = (fun j => g.c.fromDisk (idx j) (p, t j x)) := by
    funext j
    exact congrArg Subtype.val (ht j).2
  have ht_smooth : ∀ j, g.c.fromDisk (idx j) (p, t j x) ∈ g.D.reg ∧
      g.D.S.P.F.proj (g.c.fromDisk (idx j) (p, t j x)) = g.D.base p := by
    intro j
    refine ⟨(((hg.2.1.2 p hp).2.2.2.1 (idx j)).2 (t j x) (ht2 j)).1, (g.c.pos p (idx j) (t j x)).2⟩
  funext l
  unfold G.coreForm
  rw [hform (g.c.patch p i z) hreg_i (g.deriv p (g.c.patch p i) z (planeDir l.1))]
  change coreFormula g idx i (arg p (w.coeff p) t (field w p i) x z) l =
    g.frame i z (g.tube.pt ((w.tuple p x).map (g.c.pos p i z)) (g.u p (g.c.pos p i z))
      (gwResidual ((g.D.norm p).surface.j (g.c.patch p i z))
        (⇑(I.J.ac.endo ((w.tuple p x).map (g.c.pos p i z))))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun q => (w.tuple p x).map ((g.D.norm p).ν q))
          (g.c.patch p i z)))
        (fun a => g.D.S.lam.pullback (g.D.S.center.param + w.coeff p x) (g.D.base p)
          (fun j => (w.pts p x j).val) (fun j => ⟨hx_reg j, (w.pts p x j).property⟩)
          (g.c.patch p i z) ((w.tuple p x).map (g.c.pos p i z)) a)
        (g.deriv p (g.c.patch p i) z (planeDir l.1)))) l.2
  simp only [gwResidual, antilinearPart, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hpre_u, hmap_eq]
  -- Match the first `∂̄` term:
  have h1 : dbarTerm1 g i l (arg p (w.coeff p) t (field w p i) x z) =
      g.frame i z (g.tube.pt (expMap g i (z, field w p i x z)) (basePt g i z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun q => (w.tuple p x).map ((g.D.norm p).ν q))
          (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir l.1)))) l.2 := by
    rw [tuple_mfderiv_eq g hg w hp hx i hdiff hz (planeDir l.1)]
    rfl
  -- Match the second `∂̄` term:
  have h2 : dbarTerm2 g i l (arg p (w.coeff p) t (field w p i) x z) =
      g.frame i z (g.tube.pt (expMap g i (z, field w p i x z)) (basePt g i z)
        (I.J.ac.endo (expMap g i (z, field w p i x z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun q => (w.tuple p x).map ((g.D.norm p).ν q))
            (g.c.patch p i z) ((g.D.norm p).surface.j (g.c.patch p i z)
              (g.deriv p (g.c.patch p i) z (planeDir l.1)))))) l.2 := by
    rw [← deriv_patch_jCoord g hg i hp hz (planeDir l.1),
      tuple_mfderiv_eq g hg w hp hx i hdiff hz (jCoord g i (p, z) (planeDir l.1))]
    rfl
  -- Match the perturbation term:
  have h3 : perturbCoord g idx i (p, z, w.coeff p x, fun j => t j x, field w p i x z) l =
      g.frame i z (g.tube.pt (expMap g i (z, field w p i x z)) (basePt g i z)
        (g.D.S.lam.pullback (g.D.S.center.param + w.coeff p x) (g.D.base p)
          (fun j => (w.pts p x j).val) (fun j => ⟨hx_reg j, (w.pts p x j).property⟩)
          (g.c.patch p i z) (expMap g i (z, field w p i x z))
          (g.deriv p (g.c.patch p i) z (planeDir l.1)))) l.2 := by
    rw [perturbCoord_eq g hg idx i hp hz (w.coeff p x) ht2 ht_smooth (field w p i x z) l]
    have hpull_congr :
        ∀ (f₁ f₂ : Fin I.r → g.D.S.P.T)
          (hf₁ : ∀ j, f₁ j ∈ g.D.reg ∧ g.D.S.P.F.proj (f₁ j) = g.D.base p)
          (hf₂ : ∀ j, f₂ j ∈ g.D.reg ∧ g.D.S.P.F.proj (f₂ j) = g.D.base p),
          f₁ = f₂ →
          g.D.S.lam.pullback (g.D.S.center.param + w.coeff p x) (g.D.base p) f₁ hf₁
            (g.c.patch p i z) (expMap g i (z, field w p i x z))
            (g.deriv p (g.c.patch p i) z (planeDir l.1)) =
          g.D.S.lam.pullback (g.D.S.center.param + w.coeff p x) (g.D.base p) f₂ hf₂
            (g.c.patch p i z) (expMap g i (z, field w p i x z))
            (g.deriv p (g.c.patch p i) z (planeDir l.1)) := by
      intro f₁ f₂ hf₁ hf₂ heq_f
      subst heq_f
      rfl
    exact congrArg
      (fun u => g.frame i z (g.tube.pt (expMap g i (z, field w p i x z)) (basePt g i z) u) l.2)
      (hpull_congr _ _ ht_smooth _ hpts_val.symm)
  unfold coreFormula
  rw [h1, h2]
  dsimp only [arg]
  rw [h3]
  generalize (w.tuple p x).map (g.c.pos p i z) = y at hmap_eq ⊢
  subst hmap_eq
  rfl

namespace Basic

/-- Target theorem for `XT3_GW_REG_FAMILY_RESIDUAL_DIFF_CORE_FORMULA` (`CoordinateExpression`). -/
theorem proved : CoordinateExpression := by
  intro I g hg idx
  refine ⟨coreFormula g idx, fun i => coreFormula_centreSmooth g hg idx i, ?_⟩
  intro w p heq t x hx ht i hdiff z hz
  have hp : p ∈ g.D.Ω := hx.1
  have ht2 : ∀ j, t j x ∈ disk 2 := by
    intro j
    have h1 := (ht j).1
    rw [disk, Metric.mem_ball, dist_zero_right] at h1 ⊢
    linarith
  have hpre_u : g.u p (g.c.pos p i z) = basePt g i z :=
    (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
  have hsrc : frameInvTX g i (z, field w p i x z) ∈ g.tube.source := by
    have hmem := hx.2.2.1 (g.c.pos p i z)
    rw [hpre_u] at hmem
    simpa [frameInvTX, field, G.coreField] using hmem
  exact ⟨coreFormula_contDiffAt g hg idx i hp hz (w.coeff p x) ht2 hsrc
      (fderiv ℝ (field w p i x) z),
    coreFormula_eq_coreForm g hg idx w p heq t x hx ht i hdiff z hz⟩

end Basic

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
