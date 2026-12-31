import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.ComplexJ

/-!
# Smooth coordinate formula for the perturbation term on core disks

Expands `g.D.S.lam` in a finite basis of `g.D.S.E`, proves `ContDiffAt ℝ ∞` of the resulting
coordinate formula whenever `(p, z, t, v)` lies in the open core-tube domain, and identifies it
with `g.frame i z (g.tube.pt ... (g.D.S.lam.pullback ...))`.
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

/-- A finite basis of the obstruction space `g.D.S.E`. -/
def perturbBasis : Basis (Fin (Module.finrank ℝ g.D.S.E)) ℝ g.D.S.E := by
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  exact Module.finBasis ℝ g.D.S.E

/-- Smooth representative of the `k`-th basis perturbation form `g.D.S.lam.value (B k)`. -/
def perturbRep (k : Fin (Module.finrank ℝ g.D.S.E)) :
    (Fin I.r → g.D.S.P.T) × TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T × I.X → I.TX :=
  (g.D.S.lam.smooth (perturbBasis g k)).choose

/-- The `k`-th basis contribution to the perturbation coordinate formula. -/
def perturbTerm (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m)
    (k : Fin (Module.finrank ℝ g.D.S.E)) (l : Fin 2 × Fin (Module.finrank ℝ I.V))
    (q : g.D.P × PlaneCoord × Mark I.r × I.R) : ℝ :=
  g.frame i q.2.1
    (g.tube.pt (expMap g i (q.2.1, q.2.2.2)) (basePt g i q.2.1)
      (perturbRep g k
        (fun j => g.c.fromDisk (idx j) (q.1, q.2.2.1 j),
         fromDiskTX g i (q.1, q.2.1) (planeDir l.1),
         expMap g i (q.2.1, q.2.2.2))).2) l.2

/-- Full perturbation coordinate formula in `(p, z, e, t, v)`. -/
def perturbCoord (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m)
    (q : g.D.P × PlaneCoord × g.D.S.E × Mark I.r × I.R)
    (l : Fin 2 × Fin (Module.finrank ℝ I.V)) : ℝ :=
  ∑ k : Fin (Module.finrank ℝ g.D.S.E),
    ((perturbBasis g).repr (g.D.S.center.param + q.2.2.1) k) *
      perturbTerm g idx i k l (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2)

lemma perturbTerm_contDiffAt (hg : g.Good) (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m)
    (k : Fin (Module.finrank ℝ g.D.S.E)) (l : Fin 2 × Fin (Module.finrank ℝ I.V))
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2)
    {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2)
    {v : I.R} (hsrc : frameInvTX g i (z, v) ∈ g.tube.source) :
    ContDiffAt ℝ ∞ (perturbTerm g idx i k l) (p, z, t, v) := by
  letI := g.D.S.P.geom.total
  letI := I.J.ac.manifold
  have hΩ : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htube := hg.2.2.2.1
  set q₀ : g.D.P × PlaneCoord × Mark I.r × I.R := (p, z, t, v)
  let φ : g.D.P × PlaneCoord × Mark I.r × I.R →
      (Fin I.r → g.D.S.P.T) × TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T × I.X :=
    fun q =>
      (fun j => g.c.fromDisk (idx j) (q.1, q.2.2.1 j),
       fromDiskTX g i (q.1, q.2.1) (planeDir l.1),
       expMap g i (q.2.1, q.2.2.2))
  set S_lam : Set ((Fin I.r → g.D.S.P.T) × TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T × I.X) :=
    {r | g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) r.1 r.2.1.proj ∧
      r.2.1.snd ∈ g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) r.2.1.proj}
  set U : Set (g.D.P × PlaneCoord × Mark I.r × I.R) :=
    {q | q.1 ∈ g.D.Ω ∧ q.2.1 ∈ disk 2 ∧ (∀ j, q.2.2.1 j ∈ disk 2)}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {q : g.D.P × PlaneCoord × Mark I.r × I.R | q.1 ∈ g.D.Ω} :=
      hΩ.preimage continuous_fst
    have h2 : IsOpen {q : g.D.P × PlaneCoord × Mark I.r × I.R | q.2.1 ∈ disk 2} :=
      Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)
    have h3 : IsOpen {q : g.D.P × PlaneCoord × Mark I.r × I.R | ∀ j, q.2.2.1 j ∈ disk 2} := by
      have heq : {q : g.D.P × PlaneCoord × Mark I.r × I.R | ∀ j, q.2.2.1 j ∈ disk 2} =
          ⋂ j : Fin I.r, {q | q.2.2.1 j ∈ disk 2} := by
        ext q; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j =>
        Metric.isOpen_ball.preimage
          ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact h1.inter (h2.inter h3)
  have hq₀U : q₀ ∈ U := ⟨hp, hz, ht⟩
  have hmaps : MapsTo φ U S_lam := by
    rintro ⟨p', z', t', v'⟩ ⟨hp', hz', ht'⟩
    have hreg_i : (g.c.pos p' i z').val ∈ g.D.reg := (((hg.2.1.2 p' hp').2.2.2.1 i).2 z' hz').1
    have hreg_j : ∀ j, (g.c.pos p' (idx j) (t' j)).val ∈ g.D.reg :=
      fun j => (((hg.2.1.2 p' hp').2.2.2.1 (idx j)).2 (t' j) (ht' j)).1
    refine ⟨⟨hreg_i, fun j => ⟨hreg_j j, ?_⟩⟩, ?_⟩
    · have h1 : g.D.S.P.F.proj (g.c.fromDisk (idx j) (p', t' j)) = g.D.base p' :=
        (g.c.pos p' (idx j) (t' j)).2
      have h2 : g.D.S.P.F.proj (g.c.fromDisk i (p', z')) = g.D.base p' := (g.c.pos p' i z').2
      exact h1.trans h2.symm
    · rw [fromDiskTX_snd_eq_dν g hg i hp' hz' (planeDir l.1)]
      exact ((g.D.norm p').dν (g.c.patch p' i z') (g.deriv p' (g.c.patch p' i) z' (planeDir l.1))).2
  -- Smoothness of `φ` at `q₀`:
  have hφ1_comp : ∀ j : Fin I.r,
      ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, TotalM I g) ∞
        (fun q => g.c.fromDisk (idx j) (q.1, q.2.2.1 j)) q₀ := by
    intro j
    have hfd_at : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) ∞
        (g.c.fromDisk (idx j)) (p, t j) :=
      (hg.2.1.1 (idx j)).2.2.1.contMDiffAt ((hΩ.prod Metric.isOpen_ball).mem_nhds ⟨hp, ht j⟩)
    have harg : ContDiffAt ℝ ∞
        (fun q : g.D.P × PlaneCoord × Mark I.r × I.R => (q.1, q.2.2.1 j)) q₀ :=
      contDiffAt_fst.prod
        ((ContinuousLinearMap.proj (R := ℝ) j).contDiff.contDiffAt.comp q₀
          (contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)))
    exact hfd_at.comp q₀ harg.contMDiffAt
  have hφ1 : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R)
      (ModelWithCorners.pi (fun _ : Fin I.r => 𝓘(ℝ, TotalM I g))) ∞
      (fun q => fun j => g.c.fromDisk (idx j) (q.1, q.2.2.1 j)) q₀ := by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_pi.mpr fun j => (hφ1_comp j).continuousAt, ?_⟩
    rw [contDiffWithinAt_pi]
    intro j
    exact (contMDiffAt_iff.mp (hφ1_comp j)).2
  have hφ2 : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, TotalM I g).tangent ∞
      (fun q => fromDiskTX g i (q.1, q.2.1) (planeDir l.1)) q₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, g.D.P × PlaneCoord))
      (g := fun r : g.D.P × PlaneCoord => fromDiskTX g i r (planeDir l.1))
      (f := fun q : g.D.P × PlaneCoord × Mark I.r × I.R => (q.1, q.2.1))
      q₀ (fromDiskTX_contMDiffAt g hg i (planeDir l.1) hp hz)
      (contDiffAt_fst.prod (contDiffAt_fst.comp q₀ contDiffAt_snd)).contMDiffAt
  have hφ3 : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V) ∞
      (fun q => expMap g i (q.2.1, q.2.2.2)) q₀ :=
    (expMap_contMDiffAt g hg i hz hsrc).comp q₀
      ((contDiffAt_fst.comp q₀ contDiffAt_snd).prod
        (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd))).contMDiffAt
  have hφ_at : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R)
      ((ModelWithCorners.pi (fun _ : Fin I.r => 𝓘(ℝ, TotalM I g))).prod
        (𝓘(ℝ, TotalM I g).tangent.prod 𝓘(ℝ, I.V))) ∞ φ q₀ :=
    hφ1.prod_mk (hφ2.prod_mk hφ3)
  have hGk_spec := (g.D.S.lam.smooth (perturbBasis g k)).choose_spec
  have hGk_comp : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q => perturbRep g k (φ q)) q₀ :=
    ((hGk_spec.1 (φ q₀) (hmaps hq₀U)).comp q₀ hφ_at.contMDiffWithinAt hmaps).contMDiffAt
      (hU_open.mem_nhds hq₀U)
  -- On `U`, `(perturbRep g k (φ q)).1 = expMap g i (q.2.1, q.2.2.2)`:
  have hGk_eq : (fun q => (⟨expMap g i (q.2.1, q.2.2.2), (perturbRep g k (φ q)).2⟩ : I.TX))
      =ᶠ[𝓝 q₀] (fun q => perturbRep g k (φ q)) := by
    filter_upwards [hU_open.mem_nhds hq₀U] with q hq
    have hmemS := hmaps hq
    have hval := hGk_spec.2 (φ q).1 (φ q).2.1.1 hmemS.1 (φ q).2.2 ⟨(φ q).2.1.2, hmemS.2⟩
    have hproj : (perturbRep g k (φ q)).1 = expMap g i (q.2.1, q.2.2.2) :=
      congrArg Bundle.TotalSpace.proj hval
    exact Bundle.TotalSpace.ext hproj.symm (by simp)
  have hGk_tx : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q => (⟨expMap g i (q.2.1, q.2.2.2), (perturbRep g k (φ q)).2⟩ : I.TX)) q₀ :=
    hGk_comp.congr_of_eventuallyEq hGk_eq
  -- Transport from `expMap g i (q.2.1, q.2.2.2)` to `basePt g i q.2.1`:
  have htarget : (expMap g i (z, v), basePt g i z) ∈ g.tube.target :=
    (htube.2.2.2.2.2.2.2 _ _ (htube.2.2.2.2.2.2.1 _ hsrc).1).1
  have hbase_at : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V) ∞
      (fun q => basePt g i q.2.1) q₀ :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) (g := basePt g i)
      (f := fun q : g.D.P × PlaneCoord × Mark I.r × I.R => q.2.1)
      q₀ (basePt_contMDiffAt g hg i hz) (contDiffAt_fst.comp q₀ contDiffAt_snd).contMDiffAt
  have hpt : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q => (⟨basePt g i q.2.1,
        g.tube.pt (expMap g i (q.2.1, q.2.2.2)) (basePt g i q.2.1)
          (perturbRep g k (φ q)).2⟩ : I.TX)) q₀ :=
    tube_pt_contMDiffAt g hg hGk_tx hbase_at htarget
  have hframe : ContDiffAt ℝ ∞
      (fun q : g.D.P × PlaneCoord × Mark I.r × I.R =>
        g.frame i q.2.1
          (g.tube.pt (expMap g i (q.2.1, q.2.2.2)) (basePt g i q.2.1)
            (perturbRep g k (φ q)).2)) q₀ :=
    frame_apply_contDiffAt g hg i (contDiffAt_fst.comp q₀ contDiffAt_snd) hz hpt
  exact (ContinuousLinearMap.proj (R := ℝ) l.2).contDiff.contDiffAt.comp q₀ hframe

lemma perturbCoord_contDiffAt (hg : g.Good) (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2)
    (e : g.D.S.E) {t : Mark I.r} (ht : ∀ j, t j ∈ disk 2)
    {v : I.R} (hsrc : frameInvTX g i (z, v) ∈ g.tube.source)
    (l : Fin 2 × Fin (Module.finrank ℝ I.V)) :
    ContDiffAt ℝ ∞ (fun q => perturbCoord g idx i q l) (p, z, e, t, v) := by
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  set q₀ : g.D.P × PlaneCoord × g.D.S.E × Mark I.r × I.R := (p, z, e, t, v)
  refine ContDiffAt.sum fun k _ => ?_
  let coord_k : g.D.S.E →L[ℝ] ℝ := ((perturbBasis g).coord k).toContinuousLinearMap
  have hcoeff : ContDiffAt ℝ ∞
      (fun q : g.D.P × PlaneCoord × g.D.S.E × Mark I.r × I.R =>
        (perturbBasis g).repr (g.D.S.center.param + q.2.2.1) k) q₀ :=
    coord_k.contDiff.contDiffAt.comp q₀
      (contDiffAt_const.add (contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)))
  have hproj : ContDiffAt ℝ ∞
      (fun q : g.D.P × PlaneCoord × g.D.S.E × Mark I.r × I.R =>
        (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2)) q₀ :=
    contDiffAt_fst.prod
      ((contDiffAt_fst.comp q₀ contDiffAt_snd).prod
        ((contDiffAt_fst.comp q₀ (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd))).prod
          (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ (contDiffAt_snd.comp q₀ contDiffAt_snd)))))
  have hterm : ContDiffAt ℝ ∞
      (fun q : g.D.P × PlaneCoord × g.D.S.E × Mark I.r × I.R =>
        perturbTerm g idx i k l (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2)) q₀ :=
    ContDiffAt.comp (g := perturbTerm g idx i k l)
      (f := fun q : g.D.P × PlaneCoord × g.D.S.E × Mark I.r × I.R => (q.1, q.2.1, q.2.2.2.1, q.2.2.2.2))
      q₀ (perturbTerm_contDiffAt g hg idx i k l hp hz ht hsrc) hproj
  exact hcoeff.mul hterm

lemma perturbCoord_eq (hg : g.Good) (idx : Fin I.r → Fin g.c.m) (i : Fin g.c.m)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2)
    (e : g.D.S.E) {t : Mark I.r} (_ht : ∀ j, t j ∈ disk 2)
    (ht_smooth : ∀ j, g.c.fromDisk (idx j) (p, t j) ∈ g.D.reg ∧
      g.D.S.P.F.proj (g.c.fromDisk (idx j) (p, t j)) = g.D.base p)
    (v : I.R) (l : Fin 2 × Fin (Module.finrank ℝ I.V)) :
    perturbCoord g idx i (p, z, e, t, v) l =
      g.frame i z (g.tube.pt (expMap g i (z, v)) (basePt g i z)
        (g.D.S.lam.pullback (g.D.S.center.param + e) (g.D.base p)
          (fun j => g.c.fromDisk (idx j) (p, t j)) ht_smooth
          (g.c.patch p i z) (expMap g i (z, v))
          (g.deriv p (g.c.patch p i) z (planeDir l.1)))) l.2 := by
  have hreg_i : ((g.D.norm p).ν (g.c.patch p i z)).val ∈ g.D.reg :=
    (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
  have hfp : g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
      (fun j => g.c.fromDisk (idx j) (p, t j)) (g.c.fromDisk i (p, z)) :=
    ⟨hreg_i, fun j => ⟨(ht_smooth j).1, (ht_smooth j).2.trans (g.c.pos p i z).2.symm⟩⟩
  set wvec : g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) (g.c.fromDisk i (p, z)) :=
    (g.D.norm p).dν (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir l.1))
  have hpull : g.D.S.lam.pullback (g.D.S.center.param + e) (g.D.base p)
      (fun j => g.c.fromDisk (idx j) (p, t j)) ht_smooth
      (g.c.patch p i z) (expMap g i (z, v)) (g.deriv p (g.c.patch p i) z (planeDir l.1)) =
      g.D.S.lam.value (g.D.S.center.param + e) ⟨(fun j => g.c.fromDisk (idx j) (p, t j),
        g.c.fromDisk i (p, z)), hfp⟩ (expMap g i (z, v)) wvec := by
    unfold NodalPerturbation.pullback
    simp only [dif_pos hreg_i]
    rfl
  rw [hpull]
  have hterm_eq : ∀ k : Fin (Module.finrank ℝ g.D.S.E),
      perturbTerm g idx i k l (p, z, t, v) =
        g.frame i z (g.tube.pt (expMap g i (z, v)) (basePt g i z)
          (g.D.S.lam.value (perturbBasis g k)
            ⟨(fun j => g.c.fromDisk (idx j) (p, t j), g.c.fromDisk i (p, z)), hfp⟩
            (expMap g i (z, v)) wvec)) l.2 := by
    intro k
    have hGk := (g.D.S.lam.smooth (perturbBasis g k)).choose_spec.2
      (fun j => g.c.fromDisk (idx j) (p, t j)) (g.c.fromDisk i (p, z)) hfp
      (expMap g i (z, v)) wvec
    have htx : fromDiskTX g i (p, z) (planeDir l.1) = ⟨g.c.fromDisk i (p, z), wvec.val⟩ :=
      Bundle.TotalSpace.ext rfl (heq_of_eq (fromDiskTX_snd_eq_dν g hg i hp hz (planeDir l.1)))
    dsimp only [perturbTerm, perturbRep]
    rw [htx, hGk]
  unfold perturbCoord
  simp_rw [hterm_eq]
  conv_rhs => rw [← (perturbBasis g).sum_repr (g.D.S.center.param + e)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
