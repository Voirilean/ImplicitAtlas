import ImplicitAtlas.Specs.Full.GW.AtlasRegularityHighOrder
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert

/-!
# High-order smoothness of the perturbation residual map (`PertSmooth`)

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6, §9.2.3:
Assembles the global `ChartW` smoothness of each component `pertComp` (from `LocalPert`)
into `ImplicitAtlas.Full.GW.AtlasRegularityHighOrder.PertSmooth` via:
1. `rawPert_isForm`: `rawPert c φ q` is an `ℝ`-linear, `J`-antilinear 1-form (`Form a.val`).
2. `targetEmbed`: bounded-below continuous linear embedding of `M.Y` into the finite product
   of chart Sobolev spaces `ChartW (M.H.core ic) ...`.
3. Finite basis expansion in `M.E`, assembling `G : M.U × M.E → TargetSpace M` with
   `ContDiffOn ℝ (max 1 l : ℕ)`.
4. Pointwise identification on `M.H.core ic` showing `rawPert c φ q ∈ Set.range M.η` and
   `targetEmbed (F_pert q) = G q`, then lifting `ContDiffOn` along `targetEmbed` via
   `contDiffOn_of_closedEmbedding`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Basic

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff Manifold
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder
open ImplicitAtlas.Impl.Full.GW.ChartEquivariance
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalNem
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

set_option maxHeartbeats 1600000

section FormProperty

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}

private lemma mfderiv_holo_j {S₁ S₂ : AN.NormalizingSurface}
    {ψ : S₁.carrier → S₂.carrier}
    (hψ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ)
    (z : S₁.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z (S₁.j z v) =
      S₂.j (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) := by
  have hC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z :=
    hψ.mdifferentiable (by simp) z
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) := hC.hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z ψ)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    have hfR := hf.restrictScalars ℝ
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr hfR
  have hEq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z =
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z).restrictScalars ℝ := hhasR.mfderiv
  rw [hEq]
  let vC : ℂ := v
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) (Complex.I • vC) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) vC
  exact map_smul (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ z) Complex.I vC

private lemma pulledForm_eq_onBranch_of_moving {d : ThickeningDatum g n atlas J}
    {A : MarkedCurve g n} {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ) :
    ∃ (m : d.M) (ψ : A.curve.surface.carrier → (d.family.geom.norm m).surface.carrier),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ ∧
      ∀ (e : d.E) (z : A.curve.surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z),
        d.pulledForm A u φ e z v =
          d.onBranch e m (ψ z) (u (A.curve.ν z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) := by
  have ⟨_, _, m, f, hf, _⟩ := hφ
  let ψ : A.curve.surface.carrier → (d.family.geom.norm m).surface.carrier :=
    fun z => d.family.norm m (f.lift z)
  have hψC : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ :=
    (d.family.norm m).contMDiff.comp f.lift.contMDiff
  have hψR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ :=
    contMDiff_real_of_complex hψC
  have hmap : (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) =
      fun z => ((d.family.geom.norm m).ν (ψ z)).val := by
    funext z
    rw [hf]
    have h1 : f.hom (A.curve.ν z) = (d.family.obj m).val.curve.ν (f.lift z) := f.hom_ν z
    rw [h1]
    exact congrArg Subtype.val (d.family.descent m _)
  refine ⟨m, ψ, hψC, fun e z v => ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r))
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v =
      ((d.family.geom.norm m).dν (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v)).val := by
    have key : ∀ Ψ : A.curve.surface.carrier → d.C,
        Ψ = (fun z => ((d.family.geom.norm m).ν (ψ z)).val) →
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r)) Ψ z v =
          ((d.family.geom.norm m).dν (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v)).val := by
      intro Ψ hΨ
      subst hΨ
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (I'' := 𝓘(ℝ, DM.TotalModel g (n + d.r))) z
        (g := fun q => ((d.family.geom.norm m).ν q).val) (f := ψ)
        (((d.family.geom.norm m).smooth).mdifferentiableAt (by simp))
        (hψR.mdifferentiableAt (by simp))
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r))
        ((fun q => ((d.family.geom.norm m).ν q).val) ∘ ψ) z v = _
      rw [h1]
      rfl
    exact key _ hmap
  have hc : φ (A.curve.ν z) = ((d.family.geom.norm m).ν (ψ z)).val := congrFun hmap z
  have key2 : ∀ (c c' : d.C) (hcc : c = c') (hc1 : c ∈ d.family.regular)
      (hc2 : c' ∈ d.family.regular) (w : d.family.vertical c) (w' : d.family.vertical c'),
      (w.val : TangentSpace 𝓘(ℝ, DM.TotalModel g (n + d.r)) c) =
        (w'.val : TangentSpace 𝓘(ℝ, DM.TotalModel g (n + d.r)) c') →
      d.lam e (d.family.atRegular c hc1) (u (A.curve.ν z)) w =
        d.lam e (d.family.atRegular c' hc2) (u (A.curve.ν z)) w' := by
    intro c c' hcc hc1 hc2 w w' hw
    subst hcc
    rw [Subtype.ext hw]
  by_cases hreg : ((d.family.geom.norm m).ν (ψ z)).val ∈ d.family.regular
  · have hreg' : φ (A.curve.ν z) ∈ d.family.regular := by rw [hc]; exact hreg
    rw [pulledForm_of_regular_of_moving hφ e z v hreg']
    unfold ThickeningDatum.onBranch AN.NodalPerturbation.pullback
    rw [dif_pos hreg]
    exact key2 _ _ hc hreg' hreg _ _ hd
  · have hreg' : φ (A.curve.ν z) ∉ d.family.regular := by rw [hc]; exact hreg
    rw [d.pulledForm_of_not_regular e z v hreg']
    unfold ThickeningDatum.onBranch AN.NodalPerturbation.pullback
    rw [dif_neg hreg]

private lemma pulledForm_linear_of_moving {d : ThickeningDatum g n atlas J}
    {A : MarkedCurve g n} {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ) (e : d.E) (z : A.curve.surface.carrier) :
    ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u (A.curve.ν z)),
      d.pulledForm A u φ e z = ⇑L := by
  by_cases hreg : φ (A.curve.ν z) ∈ d.family.regular
  · let L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u (A.curve.ν z)) :=
      { toFun := fun v => d.pulledForm A u φ e z v
        map_add' := fun v₁ v₂ => by
          dsimp only
          rw [pulledForm_of_regular_of_moving hφ e z (v₁ + v₂) hreg,
              pulledForm_of_regular_of_moving hφ e z v₁ hreg,
              pulledForm_of_regular_of_moving hφ e z v₂ hreg]
          let lam := d.lam e (d.family.atRegular (φ (A.curve.ν z)) hreg) (u (A.curve.ν z))
          rw [← _root_.map_add lam]
          congr 1
          apply Subtype.ext
          exact (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r))
            (fun w => φ (A.curve.ν w)) z).map_add v₁ v₂
        map_smul' := fun r v => by
          dsimp only
          rw [pulledForm_of_regular_of_moving hφ e z (r • v) hreg,
              pulledForm_of_regular_of_moving hφ e z v hreg,
              RingHom.id_apply]
          let lam := d.lam e (d.family.atRegular (φ (A.curve.ν z)) hreg) (u (A.curve.ν z))
          rw [← _root_.map_smul lam]
          congr 1
          apply Subtype.ext
          exact (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r))
            (fun w => φ (A.curve.ν w)) z).map_smul r v }
    exact ⟨L, rfl⟩
  · refine ⟨0, ?_⟩
    funext v
    exact d.pulledForm_of_not_regular e z v hreg

private lemma pulledForm_antilinear_of_moving {d : ThickeningDatum g n atlas J}
    {A : MarkedCurve g n} {u : A.curve.C → X} {φ : A.curve.C → d.C}
    (hφ : movingIdentification d A u φ) (e : d.E) (z : A.curve.surface.carrier)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    d.pulledForm A u φ e z (A.curve.surface.j z v) =
      -J.ac.endo (u (A.curve.ν z)) (d.pulledForm A u φ e z v) := by
  obtain ⟨m, ψ, hψC, hbranch⟩ := pulledForm_eq_onBranch_of_moving hφ
  rw [hbranch e z (A.curve.surface.j z v), hbranch e z v, mfderiv_holo_j hψC z v]
  exact d.onBranch_antilinear e m (ψ z) (u (A.curve.ν z)) _

private lemma rawPert_isForm {β : H₂ X} {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    {k : ℕ} {p : ℝ} {M : Model a k p} (c : Coordinates M)
    {R : Set M.U} {φ : M.U → Lifts a} (hext : ExtendsOn c R φ)
    {q : M.U × M.E} (hq : q.1 ∈ R) :
    Form a (rawPert c φ q) := by
  intro z
  have hmov : ∀ i : ι, movingIdentification (α i) a.domain (vary c q.1) (φ q.1 i) :=
    fun i => (hext.2 i).2 q.1 hq
  have hraw_eq : ∀ v, rawPert c φ q z v =
      c.transport (a.u (a.domain.curve.ν z)) (M.ξ q.1 (a.domain.curve.ν z))
        (∑ i : ι, (α i).pulledForm a.domain (vary c q.1) (φ q.1 i) (M.coeff q.2 i) z v) := by
    intro v
    change c.transport (a.u (a.domain.curve.ν z)) (M.ξ q.1 (a.domain.curve.ν z))
      ((0 + ∑ i : ι, (α i).pulled a.domain (vary c q.1) (φ q.1 i) (M.coeff q.2 i)) z v) = _
    rw [zero_add]
    congr 1
    change (∑ i : ι, (α i).pulled a.domain (vary c q.1) (φ q.1 i) (M.coeff q.2 i)) z v = _
    simp [Finset.sum_apply, ThickeningDatum.pulled]
  constructor
  · choose L hL using fun i => pulledForm_linear_of_moving (hmov i) (M.coeff q.2 i) z
    let Ltot : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
      (c.transport (a.u (a.domain.curve.ν z)) (M.ξ q.1 (a.domain.curve.ν z))).toLinearMap.comp
        (∑ i : ι, L i)
    refine ⟨Ltot, ?_⟩
    funext v
    rw [hraw_eq v]
    change c.transport _ _ (∑ i, (α i).pulledForm _ _ _ _ z v) =
      c.transport _ _ ((∑ i, L i) v)
    congr 1
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (hL i) v
  · intro v
    rw [hraw_eq (a.domain.curve.surface.j z v), hraw_eq v]
    have hsum : ∑ i : ι, (α i).pulledForm a.domain (vary c q.1) (φ q.1 i) (M.coeff q.2 i) z
          (a.domain.curve.surface.j z v) =
        -(J.ac.endo (vary c q.1 (a.domain.curve.ν z))
          (∑ i : ι, (α i).pulledForm a.domain (vary c q.1) (φ q.1 i) (M.coeff q.2 i) z v)) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact pulledForm_antilinear_of_moving (hmov i) (M.coeff q.2 i) z v
    rw [hsum, map_neg]
    congr 1
    exact c.complexLinear (a.u (a.domain.curve.ν z)) (M.ξ q.1 (a.domain.curve.ν z)) _

end FormProperty

section TargetEmbedding

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Finite product of chart Sobolev Banach spaces representing the target space `M.Y`. -/
abbrev TargetSpace (M : Model a k p) : Type :=
  Fin 2 → ∀ ic : Fin M.H.count, Fin M.H.dim →
    ChartW (M.H.core ic) (M.H.isOpen ic) (k - 1) (ENNReal.ofReal p) (Coords.sobolevExponent M)

private lemma cover_target_add (M : Model a k p) (s₁ s₂ : NormalizedSections J a.domain a.u)
    (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim) (y : PlaneCoord) :
    M.H.target (s₁ + s₂) l_dir ic j_dim y =
      M.H.target s₁ l_dir ic j_dim y + M.H.target s₂ l_dir ic j_dim y := by
  unfold Cover.target Cover.components
  simp only [Pi.add_apply, map_add]

private lemma cover_target_smul (M : Model a k p) (r : ℝ) (s : NormalizedSections J a.domain a.u)
    (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim) (y : PlaneCoord) :
    M.H.target (r • s) l_dir ic j_dim y = r * M.H.target s l_dir ic j_dim y := by
  unfold Cover.target Cover.components
  simp only [Pi.smul_apply, _root_.map_smul, smul_eq_mul]

private lemma cover_target_sum {κ : Type*} (s_fin : Finset κ) (M : Model a k p)
    (f : κ → NormalizedSections J a.domain a.u)
    (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim) (y : PlaneCoord) :
    M.H.target (∑ b ∈ s_fin, f b) l_dir ic j_dim y =
      ∑ b ∈ s_fin, M.H.target (f b) l_dir ic j_dim y := by
  unfold Cover.target Cover.components
  simp only [Finset.sum_apply, map_sum]

private def targetEmbed (M : Model a k p) : M.Y →L[ℝ] TargetSpace M :=
  let hp := Coords.sobolevExponent M
  let hsob : ∀ (w : M.Y) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim),
      IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (M.H.target (M.η w) l_dir ic j_dim) := fun w l_dir ic j_dim =>
    (((M.target (M.η w)).1 ⟨w, rfl⟩).2 l_dir ic j_dim).1
  let toFun : M.Y → TargetSpace M := fun w l_dir ic j_dim =>
    ChartW.ofFun (hU := M.H.isOpen ic) (hp := hp)
      (M.H.target (M.η w) l_dir ic j_dim) (hsob w l_dir ic j_dim)
  let L : M.Y →ₗ[ℝ] TargetSpace M :=
    { toFun := toFun
      map_add' := fun w₁ w₂ => by
        funext l_dir ic j_dim
        apply ChartW.ext
        apply AEEqFun.ext
        filter_upwards [ChartW.coeFn_ofFun _ (hsob (w₁ + w₂) l_dir ic j_dim),
          ChartW.coeFn_ofFun _ (hsob w₁ l_dir ic j_dim),
          ChartW.coeFn_ofFun _ (hsob w₂ l_dir ic j_dim),
          AEEqFun.coeFn_add (toFun w₁ l_dir ic j_dim).val (toFun w₂ l_dir ic j_dim).val] with
          y hy12 hy1 hy2 hadd
        change (toFun (w₁ + w₂) l_dir ic j_dim).val y =
          ((toFun w₁ l_dir ic j_dim).val + (toFun w₂ l_dir ic j_dim).val) y
        rw [hy12, hadd, Pi.add_apply, hy1, hy2, map_add, cover_target_add]
      map_smul' := fun r w => by
        funext l_dir ic j_dim
        apply ChartW.ext
        apply AEEqFun.ext
        filter_upwards [ChartW.coeFn_ofFun _ (hsob (r • w) l_dir ic j_dim),
          ChartW.coeFn_ofFun _ (hsob w l_dir ic j_dim),
          AEEqFun.coeFn_smul r (toFun w l_dir ic j_dim).val] with y hyrw hyw hsmul
        change (toFun (r • w) l_dir ic j_dim).val y = (r • (toFun w l_dir ic j_dim).val) y
        rw [hyrw, hsmul, Pi.smul_apply, smul_eq_mul, hyw, _root_.map_smul, cover_target_smul] }
  L.mkContinuous 1 fun w => by
    rw [one_mul]
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro l_dir
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro ic
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro j_dim
    have hnorm_eq : ∀ l' ic' j',
        chartSobolevNorm (M.H.core ic') (k - 1) (ENNReal.ofReal p)
          (M.H.target (M.η w) l' ic' j') = ‖toFun w l' ic' j'‖ := fun l' ic' j' =>
      (ChartW.norm_ofFun (hU := M.H.isOpen ic') (hp := hp)
        (M.H.target (M.η w) l' ic' j') (hsob w l' ic' j')).symm
    have htnorm : ‖w‖ = ∑ l' : Fin 2, ∑ ic' : Fin M.H.count, ∑ j' : Fin M.H.dim,
        ‖toFun w l' ic' j'‖ := by
      rw [M.tnorm w]
      refine Finset.sum_congr rfl fun l' _ => ?_
      unfold Cover.norm
      refine Finset.sum_congr rfl fun ic' _ => Finset.sum_congr rfl fun j' _ => hnorm_eq l' ic' j'
    rw [htnorm]
    calc ‖L w l_dir ic j_dim‖
        = ‖toFun w l_dir ic j_dim‖ := rfl
      _ ≤ ∑ j' : Fin M.H.dim, ‖toFun w l_dir ic j'‖ :=
          Finset.single_le_sum (fun j' _ => norm_nonneg _) (Finset.mem_univ j_dim)
      _ ≤ ∑ ic' : Fin M.H.count, ∑ j' : Fin M.H.dim, ‖toFun w l_dir ic' j'‖ :=
          Finset.single_le_sum (fun ic' _ => Finset.sum_nonneg fun j' _ => norm_nonneg _)
            (Finset.mem_univ ic)
      _ ≤ ∑ l' : Fin 2, ∑ ic' : Fin M.H.count, ∑ j' : Fin M.H.dim, ‖toFun w l' ic' j'‖ :=
          Finset.single_le_sum (fun l' _ => Finset.sum_nonneg fun ic' _ =>
            Finset.sum_nonneg fun j' _ => norm_nonneg _) (Finset.mem_univ l_dir)

private lemma targetEmbed_norm_lower (M : Model a k p) :
    let c_low : ℝ := ((2 * M.H.count * M.H.dim : ℝ) + 1)⁻¹
    0 < c_low ∧ ∀ w : M.Y, c_low * ‖w‖ ≤ ‖targetEmbed M w‖ := by
  intro c_low
  have hpos : (0 : ℝ) < (2 * M.H.count * M.H.dim : ℝ) + 1 := by positivity
  refine ⟨inv_pos.mpr hpos, fun w => ?_⟩
  have hle : ‖w‖ ≤ ((2 * M.H.count * M.H.dim : ℝ) + 1) * ‖targetEmbed M w‖ := by
    have hsob : ∀ (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim),
        IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
          (M.H.target (M.η w) l_dir ic j_dim) := fun l_dir ic j_dim =>
      (((M.target (M.η w)).1 ⟨w, rfl⟩).2 l_dir ic j_dim).1
    have htnorm : ‖w‖ = ∑ l' : Fin 2, ∑ ic' : Fin M.H.count, ∑ j' : Fin M.H.dim,
        ‖targetEmbed M w l' ic' j'‖ := by
      rw [M.tnorm w]
      refine Finset.sum_congr rfl fun l' _ => ?_
      unfold Cover.norm
      refine Finset.sum_congr rfl fun ic' _ => Finset.sum_congr rfl fun j' _ => ?_
      exact (ChartW.norm_ofFun (hU := M.H.isOpen ic') (hp := Coords.sobolevExponent M)
        (M.H.target (M.η w) l' ic' j') (hsob l' ic' j')).symm
    rw [htnorm]
    have hterm : ∀ l' ic' j', ‖targetEmbed M w l' ic' j'‖ ≤ ‖targetEmbed M w‖ := fun l' ic' j' =>
      (norm_le_pi_norm (targetEmbed M w l' ic') j').trans
        ((norm_le_pi_norm (targetEmbed M w l') ic').trans
          (norm_le_pi_norm (targetEmbed M w) l'))
    calc ∑ l' : Fin 2, ∑ ic' : Fin M.H.count, ∑ j' : Fin M.H.dim,
            ‖targetEmbed M w l' ic' j'‖
        ≤ ∑ _l' : Fin 2, ∑ _ic' : Fin M.H.count, ∑ _j' : Fin M.H.dim, ‖targetEmbed M w‖ :=
          Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun ic' _ =>
            Finset.sum_le_sum fun j' _ => hterm l' ic' j'
      _ = (2 * M.H.count * M.H.dim : ℝ) * ‖targetEmbed M w‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ((2 * M.H.count * M.H.dim : ℝ) + 1) * ‖targetEmbed M w‖ := by
          nlinarith [norm_nonneg (targetEmbed M w)]
  rw [show c_low = ((2 * M.H.count * M.H.dim : ℝ) + 1)⁻¹ from rfl, inv_mul_le_iff₀ hpos]
  exact hle

end TargetEmbedding

/-- Proof of `ImplicitAtlas.Full.GW.AtlasRegularityHighOrder.PertSmooth`. -/
theorem proved : ImplicitAtlas.Full.GW.AtlasRegularityHighOrder.PertSmooth := by
  classical
  intro E X _ _ _ _ M_symp atlas J β g n hholo Idx _ data A a k p l _ M c O hO_open hO_zero
    hexp R hR h0R _ φ hext hφ_smooth
  letI := J.ac.manifold
  let hp := Coords.sobolevExponent M
  let hk := pointwise_pred M
  let bE := Module.finBasis ℝ M.E
  let dE := Module.finrank ℝ M.E
  -- Apply `exists_pertComp_chartW` for each basis vector `b`, datum `i`, and chart component
  have hcomp : ∀ (b : Fin dE) (i : A) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim),
      ∃ R_b : Set M.U, IsOpen R_b ∧ (0 : M.U) ∈ R_b ∧ R_b ⊆ R ∧
        ∃ F_b : M.U → ChartW (M.H.core ic) (M.H.isOpen ic) (k - 1) (ENNReal.ofReal p) hp,
          ContDiffOn ℝ (max 1 l : ℕ) F_b R_b ∧
          ∀ t ∈ R_b, ∀ y ∈ M.H.core ic,
            rep hk (F_b t) y = pertComp c φ i (M.coeff (bE b) i) l_dir ic j_dim t y :=
    fun b i l_dir ic j_dim =>
      exists_pertComp_chartW hholo M c O hO_open hO_zero hexp hR h0R hext l hφ_smooth
        i (M.coeff (bE b) i) l_dir ic j_dim
  choose R_idx hR_open h0_idx hRR_idx F_idx hF_cd hF_eq using hcomp
  let R' : Set M.U :=
    R ∩ ⋂ (b : Fin dE) (i : A) (l_dir : Fin 2) (ic : Fin M.H.count) (j_dim : Fin M.H.dim),
      R_idx b i l_dir ic j_dim
  have hR'_open : IsOpen R' :=
    hR.inter (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun l_dir => isOpen_iInter_of_finite fun ic =>
        isOpen_iInter_of_finite fun j_dim => hR_open b i l_dir ic j_dim)
  have h0R' : (0 : M.U) ∈ R' := by
    refine ⟨h0R, ?_⟩
    simp only [mem_iInter]
    intro b i l_dir ic j_dim
    exact h0_idx b i l_dir ic j_dim
  have hR'R : R' ⊆ R := inter_subset_left
  have hR'_sub : ∀ b i l_dir ic j_dim, R' ⊆ R_idx b i l_dir ic j_dim := by
    intro b i l_dir ic j_dim t ht
    have hm := ht.2
    simp only [mem_iInter] at hm
    exact hm b i l_dir ic j_dim
  -- Assemble the smooth target-space map `G : M.U × M.E → TargetSpace M`
  let G : M.U × M.E → TargetSpace M := fun q l_dir ic j_dim =>
    ∑ b : Fin dE, (bE.repr q.2 b) • ∑ i : A, F_idx b i l_dir ic j_dim q.1
  have hG_cd : ContDiffOn ℝ (max 1 l : ℕ) G (R' ×ˢ Set.univ) := by
    rw [contDiffOn_pi]; intro l_dir
    rw [contDiffOn_pi]; intro ic
    rw [contDiffOn_pi]; intro j_dim
    refine ContDiffOn.sum fun b _ => ?_
    have hcoord_cd : ContDiffOn ℝ (max 1 l : ℕ)
        (fun q : M.U × M.E => bE.repr q.2 b) (R' ×ˢ Set.univ) := by
      let f_lin : M.E →L[ℝ] ℝ := (bE.coord b).toContinuousLinearMap
      have hclm : ContDiff ℝ (max 1 l : ℕ) (f_lin.comp (ContinuousLinearMap.snd ℝ M.U M.E)) :=
        (f_lin.comp (ContinuousLinearMap.snd ℝ M.U M.E)).contDiff.of_le le_top
      exact hclm.contDiffOn
    have hsum_cd : ContDiffOn ℝ (max 1 l : ℕ)
        (fun q : M.U × M.E => ∑ i : A, F_idx b i l_dir ic j_dim q.1) (R' ×ˢ Set.univ) :=
      ContDiffOn.sum fun i _ =>
        (hF_cd b i l_dir ic j_dim).comp contDiffOn_fst
          (fun q hq => hR'_sub b i l_dir ic j_dim hq.1)
    exact hcoord_cd.smul hsum_cd
  -- Pointwise linearity of `M.H.target (rawPert c φ q)` in `q.2` and `i`
  have htarget_eq_sum : ∀ (q : M.U × M.E) (l_dir : Fin 2) (ic : Fin M.H.count)
      (j_dim : Fin M.H.dim) (y : PlaneCoord),
      M.H.target (rawPert c φ q) l_dir ic j_dim y =
        ∑ b : Fin dE, (bE.repr q.2 b) *
          ∑ i : A, pertComp c φ i (M.coeff (bE b) i) l_dir ic j_dim q.1 y := by
    intro q l_dir ic j_dim y
    have hq2 : q.2 = ∑ b : Fin dE, (bE.repr q.2 b) • bE b := (bE.sum_repr q.2).symm
    have hsec : rawPert c φ q =
        ∑ b : Fin dE, (bE.repr q.2 b) •
          ∑ i : A, (fun z v =>
            c.transport (a.val.u (a.val.domain.curve.ν z)) (M.ξ q.1 (a.val.domain.curve.ν z))
              ((FinFam data A i).pulledForm a.val.domain (vary c q.1) (φ q.1 i)
                (M.coeff (bE b) i) z v)) := by
      funext z v
      simp only [Finset.sum_apply, Pi.smul_apply]
      unfold rawPert GW.residual
      rw [zero_add]
      have hcoeff : ∀ i : A, M.coeff q.2 i = ∑ b : Fin dE, (bE.repr q.2 b) • M.coeff (bE b) i := by
        intro i
        conv_lhs => rw [hq2]
        rw [map_sum]
        simp only [Finset.sum_apply, _root_.map_smul, Pi.smul_apply]
      have hpull : (∑ i : A, (FinFam data A i).pulled a.val.domain (vary c q.1) (φ q.1 i)
            (M.coeff q.2 i)) z v =
          ∑ b : Fin dE, (bE.repr q.2 b) •
            ∑ i : A, (FinFam data A i).pulledForm a.val.domain (vary c q.1) (φ q.1 i)
              (M.coeff (bE b) i) z v := by
        simp only [Finset.sum_apply]
        calc ∑ i : A, ((FinFam data A i).pulled a.val.domain (vary c q.1) (φ q.1 i)
                (M.coeff q.2 i)) z v
            = ∑ i : A, ∑ b : Fin dE, (bE.repr q.2 b) •
                ((FinFam data A i).pulledForm a.val.domain (vary c q.1) (φ q.1 i)
                  (M.coeff (bE b) i) z v) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hcoeff i, map_sum]
              simp only [Finset.sum_apply, _root_.map_smul, Pi.smul_apply, ThickeningDatum.pulled]
              rfl
          _ = ∑ b : Fin dE, ∑ i : A, (bE.repr q.2 b) •
                ((FinFam data A i).pulledForm a.val.domain (vary c q.1) (φ q.1 i)
                  (M.coeff (bE b) i) z v) := Finset.sum_comm
          _ = ∑ b : Fin dE, (bE.repr q.2 b) •
                ∑ i : A, (FinFam data A i).pulledForm a.val.domain (vary c q.1) (φ q.1 i)
                  (M.coeff (bE b) i) z v := by
              refine Finset.sum_congr rfl fun b _ => (Finset.smul_sum).symm
      rw [hpull, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [_root_.map_smul, map_sum]
    rw [hsec, cover_target_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cover_target_smul, cover_target_sum]
    rfl
  -- Show `(G q l_dir ic j_dim).val =ᵐ M.H.target (rawPert c φ q) l_dir ic j_dim` on `M.H.core ic`
  have hG_ae : ∀ q : M.U × M.E, q.1 ∈ R' →
      ∀ l_dir ic j_dim,
        ((G q l_dir ic j_dim).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (M.H.core ic)]
          M.H.target (rawPert c φ q) l_dir ic j_dim := by
    intro q hq l_dir ic j_dim
    have hsum_ae : ∀ (s : Finset (Fin dE)) (f : Fin dE → ChartW (M.H.core ic) (M.H.isOpen ic)
        (k - 1) (ENNReal.ofReal p) hp),
        ((∑ b ∈ s, f b).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (M.H.core ic)]
          fun y => ∑ b ∈ s, (f b).val y := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, ChartW.val_zero]
        exact AEEqFun.coeFn_zero
      | @insert b s hbs ih =>
        rw [Finset.sum_insert hbs, ChartW.val_add]
        filter_upwards [AEEqFun.coeFn_add (f b).val (∑ x ∈ s, f x).val, ih] with y hy1 hy2
        rw [hy1, Pi.add_apply, hy2, Finset.sum_insert hbs]
    have hsum_aeA : ∀ (s : Finset A) (f : A → ChartW (M.H.core ic) (M.H.isOpen ic)
        (k - 1) (ENNReal.ofReal p) hp),
        ((∑ i ∈ s, f i).val : PlaneCoord → ℝ) =ᵐ[volume.restrict (M.H.core ic)]
          fun y => ∑ i ∈ s, (f i).val y := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, ChartW.val_zero]
        exact AEEqFun.coeFn_zero
      | @insert i s his ih =>
        rw [Finset.sum_insert his, ChartW.val_add]
        filter_upwards [AEEqFun.coeFn_add (f i).val (∑ x ∈ s, f x).val, ih] with y hy1 hy2
        rw [hy1, Pi.add_apply, hy2, Finset.sum_insert his]
    have h1 := hsum_ae Finset.univ (fun b => (bE.repr q.2 b) • ∑ i : A, F_idx b i l_dir ic j_dim q.1)
    have h2 : ∀ b : Fin dE,
        (((bE.repr q.2 b) • ∑ i : A, F_idx b i l_dir ic j_dim q.1).val : PlaneCoord → ℝ)
          =ᵐ[volume.restrict (M.H.core ic)]
          fun y => (bE.repr q.2 b) *
            ∑ i : A, pertComp c φ i (M.coeff (bE b) i) l_dir ic j_dim q.1 y := by
      intro b
      have hsm := AEEqFun.coeFn_smul (bE.repr q.2 b)
        (∑ i : A, F_idx b i l_dir ic j_dim q.1).val
      have hsi := hsum_aeA Finset.univ (fun i => F_idx b i l_dir ic j_dim q.1)
      have hrep_all : ∀ᵐ y ∂(volume.restrict (M.H.core ic)),
          ∀ i : A, (F_idx b i l_dir ic j_dim q.1).val y =
            rep hk (F_idx b i l_dir ic j_dim q.1) y :=
        ae_all_iff.2 fun i => (rep_ae hk (F_idx b i l_dir ic j_dim q.1)).symm
      filter_upwards [hsm, hsi, hrep_all, ae_restrict_mem (M.H.isOpen ic).measurableSet] with
        y hys hysi hyrep hyU
      change ((bE.repr q.2 b) • (∑ i : A, F_idx b i l_dir ic j_dim q.1).val) y = _
      rw [hys, Pi.smul_apply, smul_eq_mul, hysi]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyrep i, hF_eq b i l_dir ic j_dim q.1 (hR'_sub b i l_dir ic j_dim hq) y hyU]
    have h2_all : ∀ᵐ y ∂(volume.restrict (M.H.core ic)),
        ∀ b : Fin dE, (((bE.repr q.2 b) • ∑ i : A, F_idx b i l_dir ic j_dim q.1).val) y =
          (bE.repr q.2 b) *
            ∑ i : A, pertComp c φ i (M.coeff (bE b) i) l_dir ic j_dim q.1 y :=
      ae_all_iff.2 h2
    filter_upwards [h1, h2_all] with y hy1 hy2
    rw [hy1, htarget_eq_sum q l_dir ic j_dim y]
    exact Finset.sum_congr rfl fun b _ => hy2 b
  -- Show `rawPert c φ q ∈ Set.range M.η` for all `q.1 ∈ R'`
  have hmem_range : ∀ q : M.U × M.E, q.1 ∈ R' → rawPert c φ q ∈ Set.range M.η := by
    intro q hq
    rw [M.target (rawPert c φ q)]
    refine ⟨rawPert_isForm c hext (hR'R hq), fun l_dir ic j_dim => ?_⟩
    have hae := hG_ae q hq l_dir ic j_dim
    have hsob : IsChartSobolev (M.H.core ic) (k - 1) (ENNReal.ofReal p)
        (M.H.target (rawPert c φ q) l_dir ic j_dim) := by
      obtain ⟨J_w, hJ_w⟩ := (G q l_dir ic j_dim).mem
      exact ⟨J_w, (hasChartWeakJet_congr hae J_w).mp hJ_w⟩
    have hcont : ContinuousOn (M.H.target (rawPert c φ q) l_dir ic j_dim) (M.H.core ic) := by
      have hrep_cont : ContinuousOn
          (fun y => ∑ b : Fin dE, (bE.repr q.2 b) *
            ∑ i : A, rep hk (F_idx b i l_dir ic j_dim q.1) y) (M.H.core ic) :=
        continuousOn_finset_sum _ fun b _ =>
          continuousOn_const.mul (continuousOn_finset_sum _ fun i _ =>
            rep_continuousOn hk (F_idx b i l_dir ic j_dim q.1))
      refine hrep_cont.congr fun y hy => ?_
      rw [htarget_eq_sum q l_dir ic j_dim y]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (hF_eq b i l_dir ic j_dim q.1 (hR'_sub b i l_dir ic j_dim hq) y hy).symm
    exact ⟨hsob, hcont⟩
  -- Define `F_pert : M.U × M.E → M.Y` and lift `ContDiffOn` via `targetEmbed`
  let F_pert : M.U × M.E → M.Y := fun q =>
    if h : q.1 ∈ R' then Classical.choose (hmem_range q h) else 0
  have hF_eq_raw : ∀ q : M.U × M.E, q.1 ∈ R' → M.η (F_pert q) = rawPert c φ q := by
    intro q hq
    simp only [F_pert, dif_pos hq]
    exact Classical.choose_spec (hmem_range q hq)
  have hcomp_eq : ∀ q ∈ R' ×ˢ (Set.univ : Set M.E), targetEmbed M (F_pert q) = G q := by
    intro q hq
    funext l_dir ic j_dim
    apply ChartW.ext
    apply AEEqFun.ext
    have h1 := ChartW.coeFn_ofFun (hU := M.H.isOpen ic) (hp := hp)
      (M.H.target (M.η (F_pert q)) l_dir ic j_dim)
      ((((M.target (M.η (F_pert q))).1 ⟨F_pert q, rfl⟩).2 l_dir ic j_dim).1)
    have h2 := hG_ae q hq.1 l_dir ic j_dim
    filter_upwards [h1, h2] with y hy1 hy2
    change (ChartW.ofFun (hU := M.H.isOpen ic) (hp := hp)
      (M.H.target (M.η (F_pert q)) l_dir ic j_dim)
      ((((M.target (M.η (F_pert q))).1 ⟨F_pert q, rfl⟩).2 l_dir ic j_dim).1)).val y =
      (G q l_dir ic j_dim).val y
    rw [hy1, hF_eq_raw q hq.1, hy2]
  have hcomp_cd : ContDiffOn ℝ (max 1 l : ℕ) ((targetEmbed M) ∘ F_pert) (R' ×ˢ Set.univ) :=
    hG_cd.congr hcomp_eq
  obtain ⟨hc_low, hlow⟩ := targetEmbed_norm_lower M
  have hF_pert_cd : ContDiffOn ℝ (max 1 l : ℕ) F_pert (R' ×ˢ Set.univ) :=
    contDiffOn_of_closedEmbedding (hR'_open.prod isOpen_univ) (max 1 l) hc_low hlow hcomp_cd
  exact ⟨R', hR'_open, h0R', hR'R, F_pert, hF_pert_cd, hF_eq_raw⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.Basic
