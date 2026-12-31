import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Coord
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Data
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Generic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Buffer2

/-!
# Calculus of the moving residual on the compact disks

On each core disk the residual is a fixed smooth function of the moving points, the multiplier
and the first jet of the framed field. Its value, first variation and remainder are estimated
in `H^(k-1)` by the tame jet bounds.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open Set Topology Filter Bundle MeasureTheory Metric
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
  (chartWeakDeriv_add chartWeakDeriv_of_contDiffOn)

lemma pi_target_smooth {ι : Type*} [Fintype ι] {E F H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {IA : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace E M]
    {f : N → ι → M} {S : Set N}
    (hf : ∀ j, ContMDiffOn IA 𝓘(ℝ,E) ∞ (fun a => f a j) S) :
    ContMDiffOn IA (ModelWithCorners.pi (fun _ : ι => 𝓘(ℝ,E))) ∞ f S := by
  intro a ha
  rw [contMDiffWithinAt_iff]
  refine ⟨tendsto_pi_nhds.2 fun j => (hf j a ha).continuousWithinAt, ?_⟩
  refine contDiffWithinAt_pi.2 fun j => ?_
  exact (contMDiffWithinAt_iff.1 (hf j a ha)).2

lemma dword_zero (w : List (Fin 2)) : dword (fun _ => (0 : ℝ)) w = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    funext z
    show fderiv ℝ (dword (fun _ => (0 : ℝ)) w) z (planeDir d) = 0
    rw [ih]
    simp

lemma fieldJets_zero (n k : ℕ) :
    FieldJets n k (fun _ => 0) (fun _ _ _ => 0) where
  smooth _ := contDiffOn_const
  low r w _ := by
    show (fun _ => (0 : ℝ)) = dword (fun _ => (0 : ℝ)) w
    rw [dword_zero]
  weak r w _ d := by
    have h := chartWeakDeriv_of_contDiffOn (U := disk 2) isOpen_ball
      (f := fun _ => (0 : ℝ)) contDiffOn_const d
    simpa using h

lemma point_data (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n k : ℕ} (hk : 6 ≤ k) {u : PlaneCoord → Fin n → ℝ}
    {A : Fin n → List (Fin 2) → PlaneCoord → ℝ} (hA : FieldJets n k u A) (q : Q)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    valEquiv Q n (point (dataY Q n q A) z).2 = (q, (u z, fderiv ℝ u z)) := by
  show valEquiv Q n (fun c => dataY Q n q A c [] z) = _
  rw [valEquiv_dataY, fieldJets_value hk hA z, fieldJets_fderiv hk hA hz]

section Field

variable {I : Context} {g : G I} (S : FiberSpaces g)

lemma field_point (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (hsp : S.SpacesAt p)
    (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) :
    ∃ (La : S.X p →L[ℝ] I.R) (Ld : S.X p →L[ℝ] (PlaneCoord →L[ℝ] I.R)),
      ∀ x : S.X p, DifferentiableAt ℝ (acoord g p i (S.fld p x)) z ∧
        La x = acoord g p i (S.fld p x) z ∧
        Ld x = fderiv ℝ (acoord g p i (S.fld p x)) z := by
  obtain ⟨r₀, C, hr, hC, h⟩ := disk2_point_bound hg i hz
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have H : ∀ x : S.X p, DifferentiableAt ℝ (acoord g p i (S.fld p x)) z ∧
      ‖acoord g p i (S.fld p x) z‖ ≤ C * ‖x‖ ∧
      ‖fderiv ℝ (acoord g p i (S.fld p x)) z‖ ≤ C * ‖x‖ := by
    intro x
    obtain ⟨hcd, hb⟩ := h p hp (S.fld p x) (S.coeff p x) (‖x‖ ^ 2) (hsp.2.2.1 x)
    have e : acoord g p i (S.fld p x) = g.coreField p (S.fld p x) i := rfl
    have hzm : z ∈ closedBall z (r₀ / 2) := mem_closedBall_self (by linarith)
    rw [Real.sqrt_sq (norm_nonneg x)] at hb
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · exact (hcd.differentiableOn (by
        exact_mod_cast (show 1 ≤ g.D.k - 2 by omega))).differentiableAt (ball_mem_nhds z hr)
    · have := hb z hzm 0 (by omega)
      rwa [norm_iteratedFDeriv_zero] at this
    · have := hb z hzm 1 (by omega)
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have hadd : ∀ x y : S.X p, acoord g p i (S.fld p (x + y)) =
      fun w => acoord g p i (S.fld p x) w + acoord g p i (S.fld p y) w := fun x y => by
    funext w
    show g.frame i w (S.fld p (x + y) (g.c.pos p i w)) =
      g.frame i w (S.fld p x (g.c.pos p i w)) + g.frame i w (S.fld p y (g.c.pos p i w))
    simp only [map_add, Pi.add_apply]
  have hsmul : ∀ (c : ℝ) (x : S.X p), acoord g p i (S.fld p (c • x)) =
      fun w => c • acoord g p i (S.fld p x) w := fun c x => by
    funext w
    show g.frame i w (S.fld p (c • x) (g.c.pos p i w)) =
      c • g.frame i w (S.fld p x (g.c.pos p i w))
    simp only [_root_.map_smul, Pi.smul_apply]
  refine ⟨LinearMap.mkContinuous
      { toFun := fun x => acoord g p i (S.fld p x) z
        map_add' := fun x y => congrFun (hadd x y) z
        map_smul' := fun c x => congrFun (hsmul c x) z } C (fun x => (H x).2.1),
    LinearMap.mkContinuous
      { toFun := fun x => fderiv ℝ (acoord g p i (S.fld p x)) z
        map_add' := fun x y => by
          show fderiv ℝ (acoord g p i (S.fld p (x + y))) z =
            fderiv ℝ (acoord g p i (S.fld p x)) z + fderiv ℝ (acoord g p i (S.fld p y)) z
          rw [hadd]
          exact fderiv_add (H x).1 (H y).1
        map_smul' := fun c x => by
          show fderiv ℝ (acoord g p i (S.fld p (c • x))) z =
            c • fderiv ℝ (acoord g p i (S.fld p x)) z
          rw [hsmul]
          exact fderiv_const_smul (H x).1 c } C
      (fun x => (H x).2.2),
    fun x => ⟨(H x).1, rfl, rfl⟩⟩

lemma field_jets (hg : g.Good) (p : g.D.P) (hsp : S.SpacesAt p) (i : Fin g.c.m) (x : S.X p) :
    ∃ A, FieldJets (Module.finrank ℝ I.V) g.D.k (acoord g p i (S.fld p x)) A ∧
      ∀ r w, w.length ≤ g.D.k → IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume ∧
        ∫ z in disk 1, A r w z ^ 2 ≤ ‖x‖ ^ 2 := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  obtain ⟨_, a, b, hcomp, hcyl, hr⟩ := hsp.2.2.1 x
  have ha : a i ≤ ‖x‖ ^ 2 := by
    have h1 : a i ≤ ∑ i', a i' := Finset.single_le_sum
      (fun i' _ => Spaces.Sobolev.compactSq_nonneg (hcomp i')) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => cylSq_nonneg (hcyl j)
    nlinarith [sq_nonneg ‖S.coeff p x‖]
  obtain ⟨A, hs, hlow, hweak, hint⟩ := compactSq_jets hk (hcomp i)
  exact ⟨A, ⟨hs, hlow, hweak⟩, fun r w hw =>
    ⟨(hint r w hw).1, (hint r w hw).2.trans ha⟩⟩

lemma field_bounds (hg : g.Good) (p : g.D.P) {Cs : ℝ} (hCs : 0 < Cs)
    (hsob : ∀ ξ : S.X p, ∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) i) z‖ ≤ Cs * ‖ξ‖)
    (i : Fin g.c.m) (x : S.X p)
    {A : Fin (Module.finrank ℝ I.V) → List (Fin 2) → PlaneCoord → ℝ}
    (hA : FieldJets (Module.finrank ℝ I.V) g.D.k (acoord g p i (S.fld p x)) A)
    (hA2 : ∀ r w, w.length ≤ g.D.k → IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume ∧
      ∫ z in disk 1, A r w z ^ 2 ≤ ‖x‖ ^ 2)
    (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {C₀ : ℝ}
    (hbd : ∀ (k : ℕ) (u : PlaneCoord → Fin (Module.finrank ℝ I.V) → ℝ)
      (A : Fin (Module.finrank ℝ I.V) → List (Fin 2) → PlaneCoord → ℝ) (q : Q) (s : ℝ),
      6 ≤ k → FieldJets (Module.finrank ℝ I.V) k u A → 0 ≤ s → ‖q‖ ≤ s →
      (∀ r w, w.length + 2 ≤ k → ∀ z ∈ disk 1, |A r w z| ≤ s) →
      (∀ r w, w.length ≤ k → IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume ∧
        ∫ z in disk 1, A r w z ^ 2 ≤ s ^ 2) →
      Bounds (disk 1) (k - 1) (C₀ * s) (dataY Q (Module.finrank ℝ I.V) q A))
    (q : Q) {c : ℝ} (hc : 1 + Cs ≤ c) (hq : ‖q‖ ≤ c * ‖x‖) :
    Bounds (disk 1) (g.D.k - 1) (C₀ * (c * ‖x‖)) (dataY Q (Module.finrank ℝ I.V) q A) := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hx := norm_nonneg x
  have h1 : ‖x‖ ≤ c * ‖x‖ := le_mul_of_one_le_left hx (by linarith)
  have h2 : Cs * ‖x‖ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) hx
  refine hbd g.D.k _ A q (c * ‖x‖) hk hA (hx.trans h1) hq (fun r w hw z hz => ?_)
    (fun r w hw => ⟨(hA2 r w hw).1, (hA2 r w hw).2.trans (pow_le_pow_left₀ hx h1 2)⟩)
  rw [hA.low r w hw]
  refine (abs_dword_le (N := g.D.k - 2) (contDiffOn_pi.2 hA.smooth) r w (by omega)
    (ball_subset_ball (by norm_num) hz)).trans ?_
  exact (hsob x i z hz w.length hw).trans h2

lemma exists_w (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    ∃ w : Fin 2 → PlaneCoord → PlaneCoord, (∀ e, ContDiffOn ℝ ∞ (w e) (disk 2)) ∧
      ∀ e, ∀ z ∈ disk 2,
        (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z (w e z)) =
          Complex.I *
            (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z (planeDir e)) := by
  have h := fun e : Fin 2 => exists_rot (g.D.norm p).surface (φ := g.c.patch p i)
    (U := disk 2) isOpen_ball (patch_smooth g hg p hp i)
    (fun z hz => patch_bij g hg p hp i hz) (planeDir e)
  choose w hw1 hw2 using h
  exact ⟨w, hw1, hw2⟩

lemma chart_rep (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) (t : Picks S p)
    (x : S.X p) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {μ : K → Fin I.r → g.D.S.P.T} {κ : K} (hμκ : ∀ j, μ κ j = (t x j).val)
    (hreg : ∀ j, (t x j).val ∈ g.D.reg)
    (hsource : ∀ q, (⟨g.u p q, S.fld p x q⟩ : I.TX) ∈ g.tube.source)
    {z : PlaneCoord} (hz : z ∈ disk 2)
    (had : DifferentiableAt ℝ (acoord g p i (S.fld p x)) z)
    {v₀ : PlaneCoord} {w : PlaneCoord → PlaneCoord}
    (hw : (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z (w z)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z v₀)) :
    (z, acoord g p i (S.fld p x) z) ∈ expDom g i ∧
    g.frame i z (raw S p t x (g.c.patch p i z) (g.deriv p (g.c.patch p i) z v₀)) =
      coordF g p i μ v₀ w (z, ((κ, S.coeff p x),
        (acoord g p i (S.fld p x) z, fderiv ℝ (acoord g p i (S.fld p x)) z))) :=
  coordF_raw g S hg p hp i t x hμκ hreg hsource hz had hw

end Field

section Chart

variable {I : Context} {g : G I} [FiniteDimensional ℝ g.D.S.E]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- The domain of the residual in jet coordinates. -/
def compDom (i : Fin g.c.m) (N : Set K) :
    Set (PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)) :=
  (fun q => (q.1, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) q.2)) ⁻¹' coordDom g i N

/-- A component of the residual in jet coordinates. -/
def compF (p : g.D.P) (i : Fin g.c.m) (μ : K → Fin I.r → g.D.S.P.T)
    (w : Fin 2 → PlaneCoord → PlaneCoord) (l : Fin 2 × Fin (Module.finrank ℝ I.V))
    (q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)) : ℝ :=
  coordF g p i μ (planeDir l.1) (w l.1)
    (q.1, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) q.2) l.2

lemma compF_smooth (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) {N : Set K}
    (hN : IsOpen N) {μ : K → Fin I.r → g.D.S.P.T}
    (hμ : ContMDiffOn 𝓘(ℝ, K)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ N)
    (hμ' : ∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p)
    {w : Fin 2 → PlaneCoord → PlaneCoord} (hw : ∀ e, ContDiffOn ℝ ∞ (w e) (disk 2)) :
    IsOpen (compDom (g := g) i N) ∧
      ∀ l, ContDiffOn ℝ ∞ (compF p i μ w l) (compDom i N) := by
  have h2 : ContDiff ℝ ∞
      (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
        (q.1, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) q.2)) :=
    contDiff_fst.prod
      ((valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V)).contDiff.comp contDiff_snd)
  refine ⟨(isOpen_coordDom g hg i hN).preimage h2.continuous, fun l => ?_⟩
  have h1 := coordF_smooth g hg p hp i hN hμ hμ' (planeDir l.1) (hw l.1)
  exact contDiffOn_pi.1 (h1.comp h2.contDiffOn fun q hq => hq) l.2

lemma compF_fderiv (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) {N : Set K}
    (hN : IsOpen N) {μ : K → Fin I.r → g.D.S.P.T}
    (hμ : ContMDiffOn 𝓘(ℝ, K)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ N)
    (hμ' : ∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p)
    {w : Fin 2 → PlaneCoord → PlaneCoord} (hw : ∀ e, ContDiffOn ℝ ∞ (w e) (disk 2))
    (l : Fin 2 × Fin (Module.finrank ℝ I.V))
    (q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ))
    (hq : q ∈ compDom (g := g) i N)
    (δ : Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) :
    fderiv ℝ (compF p i μ w l) q (0, δ) =
      fderiv ℝ (coordF g p i μ (planeDir l.1) (w l.1))
        (q.1, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) q.2)
        (0, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) δ) l.2 := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ))
      →L[ℝ] (PlaneCoord × Val (K × g.D.S.E) (Module.finrank ℝ I.V)),
      ∀ q, Λ q = (q.1, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) q.2) :=
    ⟨(ContinuousLinearMap.fst ℝ _ _).prod
      (((valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V)) : _ →L[ℝ] _).comp
        (ContinuousLinearMap.snd ℝ _ _)), fun q => rfl⟩
  have hq' : Λ q ∈ coordDom g i N := by rw [hΛ]; exact hq
  have hd : DifferentiableAt ℝ (coordF g p i μ (planeDir l.1) (w l.1)) (Λ q) :=
    ((coordF_smooth g hg p hp i hN hμ hμ' (planeDir l.1) (hw l.1)).contDiffAt
      ((isOpen_coordDom g hg i hN).mem_nhds hq')).differentiableAt (by exact_mod_cast le_top)
  have h1 : HasFDerivAt (fun q => coordF g p i μ (planeDir l.1) (w l.1) (Λ q))
      ((fderiv ℝ (coordF g p i μ (planeDir l.1) (w l.1)) (Λ q)).comp Λ) q :=
    hd.hasFDerivAt.comp q Λ.hasFDerivAt
  have h2 : HasFDerivAt (compF p i μ w l)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ)
        l.2).comp ((fderiv ℝ (coordF g p i μ (planeDir l.1) (w l.1)) (Λ q)).comp Λ)) q := by
    have h3 := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ) l.2).hasFDerivAt.comp q h1
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    show compF p i μ w l q = coordF g p i μ (planeDir l.1) (w l.1) (Λ q) l.2
    rw [hΛ]
    rfl
  rw [h2.fderiv]
  show fderiv ℝ (coordF g p i μ (planeDir l.1) (w l.1)) (Λ q) (Λ (0, δ)) l.2 = _
  rw [hΛ, hΛ]

variable (S : FiberSpaces g)

/-- The moving points, in the coordinates `u`, are admissible at `x`. -/
def Moving (p : g.D.P) (t : Picks S p) (N : Set K) (μ : K → Fin I.r → g.D.S.P.T)
    (u : S.X p → K) (x : S.X p) : Prop :=
  u x ∈ N ∧ (∀ j, μ (u x) j = (t x j).val) ∧ (∀ j, (t x j).val ∈ g.D.reg) ∧
    ∀ q, (⟨g.u p q, S.fld p x q⟩ : I.TX) ∈ g.tube.source

lemma variation_eq (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (t : Picks S p) {N : Set K}
    (hN : IsOpen N) {μ : K → Fin I.r → g.D.S.P.T}
    (hμ : ContMDiffOn 𝓘(ℝ, K)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ N)
    (hμ' : ∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p)
    (u : S.X p → K) (hu : DifferentiableAt ℝ u 0)
    (hev : ∀ᶠ x in 𝓝 (0 : S.X p), Moving S p t N μ u x) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) (v₀ : PlaneCoord) {w : PlaneCoord → PlaneCoord}
    (hws : ContDiffOn ℝ ∞ w (disk 2))
    (hwm : (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z (w z)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z v₀))
    (La : S.X p →L[ℝ] I.R) (Ld : S.X p →L[ℝ] (PlaneCoord →L[ℝ] I.R))
    (hL : ∀ x : S.X p, DifferentiableAt ℝ (acoord g p i (S.fld p x)) z ∧
      La x = acoord g p i (S.fld p x) z ∧ Ld x = fderiv ℝ (acoord g p i (S.fld p x)) z) :
    DifferentiableAt ℝ
      (fun y => raw S p t y (g.c.patch p i z) (g.deriv p (g.c.patch p i) z v₀)) 0 ∧
    ∀ x : S.X p,
      g.frame i z (variation S p t x (g.c.patch p i z) (g.deriv p (g.c.patch p i) z v₀)) =
        fderiv ℝ (coordF g p i μ v₀ w) (z, ((u 0, 0), (0, 0)))
          (0, ((fderiv ℝ u 0 x, S.coeff p x), (La x, Ld x))) := by
  have h0 := hev.self_of_nhds
  have hev1 : ∀ᶠ y in 𝓝 (0 : S.X p),
      g.frame i z (raw S p t y (g.c.patch p i z) (g.deriv p (g.c.patch p i) z v₀)) =
        coordF g p i μ v₀ w (z, ((u y, S.coeff p y), (La y, Ld y))) := by
    filter_upwards [hev] with y hy
    rw [(chart_rep S hg p hp i t y hy.2.1 hy.2.2.1 hy.2.2.2 hz (hL y).1 hwm).2,
      (hL y).2.1, (hL y).2.2]
  have hdata : HasFDerivAt
      (fun y : S.X p => (z, ((u y, S.coeff p y), (La y, Ld y))))
      ((0 : S.X p →L[ℝ] PlaneCoord).prod
        (((fderiv ℝ u 0).prod (S.coeff p)).prod (La.prod Ld))) 0 :=
    (hasFDerivAt_const z (0 : S.X p)).prod
      ((hu.hasFDerivAt.prod (S.coeff p).hasFDerivAt).prod (La.hasFDerivAt.prod Ld.hasFDerivAt))
  have hd0 : (z, ((u 0, S.coeff p 0), (La 0, Ld 0))) = (z, ((u 0, 0), (0, 0))) := by
    simp only [map_zero]
  have hmem : (z, ((u 0, (0 : g.D.S.E)), ((0 : I.R), (0 : PlaneCoord →L[ℝ] I.R)))) ∈
      coordDom g i N := by
    refine ⟨h0.1, ?_⟩
    have h := (chart_rep S hg p hp i t 0 h0.2.1 h0.2.2.1 h0.2.2.2 hz (hL 0).1 hwm).1
    rw [← (hL 0).2.1, map_zero] at h
    exact h
  have hF : HasFDerivAt (coordF g p i μ v₀ w)
      (fderiv ℝ (coordF g p i μ v₀ w) (z, ((u 0, 0), (0, 0))))
      (z, ((u 0, S.coeff p 0), (La 0, Ld 0))) := by
    rw [hd0]
    exact (((coordF_smooth g hg p hp i hN hμ hμ' v₀ hws).contDiffAt
      ((isOpen_coordDom g hg i hN).mem_nhds hmem)).differentiableAt
      (by exact_mod_cast le_top)).hasFDerivAt
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : I.R →L[ℝ] I.V, ∀ v, Φ v = (g.frame i z).symm v := by
    refine ⟨∑ r : Fin (Module.finrank ℝ I.V),
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ) r).smulRight
        ((g.frame i z).symm fun j => if r = j then 1 else 0), fun v => ?_⟩
    rw [ContinuousLinearMap.sum_apply]
    exact ((g.frame i z).symm.toLinearMap.pi_apply_eq_sum_univ v).symm
  have hraw : HasFDerivAt
      (fun y => raw S p t y (g.c.patch p i z) (g.deriv p (g.c.patch p i) z v₀))
      (Φ.comp ((fderiv ℝ (coordF g p i μ v₀ w) (z, ((u 0, 0), (0, 0)))).comp
        ((0 : S.X p →L[ℝ] PlaneCoord).prod
          (((fderiv ℝ u 0).prod (S.coeff p)).prod (La.prod Ld))))) 0 := by
    refine (Φ.hasFDerivAt.comp (0 : S.X p) (hF.comp (0 : S.X p) hdata)).congr_of_eventuallyEq
      (hev1.mono fun y hy => ?_)
    show _ = Φ (coordF g p i μ v₀ w (z, ((u y, S.coeff p y), (La y, Ld y))))
    rw [hΦ, ← hy, LinearEquiv.symm_apply_apply]
  refine ⟨hraw.differentiableAt, fun x => ?_⟩
  show g.frame i z (fderiv ℝ
    (fun y => raw S p t y (g.c.patch p i z) (g.deriv p (g.c.patch p i) z v₀)) 0 x) = _
  rw [hraw.fderiv]
  show g.frame i z (Φ (fderiv ℝ (coordF g p i μ v₀ w) (z, ((u 0, 0), (0, 0)))
    (0, ((fderiv ℝ u 0 x, S.coeff p x), (La x, Ld x))))) = _
  rw [hΦ, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ g.D.S.E] in
lemma coreForm_sub (p : g.D.P) (f f' : g.Form p) (i : Fin g.c.m) (z : PlaneCoord)
    (l : Fin 2 × Fin (Module.finrank ℝ I.V)) :
    g.coreForm p (f - f') i z l = g.coreForm p f i z l - g.coreForm p f' i z l := by
  show g.frame i z
      (f (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir l.1)) -
        f' (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir l.1))) l.2 = _
  rw [map_sub]
  rfl

lemma chart_moving (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (hsp : S.SpacesAt p)
    {Cs : ℝ} (hCs : 0 < Cs) (hsobc : ∀ ξ : S.X p, ‖S.coeff p ξ‖ ≤ Cs * ‖ξ‖)
    (hsob : ∀ ξ : S.X p, ∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) i) z‖ ≤ Cs * ‖ξ‖)
    (t : Picks S p) {N : Set K} (hN : IsOpen N) {μ : K → Fin I.r → g.D.S.P.T}
    (hμ : ContMDiffOn 𝓘(ℝ, K)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ N)
    (hμ' : ∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p)
    (u : S.X p → K) (hu : DifferentiableAt ℝ u 0)
    (hev : ∀ᶠ x in 𝓝 (0 : S.X p), Moving S p t N μ u x) (i : Fin g.c.m) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : S.X p, ∃ a,
      CompactSq (g.D.k - 1) (g.coreForm p (variation S p t x) i) a ∧ a ≤ C * ‖x‖ ^ 2) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (0 : S.X p), ∃ a,
      CompactSq (g.D.k - 1)
        (g.coreForm p (raw S p t x - raw S p t 0 - variation S p t x) i) a ∧
      a ≤ ε * ‖x‖ ^ 2 := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have h0 := hev.self_of_nhds
  obtain ⟨w, hws, hwm⟩ := exists_w hg p hp i
  have hfp := fun z (hz : z ∈ disk 2) => field_point S hg p hp hsp i hz
  choose La Ld hL using hfp
  choose A hA hA2 using fun x : S.X p => field_jets S hg p hsp i x
  obtain ⟨hO, hF⟩ := compF_smooth hg p hp i hN hμ hμ' hws
  obtain ⟨y0, hy0def⟩ : ∃ y0, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) y0 =
      ((u 0, 0), (0, 0)) := ⟨(valEquiv _ _).symm _, ContinuousLinearEquiv.apply_symm_apply _ _⟩
  have hy0 : ∀ z ∈ disk 2, (z, y0) ∈ compDom (g := g) i N := by
    intro z hz
    show (z, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) y0) ∈ coordDom g i N
    rw [hy0def]
    refine ⟨h0.1, ?_⟩
    have h := (chart_rep S hg p hp i t 0 h0.2.1 h0.2.2.1 h0.2.2.2 hz (hL z hz 0).1
      (hwm 0 z hz)).1
    rw [← (hL z hz 0).2.1, map_zero] at h
    exact h
  set H : Fin 2 × Fin (Module.finrank ℝ I.V) →
      PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) → ℝ :=
    fun l q => fderiv ℝ (compF p i μ w l) (q.1, y0) (0, q.2) with hHdef
  have hdF : ∀ l, ContDiffOn ℝ ∞ (fderiv ℝ (compF p i μ w l)) (compDom (g := g) i N) :=
    fun l => (hF l).fderiv_of_isOpen hO (by exact_mod_cast le_top)
  have hsec : ContDiffOn ℝ ∞
      (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
        (q.1, y0)) (disk 2 ×ˢ univ) := (contDiff_fst.prod contDiff_const).contDiffOn
  have hH : ∀ l, ContDiffOn ℝ ∞ (H l) (disk 2 ×ˢ univ) := fun l =>
    ((hdF l).comp hsec fun q hq => hy0 q.1 hq.1).clm_apply
      (contDiff_const.prod contDiff_snd).contDiffOn
  have hHsmul : ∀ l z (c : ℝ) v, H l (z, c • v) = c * H l (z, v) := by
    intro l z c v
    have e : ((0 : PlaneCoord), c • v) = c • ((0 : PlaneCoord), v) := by
      rw [Prod.smul_mk, smul_zero]
    simp only [hHdef]
    rw [e, _root_.map_smul, smul_eq_mul]
  have hHsub : ∀ l z v v', H l (z, v - v') = H l (z, v) - H l (z, v') := by
    intro l z v v'
    have e : ((0 : PlaneCoord), v - v') = ((0 : PlaneCoord), v) - ((0 : PlaneCoord), v') := by
      rw [Prod.mk_sub_mk, sub_zero]
    simp only [hHdef]
    rw [e, map_sub]
  have hvar : ∀ z ∈ disk 2, ∀ (hz : z ∈ disk 2) (l : Fin 2 × Fin (Module.finrank ℝ I.V))
      (x : S.X p), g.coreForm p (variation S p t x) i z l =
        H l (z, (valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V)).symm
          ((fderiv ℝ u 0 x, S.coeff p x), (La z hz x, Ld z hz x))) := by
    intro z _ hz l x
    have h := (variation_eq S hg p hp t hN hμ hμ' u hu hev i hz (planeDir l.1) (hws l.1)
      (hwm l.1 z hz) (La z hz) (Ld z hz) (hL z hz)).2 x
    show g.frame i z (variation S p t x (g.c.patch p i z)
      (g.deriv p (g.c.patch p i) z (planeDir l.1))) l.2 = _
    rw [h]
    simp only [hHdef]
    rw [compF_fderiv hg p hp i hN hμ hμ' hws l (z, y0) (hy0 z hz), hy0def,
      ContinuousLinearEquiv.apply_symm_apply]
  have hsub1 : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
  have hVanH : ∀ l, Van (disk 2) 1 (H l) := by
    intro l z _
    show fderiv ℝ (compF p i μ w l) (z, y0) 0 = 0
    exact map_zero _
  have hbH : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y) (M : ℝ), Jets (disk 2) (g.D.k - 1) Y → 0 ≤ M →
      M ≤ 1 → M ≤ 1 → Bounds (disk 1) (g.D.k - 1) M Y →
      (∀ z ∈ disk 2, point Y z ∈ (disk 2 ×ˢ univ : Set _)) → ∀ v : List (Fin 2),
        v.length ≤ g.D.k - 1 → IntegrableOn (fun z => jet Y (H l) v z ^ 2) (disk 1) volume ∧
          (∫ z in disk 1, jet Y (H l) v z ^ 2) ≤ C * M ^ (2 * 1) := fun l =>
    jet_bound (O := disk 2 ×ˢ univ) (Z := disk 2) (isOpen_ball.prod isOpen_univ) isOpen_ball
      (fun z hz => ⟨hz, mem_univ _⟩) (hH l) (r := 1) (by omega) (hVanH l) (ρ := 1) zero_le_one
      (fun q hq => ⟨closedBall_subset_ball (by norm_num) hq.1, mem_univ _⟩)
      (closedBall_subset_ball (by norm_num)) isOpen_ball isOpen_ball.measurableSet hsub1
      ball_subset_closedBall (g.D.k - 1) (by omega)
  choose CH hCH0 hCH using hbH
  obtain ⟨C₀, hC₀, hbd⟩ := dataY_bounds (K × g.D.S.E) (Module.finrank ℝ I.V)
  obtain ⟨U1, hU1⟩ : ∃ U1 : S.X p →L[ℝ] K, U1 = fderiv ℝ u 0 := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = 2 + Cs + ‖U1‖ := ⟨_, rfl⟩
  have hcs1 : 1 + Cs ≤ cs := by have := norm_nonneg U1; linarith
  have hcspos : 0 < cs := by linarith
  have hC₀pos : 0 < C₀ := by linarith
  have hCc : 0 < C₀ * cs := mul_pos hC₀pos hcspos
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = (∑ j ∈ Finset.range (g.D.k - 1 + 1), (2 : ℝ) ^ j) *
      Fintype.card (Fin 2 × Fin (Module.finrank ℝ I.V)) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
      (Nat.cast_nonneg _)
  have hSH : 0 ≤ ∑ l, CH l := Finset.sum_nonneg fun l _ => hCH0 l
  have hsingleH : ∀ l, CH l ≤ ∑ l, CH l := fun l =>
    Finset.single_le_sum (fun l _ => hCH0 l) (Finset.mem_univ l)
  refine ⟨?_, ?_⟩
  · obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ℝ, δ₀ = (C₀ * cs)⁻¹ := ⟨_, rfl⟩
    have hδ₀pos : 0 < δ₀ := by rw [hδ₀]; exact inv_pos.2 hCc
    have hδ₀1 : C₀ * (cs * δ₀) = 1 := by
      rw [hδ₀, ← mul_assoc]
      exact mul_inv_cancel₀ hCc.ne'
    refine ⟨Kc * (∑ l, CH l) / δ₀ ^ 2,
      div_nonneg (mul_nonneg hKc0 hSH) (sq_nonneg _), fun x => ?_⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ‖x‖ / δ₀ := ⟨_, rfl⟩
    obtain ⟨x', hx', hxx⟩ : ∃ x' : S.X p, ‖x'‖ ≤ δ₀ ∧ x = τ • x' := by
      refine ⟨(δ₀ / ‖x‖) • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ₀pos.le (norm_nonneg _))]
        rcases eq_or_ne ‖x‖ 0 with h | h
        · rw [h, mul_zero]; exact hδ₀pos.le
        · rw [div_mul_cancel₀ _ h]
      · rcases eq_or_ne x 0 with h | h
        · rw [h, smul_zero, smul_zero]
        · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
          have e : τ * (δ₀ / ‖x‖) = 1 := by
            rw [hτ]; field_simp [hδ₀pos.ne']
          rw [smul_smul, e, one_smul]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = dataY (K × g.D.S.E) (Module.finrank ℝ I.V)
        (U1 x', S.coeff p x') (A x') := ⟨_, rfl⟩
    have hj : Jets (disk 2) (g.D.k - 1) Y := by
      rw [hY]; exact dataY_jets _ _ hk (hA x') _
    have hq : ‖((U1 x', S.coeff p x') : K × g.D.S.E)‖ ≤ cs * ‖x'‖ := by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · refine (U1.le_opNorm x').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        linarith
      · exact (hsobc x').trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hb : Bounds (disk 1) (g.D.k - 1) (C₀ * (cs * ‖x'‖)) Y := by
      rw [hY]
      exact field_bounds S hg p hCs hsob i x' (hA x') (hA2 x') (K × g.D.S.E) hbd _ hcs1 hq
    have hM0 : 0 ≤ C₀ * (cs * ‖x'‖) :=
      mul_nonneg hC₀pos.le (mul_nonneg hcspos.le (norm_nonneg _))
    have hM1 : C₀ * (cs * ‖x'‖) ≤ 1 := hδ₀1 ▸ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx' hcspos.le) hC₀pos.le
    have hy : ∀ z ∈ disk 2, point Y z ∈ (disk 2 ×ˢ univ : Set _) := fun z hz =>
      ⟨hz, mem_univ _⟩
    have hjet := fun l v hv => hCH l Y _ hj hM0 hM1 hM1 hb hy v hv
    have hint : ∀ l (v : List (Fin 2)), v.length ≤ g.D.k - 1 →
        IntegrableOn (fun z => (τ * jet Y (H l) v z) ^ 2) (disk 1) volume := by
      intro l v hv
      simp only [mul_pow]
      exact (hjet l v hv).1.const_mul _
    have h0' : ∀ z ∈ disk 2, ∀ l, g.coreForm p (variation S p t x) i z l =
        τ * jet Y (H l) [] z := by
      intro z hz l
      have e : (valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V)).symm
          ((U1 x, S.coeff p x), (La z hz x, Ld z hz x)) = τ • (point Y z).2 := by
        rw [ContinuousLinearEquiv.symm_apply_eq, _root_.map_smul, hY,
          point_data _ hk (hA x') _ hz, ← (hL z hz x').2.1, ← (hL z hz x').2.2]
        conv_lhs => rw [hxx]
        simp only [_root_.map_smul, Prod.smul_mk]
      rw [hvar z hz hz l x, ← hU1, e, hHsmul, jet_nil]
      rfl
    obtain ⟨a, ha, hab⟩ := compactSq_of_jets (g.D.k - 1)
      (g.coreForm p (variation S p t x) i) (fun l v z => τ * jet Y (H l) v z) h0'
      (fun l => continuousOn_const.mul (jet_nil_continuousOn hj (by omega) hy (hH l)))
      (fun l v hv d => chartWeakDeriv_const_mul isOpen_ball τ
        (jet_weak Y isOpen_ball hj (by omega) (isOpen_ball.prod isOpen_univ) hy (hH l) d v hv))
      hint
    refine ⟨a, ha, ?_⟩
    have hbound : a ≤ Kc * (τ ^ 2 * ∑ l, CH l) := by
      rw [hKc]
      refine hab _ fun l v hv => ?_
      simp only [mul_pow]
      rw [integral_mul_left]
      refine mul_le_mul_of_nonneg_left ((hjet l v hv).2.trans ?_) (sq_nonneg _)
      exact (mul_le_of_le_one_right (hCH0 l) (pow_le_one₀ hM0 hM1)).trans (hsingleH l)
    refine hbound.trans (le_of_eq ?_)
    rw [hτ]
    ring
  · intro ε hε
    set G₂ : Fin 2 × Fin (Module.finrank ℝ I.V) →
        PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) → ℝ :=
      fun l q => compF p i μ w l (q.1, y0 + q.2) - compF p i μ w l (q.1, y0) - H l q
      with hGdef
    obtain ⟨O₂, hO₂def⟩ : ∃ O₂ : Set (PlaneCoord ×
        (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)),
        O₂ = {q | q.1 ∈ disk 2 ∧ (q.1, y0 + q.2) ∈ compDom (g := g) i N} := ⟨_, rfl⟩
    have hshift : ContDiff ℝ ∞
        (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
          (q.1, y0 + q.2)) := contDiff_fst.prod (contDiff_const.add contDiff_snd)
    have hO₂ : IsOpen O₂ := by
      rw [hO₂def]
      exact (isOpen_ball.preimage continuous_fst).inter (hO.preimage hshift.continuous)
    have hsub₂ : ∀ q ∈ O₂, q.1 ∈ disk 2 ∧ (q.1, y0 + q.2) ∈ compDom (g := g) i N := by
      intro q hq
      rw [hO₂def] at hq
      exact hq
    have hG : ∀ l, ContDiffOn ℝ ∞ (G₂ l) O₂ := fun l =>
      (((hF l).comp hshift.contDiffOn fun q hq => (hsub₂ q hq).2).sub
        ((hF l).comp (hsec.mono fun q hq => ⟨(hsub₂ q hq).1, mem_univ _⟩)
          fun q hq => hy0 q.1 (hsub₂ q hq).1)).sub
        ((hH l).mono fun q hq => ⟨(hsub₂ q hq).1, mem_univ _⟩)
    have hVanG : ∀ l, Van (disk 2) 2 (G₂ l) := by
      intro l z hz
      refine ⟨?_, ?_⟩
      · have e : H l (z, 0) = 0 := by
          show fderiv ℝ (compF p i μ w l) (z, y0) 0 = 0
          exact map_zero _
        simp only [hGdef, add_zero, sub_self, e]
      · obtain ⟨L, hLdef⟩ : ∃ L, L = fderiv ℝ (compF p i μ w l) (z, y0) := ⟨_, rfl⟩
        have hFat : HasFDerivAt (compF p i μ w l) L (z, y0) := by
          rw [hLdef]
          exact (((hF l).contDiffAt (hO.mem_nhds (hy0 z hz))).differentiableAt
            (by exact_mod_cast le_top)).hasFDerivAt
        have h1 : HasFDerivAt
            (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
              compF p i μ w l (q.1, y0 + q.2)) L (z, 0) := by
          have hs : HasFDerivAt
              (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
                (q.1, y0 + q.2)) (ContinuousLinearMap.id ℝ _) (z, 0) := by
            have := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((z, 0) : PlaneCoord ×
              (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)))).prod
              ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((z, 0) : PlaneCoord ×
              (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)))).const_add y0)
            rwa [ContinuousLinearMap.fst_prod_snd] at this
          have hFat' : HasFDerivAt (compF p i μ w l) L
              ((z, 0).1, y0 + ((z, 0) : PlaneCoord ×
                (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)).2) := by
            simpa only [add_zero] using hFat
          have := hFat'.comp (z, 0) hs
          rwa [ContinuousLinearMap.comp_id] at this
        have h2 : HasFDerivAt
            (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
              compF p i μ w l (q.1, y0))
            (L.comp ((ContinuousLinearMap.fst ℝ PlaneCoord
              (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)).prod 0)) (z, 0) :=
          HasFDerivAt.comp (g := compF p i μ w l)
            (f := fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
              (q.1, y0)) (z, 0) hFat (hasFDerivAt_fst.prod (hasFDerivAt_const y0 _))
        have hcd : HasFDerivAt (fun a : PlaneCoord => fderiv ℝ (compF p i μ w l) (a, y0))
            (fderiv ℝ (fun a : PlaneCoord => fderiv ℝ (compF p i μ w l) (a, y0)) z) z := by
          have hc : ContDiffOn ℝ ∞ (fun a : PlaneCoord => fderiv ℝ (compF p i μ w l) (a, y0))
              (disk 2) :=
            (hdF l).comp (contDiff_id.prod contDiff_const).contDiffOn fun a ha => hy0 a ha
          exact ((hc.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
            (by exact_mod_cast le_top)).hasFDerivAt
        have h3 : HasFDerivAt (H l)
            (L.comp ((0 : (PlaneCoord × (Fin (valDim (K × g.D.S.E)
              (Module.finrank ℝ I.V)) → ℝ)) →L[ℝ] PlaneCoord).prod
              (ContinuousLinearMap.snd ℝ PlaneCoord
                (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)))) (z, 0) := by
          have hfst : HasFDerivAt
              (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) => q.1)
              (ContinuousLinearMap.fst ℝ PlaneCoord
                (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)) (z, 0) :=
            (ContinuousLinearMap.fst ℝ PlaneCoord
              (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)).hasFDerivAt
          have hc := HasFDerivAt.comp (g := fun a : PlaneCoord =>
              fderiv ℝ (compF p i μ w l) (a, y0))
            (f := fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
              q.1) (z, 0) hcd hfst
          have hv : HasFDerivAt
              (fun q : PlaneCoord × (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) =>
                ((0 : PlaneCoord), q.2))
              ((0 : (PlaneCoord × (Fin (valDim (K × g.D.S.E)
                (Module.finrank ℝ I.V)) → ℝ)) →L[ℝ] PlaneCoord).prod
                (ContinuousLinearMap.snd ℝ PlaneCoord
                  (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ))) (z, 0) :=
            (hasFDerivAt_const (0 : PlaneCoord) _).prod hasFDerivAt_snd
          have h := hc.clm_apply hv
          have e0 : (((0 : PlaneCoord), (((z, 0) : PlaneCoord ×
              (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ))).2)) = 0 := rfl
          rw [e0, map_zero, add_zero] at h
          rw [hLdef]
          exact h
        have h := (h1.sub h2).sub h3
        have ez : L - L.comp ((ContinuousLinearMap.fst ℝ PlaneCoord
              (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)).prod 0) -
            L.comp ((0 : (PlaneCoord × (Fin (valDim (K × g.D.S.E)
              (Module.finrank ℝ I.V)) → ℝ)) →L[ℝ] PlaneCoord).prod
              (ContinuousLinearMap.snd ℝ PlaneCoord
                (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ))) = 0 := by
          refine ContinuousLinearMap.ext fun v => ?_
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.zero_apply]
          rw [sub_sub, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, sub_self]
        rw [ez] at h
        exact h.fderiv
    obtain ⟨ρ, hρ, hρO⟩ : ∃ ρ : ℝ, 0 < ρ ∧
        closedBall (0 : PlaneCoord) 1 ×ˢ closedBall
          (0 : Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ) ρ ⊆ O₂ := by
      have hKc' : IsCompact (closedBall (0 : PlaneCoord) 1 ×ˢ
          ({0} : Set (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ))) :=
        (isCompact_closedBall _ _).prod isCompact_singleton
      have hKsub : closedBall (0 : PlaneCoord) 1 ×ˢ
          ({0} : Set (Fin (valDim (K × g.D.S.E) (Module.finrank ℝ I.V)) → ℝ)) ⊆ O₂ := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        have ha2 : a ∈ disk 2 := closedBall_subset_ball (by norm_num) ha
        have hb' : b = 0 := mem_singleton_iff.1 hb
        subst hb'
        rw [hO₂def]
        refine ⟨ha2, ?_⟩
        show (a, y0 + 0) ∈ compDom (g := g) i N
        rw [add_zero]
        exact hy0 a ha2
      obtain ⟨ρ, hρ, h⟩ := hKc'.exists_cthickening_subset_open hO₂ hKsub
      refine ⟨ρ, hρ, fun q hq => h ?_⟩
      refine mem_cthickening_of_dist_le q (q.1, 0) ρ _ ⟨hq.1, rfl⟩ ?_
      rw [Prod.dist_eq]
      exact max_le (by rw [dist_self]; exact hρ.le) (mem_closedBall.1 hq.2)
    have hbG : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y) (M : ℝ), Jets (disk 2) (g.D.k - 1) Y → 0 ≤ M →
        M ≤ 1 → M ≤ ρ → Bounds (disk 1) (g.D.k - 1) M Y →
        (∀ z ∈ disk 2, point Y z ∈ O₂) → ∀ v : List (Fin 2),
          v.length ≤ g.D.k - 1 → IntegrableOn (fun z => jet Y (G₂ l) v z ^ 2) (disk 1) volume ∧
            (∫ z in disk 1, jet Y (G₂ l) v z ^ 2) ≤ C * M ^ (2 * 2) := fun l =>
      jet_bound (O := O₂) (Z := disk 2) hO₂ isOpen_ball
        (fun z hz => by
          rw [hO₂def]
          refine ⟨hz, ?_⟩
          show (z, y0 + 0) ∈ compDom (g := g) i N
          rw [add_zero]
          exact hy0 z hz)
        (hG l) (r := 2) le_rfl (hVanG l) (ρ := ρ) hρ.le hρO
        (closedBall_subset_ball (by norm_num)) isOpen_ball isOpen_ball.measurableSet hsub1
        ball_subset_closedBall (g.D.k - 1) (by omega)
    choose CG hCG0 hCG using hbG
    have hSG : 0 ≤ ∑ l, CG l := Finset.sum_nonneg fun l _ => hCG0 l
    have hsingleG : ∀ l, CG l ≤ ∑ l, CG l := fun l =>
      Finset.single_le_sum (fun l _ => hCG0 l) (Finset.mem_univ l)
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Kc * (2 * ((∑ l, CG l) * (C₀ * cs) ^ 4)) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Kc * (2 * ((∑ l, CH l) * C₀ ^ 2)) := ⟨_, rfl⟩
    have hα0 : 0 ≤ α := by
      rw [hα]
      exact mul_nonneg hKc0 (mul_nonneg (by norm_num) (mul_nonneg hSG (pow_nonneg hCc.le _)))
    have hβ0 : 0 ≤ β := by
      rw [hβ]
      exact mul_nonneg hKc0 (mul_nonneg (by norm_num) (mul_nonneg hSH (sq_nonneg _)))
    obtain ⟨η, hη0, hη1, hηβ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / (2 * (β + 1)) :=
      ⟨min 1 (ε / (2 * (β + 1))), lt_min one_pos (div_pos hε (by linarith)),
        min_le_left _ _, min_le_right _ _⟩
    obtain ⟨δ, hδ0, hδ1, hδc, hδρ, hδα⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ 1 / (C₀ * cs) ∧
        δ ≤ ρ / (C₀ * cs) ∧ δ ≤ ε / (2 * (α + 1)) :=
      ⟨min 1 (min (1 / (C₀ * cs)) (min (ρ / (C₀ * cs)) (ε / (2 * (α + 1))))),
        lt_min one_pos (lt_min (div_pos one_pos hCc) (lt_min (div_pos hρ hCc)
          (div_pos hε (by linarith)))),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hsmall : ∀ᶠ x in 𝓝 (0 : S.X p), ‖x‖ < δ :=
      (continuous_norm.tendsto (0 : S.X p)).eventually_lt_const (by rw [norm_zero]; exact hδ0)
    have hrem : ∀ c : ℝ, 0 < c → ∀ᶠ x in 𝓝 (0 : S.X p), ‖u x - u 0 - U1 x‖ ≤ c * ‖x‖ := by
      intro c hc
      have h := (hU1 ▸ hu.hasFDerivAt : HasFDerivAt u U1 0).isLittleO.def hc
      simpa only [sub_zero] using h
    filter_upwards [hev, hsmall, hrem η hη0, hrem 1 one_pos] with x hx hxδ hxr hxl
    have hxn := norm_nonneg x
    obtain ⟨R, hR⟩ : ∃ R : K, R = u x - u 0 - U1 x := ⟨_, rfl⟩
    rw [← hR] at hxr
    have hlip : ‖u x - u 0‖ ≤ cs * ‖x‖ := by
      have e : u x - u 0 = (u x - u 0 - U1 x) + U1 x := by abel
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add hxl (U1.le_opNorm x)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hxn
    obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = dataY (K × g.D.S.E) (Module.finrank ℝ I.V)
        (u x - u 0, S.coeff p x) (A x) := ⟨_, rfl⟩
    obtain ⟨Y2, hY2⟩ : ∃ Y2, Y2 = dataY (K × g.D.S.E) (Module.finrank ℝ I.V)
        (R, (0 : g.D.S.E)) (fun _ _ _ => 0) := ⟨_, rfl⟩
    have hj1 : Jets (disk 2) (g.D.k - 1) Y1 := by
      rw [hY1]; exact dataY_jets _ _ hk (hA x) _
    have hj2 : Jets (disk 2) (g.D.k - 1) Y2 := by
      rw [hY2]; exact dataY_jets _ _ hk (fieldJets_zero _ _) _
    have hq1 : ‖((u x - u 0, S.coeff p x) : K × g.D.S.E)‖ ≤ cs * ‖x‖ :=
      norm_prod_le_iff.2 ⟨hlip,
        (hsobc x).trans (mul_le_mul_of_nonneg_right (by linarith) hxn)⟩
    have hb1 : Bounds (disk 1) (g.D.k - 1) (C₀ * (cs * ‖x‖)) Y1 := by
      rw [hY1]
      exact field_bounds S hg p hCs hsob i x (hA x) (hA2 x) (K × g.D.S.E) hbd _ hcs1 hq1
    have hb2 : Bounds (disk 1) (g.D.k - 1) (C₀ * ‖R‖) Y2 := by
      rw [hY2]
      refine hbd g.D.k _ _ _ ‖R‖ hk (fieldJets_zero _ _) (norm_nonneg _)
        (norm_prod_le_iff.2 ⟨le_rfl, by rw [norm_zero]; exact norm_nonneg _⟩)
        (fun _ _ _ _ _ => by rw [abs_zero]; exact norm_nonneg _) (fun _ _ _ => ?_)
      have e : (fun _ : PlaneCoord => (0 : ℝ) ^ 2) = fun _ => 0 := by
        funext; norm_num
      rw [e]
      refine ⟨integrableOn_zero, ?_⟩
      rw [integral_zero]
      exact sq_nonneg _
    have hxR : ‖R‖ ≤ ‖x‖ := hxr.trans (mul_le_of_le_one_left hxn hη1)
    have hsmul1 : C₀ * cs * ‖x‖ ≤ C₀ * cs * δ := mul_le_mul_of_nonneg_left hxδ.le hCc.le
    have hM1 : C₀ * (cs * ‖x‖) ≤ 1 := by
      rw [← mul_assoc]
      refine hsmul1.trans ?_
      have := (le_div_iff₀ hCc).1 hδc
      linarith
    have hM1ρ : C₀ * (cs * ‖x‖) ≤ ρ := by
      rw [← mul_assoc]
      refine hsmul1.trans ?_
      have := (le_div_iff₀ hCc).1 hδρ
      linarith
    have hM10 : 0 ≤ C₀ * (cs * ‖x‖) := mul_nonneg hC₀pos.le (mul_nonneg hcspos.le hxn)
    have hM20 : 0 ≤ C₀ * ‖R‖ := mul_nonneg hC₀pos.le (norm_nonneg _)
    have hM2 : C₀ * ‖R‖ ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (hxR.trans ?_) hC₀pos.le) hM1
      exact le_mul_of_one_le_left hxn (by linarith)
    have hP1 : ∀ z ∈ disk 2, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) (point Y1 z).2 =
        ((u x - u 0, S.coeff p x), (acoord g p i (S.fld p x) z,
          fderiv ℝ (acoord g p i (S.fld p x)) z)) := by
      intro z hz
      rw [hY1]
      exact point_data _ hk (hA x) _ hz
    have hP2 : ∀ z ∈ disk 2, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) (point Y2 z).2 =
        ((R, 0), (0, 0)) := by
      intro z hz
      rw [hY2, point_data _ hk (fieldJets_zero _ _) _ hz]
      simp
    have hfull : ∀ z ∈ disk 2, ∀ hz : z ∈ disk 2,
        valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) (y0 + (point Y1 z).2) =
          ((u x, S.coeff p x), (La z hz x, Ld z hz x)) := by
      intro z _ hz
      rw [map_add, hy0def, hP1 z hz, ← (hL z hz x).2.1, ← (hL z hz x).2.2]
      simp only [Prod.mk_add_mk, zero_add, add_sub_cancel]
    have hrep : ∀ z ∈ disk 2, ∀ hz : z ∈ disk 2, ∀ l : Fin 2 × Fin (Module.finrank ℝ I.V),
        g.coreForm p (raw S p t x) i z l = compF p i μ w l (z, y0 + (point Y1 z).2) ∧
          (point Y1 z) ∈ O₂ := by
      intro z _ hz l
      have h := chart_rep S hg p hp i t x hx.2.1 hx.2.2.1 hx.2.2.2 hz (hL z hz x).1
        (hwm l.1 z hz)
      refine ⟨?_, ?_⟩
      · show g.frame i z (raw S p t x (g.c.patch p i z)
          (g.deriv p (g.c.patch p i) z (planeDir l.1))) l.2 =
          coordF g p i μ (planeDir l.1) (w l.1)
            (z, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) (y0 + (point Y1 z).2)) l.2
        rw [h.2, hfull z hz hz, (hL z hz x).2.1, (hL z hz x).2.2]
      · rw [hO₂def]
        refine ⟨hz, ?_⟩
        show (z, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) (y0 + (point Y1 z).2)) ∈
          coordDom g i N
        rw [hfull z hz hz, (hL z hz x).2.1]
        exact ⟨hx.1, h.1⟩
    have hrep0 : ∀ z ∈ disk 2, ∀ hz : z ∈ disk 2, ∀ l : Fin 2 × Fin (Module.finrank ℝ I.V),
        g.coreForm p (raw S p t 0) i z l = compF p i μ w l (z, y0) := by
      intro z _ hz l
      have h := (chart_rep S hg p hp i t 0 h0.2.1 h0.2.2.1 h0.2.2.2 hz (hL z hz 0).1
        (hwm l.1 z hz)).2
      show g.frame i z (raw S p t 0 (g.c.patch p i z)
        (g.deriv p (g.c.patch p i) z (planeDir l.1))) l.2 =
        coordF g p i μ (planeDir l.1) (w l.1)
          (z, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) y0) l.2
      rw [h, hy0def, ← (hL z hz 0).2.1, ← (hL z hz 0).2.2]
      simp only [map_zero]
    have hy1 : ∀ z ∈ disk 2, point Y1 z ∈ O₂ := by
      intro z hz
      by_cases hn : Nonempty (Fin 2 × Fin (Module.finrank ℝ I.V))
      · obtain ⟨l⟩ := hn
        exact (hrep z hz hz l).2
      · rw [hO₂def]
        refine ⟨hz, ?_⟩
        show (z, valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V) (y0 + (point Y1 z).2)) ∈
          coordDom g i N
        rw [hfull z hz hz, (hL z hz x).2.1]
        exact ⟨hx.1, (chart_rep S hg p hp i t x hx.2.1 hx.2.2.1 hx.2.2.2 hz (hL z hz x).1
          (hwm 0 z hz)).1⟩
    have hy2 : ∀ z ∈ disk 2, point Y2 z ∈ (disk 2 ×ˢ univ : Set _) := fun z hz =>
      ⟨hz, mem_univ _⟩
    have h0' : ∀ z ∈ disk 2, ∀ l, g.coreForm p
        (raw S p t x - raw S p t 0 - variation S p t x) i z l =
        jet Y1 (G₂ l) [] z + jet Y2 (H l) [] z := by
      intro z hz l
      have e : (valEquiv (K × g.D.S.E) (Module.finrank ℝ I.V)).symm
          ((U1 x, S.coeff p x), (La z hz x, Ld z hz x)) =
          (point Y1 z).2 - (point Y2 z).2 := by
        rw [ContinuousLinearEquiv.symm_apply_eq, map_sub, hP1 z hz, hP2 z hz,
          ← (hL z hz x).2.1, ← (hL z hz x).2.2]
        simp only [Prod.mk_sub_mk, sub_zero, hR]
        rw [sub_sub_cancel]
      rw [coreForm_sub, coreForm_sub, (hrep z hz hz l).1, hrep0 z hz hz l, hvar z hz hz l x,
        ← hU1, e, hHsub, jet_nil, jet_nil]
      show _ = (compF p i μ w l (z, y0 + (point Y1 z).2) - compF p i μ w l (z, y0) -
        H l (z, (point Y1 z).2)) + H l (z, (point Y2 z).2)
      ring
    have hjet1 := fun l v hv => hCG l Y1 _ hj1 hM10 hM1 hM1ρ hb1 hy1 v hv
    have hjet2 := fun l v hv => hCH l Y2 _ hj2 hM20 hM2 hM2 hb2 hy2 v hv
    have hsum := fun l (v : List (Fin 2)) (hv : v.length ≤ g.D.k - 1) =>
      sq_add_bound (jet_aesm hj1 (by omega) hO₂ hy1 (hG l) v hv)
        (jet_aesm hj2 (by omega) (isOpen_ball.prod isOpen_univ) hy2 (hH l) v hv)
        (hjet1 l v hv).1 (hjet2 l v hv).1
    obtain ⟨a, ha, hab⟩ := compactSq_of_jets (g.D.k - 1)
      (g.coreForm p (raw S p t x - raw S p t 0 - variation S p t x) i)
      (fun l v z => jet Y1 (G₂ l) v z + jet Y2 (H l) v z) h0'
      (fun l => (jet_nil_continuousOn hj1 (by omega) hy1 (hG l)).add
        (jet_nil_continuousOn hj2 (by omega) hy2 (hH l)))
      (fun l v hv d => chartWeakDeriv_add isOpen_ball (planeDir d)
        (jet_weak Y1 isOpen_ball hj1 (by omega) hO₂ hy1 (hG l) d v hv)
        (jet_weak Y2 isOpen_ball hj2 (by omega) (isOpen_ball.prod isOpen_univ) hy2 (hH l) d v hv))
      (fun l v hv => (hsum l v hv).1)
    refine ⟨a, ha, ?_⟩
    have hbound : a ≤ Kc * (2 * ((∑ l, CG l) * (C₀ * (cs * ‖x‖)) ^ 4) +
        2 * ((∑ l, CH l) * (C₀ * ‖R‖) ^ 2)) := by
      rw [hKc]
      refine hab _ fun l v hv => (hsum l v hv).2.trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left ((hjet1 l v hv).2.trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (hsingleG l) (pow_nonneg hM10 _)
      · refine mul_le_mul_of_nonneg_left ((hjet2 l v hv).2.trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (hsingleH l) (pow_nonneg hM20 _)
    have hsplit : Kc * (2 * ((∑ l, CG l) * (C₀ * (cs * ‖x‖)) ^ 4) +
        2 * ((∑ l, CH l) * (C₀ * ‖R‖) ^ 2)) = α * ‖x‖ ^ 4 + β * ‖R‖ ^ 2 := by
      rw [hα, hβ]
      ring
    refine hbound.trans (hsplit.le.trans ?_)
    have hA1 : α * ‖x‖ ^ 4 ≤ ε / 2 * ‖x‖ ^ 2 := by
      have hx2 : ‖x‖ ^ 2 ≤ ε / (2 * (α + 1)) := by
        refine le_trans ?_ (hxδ.le.trans hδα)
        rw [sq]
        exact mul_le_of_le_one_left hxn (hxδ.le.trans hδ1)
      have h1 : α * ‖x‖ ^ 2 ≤ ε / 2 := by
        refine (mul_le_mul_of_nonneg_left hx2 hα0).trans ?_
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) two_pos]
        nlinarith
      have e : α * ‖x‖ ^ 4 = (α * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hB1 : β * ‖R‖ ^ 2 ≤ ε / 2 * ‖x‖ ^ 2 := by
      have h1 : ‖R‖ ^ 2 ≤ η ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hxr 2
      have h2 : β * η ^ 2 ≤ ε / 2 := by
        have h3 : η ^ 2 ≤ ε / (2 * (β + 1)) := by
          refine le_trans ?_ hηβ
          rw [sq]
          exact mul_le_of_le_one_left hη0.le hη1
        refine (mul_le_mul_of_nonneg_left h3 hβ0).trans ?_
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) two_pos]
        nlinarith
      refine (mul_le_mul_of_nonneg_left h1 hβ0).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    linarith

end Chart

section Main

variable {I : Context} {g : G I} (S : FiberSpaces g)

/-- The moving points of an admissible window, in disk coordinates. -/
lemma exists_moving [FiniteDimensional ℝ g.D.S.E] (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω)
    (t : Picks S p) (R : ℝ) (hR : 0 < R) (hW : Window S p t R) :
    ∃ (N : Set (Fin I.r → PlaneCoord))
      (μ : (Fin I.r → PlaneCoord) → Fin I.r → g.D.S.P.T) (u : S.X p → Fin I.r → PlaneCoord),
      IsOpen N ∧
      ContMDiffOn 𝓘(ℝ, Fin I.r → PlaneCoord)
        (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
        ∞ μ N ∧
      (∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p) ∧
      DifferentiableAt ℝ u 0 ∧ ∀ᶠ x in 𝓝 (0 : S.X p), Moving S p t N μ u x := by
  choose J U hUd hUe using hW.2
  obtain ⟨u, hudef⟩ : ∃ u : S.X p → Fin I.r → PlaneCoord, u = fun x j => U j x := ⟨_, rfl⟩
  have hu : DifferentiableAt ℝ u 0 := by
    rw [hudef]; exact differentiableAt_pi.2 hUd
  obtain ⟨N, hNdef⟩ : ∃ N : Set (Fin I.r → PlaneCoord), N = {κ | ∀ j, κ j ∈ disk 2} :=
    ⟨_, rfl⟩
  have hNmem : ∀ κ ∈ N, ∀ j, κ j ∈ disk 2 := fun κ hκ => by
    rw [hNdef] at hκ; exact hκ
  have hN : IsOpen N := by
    have e : N = univ.pi fun _ : Fin I.r => disk 2 := by
      rw [hNdef]; ext κ; simp [Set.mem_pi]
    rw [e]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_ball
  obtain ⟨μ, hμdef⟩ : ∃ μ : (Fin I.r → PlaneCoord) → Fin I.r → g.D.S.P.T,
      μ = fun κ j => Gpt g p (J j) (κ j) := ⟨_, rfl⟩
  have hμ : ContMDiffOn 𝓘(ℝ, Fin I.r → PlaneCoord)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ N := by
    refine pi_target_smooth fun j => ?_
    rw [hμdef]
    exact (Gpt_smooth g hg p hp (J j)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin I.r => PlaneCoord)
        j).contMDiff.contMDiffOn) fun κ hκ => hNmem κ hκ j
  have hμ' : ∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p := by
    intro κ hκ j
    rw [hμdef]
    exact ⟨pos_reg g hg p hp (J j) (hNmem κ hκ j), (g.c.pos p (J j) (κ j)).property⟩
  have hev : ∀ᶠ x in 𝓝 (0 : S.X p), Moving S p t N μ u x := by
    have h1 : ∀ᶠ x in 𝓝 (0 : S.X p), ‖x‖ < R :=
      (continuous_norm.tendsto (0 : S.X p)).eventually_lt_const (by rw [norm_zero]; exact hR)
    filter_upwards [h1, eventually_all.2 hUe] with x hx hxU
    refine ⟨?_, fun j => ?_, (hW.1 x hx).2.1, (hW.1 x hx).1.2.2.1⟩
    · rw [hNdef, hudef]
      exact fun j => ball_subset_ball (by norm_num) (hxU j).1
    · rw [(hxU j).2, hμdef, hudef]
      rfl
  exact ⟨N, μ, u, hN, hμ, hμ', hu, hev⟩

/-- Pointwise differentiability on the core. -/
lemma calc_point [FiniteDimensional ℝ g.D.S.E] (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω)
    (hspp : S.SpacesAt p) (t : Picks S p) {N : Set (Fin I.r → PlaneCoord)} (hN : IsOpen N)
    {μ : (Fin I.r → PlaneCoord) → Fin I.r → g.D.S.P.T}
    (hμ : ContMDiffOn 𝓘(ℝ, Fin I.r → PlaneCoord)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ N)
    (hμ' : ∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p)
    (u : S.X p → Fin I.r → PlaneCoord) (hu : DifferentiableAt ℝ u 0)
    (hev : ∀ᶠ x in 𝓝 (0 : S.X p), Moving S p t N μ u x) :
    ∀ z, (g.D.norm p).ν z ∈ g.c.core p →
      ∀ v, DifferentiableAt ℝ (fun y => raw S p t y z v) 0 := by
  intro z hz v
  have he : Real.exp (-1 / 4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hmid : g.c.middle p (Real.exp (-1 / 4)) ⊆ g.c.middle p 1 := by
    rintro q ⟨j, y, ⟨hy1, hy2, hy3⟩, rfl⟩
    exact ⟨j, y, ⟨hy1, hy2.trans_le he, hy3.trans_le he⟩, rfl⟩
  obtain ⟨i, z', hz', hzz⟩ := (hg.2.1.2 p hp).2.1
    (show (g.D.norm p).ν z ∈ (g.c.middle p (Real.exp (-1 / 4)))ᶜ from fun h => hz (hmid h))
  have hz2 : z' ∈ disk 2 := ball_subset_ball (by norm_num) hz'
  have hreg : ((g.D.norm p).ν z).val ∈ g.D.reg := by
    rw [← hzz]; exact pos_reg g hg p hp i hz2
  have hzeq : z = g.c.patch p i z' :=
    (g.D.norm p).unique_lift z (g.c.patch p i z') hreg hzz.symm
  obtain ⟨v₀, hv₀⟩ := (patch_bij g hg p hp i hz2).2 v
  obtain ⟨w, hws, hwm⟩ := exists_rot (g.D.norm p).surface (φ := g.c.patch p i)
    (U := disk 2) isOpen_ball (patch_smooth g hg p hp i)
    (fun z hz => patch_bij g hg p hp i hz) v₀
  obtain ⟨La, Ld, hL⟩ := field_point S hg p hp hspp i hz2
  have h := (variation_eq S hg p hp t hN hμ hμ' u hu hev i hz2 v₀ hws (hwm z' hz2)
    La Ld hL).1
  rw [hzeq, ← hv₀]
  exact h

/-- The residual itself lies in `H^(k-1)` on every disk. -/
lemma calc_orig [FiniteDimensional ℝ g.D.S.E] (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω)
    (hspp : S.SpacesAt p) {Cs : ℝ} (hCs : 0 < Cs)
    (hsobc : ∀ ξ : S.X p, ‖S.coeff p ξ‖ ≤ Cs * ‖ξ‖)
    (hsobf : ∀ ξ : S.X p, ∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) i) z‖ ≤ Cs * ‖ξ‖)
    (t : Picks S p) (x : S.X p) (hreg : ∀ j, (t x j).val ∈ g.D.reg)
    (hsrc : ∀ q, (⟨g.u p q, S.fld p x q⟩ : I.TX) ∈ g.tube.source) :
    ∀ i, ∃ a, CompactSq (g.D.k - 1) (g.coreForm p (raw S p t x) i) a := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  intro i
  obtain ⟨A, hA, hA2⟩ := field_jets S hg p hspp i x
  obtain ⟨w, hws, hwm⟩ := exists_w hg p hp i
  obtain ⟨μ₀, hμ₀def⟩ : ∃ μ₀ : ℝ → Fin I.r → g.D.S.P.T,
      μ₀ = fun _ j => (t x j).val := ⟨_, rfl⟩
  have hμ₀ : ContMDiffOn 𝓘(ℝ, ℝ)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ₀ univ := by
    rw [hμ₀def]; exact contMDiffOn_const
  have hμ₀' : ∀ κ ∈ (univ : Set ℝ), ∀ j,
      μ₀ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ₀ κ j) = g.D.base p := by
    intro κ _ j
    rw [hμ₀def]
    exact ⟨hreg j, (t x j).property⟩
  obtain ⟨hO, hF⟩ := compF_smooth hg p hp i isOpen_univ hμ₀ hμ₀' hws
  obtain ⟨C₀, hC₀, hbd⟩ := dataY_bounds (ℝ × g.D.S.E) (Module.finrank ℝ I.V)
  have hq : ‖(((0 : ℝ), S.coeff p x) : ℝ × g.D.S.E)‖ ≤ (1 + Cs) * ‖x‖ := by
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · rw [norm_zero]; exact mul_nonneg (by linarith) (norm_nonneg _)
    · exact (hsobc x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hb := field_bounds S hg p hCs hsobf i x hA hA2 (ℝ × g.D.S.E) hbd _ le_rfl hq
  have hM : 0 ≤ C₀ * ((1 + Cs) * ‖x‖) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (norm_nonneg _))
  have hpt : ∀ z ∈ disk 2, ∀ l : Fin 2 × Fin (Module.finrank ℝ I.V),
      point (dataY (ℝ × g.D.S.E) (Module.finrank ℝ I.V) (0, S.coeff p x) A) z ∈
          compDom (g := g) i (univ : Set ℝ) ∧
      g.coreForm p (raw S p t x) i z l = compF p i μ₀ w l
        (point (dataY (ℝ × g.D.S.E) (Module.finrank ℝ I.V) (0, S.coeff p x) A) z) := by
    intro z hz l
    have had : DifferentiableAt ℝ (acoord g p i (S.fld p x)) z :=
      differentiableAt_pi.2 fun r => ((hA.smooth r).differentiableOn (by
        exact_mod_cast (show 1 ≤ g.D.k - 2 by omega))).differentiableAt
          (isOpen_ball.mem_nhds hz)
    have h := chart_rep S hg p hp i t x (μ := μ₀) (κ := (0 : ℝ))
      (fun j => by rw [hμ₀def]) hreg hsrc hz had (hwm l.1 z hz)
    have hE := point_data (ℝ × g.D.S.E) hk hA ((0 : ℝ), S.coeff p x) hz
    refine ⟨?_, ?_⟩
    · show (z, valEquiv (ℝ × g.D.S.E) (Module.finrank ℝ I.V) _) ∈
        coordDom g i (univ : Set ℝ)
      rw [hE]
      exact ⟨mem_univ _, h.1⟩
    · show g.frame i z (raw S p t x (g.c.patch p i z)
          (g.deriv p (g.c.patch p i) z (planeDir l.1))) l.2 =
        coordF g p i μ₀ (planeDir l.1) (w l.1)
          (z, valEquiv (ℝ × g.D.S.E) (Module.finrank ℝ I.V) _) l.2
      rw [hE, h.2]
  by_cases hn : Nonempty (Fin 2 × Fin (Module.finrank ℝ I.V))
  · obtain ⟨l₀⟩ := hn
    exact chart_sq hk _ (compF p i μ₀ w) hO hF (dataY_jets _ _ hk hA _)
      (fun z hz => (hpt z hz l₀).1) (fun z hz l => (hpt z hz l).2) hb hM
  · have he : IsEmpty (Fin 2 × Fin (Module.finrank ℝ I.V)) := not_nonempty_iff.1 hn
    refine (compactSq_of_jets (g.D.k - 1) _ (fun _ _ _ => (0 : ℝ))
      (fun _ _ l => he.elim l) (fun l => he.elim l) (fun l => he.elim l)
      (fun l => he.elim l)).imp fun a h => h.1

theorem proved_disks : ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual.Disks := by
  intro I g S hg hS
  obtain ⟨⟨Cs, hCs, hsob⟩, hsp⟩ := hS
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ, hsp, hsob] with p hp hspp hsobp
  intro t R hR hW
  haveI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  have hsobc : ∀ ξ : S.X p, ‖S.coeff p ξ‖ ≤ Cs * ‖ξ‖ := fun ξ => (hsobp ξ).1
  have hsobf : ∀ ξ : S.X p, ∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) i) z‖ ≤ Cs * ‖ξ‖ :=
    fun ξ => (hsobp ξ).2.1
  obtain ⟨N, μ, u, hN, hμ, hμ', hu, hev⟩ := exists_moving S hg p hp t R hR hW
  have hmoving := fun i => chart_moving S hg p hp hspp hCs hsobc hsobf t hN hμ hμ' u hu hev i
  refine ⟨calc_point S hg p hp hspp t hN hμ hμ' u hu hev, ?_, ?_, ?_⟩
  · intro x hx
    choose a ha using calc_orig S hg p hp hspp hCs hsobc hsobf t x (hW.1 x hx).2.1
      (hW.1 x hx).1.2.2.1
    exact ⟨∑ i, a i, a, ha, rfl⟩
  · choose C hC0 hC using fun i => (hmoving i).1
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun x => ?_⟩
    choose a ha using fun i => hC i x
    refine ⟨∑ i, a i, ⟨a, fun i => (ha i).1, rfl⟩, ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (ha i).2
  · intro ε hε
    have hm : (0 : ℝ) < g.c.m + 1 := by positivity
    have hε' : 0 < ε / (g.c.m + 1) := div_pos hε hm
    filter_upwards [eventually_all.2 fun i => (hmoving i).2 _ hε'] with x hx
    choose a ha using hx
    refine ⟨∑ i, a i, ⟨a, fun i => (ha i).1, rfl⟩, ?_⟩
    refine (Finset.sum_le_sum fun i _ => (ha i).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← mul_div_assoc, div_le_iff₀ hm]
    nlinarith

end Main

theorem Basic.proved : ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual.Disks :=
  proved_disks

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
