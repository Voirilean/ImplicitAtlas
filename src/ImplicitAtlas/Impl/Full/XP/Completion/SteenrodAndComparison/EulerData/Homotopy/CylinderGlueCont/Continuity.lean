import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Relief

/-! The canonical frames at interior points of the cylinder are locally constant in local
trivializations. -/

noncomputable section
-- The linters traverse the very large instantiated terms of this file for many minutes.
set_option linter.all false
open CategoryTheory TopologicalSpace Bundle Metric
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_comp pointMap_bijective mapsTo_punctured
  pointCrossLocalIso pointCross_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply orientPoint_comp rankOne_model
    pointMap_homotopy pointMap_id pointMap_congr linear_punctured)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (relH translate_class pointMap_eq_derivative transition_deriv orientationMap_bijective
    cross_left_inj relCast_injective pointMap_castH)
open ImplicitAtlas.Full.GA.Impl.ReliefStalk (cl pr Rel cl_of pm_cl push_id)

/-! ### Translating a chart: purely topological constructions -/

section Translate

variable {Y : Type} [TopologicalSpace Y] {r m : ℕ}

theorem exists_trans_radius (κ : PartialHomeomorph Y (VFC.Rn m)) (y0 : Y) (hy0 : y0 ∈ κ.source)
    (M1 : Set (VFC.Rn r × Y)) (hM1 : IsOpen M1) (h0 : ((0 : VFC.Rn r), y0) ∈ M1)
    (T : Set Y) (hT : IsOpen T) (hy0T : y0 ∈ T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (v : VFC.Rn r) (q : VFC.Rn m), dist v 0 < ρ → dist q (κ y0) < ρ →
      q ∈ κ.target ∧ (v, κ.symm q) ∈ M1 ∧ κ.symm q ∈ T := by
  let G : Set (VFC.Rn r × VFC.Rn m) := Prod.snd ⁻¹' κ.target ∩
    (fun q => (q.1, κ.symm q.2)) ⁻¹' (M1 ∩ Prod.snd ⁻¹' T)
  have hGo : IsOpen G :=
    (continuous_fst.continuousOn.prod (κ.continuousOn_symm.comp continuous_snd.continuousOn
      fun _ h => h)).isOpen_inter_preimage (κ.open_target.preimage continuous_snd)
      (hM1.inter (hT.preimage continuous_snd))
  have h0G : ((0 : VFC.Rn r), κ y0) ∈ G := by
    refine ⟨κ.map_source hy0, ?_⟩
    show ((0 : VFC.Rn r), κ.symm (κ y0)) ∈ M1 ∩ Prod.snd ⁻¹' T
    rw [κ.left_inv hy0]
    exact ⟨h0, hy0T⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hGo _ h0G
  refine ⟨ρ, hρ, fun v q hv hq => ?_⟩
  have : (v, q) ∈ ball ((0 : VFC.Rn r), κ y0) ρ := by
    rw [← ball_prod_same]
    exact ⟨hv, hq⟩
  obtain ⟨h1, h2, h3⟩ := hball this
  exact ⟨h1, h2, h3⟩

theorem dist_move (u0 q w : VFC.Rn m) (ρ : ℝ) (hq : dist q u0 < ρ / 2) (hw : dist w u0 < ρ / 4)
    (t : unitInterval) : dist (q + (t : ℝ) • (w - u0)) u0 < ρ := by
  have hpos : 0 < ρ / 2 := lt_of_le_of_lt dist_nonneg hq
  have h2 : ‖(t : ℝ) • (w - u0)‖ ≤ ‖w - u0‖ := by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  rw [dist_eq_norm] at hq hw ⊢
  have h1 : q + (t : ℝ) • (w - u0) - u0 = (q - u0) + (t : ℝ) • (w - u0) := by abel
  rw [h1]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- The domain of the translated product structures. -/
def transDom (r : ℕ) {m : ℕ} (u0 : VFC.Rn m) (ρ : ℝ) : Opens (VFC.Rn r × ball u0 (ρ / 2)) :=
  ⟨{p | ‖p.1‖ < ρ / 2}, isOpen_lt (continuous_norm.comp continuous_fst) continuous_const⟩

variable (κ : PartialHomeomorph Y (VFC.Rn m)) (u0 : VFC.Rn m) (ρ : ℝ) (hρ : 0 < ρ)
  (M1 : Opens (VFC.Rn r × Y))
  (hmem : ∀ (v : VFC.Rn r) (q : VFC.Rn m), dist v 0 < ρ → dist q u0 < ρ →
    q ∈ κ.target ∧ (v, κ.symm q) ∈ M1)

include hρ hmem in
theorem trans_target (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (q : ball u0 (ρ / 2))
    (t : unitInterval) : q.val + (t : ℝ) • (w - u0) ∈ κ.target :=
  (hmem 0 _ (by rw [dist_self]; exact hρ) (dist_move u0 _ w ρ q.2 hw t)).1

/-- The translated product structures, joined over the time parameter. -/
def transMap (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) :
    C(transDom r u0 ρ × unitInterval, M1) :=
  ⟨fun q => ⟨(q.1.val.1, κ.symm (q.1.val.2.val + (q.2 : ℝ) • (w - u0))),
    (hmem q.1.val.1 _ (by
      have h1 : ‖q.1.val.1‖ < ρ / 2 := q.1.2
      rw [dist_zero_right]
      linarith) (dist_move u0 _ w ρ q.1.val.2.2 hw q.2)).2⟩, by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prod_mk ?_
    refine κ.continuousOn_symm.comp_continuous ?_
      (fun q => trans_target κ u0 ρ hρ M1 hmem w hw q.1.val.2 q.2)
    exact (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const)⟩

/-- The translated product structure at time `t`. -/
def transAt (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (t : unitInterval) :
    C(transDom r u0 ρ, M1) :=
  (transMap κ u0 ρ hρ M1 hmem w hw).comp ⟨fun p => (p, t), continuous_id.prod_mk continuous_const⟩

theorem transAt_val (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (t : unitInterval)
    (q : transDom r u0 ρ) : (transAt κ u0 ρ hρ M1 hmem w hw t q).val =
      (q.val.1, κ.symm (q.val.2.val + (t : ℝ) • (w - u0))) := rfl

theorem transAt_one (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (q : transDom r u0 ρ) :
    (transAt κ u0 ρ hρ M1 hmem w hw 1 q).val =
      (q.val.1, κ.symm (q.val.2.val + (w - u0))) := by
  rw [transAt_val, Set.Icc.coe_one, one_smul]

theorem transAt_injective (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (t : unitInterval) :
    Function.Injective (transAt κ u0 ρ hρ M1 hmem w hw t) := by
  intro q q' h
  have h1 := congrArg Subtype.val h
  rw [transAt_val, transAt_val] at h1
  have h2 := (Prod.ext_iff.1 h1).1
  have h3 := κ.symm.injOn (trans_target κ u0 ρ hρ M1 hmem w hw q.val.2 t)
    (trans_target κ u0 ρ hρ M1 hmem w hw q'.val.2 t) (Prod.ext_iff.1 h1).2
  have h4 := add_right_cancel h3
  exact Subtype.ext (Prod.ext h2 (Subtype.ext h4))

theorem transMap_zero (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (hu : dist u0 u0 < ρ / 4)
    (q : transDom r u0 ρ) :
    transMap κ u0 ρ hρ M1 hmem w hw (q, 0) = transAt κ u0 ρ hρ M1 hmem u0 hu 1 q := by
  apply Subtype.ext
  rw [transAt_one]
  show (q.val.1, κ.symm (q.val.2.val + ((0 : unitInterval) : ℝ) • (w - u0))) = _
  rw [Set.Icc.coe_zero, zero_smul, sub_self]

/-- The translated path in the second variable. -/
def transPath (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) : C(ball u0 (ρ / 2), Y) :=
  ⟨fun q => κ.symm (q.val + (w - u0)),
    κ.continuousOn_symm.comp_continuous (continuous_subtype_val.add continuous_const)
      (fun q => by
        have h := trans_target κ u0 ρ hρ M1 hmem w hw q 1
        rwa [Set.Icc.coe_one, one_smul] at h)⟩

theorem transPath_zero (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (hu0 : u0 ∈ ball u0 (ρ / 2)) :
    transPath κ u0 ρ hρ M1 hmem w hw ⟨u0, hu0⟩ = κ.symm w := by
  show κ.symm (u0 + (w - u0)) = _
  rw [add_sub_cancel]

theorem transPath_injective (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) :
    Function.Injective (transPath κ u0 ρ hρ M1 hmem w hw) := by
  intro a b h
  have ha := trans_target κ u0 ρ hρ M1 hmem w hw a 1
  have hb := trans_target κ u0 ρ hρ M1 hmem w hw b 1
  rw [Set.Icc.coe_one, one_smul] at ha hb
  have h1 := κ.symm.injOn ha hb h
  exact Subtype.ext (add_right_cancel h1)

end Translate

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- The product of a generator of the normal direction with a class at the center, lifted to
the translated domain. -/
theorem exists_crossClass (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R) {r m : ℕ}
    (u0 : VFC.Rn m) (ρ : ℝ) (hu0 : u0 ∈ ball u0 (ρ / 2)) (hρ : 0 < ρ) (k : ℕ)
    (β : HA.pointH R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) k) (g : HA.pointH R (0 : VFC.Rn r) r)
    (p00 : transDom r u0 ρ) (hp00 : p00.val = ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))) :
    ∃ b2 : HA.pointH R p00 (r + k),
      ∀ hm, HA.pointMap R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))) (r + k)
        ⟨Subtype.val, continuous_subtype_val⟩ hm b2 =
        HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r k (g ⊗ₜ[R] β) := by
  have hp : ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))) ∈ transDom r u0 ρ := by
    show ‖(0 : VFC.Rn r)‖ < ρ / 2
    rw [norm_zero]
    linarith
  obtain ⟨b'', hb''⟩ := (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R
    (VFC.Rn r × ball u0 (ρ / 2)) (transDom r u0 ρ : Set _) (transDom r u0 ρ).2 (0, ⟨u0, hu0⟩) hp
    (r + k)).2 (HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r k (g ⊗ₜ[R] β))
  obtain ⟨v, hv⟩ := p00
  have hp00' : v = ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))) := hp00
  subst hp00'
  exact ⟨b'', fun _ => hb''⟩

theorem chartRel_fun_eq (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B]
    {n : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {W : Type} [AddCommGroup W] [TopologicalSpace W] [TopologicalAddGroup W] [T2Space W]
    {D : Type} [TopologicalSpace D] [T2Space D] {k : ℕ} {p00 : D} {b2 : HA.pointH R p00 k}
    {θ θ' : D → (B × Set.Icc (0 : ℝ) 1) × W} {z : B × Set.Icc (0 : ℝ) 1}
    {T : HA.pointH R (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : W)) k} (h : θ = θ')
    (H : ChartRel R k p00 b2 θ z T) : ChartRel R k p00 b2 θ' z T := by
  subst h
  exact H

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  {S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))}
  {φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))}
  [CompactSpace ↥(famZeros S)]
  {hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)}

local notation "BA" => boundaryAtlas S φ hv

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- The chart relation at a point over `z` near the center, for the translated product
structure. -/
theorem frame_rel_of_translate (l : HA.RelativeShuffleLeibniz R) (I : Finset ι)
    (z : ↥(famZeros S)) (y : (BA).Regular I)
    (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base z)) (hy : y.val ∉ (BA).charts.bd I)
    (KK : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R) ≃ₗ[R]
      (vectorOrientation R r (E z.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B z.val.1)))
    (hKK : IsCylFrame l I z y p hy KK)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hze : z.val.1 ∈ e₀.baseSet)
    (M1 : Opens (VFC.Rn r × (BA).Regular I))
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (hψ0 : Topology.IsOpenEmbedding ψ0)
    (h0ψ : ∀ m : M1, m.val.1 = 0 → ψ0 m = cylPoint S φ hv I m.val.2)
    (hbase0 : ∀ m : M1, (ψ0 m).1.1 ∈ e₀.baseSet)
    (heq0 : ∀ m : M1, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ0 m).1.1
      (famEq S φ I (ψ0 m).1 (ψ0 m).2))).2 = m.val.1)
    {m : ℕ} (κ : PartialHomeomorph ((BA).Regular I) (VFC.Rn m)) (u0 : VFC.Rn m) (ρ : ℝ)
    (hρ : 0 < ρ)
    (hmem : ∀ (v : VFC.Rn r) (q : VFC.Rn m), dist v 0 < ρ → dist q u0 < ρ →
      q ∈ κ.target ∧ (v, κ.symm q) ∈ M1)
    (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (hyeq : y = κ.symm w)
    (hu0 : u0 ∈ ball u0 (ρ / 2)) (p00 : transDom r u0 ρ)
    (hp00 : p00.val = ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))))
    (β : HA.pointH R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) (GA.regDim (BA) I))
    (b2 : HA.pointH R p00 (r + GA.regDim (BA) I))
    (g : HA.pointH R (0 : VFC.Rn r) r)
    (hb2 : ∀ hm, HA.pointMap R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))
      (r + GA.regDim (BA) I) ⟨Subtype.val, continuous_subtype_val⟩ hm b2 =
      HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r (GA.regDim (BA) I)
        (g ⊗ₜ[R] β))
    (τ : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)
    (ψO : R ≃ₗ[R] HA.pointH R (0 : GA.E (BA).lab I) (GA.dimE (BA).lab I))
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1)
    (heT : eT 1 = HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1))
    (hσβ : ∀ (σw : C(ball u0 (ρ / 2), (BA).Regular I)),
      (∀ q, σw q = κ.symm (q.val + (w - u0))) →
      ∀ mσ : Set.MapsTo σw {(⟨u0, hu0⟩ : ball u0 (ρ / 2))}ᶜ {y}ᶜ,
      HA.pointMap R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) y (GA.regDim (BA) I) σw mσ β =
        (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (τ (ψO 1))) :
    ChartRel R (r + GA.regDim (BA) I) p00 b2
      (fun q => cylPsi (S := S) (hv := hv) I ψ0 (transAt κ u0 ρ hρ M1 hmem w hw 1 q)) z.val
      (modelClass R l (GA.dimE (BA).lab I) (reg_add_rank_cyl I y).symm ψO eT z.val.1
        (KK τ ((orientPoint R r (e₀.continuousLinearEquivAt ℝ z.val.1 hze)).symm g))) := by
  subst hyeq
  exact chartRel_of_translate (R := R) l I z (κ.symm w) p hy KK hKK e₀ hze M1 ψ0 hψ0 h0ψ hbase0
    heq0 (transDom r u0 ρ) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) p00 hp00 β b2 g hb2
    (transPath κ u0 ρ hρ M1 hmem w hw) (transPath_zero κ u0 ρ hρ M1 hmem w hw hu0)
    (transPath_injective κ u0 ρ hρ M1 hmem w hw) τ ψO eT heT (hσβ _ (fun _ => rfl))
    (transAt κ u0 ρ hρ M1 hmem w hw 1) (transAt_injective κ u0 ρ hρ M1 hmem w hw 1)
    (fun d => transAt_one κ u0 ρ hρ M1 hmem w hw d)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- The model frames at the center and at a nearby point of the product chart agree after
transport to the center. -/
theorem frame_compare (l : HA.RelativeShuffleLeibniz R) (I : Finset ι)
    (x z : ↥(famZeros S)) (y0 y : (BA).Regular I)
    (p0 : GA.Foot (BA).transitions ∅ I y0.val ((BA).base x)) (hy0bd : y0.val ∉ (BA).charts.bd I)
    (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base z)) (hy : y.val ∉ (BA).charts.bd I)
    (Kx : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y0 R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val.1)))
    (hKx : IsCylFrame l I x y0 p0 hy0bd Kx)
    (Kz : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R) ≃ₗ[R]
      (vectorOrientation R r (E z.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B z.val.1)))
    (hKz : IsCylFrame l I z y p hy Kz)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hxe : x.val.1 ∈ e₀.baseSet) (hze : z.val.1 ∈ e₀.baseSet)
    (M1 : Opens (VFC.Rn r × (BA).Regular I))
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (hψ0 : Topology.IsOpenEmbedding ψ0)
    (h0ψ : ∀ m : M1, m.val.1 = 0 → ψ0 m = cylPoint S φ hv I m.val.2)
    (hbase0 : ∀ m : M1, (ψ0 m).1.1 ∈ e₀.baseSet)
    (hchart : ∀ m : M1, (ψ0 m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (heq0 : ∀ m : M1, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ0 m).1.1
      (famEq S φ I (ψ0 m).1 (ψ0 m).2))).2 = m.val.1)
    {m : ℕ} (κ : PartialHomeomorph ((BA).Regular I) (VFC.Rn m)) (u0 : VFC.Rn m) (ρ : ℝ)
    (hρ : 0 < ρ)
    (hmem : ∀ (v : VFC.Rn r) (q : VFC.Rn m), dist v 0 < ρ → dist q u0 < ρ →
      q ∈ κ.target ∧ (v, κ.symm q) ∈ M1)
    (hx0 : dist u0 u0 < ρ / 4) (hy0u : y0 = κ.symm u0)
    (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (hyeq : y = κ.symm w)
    (yv0 : cylPoint S φ hv I y0 = (x.val, 0)) (yv : cylPoint S φ hv I y = (z.val, 0))
    (hu0 : u0 ∈ ball u0 (ρ / 2)) (p00 : transDom r u0 ρ)
    (hp00 : p00.val = ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))))
    (β : HA.pointH R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) (GA.regDim (BA) I))
    (b2 : HA.pointH R p00 (r + GA.regDim (BA) I))
    (g : HA.pointH R (0 : VFC.Rn r) r)
    (hb2 : ∀ hm, HA.pointMap R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))
      (r + GA.regDim (BA) I) ⟨Subtype.val, continuous_subtype_val⟩ hm b2 =
      HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r (GA.regDim (BA) I)
        (g ⊗ₜ[R] β))
    (τ0 : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y0 R)
    (τ1 : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)
    (ψO : R ≃ₗ[R] HA.pointH R (0 : GA.E (BA).lab I) (GA.dimE (BA).lab I))
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1)
    (heT : eT 1 = HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1))
    (hσx : ∀ (σw : C(ball u0 (ρ / 2), (BA).Regular I)),
      (∀ q, σw q = κ.symm (q.val + (u0 - u0))) →
      ∀ mσ : Set.MapsTo σw {(⟨u0, hu0⟩ : ball u0 (ρ / 2))}ᶜ {y0}ᶜ,
      HA.pointMap R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) y0 (GA.regDim (BA) I) σw mσ β =
        (eqToHom (GA.chartLine_of_not_bd (BA) I y0 hy0bd R)).hom (τ0 (ψO 1)))
    (hσz : ∀ (σw : C(ball u0 (ρ / 2), (BA).Regular I)),
      (∀ q, σw q = κ.symm (q.val + (w - u0))) →
      ∀ mσ : Set.MapsTo σw {(⟨u0, hu0⟩ : ball u0 (ρ / 2))}ᶜ {y}ᶜ,
      HA.pointMap R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) y (GA.regDim (BA) I) σw mσ β =
        (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (τ1 (ψO 1)))
    (hxe' : x.val.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).baseSet)
    (hze' : z.val.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).baseSet) :
    (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1) x.val.1 hxe').hom
        (Kx τ0 ((orientPoint R r (e₀.continuousLinearEquivAt ℝ x.val.1 hxe)).symm g)) =
      (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1) z.val.1 hze').hom
        (Kz τ1 ((orientPoint R r (e₀.continuousLinearEquivAt ℝ z.val.1 hze)).symm g)) := by
  classical
  have hκu0 : κ.symm u0 = y0 := hy0u.symm
  have hψy : ∀ (q : M1) (y : (BA).Regular I) (z : ↥(famZeros S)),
      q.val = ((0 : VFC.Rn r), y) → cylPoint S φ hv I y = (z.val, 0) → ψ0 q = (z.val, 0) := by
    intro q y z hq hy
    rw [h0ψ q (by rw [hq]), hq]
    exact hy
  have hp1 : ∀ w hw, (transAt κ u0 ρ hρ M1 hmem w hw 1 p00).val = ((0 : VFC.Rn r), κ.symm w) := by
    intro w hw
    rw [transAt_one, hp00]
    show ((0 : VFC.Rn r), κ.symm (u0 + (w - u0))) = _
    rw [add_sub_cancel]
  obtain ⟨Hf, hHf⟩ : ∃ Hf : ∀ (w : VFC.Rn m), dist w u0 < ρ / 4 →
      C(transDom r u0 ρ × unitInterval, (B × Set.Icc (0 : ℝ) 1) × GA.E (BA).lab I),
      ∀ w hw q, Hf w hw q =
        cylPsi (S := S) (hv := hv) I ψ0 (transMap κ u0 ρ hρ M1 hmem w hw q) :=
    ⟨fun w hw => (cylPsi (S := S) (hv := hv) I ψ0).comp (transMap κ u0 ρ hρ M1 hmem w hw),
      fun _ _ _ => rfl⟩
  have hH1fun : ∀ w hw, (fun q => Hf w hw (q, 1)) =
      fun q => cylPsi (S := S) (hv := hv) I ψ0 (transAt κ u0 ρ hρ M1 hmem w hw 1 q) :=
    fun w hw => funext fun q => hHf w hw (q, 1)
  have hH0 : ∀ w hw, (fun q => Hf w hw (q, 0)) = fun q => Hf u0 hx0 (q, 1) :=
    fun w hw => funext fun q => (hHf w hw (q, 0)).trans
      ((congrArg (cylPsi (S := S) (hv := hv) I ψ0)
        (transMap_zero κ u0 ρ hρ M1 hmem w hw hx0 q)).trans (hHf u0 hx0 (q, 1)).symm)
  have hHbase : ∀ w hw q, (Hf w hw q).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source := by
    intro w hw q
    rw [hHf]
    exact hchart (transMap κ u0 ρ hρ M1 hmem w hw q)
  have hHinj : ∀ w hw t, Function.Injective fun q => Hf w hw (q, t) := by
    intro w hw t a b h
    have h' : cylPsi (S := S) (hv := hv) I ψ0 (transAt κ u0 ρ hρ M1 hmem w hw t a) =
        cylPsi (S := S) (hv := hv) I ψ0 (transAt κ u0 ρ hρ M1 hmem w hw t b) :=
      (hHf w hw (a, t)).symm.trans (h.trans (hHf w hw (b, t)))
    exact transAt_injective κ u0 ρ hρ M1 hmem w hw t (cylPsi_injective I ψ0 hψ0.injective h')
  have hH0x : ∀ w hw, Hf w hw (p00, 0) = (x.val, 0) := by
    intro w hw
    have h1 : ψ0 (transMap κ u0 ρ hρ M1 hmem w hw (p00, 0)) = (x.val, 0) := by
      rw [transMap_zero κ u0 ρ hρ M1 hmem w hw hx0]
      exact hψy _ (κ.symm u0) x (hp1 u0 hx0) (by rw [hκu0]; exact yv0)
    rw [hHf]
    exact cylPsi_zero I ψ0 _ x.val h1
  have hH1 : ∀ w hw (z : ↥(famZeros S)), cylPoint S φ hv I (κ.symm w) = (z.val, 0) →
      Hf w hw (p00, 1) = (z.val, 0) := by
    intro w hw z hz
    have h1 : ψ0 (transAt κ u0 ρ hρ M1 hmem w hw 1 p00) = (z.val, 0) :=
      hψy _ (κ.symm w) z (hp1 w hw) hz
    rw [hHf]
    exact cylPsi_zero I ψ0 _ z.val h1
  have hx := frame_rel_of_translate (R := R) (S := S) (hv := hv) l I x y0 p0 hy0bd Kx hKx e₀
    hxe M1 ψ0 hψ0 h0ψ hbase0 heq0 κ u0 ρ hρ hmem u0 hx0 hy0u hu0 p00 hp00 β b2 g hb2 τ0 ψO
    eT heT hσx
  have hx1 := chartRel_fun_eq R (hH1fun u0 hx0).symm hx
  have hz := frame_rel_of_translate (R := R) (S := S) (hv := hv) l I z y p hy Kz hKz e₀ hze M1
    ψ0 hψ0 h0ψ hbase0 heq0 κ u0 ρ hρ hmem w hw hyeq hu0 p00 hp00 β b2 g hb2 τ1 ψO eT heT hσz
  have hz1 := chartRel_fun_eq R (hH1fun w hw).symm hz
  have LE : GA.E (BA).lab I ≃L[ℝ] VFC.Rn (GA.dimE (BA).lab I) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_obs_cyl I]
      exact finrank_euclideanSpace_fin.symm)
  have yv' : cylPoint S φ hv I (κ.symm w) = (z.val, 0) := by rw [← hyeq]; exact yv
  exact chartRel_compare R l x.val z.val (r + GA.regDim (BA) I) (GA.dimE (BA).lab I)
    (reg_add_rank_cyl I y0).symm LE.toHomeomorph ψO eT p00 b2 (Hf w hw)
    (hHbase w hw) (hHinj w hw) (hH0x w hw) (hH1 w hw z yv') hxe' hze' _ _
    (chartRel_fun_eq R (hH0 w hw).symm hx1) hz1

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- The relation between the frame at a nearby point and a locally constant family. -/
theorem frame_point (l : HA.RelativeShuffleLeibniz R) (I : Finset ι)
    (x : ↥(famZeros S)) (y0 : (BA).Regular I)
    (p0 : GA.Foot (BA).transitions ∅ I y0.val ((BA).base x)) (hy0bd : y0.val ∉ (BA).charts.bd I)
    (z : ↥(famZeros S)) (y : (BA).Regular I)
    (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base z)) (hy : y.val ∉ (BA).charts.bd I)
    (Kx : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y0 R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val.1)))
    (hKx : IsCylFrame l I x y0 p0 hy0bd Kx)
    (Kz : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R) ≃ₗ[R]
      (vectorOrientation R r (E z.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B z.val.1)))
    (hKz : IsCylFrame l I z y p hy Kz)
    (hxe : x.val.1 ∈ (trivializationAt (VFC.Rn r) E x.val.1).baseSet)
    (hxe' : x.val.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).baseSet)
    (M1 : Opens (VFC.Rn r × (BA).Regular I))
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (hψ0 : Topology.IsOpenEmbedding ψ0)
    (h0ψ : ∀ m : M1, m.val.1 = 0 → ψ0 m = cylPoint S φ hv I m.val.2)
    (hbase0 : ∀ m : M1, (ψ0 m).1.1 ∈ (trivializationAt (VFC.Rn r) E x.val.1).baseSet)
    (hchart : ∀ m : M1, (ψ0 m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (heq0 : ∀ m : M1, ((trivializationAt (VFC.Rn r) E x.val.1) (TotalSpace.mk' (VFC.Rn r)
      (ψ0 m).1.1 (famEq S φ I (ψ0 m).1 (ψ0 m).2))).2 = m.val.1)
    {m : ℕ} (κ : PartialHomeomorph ((BA).Regular I) (VFC.Rn m)) (u0 : VFC.Rn m) (ρ : ℝ)
    (hρ : 0 < ρ)
    (hmem : ∀ (v : VFC.Rn r) (q : VFC.Rn m), dist v 0 < ρ → dist q u0 < ρ →
      q ∈ κ.target ∧ (v, κ.symm q) ∈ M1)
    (hκu0 : κ.symm u0 = y0)
    (yv0 : cylPoint S φ hv I y0 = (x.val, 0))
    (hys : y ∈ κ.source) (hyb : κ y ∈ ball u0 (ρ / 4))
    (hu0 : u0 ∈ ball u0 (ρ / 2)) (p00 : transDom r u0 ρ)
    (hp00 : p00.val = ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))))
    (β : HA.pointH R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) (GA.regDim (BA) I))
    (b2 : HA.pointH R p00 (r + GA.regDim (BA) I))
    (eR : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn r) r)
    (hb2 : ∀ hm, HA.pointMap R p00 ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2)))
      (r + GA.regDim (BA) I) ⟨Subtype.val, continuous_subtype_val⟩ hm b2 =
      HA.pointCross R l (0 : VFC.Rn r) (⟨u0, hu0⟩ : ball u0 (ρ / 2)) r (GA.regDim (BA) I)
        (eR 1 ⊗ₜ[R] β))
    (τ0 : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y0 R)
    (τ1 : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)
    (ψO : R ≃ₗ[R] HA.pointH R (0 : GA.E (BA).lab I) (GA.dimE (BA).lab I))
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1)
    (heT : eT 1 = HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1))
    (hσx : ∀ (σw : C(ball u0 (ρ / 2), (BA).Regular I)),
      (∀ q, σw q = κ.symm (q.val + (u0 - u0))) →
      ∀ mσ : Set.MapsTo σw {(⟨u0, hu0⟩ : ball u0 (ρ / 2))}ᶜ {y0}ᶜ,
      HA.pointMap R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) y0 (GA.regDim (BA) I) σw mσ β =
        (eqToHom (GA.chartLine_of_not_bd (BA) I y0 hy0bd R)).hom (τ0 (ψO 1)))
    (hσz : ∀ (w : VFC.Rn m), dist w u0 < ρ / 4 → y = κ.symm w →
      ∀ (σw : C(ball u0 (ρ / 2), (BA).Regular I)),
      (∀ q, σw q = κ.symm (q.val + (w - u0))) →
      ∀ mσ : Set.MapsTo σw {(⟨u0, hu0⟩ : ball u0 (ρ / 2))}ᶜ {y}ᶜ,
      HA.pointMap R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) y (GA.regDim (BA) I) σw mσ β =
        (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (τ1 (ψO 1)))
    (f : modelOrientation R r →ₗ[R] modelOrientation R n) (c0 : R)
    (hc0 : c0 • (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1)
        x.val.1 hxe').hom (Kx τ0 ((orientPoint R r
          ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ x.val.1 hxe)).symm
            (eR 1))) =
      f ((fibreTransport R r (trivializationAt (VFC.Rn r) E x.val.1) x.val.1 hxe).hom
        ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ
          x.val.1 hxe)).symm (eR 1))))
    (σz : vectorOrientation R r (E z.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B z.val.1))
    (hfz : ∀ (h : z.val.1 ∈ (trivializationAt (VFC.Rn r) E x.val.1).baseSet)
      (h' : z.val.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).baseSet)
      (w : vectorOrientation R r (E z.val.1)),
      (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1) z.val.1 h').hom
        (σz w) =
        f ((fibreTransport R r (trivializationAt (VFC.Rn r) E x.val.1) z.val.1 h).hom w)) :
    Kz (c0 • τ1) = σz := by
  classical
  obtain ⟨w, hwd⟩ : ∃ w, w = κ y := ⟨_, rfl⟩
  have hw : dist w u0 < ρ / 4 := by rw [hwd]; exact hyb
  have hyeq : y = κ.symm w := by rw [hwd]; exact (κ.left_inv hys).symm
  have h00 : dist (0 : VFC.Rn r) 0 < ρ := by rw [dist_self]; exact hρ
  have hx0 : dist u0 u0 < ρ / 4 := by rw [dist_self]; linarith
  have yv : cylPoint S φ hv I y = (z.val, 0) := foot_point_cyl I z y p
  have hM : ((0 : VFC.Rn r), y) ∈ M1 := by
    rw [hyeq]
    exact (hmem 0 w h00 (by linarith)).2
  have hψ1 : ψ0 ⟨_, hM⟩ = (z.val, 0) := by
    rw [h0ψ ⟨_, hM⟩ rfl]
    exact yv
  have hze : z.val.1 ∈ (trivializationAt (VFC.Rn r) E x.val.1).baseSet := by
    have h := hbase0 ⟨_, hM⟩
    rwa [hψ1] at h
  have hzc : z.val.1 ∈ (chartAt (VFC.Rn n) x.val.1).source := by
    have h := hchart ⟨_, hM⟩
    rwa [hψ1] at h
  have hze' : z.val.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hzc
  have hconst' := frame_compare (R := R) (S := S) (hv := hv) l I x z y0 y p0 hy0bd p hy Kx hKx Kz
    hKz (trivializationAt (VFC.Rn r) E x.val.1) hxe hze M1 ψ0 hψ0 h0ψ hbase0 hchart heq0 κ u0 ρ
    hρ hmem hx0 hκu0.symm w hw hyeq yv0 yv hu0 p00 hp00 β b2 (eR 1) hb2 τ0 τ1 ψO eT heT hσx
    (hσz w hw hyeq) hxe' hze'
  have hv0 : (fibreTransport R r (trivializationAt (VFC.Rn r) E x.val.1) z.val.1 hze).hom
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ z.val.1
        hze)).symm (eR 1)) =
      (fibreTransport R r (trivializationAt (VFC.Rn r) E x.val.1) x.val.1 hxe).hom
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ x.val.1
        hxe)).symm (eR 1)) :=
    relCast_injective R (vectorOrientation_eq R r (VFC.Rn r))
      ((relCast_orientationMap_symm _ (eR 1)).trans (relCast_orientationMap_symm _ (eR 1)).symm)
  exact smul_frame_eq (R := R) Kz τ1 σz c0
    (eR ≪≫ₗ (orientPoint R r
      ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ x.val.1 hxe)).symm)
    (eR ≪≫ₗ (orientPoint R r
      ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ z.val.1 hze)).symm)
    (fibreTransport R r (trivializationAt (VFC.Rn r) E x.val.1) x.val.1 hxe).hom
    (fibreTransport R r (trivializationAt (VFC.Rn r) E x.val.1) z.val.1 hze).hom f
    (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1) x.val.1 hxe').hom
    (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1) z.val.1 hze').hom
    (orientationMap_bijective (R := R) n _).1 _ (hfz hze hze' _) hv0 hc0 hconst'

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 8000000 in
theorem frame_continuous_cyl (l : HA.RelativeShuffleLeibniz R)
    (hlines : GA.LocalOrientationLineFacts (BA) R)
    (I : Finset ι) (x : ↥(famZeros S)) (y0 : (BA).Regular I)
    (p0 : GA.Foot (BA).transitions ∅ I y0.val ((BA).base x))
    (ht0 : 0 < (x.val.2 : ℝ)) (ht1 : (x.val.2 : ℝ) < 1)
    (K : ∀ (z : ↥(famZeros S)) (y : (BA).Regular I),
      GA.Foot (BA).transitions ∅ I y.val ((BA).base z) → y.val ∉ (BA).charts.bd I →
      ((GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R) ≃ₗ[R]
        (vectorOrientation R r (E z.val.1) →ₗ[R]
          vectorOrientation R n (TangentFibre n B z.val.1))))
    (hK : ∀ z y p hy, IsCylFrame l I z y p hy (K z y p hy))
    (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V) (hxV : x.val.1 ∈ V) :
    ∃ (W0 N : Set ((BA).Regular I)) (τ : ∀ y, y ∈ W0 →
        (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)) (U : Set B) (c0 : R),
      GA.IsRegularSection (BA) I R {zr : GA.RegularZero (BA) I | zr.chart ∈ W0}
        (fun zr => τ zr.1.chart zr.2) ∧
      IsOpen N ∧ y0 ∈ N ∧ N ⊆ W0 ∧ IsOpen U ∧ x.val.1 ∈ U ∧
      ∀ (z : ↥(famZeros S)) (y : (BA).Regular I)
        (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base z))
        (hy : y.val ∉ (BA).charts.bd I) (hyW : y ∈ W0), y ∈ N → z.val.1 ∈ U →
        ∀ hzV : z.val.1 ∈ V, K z y p hy (c0 • τ y hyW) = σ.1 ⟨z.val.1, hzV⟩ := by
  classical
  have yv0 : cylPoint S φ hv I y0 = (x.val, 0) := foot_point_cyl I x y0 p0
  have hy0bd : y0.val ∉ (BA).charts.bd I :=
    not_bd_cyl I y0 (by rw [yv0]; exact ht0) (by rw [yv0]; exact ht1)
  obtain ⟨W0, τ, ψO, K', Γ, hW0, hy0W, hτ, hreg, hK'bd, hK'int, hres⟩ :=
    relief_data (BA) (R := R) hlines I x y0 p0 hy0bd
  -- the product structure around `y0`
  obtain ⟨m, P, hq0P, hP⟩ := exists_cylChart S φ I y0 x.val.1 x.val.2 ht0 ht1
    (congrArg Prod.fst yv0)
  have hzero : ∀ q ∈ P.source, q ∈ famSpace S φ I ↔
      cylFibreEq S φ (trivializationAt (VFC.Rn r) E x.val.1) I q = 0 :=
    fun q hq => mem_famSpace_iff_cylFibreEq S φ (trivializationAt (VFC.Rn r) E x.val.1) I q
      (hP q hq).2.1 (hP q hq).2.2.1
  obtain ⟨κ, hy0κ, M1, h0M1, ψ0, hψ0, h0ψ, hψs, heq0⟩ := product_of_chart
    (cylFibreEq S φ (trivializationAt (VFC.Rn r) E x.val.1) I) (famSpace S φ I)
    ((BA).charts.reg I) ((BA).reg_open I) P (fun q hq => (hP q hq).1) hzero y0 hq0P
  have hbase0 : ∀ z : M1, (ψ0 z).1.1 ∈ (trivializationAt (VFC.Rn r) E x.val.1).baseSet ∧
      (ψ0 z).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source ∧
      0 < ((ψ0 z).1.2 : ℝ) ∧ ((ψ0 z).1.2 : ℝ) < 1 := fun z => by
    have h := hP _ (hψs z)
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hxe : x.val.1 ∈ (trivializationAt (VFC.Rn r) E x.val.1).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val.1
  have hxe' : x.val.1 ∈ (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1
  obtain ⟨ρ, hρ, hball⟩ := exists_trans_radius κ y0 hy0κ M1.carrier M1.is_open' h0M1
    (interior K' ∩ W0) (isOpen_interior.inter hW0) ⟨hK'int, hy0W⟩
  obtain ⟨u0, hu0d⟩ : ∃ u0, u0 = κ y0 := ⟨_, rfl⟩
  have hκu0 : κ.symm u0 = y0 := by rw [hu0d]; exact κ.left_inv hy0κ
  rw [← hu0d] at hball
  have hmem : ∀ (v : VFC.Rn r) (q : VFC.Rn m), dist v 0 < ρ → dist q u0 < ρ →
      q ∈ κ.target ∧ (v, κ.symm q) ∈ M1 := fun v q hv hq =>
    ⟨(hball v q hv hq).1, (hball v q hv hq).2.1⟩
  have h00 : dist (0 : VFC.Rn r) 0 < ρ := by rw [dist_self]; exact hρ
  have hb1 : ball u0 ρ ⊆ κ.target := fun q hq => (hball 0 q h00 hq).1
  have hb2 : ∀ q ∈ ball u0 ρ, κ.symm q ∈ K' := fun q hq =>
    interior_subset (hball 0 q h00 hq).2.2.1
  have hu0 : u0 ∈ ball u0 (ρ / 2) := mem_ball_self (by linarith)
  obtain ⟨β, hβ⟩ := translate_class R κ K' u0 ρ hρ hb1 hb2 (GA.regDim (BA) I) Γ hu0
  obtain ⟨N, hNd⟩ : ∃ N : Set ((BA).Regular I),
      N = κ.source ∩ κ ⁻¹' ball u0 (ρ / 4) ∩ interior K' ∩ W0 := ⟨_, rfl⟩
  have hNo : IsOpen N := by
    rw [hNd]
    exact ((κ.continuousOn.isOpen_inter_preimage κ.open_source isOpen_ball).inter
      isOpen_interior).inter hW0
  have hy0N : y0 ∈ N := by
    rw [hNd]
    refine ⟨⟨⟨hy0κ, ?_⟩, hK'int⟩, hy0W⟩
    show κ y0 ∈ ball u0 (ρ / 4)
    rw [← hu0d]
    exact mem_ball_self (by linarith)
  have hNW : N ⊆ W0 := by
    rw [hNd]
    exact fun _ h => h.2
  -- the family in the preferred trivializations at `x`
  obtain ⟨f, hf⟩ := σ.2 (trivializationAt (VFC.Rn r) E x.val.1)
    (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1) ⟨x.val.1, hxV⟩ hxe hxe'
  rw [_root_.eventually_nhds_iff] at hf
  obtain ⟨t, ht, hto, hxt⟩ := hf
  obtain ⟨U, hU, hUt⟩ := isOpen_induced_iff.1 hto
  have hxU : x.val.1 ∈ U := by rw [← hUt] at hxt; exact hxt
  have hp : ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))) ∈ transDom r u0 ρ := by
    show ‖(0 : VFC.Rn r)‖ < ρ / 2
    rw [norm_zero]
    linarith
  obtain ⟨p00, hp00⟩ : ∃ p00 : transDom r u0 ρ,
      p00.val = ((0 : VFC.Rn r), (⟨u0, hu0⟩ : ball u0 (ρ / 2))) := ⟨⟨_, hp⟩, rfl⟩
  -- generators
  obtain ⟨eR⟩ := rankOne_model R r
  obtain ⟨eT, heT⟩ := exists_timeGen R
  obtain ⟨b2, hb2'⟩ := exists_crossClass R l u0 ρ hu0 hρ (GA.regDim (BA) I) β (eR 1) p00 hp00
  have hx0 : dist u0 u0 < ρ / 4 := by rw [dist_self]; linarith
  -- the class of the translated path is the value of the frame
  have hσβ : ∀ (w : VFC.Rn m) (hw : dist w u0 < ρ / 4) (z : ↥(famZeros S))
      (y : (BA).Regular I) (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base z))
      (hy : y.val ∉ (BA).charts.bd I) (hyW : y ∈ W0), y = κ.symm w →
      ∀ (σw : C(ball u0 (ρ / 2), (BA).Regular I)),
      (∀ q, σw q = κ.symm (q.val + (w - u0))) →
      ∀ mσ : Set.MapsTo σw {(⟨u0, hu0⟩ : ball u0 (ρ / 2))}ᶜ {y}ᶜ,
      HA.pointMap R (⟨u0, hu0⟩ : ball u0 (ρ / 2)) y (GA.regDim (BA) I) σw mσ β =
        (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (τ y hyW (ψO 1)) := by
    intro w hw z y p hy hyW hyeq σw hσw mσ
    subst hyeq
    have hwρ : dist w u0 < ρ := by linarith
    have hyK : κ.symm w ∈ K' := interior_subset (hball 0 w h00 hwρ).2.2.1
    have mK : Set.MapsTo (ContinuousMap.id ((BA).Regular I)) K'ᶜ {κ.symm w}ᶜ := by
      intro v hv hv1
      have e : v = κ.symm w := hv1
      exact hv (by rw [e]; exact hyK)
    exact (hβ w hw σw hσw mσ mK).trans (hres (κ.symm w) hyW z p hyK hy mK)
  -- the constant relating the family to the frame
  obtain ⟨c0, hc0⟩ := exists_smul_frame (R := R) (K x y0 p0 hy0bd) (τ y0 hy0W) (hτ y0 hy0W)
    (fibreTransport R n (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1) x.val.1 hxe').hom
    (orientationMap_bijective n _)
    (eR ≪≫ₗ (orientPoint R r
      ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ x.val.1 hxe)).symm)
    (f ((fibreTransport R r (trivializationAt (VFC.Rn r) E x.val.1) x.val.1 hxe).hom
      ((orientPoint R r ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ
        x.val.1 hxe)).symm (eR 1))))
  refine ⟨W0, N, τ, U, c0, hreg, hNo, hy0N, hNW, hU, hxU,
    fun z y p hy hyW hyN hzU hzV => ?_⟩
  rw [hNd] at hyN
  obtain ⟨⟨⟨hys, hyb⟩, -⟩, -⟩ := hyN
  have hmemU : (⟨z.val.1, hzV⟩ : V) ∈ t := by rw [← hUt]; exact hzU
  exact frame_point (R := R) (S := S) (hv := hv) l I x y0 p0 hy0bd z y p hy (K x y0 p0 hy0bd)
    (hK x y0 p0 hy0bd) (K z y p hy) (hK z y p hy) hxe hxe' M1 ψ0 hψ0 h0ψ
    (fun q => (hbase0 q).1) (fun q => (hbase0 q).2.1) heq0 κ u0 ρ hρ hmem hκu0 yv0 hys hyb hu0
    p00 hp00 β b2 eR hb2' (τ y0 hy0W) (τ y hyW) ψO eT heT
    (hσβ u0 hx0 x y0 p0 hy0bd hy0W hκu0.symm) (fun w hw h => hσβ w hw z y p hy hyW h) f c0 hc0
    (σ.1 ⟨z.val.1, hzV⟩) (ht _ hmemU)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont
end
