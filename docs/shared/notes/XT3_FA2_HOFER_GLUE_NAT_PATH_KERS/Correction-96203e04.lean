import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Basic
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
/-!
Pardon (C.13.22)–(C.13.24).  The fixed positive low weight is common to both
pieces.  We solve for the cross terms of **kernel vectors only**.  The input
norm below is the product Banach norm on the broken spaces, so the
order mismatch of the old arbitrary-neck-source estimate never arises.
-/
private theorem solve_near_identity {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (EZ : Z →L[ℝ] Z) (hEZ : ‖EZ‖ ≤ 1 / 2)
    (v₀ : Z) : ∃ u : Z, u + EZ u = v₀ := by
  let iterEZ : ℕ → (Z →L[ℝ] Z) := Nat.rec (ContinuousLinearMap.id ℝ Z)
    (fun _ prev => (-EZ).comp prev)
  have hiter_norm : ∀ n : ℕ, ‖iterEZ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [iterEZ, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      calc ‖iterEZ (n + 1)‖ = ‖(-EZ).comp (iterEZ n)‖ := rfl
        _ ≤ ‖-EZ‖ * ‖iterEZ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖EZ‖ * ‖iterEZ n‖ := by rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul hEZ ih (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']
  have hterm_le : ∀ n : ℕ, ‖iterEZ n v₀‖ ≤ (1 / 2 : ℝ) ^ n * ‖v₀‖ := fun n =>
    (iterEZ n).le_opNorm v₀ |>.trans (mul_le_mul_of_nonneg_right (hiter_norm n) (norm_nonneg v₀))
  have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖v₀‖) :=
    (summable_geometric_two).mul_right ‖v₀‖
  have hsum_v : Summable (fun n : ℕ => iterEZ n v₀) :=
    Summable.of_norm_bounded (fun n => (1 / 2 : ℝ) ^ n * ‖v₀‖) hsum_geom hterm_le
  let u : Z := ∑' n : ℕ, iterEZ n v₀
  have hs_tendsto : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, iterEZ i v₀) atTop (𝓝 u) :=
    hsum_v.hasSum.tendsto_sum_nat
  have htel : ∀ N : ℕ, (∑ i ∈ Finset.range N, iterEZ i v₀) +
      EZ (∑ i ∈ Finset.range N, iterEZ i v₀) = v₀ - iterEZ N v₀ := by
    intro N
    induction N with
    | zero =>
      change (0 : Z) + EZ 0 = v₀ - ContinuousLinearMap.id ℝ Z v₀
      simp only [map_zero, add_zero, ContinuousLinearMap.id_apply, sub_self]
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add]
      have hstep : EZ (iterEZ N v₀) = -(iterEZ (N + 1) v₀) := by
        change EZ (iterEZ N v₀) = -((-EZ) (iterEZ N v₀))
        simp only [ContinuousLinearMap.neg_apply, neg_neg]
      calc (∑ i ∈ Finset.range N, iterEZ i v₀) + iterEZ N v₀ +
            (EZ (∑ i ∈ Finset.range N, iterEZ i v₀) + EZ (iterEZ N v₀))
          = ((∑ i ∈ Finset.range N, iterEZ i v₀) +
              EZ (∑ i ∈ Finset.range N, iterEZ i v₀)) +
            iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [hstep]; abel
        _ = (v₀ - iterEZ N v₀) + iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [ih]
        _ = v₀ - iterEZ (N + 1) v₀ := by abel
  have hterm_zero : Tendsto (fun N : ℕ => iterEZ N v₀) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hterm_le
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v₀‖))
  have hEZu : u + EZ u = v₀ :=
    tendsto_nhds_unique
      ((hs_tendsto.add ((EZ.continuous.tendsto u).comp hs_tendsto)).congr htel)
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hterm_zero)
  exact ⟨u,hEZu⟩

private theorem zero_form {p' q' : FloerEnd T} {d : ℝ} (D : FloerModelledDatum T p' q' k d) :
    D.tgt.rel 0 0 := by
  obtain ⟨η,hη⟩ := D.tgt.isRealization.exists_rep 0
  simpa only [zero_smul] using (D.tgt.isRealization.rel_smul (0:ℝ) _ _ hη)

theorem correct_pair {X Y W V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace Y] [CompleteSpace V]
    (A₀ A : X →L[ℝ] Y) (B₀ B : W →L[ℝ] V) (Q : Y →L[ℝ] X) (R : V →L[ℝ] W)
    (hq : ∀ y, A₀ (Q y) = y) (hr : ∀ v, B₀ (R v) = v)
    (E : W →L[ℝ] Y) (F : X →L[ℝ] V)
    (hA : ‖A - A₀‖ * ‖Q‖ ≤ 1/4) (hB : ‖B - B₀‖ * ‖R‖ ≤ 1/4)
    (hE : ‖E‖ * ‖R‖ ≤ 1/4) (hF : ‖F‖ * ‖Q‖ ≤ 1/4)
    {ε : ℝ}
    (hsmall : 2 * max ‖Q‖ ‖R‖ * max ‖E‖ ‖F‖ ≤ ε)
    (x : X) (w : W) (hx : A x = 0) (hw : B w = 0) :
    ∃ x' w', A x' + E w' = 0 ∧ B w' + F x' = 0 ∧
      ‖(x' - x, w' - w)‖ ≤ ε * ‖(x,w)‖ := by
  let q := Q.comp (ContinuousLinearMap.fst ℝ Y V)
  let r := R.comp (ContinuousLinearMap.snd ℝ Y V)
  let H : (Y × V) →L[ℝ] (Y × V) :=
    (((A - A₀).comp q) + E.comp r).prod (((B - B₀).comp r) + F.comp q)
  have hH : ‖H‖ ≤ 1/2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    have hq' : ‖q z‖ ≤ ‖Q‖ * ‖z‖ := (Q.le_opNorm z.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
    have hr' : ‖r z‖ ≤ ‖R‖ * ‖z‖ := (R.le_opNorm z.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    have bound {D C : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
        [NormedAddCommGroup C] [NormedSpace ℝ C] (L : D →L[ℝ] C) {a : D} {M : ℝ}
        (ha : ‖a‖ ≤ M * ‖z‖) (hL : ‖L‖ * M ≤ 1/4) : ‖L a‖ ≤ (1/4 : ℝ) * ‖z‖ := by
      refine (L.le_opNorm a).trans ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL (norm_nonneg z)
    change max ‖(A - A₀) (q z) + E (r z)‖ ‖(B - B₀) (r z) + F (q z)‖ ≤ _
    refine max_le ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
    · linarith [bound (A - A₀) hq' hA, bound E hr' hE]
    · linarith [bound (B - B₀) hr' hB, bound F hq' hF]
  obtain ⟨z,hz⟩ := solve_near_identity H hH (-(E w),-(F x))
  refine ⟨x + Q z.1,w + R z.2,?_,?_,?_⟩
  · have h := congrArg Prod.fst hz
    change z.1 + (A (Q z.1) - A₀ (Q z.1) + E (R z.2)) = -(E w) at h
    rw [hq] at h
    rw [map_add,hx,zero_add,map_add]
    rw [← neg_neg (E w),← h]; abel
  · have h := congrArg Prod.snd hz
    change z.2 + (B (R z.2) - B₀ (R z.2) + F (Q z.1)) = -(F x) at h
    rw [hr] at h
    rw [map_add,hw,zero_add,map_add]
    rw [← neg_neg (F x),← h]; abel
  · rw [add_sub_cancel_left,add_sub_cancel_left]
    have prod_bd {X W Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        [NormedAddCommGroup V] [NormedSpace ℝ V] (D : X →L[ℝ] Y) (C : W →L[ℝ] V)
        (a : X) (b : W) : max ‖D a‖ ‖C b‖ ≤ max ‖D‖ ‖C‖ * max ‖a‖ ‖b‖ :=
      max_le ((D.le_opNorm a).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
          (norm_nonneg _) (le_trans (norm_nonneg D) (le_max_left _ _))))
        ((C.le_opNorm b).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
          (norm_nonneg _) (le_trans (norm_nonneg D) (le_max_left _ _))))
    have hRhs : ‖(-(E w),-(F x))‖ ≤ max ‖E‖ ‖F‖ * ‖(x,w)‖ := by
      change max ‖-(E w)‖ ‖-(F x)‖ ≤ _ * max ‖x‖ ‖w‖
      rw [norm_neg,norm_neg,max_comm ‖x‖]; exact prod_bd E F w x
    have hz' : ‖z‖ ≤ 2 * (max ‖E‖ ‖F‖ * ‖(x,w)‖) := by
      have ht := norm_sub_le (z + H z) (H z)
      rw [add_sub_cancel_right,hz] at ht
      linarith [(H.le_opNorm z).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg z))]
    refine (prod_bd Q R z.1 z.2).trans ?_
    change max ‖Q‖ ‖R‖ * ‖z‖ ≤ _
    refine (mul_le_mul_of_nonneg_left hz' (le_trans (norm_nonneg Q) (le_max_left _ _))).trans ?_
    convert mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x,w)) using 1
    ring

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff
variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)
private theorem sum_pieces {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (a b d e f g y : E)
    (h : a + b - e = part true t • y)
    (h' : d + f - g = part false t • y) :
    (a + d) + ((b - g) + (f - e)) = y := by
  calc
    _ = (a + b - e) + (d + f - g) := by abel
    _ = y := by
      rw [h,h',← add_smul]
      have he : part true t + part false t = 1 := by
        change stepUp 0 t + (1 - stepUp 0 t) = 1; ring
      rw [he,one_smul]
theorem glue_coupled (s : unitInterval)
    {δ' : ℝ} (D : FloerModelledDatum T p r k δ') (G : FloerModelledDatum T p r k d)
    (hG : G.stage.map = D.stage.map) (hG' : G.stage.path = D.stage.path)
    (c L : ℝ) (hc : 2 ≤ c) (hL : c+4 ≤ L)
    (hL₁ : U.R_supp + 3 ≤ L) (hL₂ : U'.R_supp + 3 ≤ L)
    (hm : ShiftMap V.D.stage.map D.stage.map true c L)
    (hm' : ShiftMap Z.D.stage.map D.stage.map false c L)
    (hm₁ : (F.stage (γ s)).map = V.D.stage.map)
    (hm₂ : (F'.stage (γ s)).map = Z.D.stage.map)
    (hp : ShiftPath (F.stage (γ s)).path D.stage.path true c L)
    (hp' : ShiftPath (F'.stage (γ s)).path D.stage.path false c L)
    (hov : Overlap (V.σ s) (Z.σ s) c L true)
    (R : ℕ) (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R)
    {E : V.D.Y →L[ℝ] Z.D.Y} {E' : Z.D.Y →L[ℝ] V.D.Y}
    (hE : IsCross V.D Z.D true c L E) (hE' : IsCross Z.D V.D false c L E')
    (x : Aux U.n × V.D.W) (x' : Aux U'.n × Z.D.W)
    (hx : V.diag s x - E' (Z.off s x') = 0) (hx' : Z.diag s x' - E (V.off s x) = 0)
    (M : Aux (U.n + U'.n) →ₗ[ℝ] G.Y)
    (hM : ∀ a a' θ θ', (F.tgt (γ s)).rel (F.Ψ (γ s) (U.L a)) θ →
      (F'.tgt (γ s)).rel (F'.Ψ (γ s) (U'.L a')) θ' →
      G.tgt.rel (M (Fin.append a a')) (cutSum (T := T) L θ θ'))
    (ξ ξ' : PlaneCoord → T.E) (hξ : V.D.src.rel x.2 ξ) (hξ' : Z.D.src.rel x'.2 ξ') :
    ∃ w : G.W, M (Fin.append x.1 x'.1) + G.op w = 0 ∧
      G.src.rel w (fun y => collar true c (y 1) • ξ (y - axial true L) +
        collar false c (y 1) • ξ' (y - axial false L)) := by
  let η : Form T := 0
  have hζ : V.D.tgt.rel 0 η := (zero_form V.D)
  have hζ' : Z.D.tgt.rel 0 η := (zero_form Z.D)
  have hv : ∀ y, wide true L (V.σ s) η y = part true (y 1) • η y := by
    intro y; simp [wide,push,η]
  have hv' : ∀ y, wide false L (Z.σ s) η y = part false (y 1) • η y := by
    intro y; simp [wide,push,η]
  obtain ⟨α,hα⟩ := V.D.tgt.isRealization.exists_rep (V.A s x.2)
  obtain ⟨α',hα'⟩ := Z.D.tgt.isRealization.exists_rep (Z.A s x'.2)
  obtain ⟨κ,hκ⟩ := V.D.tgt.isRealization.exists_rep (V.K s x.2)
  obtain ⟨κ',hκ'⟩ := Z.D.tgt.isRealization.exists_rep (Z.K s x'.2)
  obtain ⟨β,hβ,hβr,hsβ⟩ := V.stab s x.1
  obtain ⟨β',hβ',hβr',hsβ'⟩ := Z.stab s x'.1
  have hr := wide_diag V s true c L hc hL₁ x _ _ hx α β κ' η η hα hβ hsβ
    (hE' _ _ hκ') hζ hv
  have hr' := wide_diag Z s false c L hc hL₂ x' _ _ hx' α' β' κ η η hα' hβ' hsβ'
    (hE _ _ hκ) hζ' hv'
  obtain ⟨A,_,hA,_,_⟩ := mkEndConstNormChoice V.D R hs
    (G.src.choice.tube true) (V.D.src.choice.tube false)
  obtain ⟨B,_,_,hB,_⟩ := mkEndConstNormChoice Z.D R hs'
    (Z.D.src.choice.tube true) (G.src.choice.tube false)
  obtain ⟨w,hw⟩ := source_shift V.D G true c L hc (by linarith) rfl A
    (heq_of_eq hA) (by rw [hG]; exact hm) hξ
  obtain ⟨w',hw'⟩ := source_shift Z.D G false c L hc (by linarith) rfl B
    (heq_of_eq hB) (by rw [hG]; exact hm') hξ'
  have hu := cut_output V s G true c L hc hL
    (by rw [V.map,hm₁,hG]; exact hm)
    (by rw [V.path,hG']; exact hp) (Z.σ s) hov _ ξ hξ α κ hα hκ w hw
  have hu' := cut_output Z s G false c L hc hL
    (by rw [Z.map,hm₂,hG]; exact hm')
    (by rw [Z.path,hG']; exact hp') (V.σ s) (fun y hy => (hov y hy).symm)
    _ ξ' hξ' α' κ' hα' hκ' w' hw'
  refine ⟨w+w',?_,G.src.isRealization.rel_add _ _ _ _ hw hw'⟩
  refine G.tgt.rel_injective ?_ (zero_form G)
  rw [map_add]
  refine targetModel_rel_of_ae _ (G.tgt.isRealization.rel_add _ _ _ _
    (hM _ _ _ _ hβr hβr') (G.tgt.isRealization.rel_add _ _ _ _ hu hu')) ?_
  filter_upwards [hr,hr'] with y hy hy'
  have e : y + !₂[0,L] = y - axial false L := by
    ext i; fin_cases i <;> simp [axial,orient,sub_eq_add_neg]
  simp only [Pi.add_apply,cutSum,e]
  exact sum_pieces (y 1) _ _ _ _ _ _ (η y) hy hy'

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
