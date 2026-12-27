import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Assembly
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Basic

/-!
# Finite dimensionality of the cokernel of the weighted cylindrical operator

A bounded sequence of the weighted target has, after passing to differences, elements within
distance one of the image of the operator (the parametrix); hence the cokernel is finite
dimensional by the Riesz lemma (Pardon, arXiv:1309.2370v6, Lemma B.5.2 and C.4;
Lockhart–McOwen 1985).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped ENNReal Topology ContDiff Manifold Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

/-- Triples of a source, a target and the relation of weak image. -/
def goodPairs (hD : D.Admissible k δb δm)
    (h0 : IsWeakImage D δb δm (0 : SrcTuple D) (0 : TgtTuple D)) :
    AddSubmonoid (SrcTuple D × TgtTuple D) where
  carrier := {p | p.1 ∈ srcSections D k δb δm ∧ p.2 ∈ tgtSections D k δb δm ∧
    IsWeakImage D δb δm p.1 p.2}
  add_mem' := fun {p q} hp hq =>
    ⟨(ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.srcData hD).add_mem _ _ hp.1 hq.1,
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.tgtData hD).add_mem _ _ hp.2.1 hq.2.1,
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakImage_add hD hp.2.2 hq.2.2⟩
  zero_mem' :=
    ⟨(ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.srcData hD).zero_mem,
      (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.tgtData hD).zero_mem, h0⟩

set_option maxHeartbeats 8000000 in
/-- **The parametrix**: in a bounded sequence of the target there are two elements whose
difference lies within distance one of the image. -/
theorem approx (hD : D.Admissible k δb δm) (M : ℝ) (η : ℕ → TgtTuple D)
    (hη : ∀ n, η n ∈ tgtSections D k δb δm) (hM : ∀ n, tgtNorm D k δb δm (η n) ≤ M) :
    ∃ i j : ℕ, ∃ s ∈ srcSections D k δb δm, ∃ θ ∈ tgtSections D k δb δm,
      i ≠ j ∧ IsWeakImage D δb δm s θ ∧ tgtNorm D k δb δm (η i - η j - θ) < 1 := by
  have hk6 : 6 ≤ k := hD.order
  have hk1 : 1 ≤ k - 1 := by omega
  have hk2 : 2 ≤ k := by omega
  -- the collars
  have hgl := fun e => exists_gluing' hD e
  choose w ε hg hfr using hgl
  -- the discs of the compact part
  obtain ⟨nc, a, x, r, hr, hcore, hav, hsolve, hcov⟩ := core_balls (ι := ι) hD hg hfr
  have hxt : ∀ j, closedBall (x j) (r j) ⊆ (D.S.chart (a j)).target := fun j y hy =>
    (D.S.relCompact_core (a j)).2 (subset_closure (hcore j hy).1)
  -- the far ends
  set εf : ℝ := 1 / (4 * ((Fintype.card D.E : ℝ) + 1)) with hεf
  have εf0 : 0 < εf := by positivity
  have hfar := fun e => far_end hD e M εf εf0 (w e + 1)
  choose T hT hfar using hfar
  have hfar' := fun e => hfar e η hη hM
  choose sf hsf P Q hfi hP hQ using hfar'
  -- the discs of the ends
  have hmid := fun e => mid_balls (ι := ι) hD e (hg e) (T e)
  choose nm y ρ hρ hρ8 hρε hρU hbc hmsolve hmcov using hmid
  set near : (e : D.E) → Fin (nm e) → Prop := fun e l =>
    (D.endData e).region.distance (y e l) ≤ w e + ε e / 4 with hnear
  have hτ : ∀ (e : D.E) (l : Fin (nm e)), ∃ τ : PlaneCoord → PlaneCoord, near e l →
      BallChart D e (y e l) (ρ e l) τ ∧
        ball (y e l) (ρ e l) ⊆ (D.endData e).region.extCollarStrip (w e) (ε e) := by
    intro e l
    by_cases h : near e l
    · obtain ⟨τ, h1⟩ := hbc e l h
      exact ⟨τ, fun _ => h1⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose τ hτ using hτ
  have hpos : ∀ (e : D.E) (l : Fin (nm e)), ∀ z ∈ ball (y e l) (ρ e l),
      0 < (D.endData e).region.distance z := by
    intro e l z hz
    have h1 : w e / 8 < (D.endData e).region.distance z := hρU e l (ball_subset_closedBall hz)
    have := (hg e).w_pos
    linarith
  have hstrip : ∀ (e : D.E) (l : Fin (nm e)),
      closedBall (y e l) (ρ e l) ⊆ (D.endData e).region.strip := by
    intro e l z hz
    rw [strip_eq]
    have h1 : w e / 8 < (D.endData e).region.distance z := hρU e l hz
    have := (hg e).w_pos
    show 0 < (D.endData e).region.distance z
    linarith
  have hfarball : ∀ (e : D.E) (l : Fin (nm e)), ¬near e l →
      ∀ z ∈ closedBall (y e l) (3 * ρ e l / 4), w e < (D.endData e).region.distance z := by
    intro e l h z hz
    have h1 : w e + ε e / 4 < (D.endData e).region.distance (y e l) := not_le.1 h
    rw [mem_closedBall, dist_eq_norm] at hz
    have h2 := (abs_le.1 ((dist_lip e z (y e l)).trans hz)).1
    have h3 := hρε e l
    have h4 := hρ e l
    have h5 := (hg e).ε_pos
    linarith
  -- the data in the discs of the compact part
  have hcsmall : ∀ j (z : PlaneCoord), z ∉ closedBall (x j) (r j / 2) →
      coreCut D w ε a x r j z = 0 := fun j z hz => coreCut_zero hr hxt j hz
  have hhalf : ∀ j, closedBall (x j) (r j / 2) ⊆ D.puncturedCore (a j) := fun j =>
    (closedBall_subset_closedBall (by linarith [hr j])).trans (hcore j)
  set fc : Fin nc → ℕ → PlaneCoord → ι → ℝ := fun j n z =>
    coreCut D w ε a x r j z • (η n).1 (a j) z with hfc
  have hcnorm : ∀ n (b : D.A), chartSobolevNormVec (D.puncturedCore b) (k - 1) 2 ((η n).1 b) ≤
      M ∧ ∀ e, endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm (η n) e) ≤
      M := by
    intro n b
    have h1 := hM n
    unfold tgtNorm CylindricalEllipticData.puncturedSobolevNorm at h1
    have n1 : ∀ c : D.A, 0 ≤ chartSobolevNormVec (D.puncturedCore c) (k - 1) 2 ((η n).1 c) :=
      fun c => cnorm_nonneg _ _ _
    have n2 : ∀ e : D.E, 0 ≤ endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D δb δm (η n) e) := fun e =>
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_nonneg _ _ _
    refine ⟨?_, fun e => ?_⟩
    · have h2 := Finset.single_le_sum (f := fun c =>
        chartSobolevNormVec (D.puncturedCore c) (k - 1) 2 ((η n).1 c)) (fun c _ => n1 c)
        (Finset.mem_univ b)
      have h3 := Finset.sum_nonneg (s := (Finset.univ : Finset D.E)) fun e _ => n2 e
      linarith
    · have h2 := Finset.single_le_sum (f := fun e => endSobolevNormVec (D.endData e).region
        (k - 1) (tgtWeighted D δb δm (η n) e)) (fun e _ => n2 e) (Finset.mem_univ e)
      have h3 := Finset.sum_nonneg (s := (Finset.univ : Finset D.A)) fun c _ => n1 c
      linarith
  have hfcs : ∀ j, ∃ Mj : ℝ, ∀ n, IsChartSobolevVec univ (k - 1) 2 (fc j n) ∧
      chartSobolevNormVec univ (k - 1) 2 (fc j n) ≤ Mj := by
    intro j
    obtain ⟨C, C0, h⟩ := smooth_cut (ι := ι) (isOpen_puncturedCore hD (a j))
      (isCompact_closedBall (x j) (r j / 2)) (hhalf j) (k - 1) hk1
      (coreCut_contDiff hD hg hfr hr hxt j) (hcsmall j)
    refine ⟨C * M, fun n => ?_⟩
    have h1 := h ((η n).1 (a j)) ((hη n).1.2 (a j))
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left (hcnorm n (a j)).1 C0)⟩
  choose Mc hfcs using hfcs
  have hfc0 : ∀ j n, ∀ z ∉ closedBall (x j) (r j / 2), fc j n z = 0 := fun j n z hz => by
    show coreCut D w ε a x r j z • (η n).1 (a j) z = 0
    rw [hcsmall j z hz, zero_smul]
  have hlc := fun j => local_piece (D.op (a j)) (isOpen_puncturedCore hD (a j))
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.smoothElliptic_mono
      (hD.core_elliptic (a j)) fun z hz => (D.S.relCompact_core (a j)).2 (subset_closure hz.1))
    (x j) (hr j) (hcore j) (hsolve j) k hk2 (Mc j) (fc j) (hfc0 j)
    (fun n => (hfcs j n).1) (fun n => (hfcs j n).2)
  choose vc Rc Gc vc0 Rc0 Gc0 hGc hceq hRcs hRcc using hlc
  -- the data in the discs of the ends
  set fm : (e : D.E) → Fin (nm e) → ℕ → PlaneCoord → ι → ℝ := fun e l n z =>
    midCut D e (w e) (T e) (y e) (ρ e) l z • (η n).2 e z with hfm
  have hfms : ∀ (e : D.E) (l : Fin (nm e)), ∃ Mm : ℝ, ∀ n,
      IsChartSobolevVec univ (k - 1) 2 (fm e l n) ∧
        chartSobolevNormVec univ (k - 1) 2 (fm e l n) ≤ Mm := by
    intro e l
    set om : PlaneCoord → ℝ := fun z => midCut D e (w e) (T e) (y e) (ρ e) l z *
      Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance z) with hom
    have homs : ContDiff ℝ ∞ om := (midCut_contDiff (hρ e) (hρ8 e) l).mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_distance e)))
    have hom0 : ∀ z ∉ closedBall (y e l) (ρ e l / 2), om z = 0 := fun z hz => by
      show midCut D e (w e) (T e) (y e) (ρ e) l z * _ = 0
      rw [midCut_zero (hρ e) l hz, zero_mul]
    obtain ⟨C, C0, h⟩ := smooth_cut (ι := ι) (U := ball (y e l) (ρ e l)) isOpen_ball
      (isCompact_closedBall (y e l) (ρ e l / 2))
      (closedBall_subset_ball (by linarith [hρ e l])) (k - 1) hk1 homs hom0
    obtain ⟨M1, M10, h1⟩ := end_ball (ι := ι) e hk1 (hstrip e l)
    refine ⟨C * (M1 * M), fun n => ?_⟩
    have h2 := h1 _ ((hη n).2.1 e)
    have h3 := h _ h2.1
    have e1 : fm e l n = fun z => om z • tgtWeighted D δb δm (η n) e z := by
      funext z
      show midCut D e (w e) (T e) (y e) (ρ e) l z • (η n).2 e z =
        om z • (Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) • (η n).2 e z)
      rw [smul_smul]
      congr 1
      show _ = midCut D e (w e) (T e) (y e) (ρ e) l z * _ * _
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [e1]
    refine ⟨h3.1, h3.2.trans (mul_le_mul_of_nonneg_left (h2.2.trans
      (mul_le_mul_of_nonneg_left ((hcnorm n (D.endData e).chartIdx).2 e) M10)) C0)⟩
  choose Mm hfms using hfms
  have hfm0 : ∀ (e : D.E) (l : Fin (nm e)) n, ∀ z ∉ closedBall (y e l) (ρ e l / 2),
      fm e l n z = 0 := fun e l n z hz => by
    show midCut D e (w e) (T e) (y e) (ρ e) l z • (η n).2 e z = 0
    rw [midCut_zero (hρ e) l hz, zero_smul]
  have hlm := fun (e : D.E) (l : Fin (nm e)) => local_piece (D.endData e).op
    (D.endData e).region.isOpen_strip
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.end_smooth hD e)
    (y e l) (hρ e l) (hstrip e l) (hmsolve e l) k hk2 (Mm e l) (fm e l) (hfm0 e l)
    (fun n => (hfms e l n).1) (fun n => (hfms e l n).2)
  choose vm Rm Gm vm0 Rm0 Gm0 hGm hmeq hRms hRmc using hlm
  have h34 : ∀ (c : PlaneCoord) (s : ℝ), 0 < s →
      ∀ z ∉ closedBall c (3 * s / 4), z ∉ closedBall c (s / 2) := fun c s hs z hz h =>
    hz (closedBall_subset_closedBall (by linarith) h)
  have hcsum0 : ∀ j n, ∀ z ∉ closedBall (x j) (3 * r j / 4), (fc j n + Rc j n) z = 0 := by
    intro j n z hz
    rw [Pi.add_apply, hfc0 j n z (h34 _ _ (hr j) z hz), Rc0 j n z hz, add_zero]
  have hmsum0 : ∀ e l n, ∀ z ∉ closedBall (y e l) (3 * ρ e l / 4),
      (fm e l n + Rm e l n) z = 0 := by
    intro e l n z hz
    rw [Pi.add_apply, hfm0 e l n z (h34 _ _ (hρ e l) z hz), Rm0 e l n z hz, add_zero]
  have hvcs : ∀ j n, IsChartSobolevVec univ k 2 (vc j n) := fun j n i => ⟨_, hGc j n i⟩
  have hvms : ∀ e l n, IsChartSobolevVec univ k 2 (vm e l n) := fun e l n i =>
    ⟨_, hGm e l n i⟩
  -- the sources
  set sc : Fin nc → ℕ → SrcTuple D := fun j n =>
    (chartSection D (a j) D.src (vc j n), 0, fun e => pull D e (w e) (ε e) (a j) D.src
      (D.endData e).srcFrame (D.endWeight δb δm e) (vc j n)) with hsc
  set sm : ((e : D.E) × Fin (nm e)) → ℕ → SrcTuple D := fun q n =>
    (if near q.1 q.2 then chartSection D (D.endData q.1).chartIdx D.src
        (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).srcFrame
          (vm q.1 q.2 n)) else 0, 0,
      Pi.single q.1 (per fun z => Real.exp (D.endWeight δb δm q.1 *
        (D.endData q.1).region.distance z) • vm q.1 q.2 n z)) with hsm
  have hsmn : ∀ q n, near q.1 q.2 → sm q n =
      (chartSection D (D.endData q.1).chartIdx D.src
        (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).srcFrame
          (vm q.1 q.2 n)), 0,
      Pi.single q.1 (per fun z => Real.exp (D.endWeight δb δm q.1 *
        (D.endData q.1).region.distance z) • vm q.1 q.2 n z)) := fun q n h => by
    simp only [hsm, if_pos h]
  have hsmf : ∀ q n, ¬near q.1 q.2 → sm q n =
      (0, 0, Pi.single q.1 (per fun z => Real.exp (D.endWeight δb δm q.1 *
        (D.endData q.1).region.distance z) • vm q.1 q.2 n z)) := fun q n h => by
    simp only [hsm, if_neg h]
  have hscm : ∀ j n, sc j n ∈ srcSections D k δb δm := fun j n =>
    (core_source hD hg (a j) (hr j) (hcore j) (hav j) (vc0 j n) (hvcs j n) rfl).1
  have hsmm : ∀ q n, sm q n ∈ srcSections D k δb δm := by
    intro q n
    by_cases h : near q.1 q.2
    · exact (near_source hD hg q.1 (hρ _ _) (hρ8 _ _) (hτ _ _ h).1 (hτ _ _ h).2 (hpos _ _)
        (vm0 _ _ n) (hvms _ _ n) (hsmn q n h)).1
    · exact (far_source hD hg q.1 (hρ _ _) (hρ8 _ _) (hfarball _ _ h) (vm0 _ _ n)
        (hvms _ _ n) (hsmf q n h)).1
  -- their images
  obtain ⟨Cw, -, hWB⟩ := weakImageBound ι D k δb δm hD
  have hWB' : ∀ s : SrcTuple D, ∃ θ : TgtTuple D, s ∈ srcSections D k δb δm →
      θ ∈ tgtSections D k δb δm ∧ IsWeakImage D δb δm s θ := by
    intro s
    by_cases h : s ∈ srcSections D k δb δm
    · obtain ⟨θ, h1, h2, -⟩ := hWB s h
      exact ⟨θ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Θ hΘ using hWB'
  have h00 : IsWeakImage D δb δm (0 : SrcTuple D) (0 : TgtTuple D) := by
    have h1 := (hΘ 0 (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.srcData hD).zero_mem).2
    have h2 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakImage_smul 0 h1
    rwa [zero_smul, zero_smul] at h2
  set p : ℕ → SrcTuple D × TgtTuple D := fun n =>
    (∑ j, (sc j n, Θ (sc j n))) + (∑ q, (sm q n, Θ (sm q n))) +
      ∑ e, (sf e n, Θ (sf e n)) with hp
  have hgood : ∀ n, p n ∈ goodPairs hD h00 := by
    intro n
    refine add_mem (add_mem (sum_mem fun j _ => ?_) (sum_mem fun q _ => ?_))
      (sum_mem fun e _ => ?_)
    · exact ⟨hscm j n, hΘ _ (hscm j n)⟩
    · exact ⟨hsmm q n, hΘ _ (hsmm q n)⟩
    · exact ⟨hsf e n, hΘ _ (hsf e n)⟩
  have hθ1 : ∀ n (b : D.A) (z : PlaneCoord), (p n).2.1 b z =
      (∑ j, (Θ (sc j n)).1 b z) + (∑ q, (Θ (sm q n)).1 b z) + ∑ e, (Θ (sf e n)).1 b z := by
    intro n b z
    simp only [hp, Prod.snd_add, Prod.snd_sum, Prod.fst_add, Prod.fst_sum, Pi.add_apply,
      Finset.sum_apply]
  have hθ2 : ∀ n (e : D.E) (z : PlaneCoord), (p n).2.2 e z =
      (∑ j, (Θ (sc j n)).2 e z) + (∑ q, (Θ (sm q n)).2 e z) + ∑ e', (Θ (sf e' n)).2 e z := by
    intro n e z
    simp only [hp, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
  -- the errors
  set A : D.A → ℕ → PlaneCoord → ι → ℝ := fun b n =>
    (∑ j, chartSection D (a j) D.tgt (Rc j n) b) +
      ∑ q : (e : D.E) × Fin (nm e), if near q.1 q.2 then
        chartSection D (D.endData q.1).chartIdx D.tgt
          (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).tgtFrame
            (Rm q.1 q.2 n)) b else 0 with hA
  set B : D.E → ℕ → PlaneCoord → ι → ℝ := fun e n =>
    (∑ j, pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame (D.endWeight δb δm e)
      (Rc j n)) +
      (∑ l, per fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
        Rm e l n z) + Q e n with hB
  -- the images of the pieces
  have hcid := fun j n => core_identify hD hg (a j) (hr j) (hcore j) (hav j) (vc0 j n)
    (hcsum0 j n) (hGc j n) (hceq j n) (s := sc j n) rfl (hΘ _ (hscm j n)).1
    (hΘ _ (hscm j n)).2
  have hnid := fun (q : (e : D.E) × Fin (nm e)) n (h : near q.1 q.2) =>
    near_identify hD hg q.1 (hρ _ _) (hρ8 _ _) (hτ _ _ h).1 (hτ _ _ h).2 (hpos _ _)
      (vm0 _ _ n) (hmsum0 _ _ n) (hGm _ _ n) (Gm0 _ _ n) (hmeq _ _ n) (hsmn q n h)
      (hΘ _ (hsmm q n)).1 (hΘ _ (hsmm q n)).2
  have hfid := fun (q : (e : D.E) × Fin (nm e)) n (h : ¬near q.1 q.2) =>
    far_identify hD hg q.1 (hρ _ _) (hρ8 _ _) (hfarball _ _ h) (vm0 _ _ n) (hmsum0 _ _ n)
      (hGm _ _ n) (Gm0 _ _ n) (hmeq _ _ n) (hsmf q n h) (hΘ _ (hsmm q n)).2
  have heid := fun e n => hfi e n (Θ (sf e n)) (hΘ _ (hsf e n)).2
  -- the data glue to the given element on the charts
  have hchc : ∀ n (b : D.A) j, ∀ᵐ z ∂volume.restrict (D.puncturedTarget b),
      chartSection D (a j) D.tgt (fc j n) b z =
        coreWt D w ε a x r j ((D.S.chart b).symm z) • (η n).1 b z := by
    intro n b j
    have o1 := isOpen_puncturedOverlap hD b (a j)
    have h1 := (hη n).1.1 b (a j)
    have h2 := (ae_restrict_iff' o1.measurableSet).1 h1
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem (isOpen_punctured hD b).measurableSet]
      with z k1 hz
    set p0 := (D.S.chart b).symm z with hp0
    have hpb : p0 ∈ (D.S.chart b).source := (D.S.chart b).map_target hz.1
    by_cases hpa : p0 ∈ (D.S.chart (a j)).source
    · have hzo : z ∈ D.puncturedOverlap b (a j) := ⟨mem_overlap.2 ⟨hz.1, hpa⟩, hz.2⟩
      have k2 := k1 hzo
      have k3 : D.tgt.trans (a j) b p0 * D.tgt.trans b (a j) p0 = 1 := by
        rw [D.tgt.trans_comp b (a j) b p0 hpb hpa hpb, D.tgt.trans_self b p0 hpb]
      unfold chartSection
      rw [if_pos hpa]
      show D.tgt.trans (a j) b p0 *ᵥ (coreCut D w ε a x r j (D.S.chart (a j) p0) •
        (η n).1 (a j) (D.S.chart (a j) p0)) = _
      rw [coreCut_chart hr j hpa, k2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, k3,
        Matrix.one_mulVec]
    · unfold chartSection
      rw [if_neg hpa, coreWt_zero hr j fun h => absurd h hpa, zero_smul]
  set wm : (e : D.E) → Fin (nm e) → D.Surf → ℝ := fun e l p0 =>
    if p0 ∈ (D.S.chart (D.endData e).chartIdx).source ∧
        D.S.chart (D.endData e).chartIdx p0 ∈ (D.endData e).change '' ball (y e l) (ρ e l) then
      midCut D e (w e) (T e) (y e) (ρ e) l (τ e l (D.S.chart (D.endData e).chartIdx p0)) else 0
    with hwm
  have hchm : ∀ n (b : D.A) e l, near e l → ∀ᵐ z ∂volume.restrict (D.puncturedTarget b),
      chartSection D (D.endData e).chartIdx D.tgt
        (push D e (y e l) (ρ e l) (τ e l) (D.endData e).tgtFrame (fm e l n)) b z =
        wm e l ((D.S.chart b).symm z) • (η n).1 b z := by
    intro n b e l hn
    set c := (D.endData e).chartIdx with hc
    have h1 := ae_push hD e (hg e) (hτ e l hn).1 (hτ e l hn).2 (hpos e l) ((hη n).2.2 e)
    have h2 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.ae_pullback_change
      hD b c h1
    have o1 := isOpen_puncturedOverlap hD b c
    have h3 := (hη n).1.1 b c
    have h4 := (ae_restrict_iff' o1.measurableSet).1 h2
    have h5 := (ae_restrict_iff' o1.measurableSet).1 h3
    filter_upwards [ae_restrict_of_ae h4, ae_restrict_of_ae h5,
      ae_restrict_mem (isOpen_punctured hD b).measurableSet] with z k4 k5 hz
    set p0 := (D.S.chart b).symm z with hp0
    have hpb : p0 ∈ (D.S.chart b).source := (D.S.chart b).map_target hz.1
    by_cases hpc : p0 ∈ (D.S.chart c).source
    · have hzo : z ∈ D.puncturedOverlap b c := ⟨mem_overlap.2 ⟨hz.1, hpc⟩, hz.2⟩
      have m1 := k4 hzo
      have m2 := k5 hzo
      have hch : D.S.change b c z = D.S.chart c p0 := rfl
      rw [hch] at m1
      have k3 : D.tgt.trans c b p0 * D.tgt.trans b c p0 = 1 := by
        rw [D.tgt.trans_comp b c b p0 hpb hpc hpb, D.tgt.trans_self b p0 hpb]
      unfold chartSection
      rw [if_pos hpc]
      by_cases hmem : D.S.chart c p0 ∈ (D.endData e).change '' ball (y e l) (ρ e l)
      · obtain ⟨-, -, t1, t2⟩ := m1 hmem
        have e1 : push D e (y e l) (ρ e l) (τ e l) (D.endData e).tgtFrame (fm e l n)
            (D.S.chart c p0) = midCut D e (w e) (T e) (y e) (ρ e) l (τ e l (D.S.chart c p0)) •
              (η n).1 c (D.S.chart c p0) := by
          unfold push
          rw [if_pos hmem]
          show _ *ᵥ (midCut D e (w e) (T e) (y e) (ρ e) l _ • (η n).2 e _) = _
          rw [Matrix.mulVec_smul, ← t2]
          rw [t1]
        have e2 : wm e l p0 = midCut D e (w e) (T e) (y e) (ρ e) l (τ e l (D.S.chart c p0)) := by
          show (if _ then _ else _) = _
          rw [if_pos ⟨hpc, hmem⟩]
        rw [e1, e2, m2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, k3, Matrix.one_mulVec]
      · have e1 : push D e (y e l) (ρ e l) (τ e l) (D.endData e).tgtFrame (fm e l n)
            (D.S.chart c p0) = 0 := by
          unfold push
          rw [if_neg hmem]
        have e2 : wm e l p0 = 0 := by
          show (if _ then _ else _) = _
          rw [if_neg fun h => hmem h.2]
        rw [e1, e2, Matrix.mulVec_zero, zero_smul]
    · have e2 : wm e l p0 = 0 := by
        show (if _ then _ else _) = _
        rw [if_neg fun h => hpc h.1]
      unfold chartSection
      rw [if_neg hpc, e2, zero_smul]
  -- the weights of the ends on the surface
  have hwmsum : ∀ (e : D.E) (p0 : D.Surf), p0 ∉ D.excisedSurf →
      ∑ l, (if near e l then wm e l p0 else 0) = capFn D e (w e) (ε e) p0 := by
    intro e p0 hpx
    set c := (D.endData e).chartIdx with hc
    have hw := (hg e).w_pos
    have hε := (hg e).ε_pos
    by_cases h0 : capFn D e (w e) (ε e) p0 = 0
    · rw [h0]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hn
      swap
      · rfl
      show (if _ then _ else _) = _
      split_ifs with h
      swap
      · rfl
      obtain ⟨h1, z, hz, hzp⟩ := h
      have hbt := (hτ e l hn).1
      have hze := (hτ e l hn).2 hz
      rw [← hzp, hbt.left z hz]
      have h2 : p0 = (D.S.chart c).symm ((D.endData e).change z) := by
        rw [hzp, (D.S.chart c).left_inv h1]
      rw [h2, capFn_change e (hg e) hze] at h0
      unfold midCut midP
      rw [h0, mul_zero, zero_mul, mul_zero]
    obtain ⟨x1, hx1, hx1p⟩ := capFn_support e (hg e) h0
    rcases hx1 with hx1 | ⟨z, hz, rfl⟩
    · exact (hpx (mem_iUnion.2 ⟨e, x1, hx1, hx1p⟩)).elim
    have hzw : (D.endData e).region.distance z < w e := by
      by_contra hcon
      have hze : z ∈ (D.endData e).region.extCollarStrip (w e) (ε e) :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact hpx (mem_iUnion.2 ⟨e, _, (hg e).excised z hze |>.2 (not_lt.1 hcon), hx1p⟩)
    have hzc : z ∈ (D.endData e).collar := by
      rw [(hg e).collar_eq]
      exact ⟨lt_of_lt_of_le (by linarith) hz.1, hzw⟩
    have hze : z ∈ (D.endData e).region.extCollarStrip (w e) (ε e) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hzt := (hg e).mem z hze
    have hps : p0 ∈ (D.S.chart c).source := hx1p ▸ (D.S.chart c).map_target hzt
    have hchart : D.S.chart c p0 = (D.endData e).change z := by
      rw [← hx1p, (D.S.chart c).right_inv hzt]
    have hcap : capFn D e (w e) (ε e) p0 = lam (w e) ((D.endData e).region.distance z) := by
      rw [← hx1p]
      exact capFn_change e (hg e) hze
    have hcut : cut D e (T e) z = 0 := cut_zero e (by linarith [hT e])
    have key : ∀ l, (if near e l then wm e l p0 else 0) =
        midPhi D e (w e) (T e) (y e) (ρ e) l z := by
      intro l
      split_ifs with hn
      swap
      · obtain ⟨n, hnw⟩ := exists_window (y e l) z
        have h1 : bmp (y e l) (ρ e l) (z + (n : ℝ) • planeDir 0) = 0 := by
          refine bmp_supp (hρ e l) _ fun h => ?_
          have h2 := hfarball e l hn _ h
          rw [distance_int] at h2
          exact absurd (h2.trans hzw) (lt_irrefl _)
        unfold midPhi
        rw [perS_eq (hρ8 e l) (bmp_supp (hρ e l)) hnw, h1, zero_mul]
      have hbt := (hτ e l hn).1
      have hball := (hτ e l hn).2
      by_cases hmem : D.S.chart c p0 ∈ (D.endData e).change '' ball (y e l) (ρ e l)
      · have e1 : wm e l p0 =
            midCut D e (w e) (T e) (y e) (ρ e) l (τ e l (D.S.chart c p0)) := by
          show (if _ then _ else _) = _
          rw [if_pos ⟨hps, hmem⟩]
        rw [hchart] at hmem
        obtain ⟨z', hz', hz'e⟩ := hmem
        obtain ⟨m, hm⟩ := ((hg e).inj _ (hball hz') _ hze).1 hz'e
        have h1 : |(z + (m : ℝ) • planeDir 0 - y e l : PlaneCoord) 0| < 3 / 4 := by
          rw [← hm]
          exact near_of_ball (hρ8 e l) (hρ e l) (ball_subset_closedBall hz')
        rw [e1, hchart, ← hz'e, hbt.left z' hz', hm]
        exact midCut_shift (hρ e) (hρ8 e) l h1
      · have e1 : wm e l p0 = 0 := by
          show (if _ then _ else _) = _
          rw [if_neg fun h => hmem h.2]
        obtain ⟨n, hnw⟩ := exists_window (y e l) z
        have h1 : bmp (y e l) (ρ e l) (z + (n : ℝ) • planeDir 0) = 0 := by
          refine bmp_supp (hρ e l) _ fun h => hmem ?_
          have h2 : z + (n : ℝ) • planeDir 0 ∈ ball (y e l) (ρ e l) :=
            closedBall_subset_ball (by linarith [hρ e l]) h
          refine ⟨_, h2, ?_⟩
          rw [hchart]
          exact ((hg e).inj _ (hball h2) _ hze).2 ⟨n, rfl⟩
        rw [e1]
        unfold midPhi
        rw [perS_eq (hρ8 e l) (bmp_supp (hρ e l)) hnw, h1, zero_mul]
    rw [Finset.sum_congr rfl fun l _ => key l, midPhi_sum hw (hρ e) (hρ8 e) (hmcov e) z, hcut,
      sub_zero, mul_one, hcap]
  -- the error identity on the charts
  have hR1 : ∀ n (b : D.A), (η n - (p n).2).1 b
      =ᵐ[volume.restrict (D.puncturedTarget b)] -(A b n) := by
    intro n b
    have k1 : ∀ᵐ z ∂volume.restrict (D.puncturedTarget b), ∀ j,
        (Θ (sc j n)).1 b z = coreWt D w ε a x r j ((D.S.chart b).symm z) • (η n).1 b z +
          chartSection D (a j) D.tgt (Rc j n) b z := by
      refine ae_all_iff.2 fun j => ?_
      filter_upwards [(hcid j n).1 b, hchc n b j] with z h1 h2
      rw [h1, chartSection_add, Pi.add_apply, h2]
    have k2 : ∀ᵐ z ∂volume.restrict (D.puncturedTarget b), ∀ q : (e : D.E) × Fin (nm e),
        (Θ (sm q n)).1 b z =
          (if near q.1 q.2 then wm q.1 q.2 ((D.S.chart b).symm z) else 0) • (η n).1 b z +
          (if near q.1 q.2 then chartSection D (D.endData q.1).chartIdx D.tgt
            (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).tgtFrame
              (Rm q.1 q.2 n)) b else 0) z := by
      refine ae_all_iff.2 fun q => ?_
      by_cases h : near q.1 q.2
      · filter_upwards [(hnid q n h).1 b, hchm n b q.1 q.2 h] with z h1 h2
        rw [if_pos h, if_pos h, h1, push_add, chartSection_add, Pi.add_apply, h2]
      · filter_upwards [(hfid q n h).1 b] with z h1
        rw [if_neg h, if_neg h, h1, zero_smul, zero_add]
    have k3 : ∀ᵐ z ∂volume.restrict (D.puncturedTarget b), ∀ e, (Θ (sf e n)).1 b z = 0 :=
      ae_all_iff.2 fun e => (heid e n).1 b
    filter_upwards [k1, k2, k3, ae_restrict_mem (isOpen_punctured hD b).measurableSet]
      with z h1 h2 h3 hz
    set p0 := (D.S.chart b).symm z with hp0
    have hsum : (∑ j, coreWt D w ε a x r j p0) +
        (∑ q : (e : D.E) × Fin (nm e), if near q.1 q.2 then wm q.1 q.2 p0 else 0) = 1 := by
      have e1 : (∑ q : (e : D.E) × Fin (nm e), if near q.1 q.2 then wm q.1 q.2 p0 else 0) =
          ∑ e, capFn D e (w e) (ε e) p0 := by
        rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
        exact Finset.sum_congr rfl fun e _ => hwmsum e p0 hz.2
      rw [e1, coreWt_sum hD hg hr hcov, sub_add_cancel]
    have htot : (p n).2.1 b z = (η n).1 b z + A b n z := by
      rw [hθ1, Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_congr rfl (fun q _ => h2 q),
        Finset.sum_eq_zero (fun e _ => h3 e), add_zero, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
      have e2 : A b n z = (∑ j, chartSection D (a j) D.tgt (Rc j n) b z) +
          ∑ q : (e : D.E) × Fin (nm e), (if near q.1 q.2 then
            chartSection D (D.endData q.1).chartIdx D.tgt
              (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).tgtFrame
                (Rm q.1 q.2 n)) b else 0) z := by
        simp only [hA, Pi.add_apply, Finset.sum_apply]
      have e3 : (η n).1 b z = ((∑ j, coreWt D w ε a x r j p0) +
          (∑ q : (e : D.E) × Fin (nm e), if near q.1 q.2 then wm q.1 q.2 p0 else 0)) •
            (η n).1 b z := by rw [hsum, one_smul]
      rw [e2]
      conv_rhs => rw [e3, add_smul]
      abel
    show (η n).1 b z - (p n).2.1 b z = -(A b n z)
    rw [htot]
    abel
  -- the error identity on the ends
  have hR2 : ∀ n (e : D.E), tgtWeighted D δb δm (η n - (p n).2) e
      =ᵐ[volume.restrict (D.endData e).region.strip] -(B e n + P e n) := by
    intro n e
    have hw := (hg e).w_pos
    have hε := (hg e).ε_pos
    set c := (D.endData e).chartIdx with hc
    have hSo := (D.endData e).region.isOpen_strip
    have hcS : (D.endData e).collar ⊆ (D.endData e).region.strip := (D.endData e).collar_sub
    -- the core data on the strip
    have k0 : ∀ᵐ z ∂volume.restrict (D.endData e).collar, ∀ j,
        chartSection D (a j) D.tgt (fc j n) c ((D.endData e).change z) =
          coreWt D w ε a x r j ((D.S.chart c).symm ((D.endData e).change z)) •
            (η n).1 c ((D.endData e).change z) := by
      refine ae_all_iff.2 fun j => ?_
      exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.ae_pullback_collar hD e
        (hchc n c j)
    have k0' := (ae_restrict_iff' (D.endData e).isOpen_collar.measurableSet).1 k0
    have k0'' := (ae_restrict_iff' (D.endData e).isOpen_collar.measurableSet).1 ((hη n).2.2 e)
    have k1 : ∀ᵐ z ∂volume.restrict (D.endData e).region.strip,
        ∑ j, pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (fc j n) z =
          (1 - lam (w e) ((D.endData e).region.distance z)) • (η n).2 e z := by
      filter_upwards [ae_restrict_of_ae k0', ae_restrict_of_ae k0'',
        ae_restrict_mem hSo.measurableSet] with z h1 h2 hz
      rw [strip_eq] at hz
      have hz0 : 0 < (D.endData e).region.distance z := hz
      by_cases hzw : (D.endData e).region.distance z < w e
      · have hzc : z ∈ (D.endData e).collar := by
          rw [(hg e).collar_eq]
          exact ⟨hz0, hzw⟩
        have hze : z ∈ (D.endData e).region.extCollarStrip (w e) (ε e) :=
          ⟨by linarith, by linarith⟩
        have hcond : -ε e < (D.endData e).region.distance z ∧
            (D.endData e).region.distance z < w e := ⟨by linarith, hzw⟩
        have e1 : ∀ j, pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (fc j n) z =
            ((D.endData e).tgtFrame z)⁻¹ *ᵥ
              (coreWt D w ε a x r j ((D.S.chart c).symm ((D.endData e).change z)) •
                (η n).1 c ((D.endData e).change z)) := by
          intro j
          unfold pull
          rw [if_pos hcond, zero_mul, Real.exp_zero, one_smul, h1 hzc j]
        have hsumw : ∑ j, coreWt D w ε a x r j ((D.S.chart c).symm ((D.endData e).change z)) =
            1 - lam (w e) ((D.endData e).region.distance z) := by
          rw [coreWt_sum hD hg hr hcov, cap_collar hD hg e hzc]
        rw [Finset.sum_congr rfl (fun j _ => e1 j)]
        simp only [Matrix.mulVec_smul]
        rw [← Finset.sum_smul, hsumw, h2 hzc, Matrix.mulVec_mulVec,
          nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 ((hg e).tgt_unit z hze)), one_mulVec]
      · have e1 : ∀ j, pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (fc j n) z =
            0 := by
          intro j
          unfold pull
          rw [if_neg fun h => hzw h.2]
        rw [Finset.sum_eq_zero (fun j _ => e1 j),
          lam_one hw (by linarith [not_lt.1 hzw]), sub_self, zero_smul]
    have hper : ∀ᵐ z ∂volume.restrict (D.endData e).region.strip,
        ∀ m : ℤ, (η n).2 e (z + (m : ℝ) • planeDir 0) = (η n).2 e z := by
      have h1 : ∀ i, ∀ᵐ z ∂volume.restrict (D.endData e).region.strip, ∀ m : ℤ,
          tgtWeighted D δb δm (η n) e (z + (m : ℝ) • planeDir 0) i =
            tgtWeighted D δb δm (η n) e z i := fun i =>
        ae_periodic_int e ((hη n).2.1 e i).1
      filter_upwards [ae_all_iff.2 h1] with z hz m
      funext i
      have h2 := hz i m
      unfold tgtWeighted at h2
      simp only [Pi.smul_apply, smul_eq_mul, distance_int] at h2
      exact mul_left_cancel₀ (Real.exp_ne_zero _) h2
    have k2 : ∀ᵐ z ∂volume.restrict (D.endData e).region.strip,
        ∑ l, per (fm e l n) z =
          (lam (w e) ((D.endData e).region.distance z) * (1 - cut D e (T e) z)) •
            (η n).2 e z := by
      filter_upwards [hper] with z hz
      have e1 : ∀ l, per (fm e l n) z = midPhi D e (w e) (T e) (y e) (ρ e) l z • (η n).2 e z :=
        fun l => per_mid (hρ e) (hρ8 e) l hz
      rw [Finset.sum_congr rfl (fun l _ => e1 l), ← Finset.sum_smul,
        midPhi_sum hw (hρ e) (hρ8 e) (hmcov e) z]
    -- the images
    have m1 : ∀ᵐ z ∂volume.restrict (D.endData e).region.strip, ∀ j,
        (Θ (sc j n)).2 e z =
          pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (fc j n) z +
          pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (Rc j n) z := by
      refine ae_all_iff.2 fun j => ?_
      filter_upwards [(hcid j n).2 e] with z h1
      rw [h1, pull_add, Pi.add_apply]
    have m2 : ∀ᵐ z ∂volume.restrict (D.endData e).region.strip,
        ∀ q : (e : D.E) × Fin (nm e), (Θ (sm q n)).2 e z =
          if q.1 = e then per (fm q.1 q.2 n + Rm q.1 q.2 n) z else 0 := by
      refine ae_all_iff.2 fun q => ?_
      have himg : (Θ (sm q n)).2 q.1 =ᵐ[volume.restrict (D.endData q.1).region.strip]
          per (fm q.1 q.2 n + Rm q.1 q.2 n) ∧ ∀ e', e' ≠ q.1 →
          (Θ (sm q n)).2 e' =ᵐ[volume.restrict (D.endData e').region.strip] 0 := by
        by_cases h : near q.1 q.2
        · exact (hnid q n h).2
        · exact (hfid q n h).2
      by_cases h : q.1 = e
      · subst h
        filter_upwards [himg.1] with z h1
        rw [if_pos rfl, h1]
      · filter_upwards [himg.2 e (Ne.symm h)] with z h1
        rw [if_neg h, h1]
        rfl
    have m3 : ∀ᵐ z ∂volume.restrict (D.endData e).region.strip, ∀ e',
        (Θ (sf e' n)).2 e z = if e' = e then
          cut D e (T e) z • (η n).2 e z +
            Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance z) •
              (P e n z + Q e n z) else 0 := by
      refine ae_all_iff.2 fun e' => ?_
      by_cases h : e' = e
      · subst h
        filter_upwards [(heid e' n).2.2] with z h1
        rw [if_pos rfl]
        have h2 := congrArg (fun v => Real.exp (-(D.endWeight δb δm e') *
          (D.endData e').region.distance z) • v) h1
        have h3 : Real.exp (-(D.endWeight δb δm e') * (D.endData e').region.distance z) *
            Real.exp (D.endWeight δb δm e' * (D.endData e').region.distance z) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        unfold tgtWeighted at h2
        simp only [smul_add] at h2 ⊢
        rw [smul_smul, h3, one_smul] at h2
        rw [h2, smul_comm (Real.exp _) (cut D e' (T e') z), smul_smul (Real.exp _) (Real.exp _),
          h3, one_smul]
        abel
      · filter_upwards [(heid e' n).2.1 e (Ne.symm h)] with z h1
        rw [if_neg h, h1]
        rfl
    filter_upwards [k1, k2, m1, m2, m3, ae_restrict_mem hSo.measurableSet]
      with z h1 h2 h3 h4 h5 hz
    have e1 : ∑ j, (Θ (sc j n)).2 e z =
        (1 - lam (w e) ((D.endData e).region.distance z)) • (η n).2 e z +
          ∑ j, pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (Rc j n) z := by
      rw [Finset.sum_congr rfl (fun j _ => h3 j), Finset.sum_add_distrib, h1]
    have e2 : ∑ q, (Θ (sm q n)).2 e z =
        (lam (w e) ((D.endData e).region.distance z) * (1 - cut D e (T e) z)) • (η n).2 e z +
          ∑ l, per (Rm e l n) z := by
      rw [Finset.sum_congr rfl (fun q _ => h4 q), ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Finset.sum_eq_single e (fun e' _ h => Finset.sum_eq_zero fun l _ => if_neg h)
          (fun h => absurd (Finset.mem_univ _) h)]
      have e3 : ∀ l, per (fm e l n + Rm e l n) z = per (fm e l n) z + per (Rm e l n) z := by
        intro l
        have hρ1 : 3 * ρ e l / 4 < 1 := by linarith [hρ8 e l]
        exact congrFun (per_add hρ1 (fun z hz => hfm0 e l n z (h34 _ _ (hρ e l) z hz))
          (Rm0 e l n)) z
      rw [Finset.sum_congr rfl (fun l _ => (if_pos rfl).trans (e3 l)), Finset.sum_add_distrib,
        h2]
    have e4 : ∑ e', (Θ (sf e' n)).2 e z = cut D e (T e) z • (η n).2 e z +
        Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance z) •
          (P e n z + Q e n z) := by
      rw [Finset.sum_congr rfl (fun e' _ => h5 e'), Finset.sum_ite_eq' Finset.univ e,
        if_pos (Finset.mem_univ _)]
    have hchi : cut D e (T e) z * (1 - lam (w e) ((D.endData e).region.distance z)) = 0 := by
      by_cases hz' : (D.endData e).region.distance z ≤ T e
      · rw [cut_zero e hz', zero_mul]
      · have h6 := hT e
        have h7 := not_le.1 hz'
        rw [lam_one hw (by linarith), sub_self, mul_zero]
    have htot : (p n).2.2 e z = (η n).2 e z +
        (∑ j, pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (Rc j n) z) +
        (∑ l, per (Rm e l n) z) +
        Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance z) •
          (P e n z + Q e n z) := by
      have hone : (1 - lam (w e) ((D.endData e).region.distance z)) +
          lam (w e) ((D.endData e).region.distance z) * (1 - cut D e (T e) z) +
          cut D e (T e) z = 1 := by linear_combination hchi
      have e5 : (η n).2 e z = ((1 - lam (w e) ((D.endData e).region.distance z)) +
          lam (w e) ((D.endData e).region.distance z) * (1 - cut D e (T e) z) +
          cut D e (T e) z) • (η n).2 e z := by rw [hone, one_smul]
      rw [hθ2, e1, e2, e4]
      conv_rhs => rw [e5, add_smul, add_smul]
      abel
    have hexp : Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) *
        Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance z) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have e6 : ∀ j, Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
        pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0 (Rc j n) z =
        pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame (D.endWeight δb δm e)
          (Rc j n) z := by
      intro j
      have h := pull_weight e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame 0
        (D.endWeight δb δm e) (Rc j n) z
      rwa [add_zero] at h
    have e7 : ∀ l, Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
        per (Rm e l n) z = per (fun z => Real.exp (D.endWeight δb δm e *
          (D.endData e).region.distance z) • Rm e l n z) z := fun l =>
      (per_weight e _ _ z).symm
    show Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
      ((η n).2 e z - (p n).2.2 e z) = -(B e n z + P e n z)
    have e8 : B e n z = (∑ j, pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame
        (D.endWeight δb δm e) (Rc j n) z) +
        (∑ l, per (fun z => Real.exp (D.endWeight δb δm e *
          (D.endData e).region.distance z) • Rm e l n z) z) + Q e n z := by
      simp only [hB, Pi.add_apply, Finset.sum_apply]
    rw [htot, e8]
    simp only [smul_sub, smul_add, Finset.smul_sum]
    rw [smul_smul (Real.exp _) (Real.exp _) (P e n z),
      smul_smul (Real.exp _) (Real.exp _) (Q e n z), hexp, one_smul, one_smul,
      Finset.sum_congr rfl (fun j _ => e6 j), Finset.sum_congr rfl (fun l _ => e7 l)]
    abel
  -- compactness
  have hIcol : ∀ b : D.A, D.puncturedCore b ⊆ D.puncturedTarget b := fun b z hz =>
    ⟨(D.S.relCompact_core b).2 (subset_closure hz.1), hz.2⟩
  obtain ⟨ns, hns, hsub⟩ :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.exists_common_subseq
      (J := (Fin nc ⊕ ((e : D.E) × Fin (nm e))) ⊕ D.E)
      (fun (t : (Fin nc ⊕ ((e : D.E) × Fin (nm e))) ⊕ D.E) (ms : ℕ → ℕ) =>
        ∀ ε' : ℝ, 0 < ε' → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
        Sum.elim (Sum.elim
          (fun c : Fin nc => chartSobolevNormVec univ (k - 1) 2 (Rc c (ms i) - Rc c (ms j)) < ε')
          (fun q : (e : D.E) × Fin (nm e) => chartSobolevNormVec univ (k - 1) 2
            (Rm q.1 q.2 (ms i) - Rm q.1 q.2 (ms j)) < ε'))
          (fun e : D.E => IsEndSobolevVec (D.endData e).region (k - 1) (Q e (ms i) - Q e (ms j)) ∧
            endSobolevNormVec (D.endData e).region (k - 1) (Q e (ms i) - Q e (ms j)) < ε') t)
      (fun t ms hms => by
        rcases t with (c | q) | e
        · obtain ⟨ms', h1, h2⟩ := hRcc c ms hms
          exact ⟨ms', h1, h2⟩
        · obtain ⟨ms', h1, h2⟩ := hRmc q.1 q.2 ms hms
          exact ⟨ms', h1, h2⟩
        · obtain ⟨ms', h1, h2⟩ := hQ e ms hms
          exact ⟨ms', h1, h2⟩)
      (fun t ms ms' hms' h ε' hε' => by
        obtain ⟨N, hN⟩ := h ε' hε'
        exact ⟨N, fun i j hi hj => hN (ms' i) (ms' j) (hi.trans (hms'.id_le i))
          (hj.trans (hms'.id_le j))⟩)
  -- the constants of the estimates
  have hc1 : ∀ (j : Fin nc) (b : D.A), ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ,
      (∀ z ∉ closedBall (x j) (3 * r j / 4), h z = 0) → IsChartSobolevVec univ (k - 1) 2 h →
      IsChartSobolevVec (D.puncturedCore b) (k - 1) 2 (chartSection D (a j) D.tgt h b) ∧
        chartSobolevNormVec (D.puncturedCore b) (k - 1) 2 (chartSection D (a j) D.tgt h b) ≤
          C * chartSobolevNormVec univ (k - 1) 2 h := fun j b =>
    section_push hD hD.smoothTgt (a j) b (k - 1) (isCompact_closedBall _ _)
      ((closedBall_subset_closedBall (by linarith [hr j])).trans (hxt j))
  choose C1 C10 hC1 using hc1
  have hc2 : ∀ (q : (e : D.E) × Fin (nm e)) (b : D.A), ∃ C : ℝ, 0 ≤ C ∧
      ∀ h : PlaneCoord → ι → ℝ, (∀ z ∉ closedBall (y q.1 q.2) (3 * ρ q.1 q.2 / 4), h z = 0) →
      IsChartSobolevVec univ (k - 1) 2 h → near q.1 q.2 →
      IsChartSobolevVec (D.puncturedCore b) (k - 1) 2
        (chartSection D (D.endData q.1).chartIdx D.tgt
          (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).tgtFrame h) b) ∧
        chartSobolevNormVec (D.puncturedCore b) (k - 1) 2
          (chartSection D (D.endData q.1).chartIdx D.tgt
            (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).tgtFrame h) b) ≤
          C * chartSobolevNormVec univ (k - 1) 2 h := by
    intro q b
    by_cases hn : near q.1 q.2
    swap
    · exact ⟨0, le_rfl, fun _ _ _ h => absurd h hn⟩
    have hbt := (hτ _ _ hn).1
    have hball := (hτ _ _ hn).2
    obtain ⟨hK, hKt, -⟩ := near_support q.1 (hg q.1) (hρ q.1 q.2) hball (hpos q.1 q.2)
    obtain ⟨K1, K10, h1⟩ := push_bound (ι := ι) q.1 (hg q.1) (hρ q.1 q.2) hbt hball
      (D.endData q.1).tgtFrame (hg q.1).tgt_smooth (k - 1)
    obtain ⟨K2, K20, h2⟩ := section_push (ι := ι) hD hD.smoothTgt (D.endData q.1).chartIdx b
      (k - 1) hK hKt
    refine ⟨K2 * K1, mul_nonneg K20 K10, fun h h0 hs _ => ?_⟩
    have m1 := h1 h h0 hs
    have m2 := h2 _ (push_zero q.1 hbt _ h0) m1.1
    exact ⟨m2.1, m2.2.trans ((mul_le_mul_of_nonneg_left m1.2 K20).trans
      (le_of_eq (mul_assoc _ _ _).symm))⟩
  choose C2 C20 hC2 using hc2
  have hc3 : ∀ (j : Fin nc) (e : D.E), ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ,
      (∀ z ∉ closedBall (x j) (3 * r j / 4), h z = 0) → IsChartSobolevVec univ (k - 1) 2 h →
      IsEndSobolevVec (D.endData e).region (k - 1)
        (pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame (D.endWeight δb δm e) h) ∧
      endSobolevNormVec (D.endData e).region (k - 1)
        (pull D e (w e) (ε e) (a j) D.tgt (D.endData e).tgtFrame (D.endWeight δb δm e) h) ≤
        C * chartSobolevNormVec univ (k - 1) 2 h := by
    intro j e
    have hw := (hg e).w_pos
    exact pull_bound hD e (hg e) (a j) hD.smoothTgt (D.endData e).tgtFrame (hg e).tgt_smooth
      (hg e).tgt_unit (hg e).tgt_per (D.endWeight δb δm e) (k - 1) (isCompact_closedBall _ _)
      ((closedBall_subset_closedBall (by linarith [hr j])).trans (hxt j)) (3 * w e / 4)
      (by linarith) (by linarith) (avoid_of_core (hr j) (hav j) e)
  choose C3 C30 hC3 using hc3
  have hc4 : ∀ (e : D.E) (l : Fin (nm e)), ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ,
      (∀ z ∉ closedBall (y e l) (3 * ρ e l / 4), h z = 0) →
      IsChartSobolevVec univ (k - 1) 2 h →
      IsEndSobolevVec (D.endData e).region (k - 1) (per fun z =>
        Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) • h z) ∧
      endSobolevNormVec (D.endData e).region (k - 1) (per fun z =>
        Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) • h z) ≤
        C * chartSobolevNormVec univ (k - 1) 2 h := by
    intro e l
    obtain ⟨K1, K10, h1⟩ := smul_bound (ι := ι) (k - 1)
      (wf := fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z))
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_distance e)))
      (x := y e l) (ρ := 3 * ρ e l / 4)
    obtain ⟨K2, K20, h2⟩ := per_bound (ι := ι) (D := D) e (k - 1)
    refine ⟨K2 * K1, mul_nonneg K20 K10, fun h h0 hs => ?_⟩
    have m1 := h1 h h0 hs
    have m2 := h2 (y e l) (3 * ρ e l / 4) (by linarith [hρ8 e l]) _ (fun z hz => by
      rw [h0 z hz, smul_zero]) m1.1
    exact ⟨m2.1, m2.2.trans ((mul_le_mul_of_nonneg_left m1.2 K20).trans
      (le_of_eq (mul_assoc _ _ _).symm))⟩
  choose C4 C40 hC4 using hc4
  set Ic : ℝ := ((chartMultiIndices (k - 1)).card : ℝ) with hIc
  have Ic0 : 0 ≤ Ic := Nat.cast_nonneg _
  set K : ℝ := (∑ b : D.A, Ic * ((∑ j, C1 j b) + ∑ q, C2 q b)) +
    (∑ e, ((∑ j, C3 j e) + (∑ l, C4 e l) + 1)) with hK
  have K0 : 0 ≤ K := by
    refine add_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg Ic0 (add_nonneg
      (Finset.sum_nonneg fun j _ => C10 j b) (Finset.sum_nonneg fun q _ => C20 q b)))
      (Finset.sum_nonneg fun e _ => add_nonneg (add_nonneg
        (Finset.sum_nonneg fun j _ => C30 j e) (Finset.sum_nonneg fun l _ => C40 e l))
        zero_le_one)
  set δ1 : ℝ := 1 / (4 * (K + 1)) with hδ1
  have δ10 : 0 < δ1 := by
    have : 0 < K + 1 := by linarith
    positivity
  have hN := fun t => hsub t δ1 δ10
  choose N hN using hN
  set N0 : ℕ := ∑ t, N t with hN0
  have hNt : ∀ t, N t ≤ N0 := fun t =>
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  set i := ns N0 with hi
  set j := ns (N0 + 1) with hj
  have hij : i ≠ j := (hns (Nat.lt_succ_self N0)).ne
  have hdc : ∀ c, chartSobolevNormVec univ (k - 1) 2 (Rc c j - Rc c i) < δ1 := fun c =>
    hN (Sum.inl (Sum.inl c)) (N0 + 1) N0 ((hNt _).trans (Nat.le_succ _)) (hNt _)
  have hdm : ∀ q : (e : D.E) × Fin (nm e),
      chartSobolevNormVec univ (k - 1) 2 (Rm q.1 q.2 j - Rm q.1 q.2 i) < δ1 := fun q =>
    hN (Sum.inl (Sum.inr q)) (N0 + 1) N0 ((hNt _).trans (Nat.le_succ _)) (hNt _)
  have hdq : ∀ e, IsEndSobolevVec (D.endData e).region (k - 1) (Q e j - Q e i) ∧
      endSobolevNormVec (D.endData e).region (k - 1) (Q e j - Q e i) < δ1 := fun e =>
    hN (Sum.inr e) (N0 + 1) N0 ((hNt _).trans (Nat.le_succ _)) (hNt _)
  -- the source and its image
  have hgi := hgood i
  have hgj := hgood j
  have hsmem := (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.srcData hD).add_mem _ _
    hgi.1 ((ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.srcData hD).smul_mem
      (-1) _ hgj.1)
  have hθmem := (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.tgtData hD).add_mem _ _
    hgi.2.1 ((ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.tgtData hD).smul_mem
      (-1) _ hgj.2.1)
  have hwi := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakImage_add hD hgi.2.2
    (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakImage_smul (-1) hgj.2.2)
  refine ⟨i, j, _, hsmem, _, hθmem, hij, hwi, ?_⟩
  have halg : η i - η j - ((p i).2 + (-1 : ℝ) • (p j).2) =
      (η i - (p i).2) - (η j - (p j).2) := by
    rw [neg_one_smul]
    abel
  rw [halg]
  -- the norm on the charts
  have hchart : ∀ b : D.A, chartSobolevNormVec (D.puncturedCore b) (k - 1) 2
      (((η i - (p i).2) - (η j - (p j).2)).1 b) ≤ Ic * ((∑ c, C1 c b) + ∑ q, C2 q b) * δ1 := by
    intro b
    set tc : Fin nc → PlaneCoord → ι → ℝ := fun c =>
      chartSection D (a c) D.tgt (Rc c j - Rc c i) b with htc
    set tm : ((e : D.E) × Fin (nm e)) → PlaneCoord → ι → ℝ := fun q =>
      if near q.1 q.2 then chartSection D (D.endData q.1).chartIdx D.tgt
        (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).tgtFrame
          (Rm q.1 q.2 j - Rm q.1 q.2 i)) b else 0 with htm
    have hUo := isOpen_puncturedCore hD b
    have h1 : ∀ c, IsChartSobolevVec (D.puncturedCore b) (k - 1) 2 (tc c) ∧
        chartSobolevNormVec (D.puncturedCore b) (k - 1) 2 (tc c) ≤ C1 c b * δ1 := by
      intro c
      have h := hC1 c b (Rc c j - Rc c i) (fun z hz => by
        rw [Pi.sub_apply, Rc0 c j z hz, Rc0 c i z hz, sub_zero])
        (vec_sub isOpen_univ (hRcs c j) (hRcs c i))
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hdc c).le (C10 c b))⟩
    have h2 : ∀ q, IsChartSobolevVec (D.puncturedCore b) (k - 1) 2 (tm q) ∧
        chartSobolevNormVec (D.puncturedCore b) (k - 1) 2 (tm q) ≤ C2 q b * δ1 := by
      intro q
      by_cases hn : near q.1 q.2
      · have h := hC2 q b (Rm q.1 q.2 j - Rm q.1 q.2 i) (fun z hz => by
          rw [Pi.sub_apply, Rm0 q.1 q.2 j z hz, Rm0 q.1 q.2 i z hz, sub_zero])
          (vec_sub isOpen_univ (hRms q.1 q.2 j) (hRms q.1 q.2 i)) hn
        have e1 : tm q = chartSection D (D.endData q.1).chartIdx D.tgt
            (push D q.1 (y q.1 q.2) (ρ q.1 q.2) (τ q.1 q.2) (D.endData q.1).tgtFrame
              (Rm q.1 q.2 j - Rm q.1 q.2 i)) b := if_pos hn
        rw [e1]
        exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hdm q).le (C20 q b))⟩
      · have e1 : tm q = fun _ => (0 : ι → ℝ) := if_neg hn
        rw [e1]
        have h := vec_zero_norm (ι := ι) _ hUo (k - 1)
        exact ⟨h.1, h.2.trans (mul_nonneg (C20 q b) δ10.le)⟩
    have hsum : ∀ t ∈ (Finset.univ : Finset (Fin nc ⊕ ((e : D.E) × Fin (nm e)))),
        IsChartSobolevVec (D.puncturedCore b) (k - 1) 2 (Sum.elim tc tm t) := by
      intro t _
      rcases t with c | q
      · exact (h1 c).1
      · exact (h2 q).1
    have h3 := vec_sum hUo Finset.univ (Sum.elim tc tm) hsum
    have e1 : ((η i - (p i).2) - (η j - (p j).2)).1 b
        =ᵐ[volume.restrict (D.puncturedCore b)] fun z => ∑ t, Sum.elim tc tm t z := by
      have h4 := ae_restrict_of_ae_restrict_of_subset (s := D.puncturedCore b)
        (t := D.puncturedTarget b) (hIcol b) ((hR1 i b).sub (hR1 j b))
      filter_upwards [h4] with z hz
      have e2 : (∑ t, Sum.elim tc tm t z) = A b j z - A b i z := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, hA, Pi.add_apply, Finset.sum_apply]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun c _ => ?_
          show chartSection D (a c) D.tgt (Rc c j - Rc c i) b z = _
          rw [chartSection_sub, Pi.sub_apply]
        · refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hn : near q.1 q.2
          · simp only [htm, if_pos hn]
            rw [push_sub, chartSection_sub, Pi.sub_apply]
          · simp only [htm, if_neg hn, Pi.zero_apply, sub_zero]
      show (η i - (p i).2).1 b z - (η j - (p j).2).1 b z = _
      have e3 : (η i - (p i).2).1 b z - (η j - (p j).2).1 b z =
          -(A b i z) - -(A b j z) := hz
      rw [e3, e2]
      abel
    rw [(vec_congr e1).1]
    refine h3.2.trans ?_
    have h5 : ∑ t, chartSobolevNormVec (D.puncturedCore b) (k - 1) 2 (Sum.elim tc tm t) ≤
        ((∑ c, C1 c b) + ∑ q, C2 q b) * δ1 := by
      rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul, Finset.sum_mul]
      exact add_le_add (Finset.sum_le_sum fun c _ => (h1 c).2)
        (Finset.sum_le_sum fun q _ => (h2 q).2)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 Ic0
  -- the norm on the ends
  have hend : ∀ e : D.E, endSobolevNormVec (D.endData e).region (k - 1)
      (tgtWeighted D δb δm ((η i - (p i).2) - (η j - (p j).2)) e) ≤
      ((∑ c, C3 c e) + (∑ l, C4 e l) + 1) * δ1 + 2 * εf := by
    intro e
    set tc : Fin nc → PlaneCoord → ι → ℝ := fun c =>
      pull D e (w e) (ε e) (a c) D.tgt (D.endData e).tgtFrame (D.endWeight δb δm e)
        (Rc c j - Rc c i) with htc
    set tm : Fin (nm e) → PlaneCoord → ι → ℝ := fun l =>
      per fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
        (Rm e l j - Rm e l i) z with htm
    have h1 : ∀ c, IsEndSobolevVec (D.endData e).region (k - 1) (tc c) ∧
        endSobolevNormVec (D.endData e).region (k - 1) (tc c) ≤ C3 c e * δ1 := by
      intro c
      have h := hC3 c e (Rc c j - Rc c i) (fun z hz => by
        rw [Pi.sub_apply, Rc0 c j z hz, Rc0 c i z hz, sub_zero])
        (vec_sub isOpen_univ (hRcs c j) (hRcs c i))
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hdc c).le (C30 c e))⟩
    have h2 : ∀ l, IsEndSobolevVec (D.endData e).region (k - 1) (tm l) ∧
        endSobolevNormVec (D.endData e).region (k - 1) (tm l) ≤ C4 e l * δ1 := by
      intro l
      have h := hC4 e l (Rm e l j - Rm e l i) (fun z hz => by
        rw [Pi.sub_apply, Rm0 e l j z hz, Rm0 e l i z hz, sub_zero])
        (vec_sub isOpen_univ (hRms e l j) (hRms e l i))
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hdm ⟨e, l⟩).le (C40 e l))⟩
    have s1 := endVec_sum e hk1 Finset.univ tc fun c _ => (h1 c).1
    have s2 := endVec_sum e hk1 Finset.univ tm fun l _ => (h2 l).1
    have hPn : IsEndSobolevVec (D.endData e).region (k - 1) ((-1 : ℝ) • P e i) :=
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_smul hk1 (-1) (hP e i).1
    have hPs : IsEndSobolevVec (D.endData e).region (k - 1) (P e j + (-1 : ℝ) • P e i) :=
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_add hk1 (hP e j).1 hPn
    have hPle : endSobolevNormVec (D.endData e).region (k - 1) (P e j + (-1 : ℝ) • P e i) ≤
        2 * εf := by
      refine (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_add hk1
        (hP e j).1 hPn).trans ?_
      have m1 : endSobolevNormVec (D.endData e).region (k - 1) ((-1 : ℝ) • P e i) =
          endSobolevNormVec (D.endData e).region (k - 1) (P e i) := by
        refine (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_smul hk1 (-1)
          (hP e i).1).trans ?_
        rw [abs_neg, abs_one, one_mul]
        rfl
      refine (add_le_add (hP e j).2 (le_of_eq_of_le m1 (hP e i).2)).trans (le_of_eq ?_)
      exact (two_mul _).symm
    have u1 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_add hk1 s1.1 s2.1
    have u2 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endVec_add hk1 u1 (hdq e).1
    have v1 : endSobolevNormVec (D.endData e).region (k - 1) ((∑ c, tc c) + ∑ l, tm l) ≤
        endSobolevNormVec (D.endData e).region (k - 1) (∑ c, tc c) +
          endSobolevNormVec (D.endData e).region (k - 1) (∑ l, tm l) :=
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_add hk1 s1.1 s2.1
    have v2 : endSobolevNormVec (D.endData e).region (k - 1)
          ((∑ c, tc c) + (∑ l, tm l) + (Q e j - Q e i)) ≤
        endSobolevNormVec (D.endData e).region (k - 1) ((∑ c, tc c) + ∑ l, tm l) +
          endSobolevNormVec (D.endData e).region (k - 1) (Q e j - Q e i) :=
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_add hk1 u1 (hdq e).1
    have v3 : endSobolevNormVec (D.endData e).region (k - 1)
          ((∑ c, tc c) + (∑ l, tm l) + (Q e j - Q e i) + (P e j + (-1 : ℝ) • P e i)) ≤
        endSobolevNormVec (D.endData e).region (k - 1)
          ((∑ c, tc c) + (∑ l, tm l) + (Q e j - Q e i)) +
          endSobolevNormVec (D.endData e).region (k - 1) (P e j + (-1 : ℝ) • P e i) :=
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNormVec_add hk1 u2 hPs
    have e1 : tgtWeighted D δb δm ((η i - (p i).2) - (η j - (p j).2)) e
        =ᵐ[volume.restrict (D.endData e).region.strip]
          (∑ c, tc c) + (∑ l, tm l) + (Q e j - Q e i) + (P e j + (-1 : ℝ) • P e i) := by
      filter_upwards [hR2 i e, hR2 j e] with z hzi hzj
      have e2 : tgtWeighted D δb δm ((η i - (p i).2) - (η j - (p j).2)) e z =
          tgtWeighted D δb δm (η i - (p i).2) e z -
            tgtWeighted D δb δm (η j - (p j).2) e z := by
        unfold tgtWeighted
        rw [← smul_sub]
        rfl
      have e3 : ∀ c, tc c z = pull D e (w e) (ε e) (a c) D.tgt (D.endData e).tgtFrame
          (D.endWeight δb δm e) (Rc c j) z - pull D e (w e) (ε e) (a c) D.tgt
          (D.endData e).tgtFrame (D.endWeight δb δm e) (Rc c i) z := by
        intro c
        show pull D e (w e) (ε e) (a c) D.tgt (D.endData e).tgtFrame (D.endWeight δb δm e)
          (Rc c j - Rc c i) z = _
        rw [pull_sub, Pi.sub_apply]
      have e4 : ∀ l, tm l z = per (fun z => Real.exp (D.endWeight δb δm e *
          (D.endData e).region.distance z) • Rm e l j z) z - per (fun z => Real.exp
          (D.endWeight δb δm e * (D.endData e).region.distance z) • Rm e l i z) z := by
        intro l
        have hρ1 : 3 * ρ e l / 4 < 1 := by linarith [hρ8 e l]
        have h := congrFun (per_sub (y₀ := y e l) hρ1
          (v := fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
            Rm e l j z)
          (w := fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
            Rm e l i z)
          (fun z hz => by
            show _ • Rm e l j z = 0
            rw [Rm0 e l j z hz, smul_zero])
          (fun z hz => by
            show _ • Rm e l i z = 0
            rw [Rm0 e l i z hz, smul_zero])) z
        rw [Pi.sub_apply] at h
        have e5 : (fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
              (Rm e l j - Rm e l i) z) =
            (fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
              Rm e l j z) - fun z => Real.exp (D.endWeight δb δm e *
              (D.endData e).region.distance z) • Rm e l i z := by
          funext z'
          simp only [Pi.sub_apply, smul_sub]
        show per (fun z => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance z) •
          (Rm e l j - Rm e l i) z) z = _
        rw [e5]
        exact h
      rw [e2, hzi, hzj]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply,
        neg_one_smul]
      rw [Finset.sum_congr rfl (fun c _ => e3 c), Finset.sum_congr rfl (fun l _ => e4 l),
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [hB, Pi.add_apply, Finset.sum_apply]
      abel
    have e5 : endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D δb δm ((η i - (p i).2) - (η j - (p j).2)) e) =
        endSobolevNormVec (D.endData e).region (k - 1)
          ((∑ c, tc c) + (∑ l, tm l) + (Q e j - Q e i) + (P e j + (-1 : ℝ) • P e i)) := by
      unfold endSobolevNormVec
      refine Finset.sum_congr rfl fun i0 _ => ?_
      exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.endNorm_congr_ae
        (e1.mono fun z hz => congrFun hz i0)
    rw [e5]
    have t1 : endSobolevNormVec (D.endData e).region (k - 1) (∑ c, tc c) ≤
        (∑ c, C3 c e) * δ1 := by
      rw [Finset.sum_mul]
      exact s1.2.trans (Finset.sum_le_sum fun c _ => (h1 c).2)
    have t2 : endSobolevNormVec (D.endData e).region (k - 1) (∑ l, tm l) ≤
        (∑ l, C4 e l) * δ1 := by
      rw [Finset.sum_mul]
      exact s2.2.trans (Finset.sum_le_sum fun l _ => (h2 l).2)
    have t3 := (hdq e).2.le
    rw [add_mul, add_mul, one_mul]
    linarith
  -- conclusion
  have htot : tgtNorm D k δb δm ((η i - (p i).2) - (η j - (p j).2)) ≤
      K * δ1 + (Fintype.card D.E : ℝ) * (2 * εf) := by
    unfold tgtNorm CylindricalEllipticData.puncturedSobolevNorm
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset D.A)) fun b _ => hchart b
    have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset D.E)) fun e _ => hend e
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.sum_mul, ← Finset.sum_mul, hK]
    ring
  refine htot.trans_lt ?_
  have h1 : K * δ1 < 1 / 2 := by
    have h2 : (K + 1) * δ1 = 1 / 4 := by
      rw [hδ1]
      have : K + 1 ≠ 0 := by linarith
      field_simp
      ring
    nlinarith
  have h3 : (Fintype.card D.E : ℝ) * (2 * εf) ≤ 1 / 2 := by
    have h4 : ((Fintype.card D.E : ℝ) + 1) * εf = 1 / 4 := by
      rw [hεf]
      have : ((Fintype.card D.E : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    nlinarith
  calc K * δ1 + (Fintype.card D.E : ℝ) * (2 * εf) < 1 / 2 + 1 / 2 :=
        add_lt_add_of_lt_of_le h1 h3
    _ = 1 := by norm_num

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
open ImplicitAtlas.Full.EL Cokernel

/-- **The cokernel of the weighted cylindrical operator is finite dimensional.** -/
theorem finiteDimensional_coker :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
        ∀ X : CylindricalBoundedRealization D k δb δm,
          FiniteDimensional ℝ (X.Xt ⧸ LinearMap.range X.op.toLinearMap) := by
  intro ι _ _ D k δb δm hD X
  have hker := isClosed_range_and_finiteDimensional_ker ι D k δb δm hD X
  set V := LinearMap.range X.op.toLinearMap with hV
  haveI : IsClosed (V : Set X.Xt) := by
    rw [hV, LinearMap.range_coe]
    exact hker.1
  by_contra hfin
  obtain ⟨R, f, -, hbound, hsep⟩ :=
    exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) (E := X.Xt ⧸ V) hfin
  have hlift : ∀ n, ∃ z : X.Xt, Submodule.Quotient.mk z = f n ∧ ‖z‖ < ‖f n‖ + 1 := fun n =>
    Submodule.Quotient.norm_mk_lt (f n) one_pos
  choose z hz hzn using hlift
  have hrep := fun n => X.isRealizationT.exists_rep (z n)
  choose η hη using hrep
  obtain ⟨i, j, s, hs, θ, hθ, hij, hw, hlt⟩ := approx hD (R + 1) η
    (fun n => X.isRealizationT.rep_mem _ _ (hη n)) (fun n => by
      rw [← X.isRealizationT.norm_rep _ _ (hη n)]
      linarith [hzn n, hbound n])
  obtain ⟨ξ, hξ⟩ := X.isRealizationS.surj s hs
  obtain ⟨ζ, hζ⟩ := X.isRealizationT.exists_rep (X.op ξ)
  have hwζ := X.realizes ξ s ζ hξ hζ
  have hrel : X.relT (z i + (-1 : ℝ) • z j + (-1 : ℝ) • X.op ξ)
      (η i + (-1 : ℝ) • η j + (-1 : ℝ) • ζ) :=
    X.isRealizationT.rel_add _ _ _ _
      (X.isRealizationT.rel_add _ _ _ _ (hη i) (X.isRealizationT.rel_smul _ _ _ (hη j)))
      (X.isRealizationT.rel_smul _ _ _ hζ)
  have hnorm := X.isRealizationT.norm_rep _ _ hrel
  have halg : η i + (-1 : ℝ) • η j + (-1 : ℝ) • ζ = (η i - η j - θ) + (θ - ζ) := by
    rw [neg_one_smul, neg_one_smul]
    abel
  have hζmem := X.isRealizationT.rep_mem _ _ hζ
  set TD := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.tgtData hD with hTD
  have m1 : η i - η j - θ ∈ tgtSections D k δb δm := by
    have e : η i - η j - θ = η i + (-1 : ℝ) • η j + (-1 : ℝ) • θ := by
      rw [neg_one_smul, neg_one_smul]
      abel
    rw [e]
    exact TD.add_mem _ _ (TD.add_mem _ _ (X.isRealizationT.rep_mem _ _ (hη i))
      (TD.smul_mem _ _ (X.isRealizationT.rep_mem _ _ (hη j)))) (TD.smul_mem _ _ hθ)
  have m2 : θ - ζ ∈ tgtSections D k δb δm := by
    have e : θ - ζ = θ + (-1 : ℝ) • ζ := by
      rw [neg_one_smul]
      abel
    rw [e]
    exact TD.add_mem _ _ hθ (TD.smul_mem _ _ hζmem)
  have h0 := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakImage_null hD hw hwζ
  have hsmall : ‖z i + (-1 : ℝ) • z j + (-1 : ℝ) • X.op ξ‖ < 1 := by
    rw [hnorm, halg]
    have h1 : tgtNorm D k δb δm ((η i - η j - θ) + (θ - ζ)) ≤
        tgtNorm D k δb δm (η i - η j - θ) + tgtNorm D k δb δm (θ - ζ) :=
      TD.nrm_add _ _ m1 m2
    rw [h0, add_zero] at h1
    exact lt_of_le_of_lt h1 hlt
  have hq : (Submodule.Quotient.mk (z i + (-1 : ℝ) • z j + (-1 : ℝ) • X.op ξ) : X.Xt ⧸ V) =
      f i - f j := by
    have h1 : (Submodule.Quotient.mk (X.op ξ) : X.Xt ⧸ V) = 0 :=
      (Submodule.Quotient.mk_eq_zero V).2 ⟨ξ, rfl⟩
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, h1, smul_zero, add_zero, hz, hz, neg_one_smul,
      sub_eq_add_neg]
  have h2 := hsep hij
  have h3 := Submodule.Quotient.norm_mk_le V (z i + (-1 : ℝ) • z j + (-1 : ℝ) • X.op ξ)
  rw [hq] at h3
  exact absurd (lt_of_le_of_lt (h2.trans h3) hsmall) (lt_irrefl _)

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
end
