import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Maps

/-!
# The ordinary operator
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm (weakImageBound)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open scoped ENNReal Topology Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

theorem tgtNorm_nonneg' (η : TgtTuple D) : 0 ≤ tgtNorm D k δb δm η :=
  add_nonneg (core_norm_nonneg _ _) (Finset.sum_nonneg fun _ _ => endNormVec_nonneg _ _ _)

theorem tgt_null (hD : D.Admissible k δb δm) (hpb : PullbackNormBound) {η : OrdinaryTuple D}
    (hη : η ∈ ordinaryTgtSections D k δb δm) (h : tgtNorm D k δb δm (incTgtRep D η) = 0) :
    ordinaryTgtNorm D k δb δm η = 0 := by
  have hk := order_pred_one_le hD
  obtain ⟨C, -, hinc⟩ := incTgt_bound hD hpb
  have hmem := (hinc η hη).1.2.1
  rw [ordTgtSections_iff] at hη
  unfold tgtNorm at h
  obtain ⟨hcore, hsum⟩ := (add_eq_zero_iff_of_nonneg (core_norm_nonneg _ _)
    (Finset.sum_nonneg fun e _ => endNormVec_nonneg _ _ _)).1 h
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => endNormVec_nonneg _ _ _).1 hsum
  rw [ordTgtNorm_eq]
  have hcore' : D.puncturedSobolevNorm (k - 1) 2 η.1 = 0 := hcore
  rw [hcore', zero_add]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h0 := he e (Finset.mem_univ e)
  have hm := hmem e
  have hw : tgtWeighted D δb δm (incTgtRep D η) e = fun y =>
      Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) •
        tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start (η.2 e) y := by
    funext y
    rw [tgtWeighted, incTgtRep_snd]
  rw [hw] at h0 hm
  have hp := hη.2.1 e
  cases hs : (D.endData e).spectral with
  | main mo =>
    rw [(endWeight_of_model e).2 mo hs, hs] at h0
    rw [model_main e hs]
    exact h0
  | bubble J A =>
    have hJ : J * J = -1 := by
      have := (hD.ends e).spectral
      rw [hs] at this
      exact this.1
    rw [hs] at h0 hm
    rw [model_bubble e hs] at hp ⊢
    refine sobVec_norm_eq_zero (ae_push (D.endData e).direction (D.endData e).start ?_)
    have h1 := endVec_ae_zero (dir := (D.endData e).direction) (N := (D.endData e).start) hk hm h0
    filter_upwards [h1] with y hy
    rw [smul_eq_zero] at hy
    have h2 : Mmat (D.endData e).direction (D.endData e).start J y *ᵥ
        η.2 e (bubbleParam (D.endData e).direction (D.endData e).start y) = 0 := by
      rw [← bubbleTargetPull_eq]
      exact hy.resolve_left (Real.exp_pos _).ne'
    have h3 := congrArg (fun v => Minv (D.endData e).direction (D.endData e).start J y *ᵥ v) h2
    simp only [Matrix.mulVec_mulVec, Minv_mul_Mmat _ _ hJ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h3
    exact h3

/-- The image of a disc section on a bubble end. -/
theorem bubble_image (hD : D.Admissible k δb δm) (e : D.E) (discOp : ChartFirstOrder ι)
    (hext : (D.endData e).HasBubbleDiscOperator discOp) {J : Matrix ι ι ℝ} {A}
    (hs : (D.endData e).spectral = .bubble J A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec bubbleDisc k 2 f →
      ∃ g : PlaneCoord → ι → ℝ, IsChartSobolevVec bubbleDisc (k - 1) 2 g ∧
        discOp.WeakEquation bubbleDisc f g ∧
        (D.endData e).op.WeakEquation (D.endData e).region.strip
          (fun y => f (bubbleParam (D.endData e).direction (D.endData e).start y))
          (fun y => bubbleTargetPull (D.endData e).direction (D.endData e).start J g y) ∧
        chartSobolevNormVec bubbleDisc (k - 1) 2 g ≤ C * chartSobolevNormVec bubbleDisc k 2 f := by
  have hin := disc_inK (D.endData e) (hD.ends e) hs hext
  have h' := hext
  unfold CylindricalEnd.HasBubbleDiscOperator at h'
  rw [hs] at h'
  obtain ⟨hsm, hid⟩ := h'
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (order_one_le hD)).symm⟩
  have hm' : k - 1 = m := by omega
  obtain ⟨C, hC, hb⟩ := discImage_bound discOp (fun d i j => (hin.2 d i j).good)
    (fun i j => (hin.1 i j).good) m
  refine ⟨C, hC, fun f hf => ?_⟩
  have hj : ∀ j, ∃ G, HasChartWeakJet bubbleDisc (m + 1) 2 (fun x => f x j) G := by
    intro j
    rw [← hm]
    exact hf j
  choose G hG using hj
  obtain ⟨h1, h2⟩ := hb f G hG
  refine ⟨discImage discOp f G, ?_, discImage_weak discOp hsm hG, ?_, ?_⟩
  · rw [hm']
    exact h1
  · have h := discImage_weak_pull (D.endData e) (end_smooth hD e) discOp J hid hG
    have e' : (fun y => bubbleTargetPull (D.endData e).direction (D.endData e).start J
        (discImage discOp f G) y) = fun y =>
        Mmat (D.endData e).direction (D.endData e).start J y *ᵥ discImage discOp f G
          (bubbleParam (D.endData e).direction (D.endData e).start y) :=
      funext fun y => bubbleTargetPull_eq _ _ _ _ _
    rw [e']
    exact h
  · rw [hm', hm]
    exact h2

theorem exists_image (hD : D.Admissible k δb δm) (hpb : PullbackNormBound)
    (discOp : D.E → ChartFirstOrder ι)
    (hext : ∀ e, (D.endData e).HasBubbleDiscOperator (discOp e)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ ordinarySrcSections D k δb δm,
      ∃ η ∈ ordinaryTgtSections D k δb δm,
        IsWeakImage D δb δm (incSrcRep D δb δm u) (incTgtRep D η) ∧
        IsOrdinaryDiscImage D discOp u η ∧
        ordinaryTgtNorm D k δb δm η ≤ C * ordinarySrcNorm D k δb δm u := by
  obtain ⟨C1, hC1, hS⟩ := incSrc_bound hD hpb
  obtain ⟨C2, hC2, hW⟩ := weakImageBound ι D k δb δm hD
  have hb : ∀ e : D.E, ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ J A, (D.endData e).spectral = .bubble J A →
      ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec bubbleDisc k 2 f →
      ∃ g : PlaneCoord → ι → ℝ, IsChartSobolevVec bubbleDisc (k - 1) 2 g ∧
        (discOp e).WeakEquation bubbleDisc f g ∧
        (D.endData e).op.WeakEquation (D.endData e).region.strip
          (fun y => f (bubbleParam (D.endData e).direction (D.endData e).start y))
          (fun y => bubbleTargetPull (D.endData e).direction (D.endData e).start J g y) ∧
        chartSobolevNormVec bubbleDisc (k - 1) 2 g ≤
          Cb * chartSobolevNormVec bubbleDisc k 2 f := by
    intro e
    cases hs : (D.endData e).spectral with
    | main mo => exact ⟨0, le_rfl, fun J A h => by simp at h⟩
    | bubble J A =>
      obtain ⟨C, hC, h⟩ := bubble_image hD e (discOp e) (hext e) hs
      refine ⟨C, hC, fun J' A' h' f hf => ?_⟩
      cases h'
      exact h f hf
  choose Cb hCb0 hCb using hb
  have hC21 : 0 ≤ C2 * C1 := mul_nonneg hC2 hC1
  refine ⟨C2 * C1 + ∑ e, (Cb e + C2 * C1), add_nonneg hC21
    (Finset.sum_nonneg fun e _ => add_nonneg (hCb0 e) hC21), fun u hu => ?_⟩
  obtain ⟨t, ht, hwi, htn⟩ := hW _ (hS u hu).1
  set N := ordinarySrcNorm D k δb δm u with hN
  have htN : tgtNorm D k δb δm t ≤ C2 * C1 * N := by
    refine htn.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS u hu).2 hC2
  have hu' := (ordSrcSections_iff D k δb δm u).1 hu
  have hN0 : 0 ≤ N := by
    rw [hN, ordSrcNorm_eq]
    exact add_nonneg (core_norm_nonneg _ _) (Finset.sum_nonneg fun _ _ => nrmS_nonneg _)
  have hnS : ∀ e, nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k
      (u.2 e) ≤ N := by
    intro e
    rw [hN, ordSrcNorm_eq]
    refine le_trans ?_ (le_add_of_nonneg_left (core_norm_nonneg _ _))
    exact Finset.single_le_sum (f := fun e => nrmS (ordinaryEndModel D δb δm e)
      (D.endData e).direction (D.endData e).start k (u.2 e))
      (fun _ _ => nrmS_nonneg _) (Finset.mem_univ e)
  have hend : ∀ e : D.E, ∃ g : PlaneCoord → ι → ℝ,
      PreT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1) g ∧
      (∀ J A, (D.endData e).spectral = .bubble J A →
        (discOp e).WeakEquation bubbleDisc (u.2 e) g) ∧
      (D.endData e).op.WeakEquation (D.endData e).region.strip
        (srcEndExpr D δb δm (incSrcRep D δb δm u) e)
        (fun y => tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start
          g y) ∧
      (∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
        tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start g y =
          t.2 e y) ∧
      nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1) g ≤
        (Cb e + C2 * C1) * N := by
    intro e
    have htw : endSobolevNormVec (D.endData e).region (k - 1) (tgtWeighted D δb δm t e) ≤
        C2 * C1 * N := by
      refine le_trans ?_ htN
      unfold tgtNorm
      refine le_trans ?_ (le_add_of_nonneg_left (core_norm_nonneg _ _))
      exact Finset.single_le_sum (f := fun e => endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D δb δm t e)) (fun _ _ => endNormVec_nonneg _ _ _) (Finset.mem_univ e)
    cases hs : (D.endData e).spectral with
    | main mo =>
      have ew : tgtWeighted D δb δm t e = fun y =>
          Real.exp (δm * ((D.endData e).direction.region (D.endData e).start).distance y) •
            t.2 e y := by
        funext y
        rw [tgtWeighted, (endWeight_of_model e).2 mo hs]
        rfl
      refine ⟨t.2 e, ?_, fun J A h => by simp at h, hwi.2 e, Eventually.of_forall fun _ => rfl,
        ?_⟩
      · rw [model_main e hs]
        show IsEndSobolevVec _ _ _
        rw [← ew]
        exact ht.2.1 e
      · rw [model_main e hs]
        show endSobolevNormVec _ _ _ ≤ _
        rw [← ew]
        exact htw.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hCb0 e)) hN0)
    | bubble J A =>
      have hf : IsChartSobolevVec bubbleDisc k 2 (u.2 e) := by
        have h := hu'.2.1 e
        rw [model_bubble e hs] at h
        exact h.1
      obtain ⟨g, hg, hd, hw, hb'⟩ := hCb e J A hs (u.2 e) hf
      have esrc : srcEndExpr D δb δm (incSrcRep D δb δm u) e = fun y =>
          u.2 e (bubbleParam (D.endData e).direction (D.endData e).start y) := by
        rw [srcEndExpr_incSrcRep]
        funext y
        simp only [ordinarySrcExpr, model_bubble e hs]
      have hw' : (D.endData e).op.WeakEquation (D.endData e).region.strip
          (srcEndExpr D δb δm (incSrcRep D δb δm u) e)
          (fun y => bubbleTargetPull (D.endData e).direction (D.endData e).start J g y) := by
        rw [esrc]
        exact hw
      refine ⟨g, ?_, fun _ _ _ => hd, hw', ?_, ?_⟩
      · rw [model_bubble e hs]
        exact hg
      · exact weakEquation_unique _ (D.endData e).region.isOpen_strip hw' (hwi.2 e)
      · rw [model_bubble e hs]
        refine hb'.trans ?_
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (hCb0 e))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC21) hN0)
        have h := hnS e
        rw [model_bubble e hs] at h
        exact h
  choose g hg1 hg2 hg3 hg4 hg5 using hend
  refine ⟨(t.1, g), ?_, ⟨fun a => hwi.1 a, fun e => ?_⟩, fun e => ?_, ?_⟩
  · rw [ordTgtSections_iff]
    refine ⟨ht.1, hg1, fun e => ?_⟩
    have hcol : (D.endData e).collar ⊆ (D.endData e).region.strip := (D.endData e).collar_sub
    filter_upwards [ht.2.2 e, ae_restrict_of_ae_restrict_of_subset hcol (hg4 e)] with y h1 h2
    show t.1 _ _ = _ *ᵥ tgtExprOf _ _ _ (g e) y
    rw [h2]
    exact h1
  · have e' : (incTgtRep D ((t.1, g) : OrdinaryTuple D)).2 e = fun y =>
        tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start (g e) y :=
      funext fun y => incTgtRep_snd D _ e y
    rw [e']
    exact hg3 e
  · cases hs : (D.endData e).spectral with
    | main mo => trivial
    | bubble J A => exact hg2 e J A hs
  · rw [ordTgtNorm_eq]
    have hcore : D.puncturedSobolevNorm (k - 1) 2 t.1 ≤ C2 * C1 * N := by
      refine le_trans ?_ htN
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => endNormVec_nonneg _ _ _)
    rw [add_mul, Finset.sum_mul]
    exact add_le_add hcore (Finset.sum_le_sum fun e _ => hg5 e)

/-- The ordinary operator between the ordinary realizations. -/
theorem exists_ordOp (hD : D.Admissible k δb δm) (hpb : PullbackNormBound)
    (discOp : D.E → ChartFirstOrder ι)
    (hext : ∀ e, (D.endData e).HasBubbleDiscOperator (discOp e)) :
    ∃ op : (ordSrcData hD hpb).Space →L[ℝ] (ordTgtData hD).Space,
      ∀ x u η, (ordSrcData hD hpb).rel x u → (ordTgtData hD).rel (op x) η →
        IsOrdinaryWeakImage D δb δm u η ∧ IsOrdinaryDiscImage D discOp u η := by
  classical
  obtain ⟨C, hC, h⟩ := exists_image hD hpb discOp hext
  choose img0 hmem hwi hdi hbd using h
  set img : OrdinaryTuple D → OrdinaryTuple D := fun u =>
    if hu : u ∈ ordinarySrcSections D k δb δm then img0 u hu else 0 with himg
  have eimg : ∀ u (hu : u ∈ ordinarySrcSections D k δb δm), img u = img0 u hu := fun u hu =>
    dif_pos hu
  have hsub : ∀ a b : OrdinaryTuple D, a ∈ ordinaryTgtSections D k δb δm →
      b ∈ ordinaryTgtSections D k δb δm → a - b ∈ ordinaryTgtSections D k δb δm := by
    intro a b ha hb'
    have h := (ordTgtData hD).add_mem a _ ha ((ordTgtData hD).smul_mem (-1) b hb')
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  have incsub : ∀ a b : OrdinaryTuple D, incTgtRep D (a - b) = incTgtRep D a - incTgtRep D b := by
    intro a b
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, incTgtRep_add, incTgtRep_smul, neg_one_smul,
      ← sub_eq_add_neg]
  have img_mem : ∀ s ∈ (ordSrcData hD hpb).carrier, img s ∈ (ordTgtData hD).carrier := by
    intro s hs
    rw [eimg s hs]
    exact hmem s hs
  have img_add : ∀ s t, s ∈ (ordSrcData hD hpb).carrier → t ∈ (ordSrcData hD hpb).carrier →
      (ordTgtData hD).nrm (img (s + t) - (img s + img t)) = 0 := by
    intro s t hs ht
    have hst := (ordSrcData hD hpb).add_mem s t hs ht
    rw [eimg s hs, eimg t ht, eimg _ hst]
    refine tgt_null hD hpb (hsub _ _ (hmem _ hst)
      ((ordTgtData hD).add_mem _ _ (hmem s hs) (hmem t ht))) ?_
    rw [incsub, incTgtRep_add]
    refine weakImage_null hD (hwi _ hst) ?_
    rw [incSrcRep_add]
    exact weakImage_add hD (hwi s hs) (hwi t ht)
  have img_smul : ∀ (c : ℝ) s, s ∈ (ordSrcData hD hpb).carrier →
      (ordTgtData hD).nrm (img (c • s) - c • img s) = 0 := by
    intro c s hs
    have hcs := (ordSrcData hD hpb).smul_mem c s hs
    rw [eimg s hs, eimg _ hcs]
    refine tgt_null hD hpb (hsub _ _ (hmem _ hcs) ((ordTgtData hD).smul_mem c _ (hmem s hs))) ?_
    rw [incsub, incTgtRep_smul]
    refine weakImage_null hD (hwi _ hcs) ?_
    rw [incSrcRep_smul]
    exact weakImage_smul c (hwi s hs)
  have bound : ∀ s ∈ (ordSrcData hD hpb).carrier,
      (ordTgtData hD).nrm (img s) ≤ C * (ordSrcData hD hpb).nrm s := by
    intro s hs
    rw [eimg s hs]
    exact hbd s hs
  obtain ⟨op, hop⟩ := exists_op (ordSrcData hD hpb) (ordTgtData hD) img img_mem img_add img_smul
    C bound
  refine ⟨op, fun x u η hx hη => ?_⟩
  obtain ⟨hu, hη', h0⟩ := hop x u η hx hη
  have hu' : u ∈ ordinarySrcSections D k δb δm := hu
  rw [eimg u hu'] at h0
  set ζ := img0 u hu' with hζ
  have hζm : ζ ∈ ordinaryTgtSections D k δb δm := hmem u hu'
  have hηm : η ∈ ordinaryTgtSections D k δb δm := hη'
  have hdiff := hsub η ζ hηm hζm
  have h0' : ordinaryTgtNorm D k δb δm (η - ζ) = 0 := h0
  obtain ⟨C3, -, hinc⟩ := incTgt_bound hD hpb
  have hn : tgtNorm D k δb δm (incTgtRep D η - incTgtRep D ζ) = 0 := by
    have h := (hinc _ hdiff).2
    rw [h0', mul_zero, incsub] at h
    exact le_antisymm h (tgtNorm_nonneg' _)
  obtain ⟨h1, h2⟩ := tgt_ae_eq hD (hinc η hηm).1 (hinc ζ hζm).1 hn
  refine ⟨⟨fun a => ?_, fun e => ?_⟩, fun e => ?_⟩
  · exact weakEquation_congr _ (hD.isOpen_puncturedTarget a) ((hwi u hu').1 a)
      Filter.EventuallyEq.rfl (Filter.EventuallyEq.symm (h1 a))
  · exact weakEquation_congr _ (D.endData e).region.isOpen_strip ((hwi u hu').2 e)
      Filter.EventuallyEq.rfl (Filter.EventuallyEq.symm (h2 e))
  · have hdisc := hdi u hu' e
    cases hs : (D.endData e).spectral with
    | main mo => trivial
    | bubble J A =>
      rw [hs] at hdisc
      have hz : nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
          (k - 1) ((η - ζ).2 e) = 0 := by
        rw [ordTgtNorm_eq] at h0'
        have h := (add_eq_zero_iff_of_nonneg (core_norm_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => nrmT_nonneg _)).1 h0'
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => nrmT_nonneg _).1 h.2 e
          (Finset.mem_univ e)
      have hp := ((ordTgtSections_iff D k δb δm _).1 hdiff).2.1 e
      rw [model_bubble e hs] at hz hp
      have hae := sobVec_ae_zero hp hz
      have heq : ζ.2 e =ᵐ[volume.restrict bubbleDisc] η.2 e := by
        filter_upwards [hae] with y hy
        exact (sub_eq_zero.1 hy).symm
      exact weakEquation_congr _ isOpen_bubbleDisc hdisc Filter.EventuallyEq.rfl heq

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
