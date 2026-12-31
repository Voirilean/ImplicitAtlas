import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Boundary

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

variable {δ S : ℝ}
abbrev NeckH (ι : Type) [Fintype ι] (k : ℕ) (δ S : ℝ) :=
  ↥(cylGraph ι k (PieceKind.bubbleNeck S).region δ)

def mid (S t : ℝ) : PlaneCoord := !₂[t,3*S]

lemma midIn (hs : 0 < S) (t : ℝ) : mid S t ∈ (PieceKind.bubbleNeck S).region.strip := by
  change 0 < 3*S ∧ 3*S < 6*S
  constructor <;> linarith

lemma midCont (hs : 0 < S) (v : NeckH ι k δ S) :
    Continuous (fun t => cylFn v (mid S t)) := by
  have hm : Continuous (mid S) := by
    apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℝ)).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  exact (cylSpec v).1.comp_continuous hm (midIn hs)

lemma midInt (hs : 0 < S) (v : NeckH ι k δ S) :
    IntegrableOn (fun t => cylFn v (mid S t)) (Ioc (0:ℝ) 1) :=
  ((midCont hs v).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

lemma midBound (hk : 2 ≤ k) (hδ : 0 < δ) (hs : 0 < S) :
    ∃ C : ℝ, ∀ v : NeckH ι k δ S,
      ‖∫ t in Ioc (0:ℝ) 1, cylFn v (mid S t)‖ ≤ C * ‖v‖ := by
  obtain ⟨C,_,hb⟩ := bandBound (ι := ι) (PieceKind.bubbleNeck S).region hk hδ hs
  refine ⟨C,fun v => (norm_integral_le_integral_norm _).trans ?_⟩
  have he : (∫ _t in Ioc (0:ℝ) 1, C * ‖v‖) = C * ‖v‖ := by simp
  refine le_trans ?_ he.le
  refine integral_mono_ae (midInt hs v).norm (integrableOn_const.mpr (Or.inr (by simp))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
  refine hb (mid S t) (show |t| ≤ 1 by rw [abs_of_pos ht.1]; exact ht.2) ?_ v
  intro y hy
  have h := (coordDist y (mid S t) 1).trans_lt (Metric.mem_ball.mp hy)
  change |y 1 - 3*S| < S at h
  change 0 < y 1 ∧ y 1 < 6*S
  constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

def midMean (hk : 2 ≤ k) (hδ : 0 < δ) (hs : 0 < S) :
    NeckH ι k δ S →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ t in Ioc (0:ℝ) 1, cylFn v (mid S t)
      map_add' := by
        intro a b
        simp only [cylFn_add a b (midIn hs _)]
        exact integral_add (midInt hs a) (midInt hs b)
      map_smul' := by
        intro t a
        simp only [cylFn_smul t a (midIn hs _),RingHom.id_apply]
        exact integral_smul _ _ }
    (midBound (ι := ι) hk hδ hs).choose (midBound (ι := ι) hk hδ hs).choose_spec

lemma midMean_apply (hk : 2 ≤ k) (hδ : 0 < δ) (hs : 0 < S) (v : NeckH ι k δ S) :
    midMean hk hδ hs v = ∫ t in Ioc (0:ℝ) 1, cylFn v (mid S t) := rfl

lemma neckEquation (hs : 0 < S) (g : Raw ι) (c : ι → ℝ)
    (hg : IntegrableOn (fun t => g (mid S t)) (Ioc (0:ℝ) 1))
    (he : EqOn f (fun y => g y + c) (PieceKind.bubbleNeck S).region.strip) :
    (PieceKind.bubbleNeck S).IsConstant f c ↔ (∫ t in Ioc (0:ℝ) 1, g (mid S t)) = 0 := by
  have hfc : (fun t : ℝ => f !₂[t,3*S]) = fun t => g (mid S t) + c :=
    funext fun t => he (midIn hs t)
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioc (0:ℝ) 1) := integrableOn_const.mpr (Or.inr (by simp))
  have hc : (∫ _t in Ioc (0:ℝ) 1, c) = c := by simp
  have hg' : IntegrableOn (fun t => g (mid S t) + c) (Ioc (0:ℝ) 1) volume := hg.add hi
  rw [PieceKind.IsConstant, hfc, integral_add hg hi, hc]
  constructor
  · rintro ⟨_,_,h⟩
    exact add_right_cancel (h.symm.trans (zero_add c).symm)
  · intro h
    exact ⟨hs,hg',by rw [h,zero_add]⟩

lemma neckMode (hk : 2 ≤ k) (hδ : 0 < δ) (hs : 0 < S) (v : NeckH ι k δ S)
    (c : ι → ℝ) (he : EqOn f (fun y => cylFn v y + c) (PieceKind.bubbleNeck S).region.strip) :
    (PieceKind.bubbleNeck S).IsConstant f c ↔ v ∈ LinearMap.ker (midMean (ι := ι) hk hδ hs).toLinearMap := by
  rw [LinearMap.mem_ker]
  change _ ↔ midMean hk hδ hs v = 0
  rw [midMean_apply]
  exact neckEquation hs (cylFn v) c (midInt hs v) he

lemma endMode (v : EndH ι k δ) (c : ι → ℝ)
    (he : EqOn f (fun y => cylFn v y + c) PieceKind.bubbleEnd.region.strip) :
    PieceKind.bubbleEnd.IsConstant f c ↔ v ∈ decay ι k δ := by
  constructor
  · intro h ε hε
    obtain ⟨R,hR⟩ := h ε hε
    refine ⟨R,fun y hy hr => ?_⟩
    have hh := hR y hy hr
    rw [he (show y ∈ PieceKind.bubbleEnd.region.strip from hy),add_sub_cancel_right] at hh
    exact hh
  · intro h ε hε
    obtain ⟨R,hR⟩ := h ε hε
    refine ⟨R,fun y hy hr => ?_⟩
    rw [he (show y ∈ PieceKind.bubbleEnd.region.strip from hy),add_sub_cancel_right]
    exact hR y hy hr

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
