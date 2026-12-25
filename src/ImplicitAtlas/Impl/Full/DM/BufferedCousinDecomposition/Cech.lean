import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Transport

/-!
# Čech cocycles of the normalization cover and the data of the linear problem

A compatible datum of the linear problem on the working cover is the same as a Čech one-cocycle,
on the cover of the normalization of the central fibre, with values in holomorphic vector fields
vanishing at the special points.  On a product-product or product-branch overlap the cocycle is the
local coefficient of the datum times the chart factor, the opposite edge carries the opposite sign,
and two different branch discs do not meet.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- A holomorphic field on `S` which vanishes at the special points of `S`. -/
def FieldOn {D : WorkingCover F b}
    (s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N)
    (S : Set (F.obj b).val.curve.N) (f : (F.obj b).val.curve.N → ℂ) : Prop :=
  HolField S f ∧ ∀ k, s k ∈ S → f (s k) = 0

variable {D : WorkingCover F b}

/-- A Čech one-cocycle of the normalization cover. -/
def CechOk (C : NormalizationCharts D)
    (s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N)
    (θ : NI D → NI D → (F.obj b).val.curve.N → ℂ) : Prop :=
  (∀ i j, FieldOn (D := D) s (C.U i ∩ C.U j) (θ i j)) ∧
    ∀ i j k, ∀ x ∈ C.U i ∩ C.U j ∩ C.U k, θ i k x = θ i j x + θ j k x

/-- Two data agree on the overlaps (the smoothing parameters are not compared). -/
def SameData (z w : Dat D) : Prop :=
  (∀ i j, ∀ z' ∈ D.Ov i j, z.θ i j z' = w.θ i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ax i j, z.θx i j z' = w.θx i j z') ∧
  (∀ i j, ∀ z' ∈ D.Ay i j, z.θy i j z' = w.θy i j z')

/-- The datum of the linear problem read off a cocycle. -/
def readDat (C : NormalizationCharts D) (τ : NI D → NI D → (F.obj b).val.curve.N → ℂ) : Dat D where
  θ i j := localField C (pi D i) (τ (pi D i) (pi D j))
  θx i j := localField C (pi D i) (τ (pi D i) (xi D j))
  θy i j := localField C (pi D i) (τ (pi D i) (yi D j))
  s := 0

private def bval (z : Dat D) (i : Fin D.m) (a : Fin D.δ × Bool) : ℂ → ℂ :=
  cond a.2 (z.θx i a.1) (z.θy i a.1)

private def bdom (D : WorkingCover F b) (i : Fin D.m) (a : Fin D.δ × Bool) : Set ℂ :=
  cond a.2 (D.Ax i a.1) (D.Ay i a.1)

private def prodEdge (C : NormalizationCharts D) (z : Dat D) (i j : Fin D.m)
    (x : (F.obj b).val.curve.N) : ℂ :=
  z.θ i j (C.coord (pi D i) x) * factor C (pi D i) x

private def branchEdge (C : NormalizationCharts D) (z : Dat D) (i : Fin D.m)
    (a : Fin D.δ × Bool) (x : (F.obj b).val.curve.N) : ℂ :=
  bval z i a (C.coord (pi D i) x) * factor C (pi D i) x

private def encode (C : NormalizationCharts D) (z : Dat D) :
    NI D → NI D → (F.obj b).val.curve.N → ℂ
  | .inl i, .inl j => prodEdge C z i j
  | .inl i, .inr a => branchEdge C z i a
  | .inr a, .inl i => fun x => -branchEdge C z i a x
  | .inr _, .inr _ => fun _ => 0

private theorem ov_mem (C : NormalizationCharts D) {i j : Fin D.m} {w : ℂ} (hw : w ∈ D.Ov i j) :
    C.p (pi D i) w ∈ C.U (pi D j) := by
  rw [C.overlap i j w hw]
  exact C.p_mem (pi D j) _ (D.Ov_spec hw).2.1

private theorem bdom_mem (C : NormalizationCharts D) {i : Fin D.m} {a : Fin D.δ × Bool} {w : ℂ}
    (hw : w ∈ bdom D i a) : C.p (pi D i) w ∈ C.U (.inr a) := by
  obtain ⟨k, e⟩ := a
  cases e
  · have h : w ∈ D.Ay i k := hw
    rw [C.overlap_y i k w h]
    exact C.p_mem (yi D k) _ (mem_ball_zero_iff.2 (D.work_bound h.2.1).2)
  · have h : w ∈ D.Ax i k := hw
    rw [C.overlap_x i k w h]
    exact C.p_mem (xi D k) _ (mem_ball_zero_iff.2 (D.work_bound h.2.1).1)

private theorem mem_bdom (C : NormalizationCharts D) (i : Fin D.m) (a : Fin D.δ × Bool)
    (x : (F.obj b).val.curve.N) (hi : x ∈ C.U (pi D i)) (ha : x ∈ C.U (.inr a)) :
    C.coord (pi D i) x ∈ bdom D i a := by
  obtain ⟨k, e⟩ := a
  cases e
  · exact C.overlap_y_mem i k x hi ha
  · exact C.overlap_x_mem i k x hi ha

private theorem coord_overlap (C : NormalizationCharts D) (i j : Fin D.m)
    (x : (F.obj b).val.curve.N) (hi : x ∈ C.U (pi D i)) (hj : x ∈ C.U (pi D j)) :
    C.coord (pi D j) x = D.G i j (C.coord (pi D i) x) := by
  have hw := C.overlap_mem i j x hi hj
  have h := C.overlap i j _ hw
  rw [C.p_coord (pi D i) x hi] at h
  calc C.coord (pi D j) x
      = C.coord (pi D j) (C.p (pi D j) (D.G i j (C.coord (pi D i) x))) := congrArg _ h
    _ = _ := C.coord_p (pi D j) _ (D.Ov_spec hw).2.1

private theorem factor_overlap (C : NormalizationCharts D) (i j : Fin D.m)
    (x : (F.obj b).val.curve.N) (hi : x ∈ C.U (pi D i)) (hj : x ∈ C.U (pi D j)) :
    factor C (pi D i) x =
      deriv (D.G i j) (C.coord (pi D i) x) * factor C (pi D j) x := by
  have h := (normalization_transport C).2.2.1 i j _ (C.overlap_mem i j x hi hj)
  rwa [C.p_coord (pi D i) x hi] at h

private theorem localField_coord (C : NormalizationCharts D) (i : Fin D.m) (φ : ℂ → ℂ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.r) :
    localField C (pi D i) (fun x => φ (C.coord (pi D i) x) * factor C (pi D i) x) w = φ w := by
  unfold localField
  dsimp only
  rw [C.coord_p (pi D i) w hw]
  exact mul_div_cancel_right₀ _ (factor_ne_zero C _ _ (C.p_mem (pi D i) w hw))

private theorem holField_coord (C : NormalizationCharts D) (i : Fin D.m)
    (S : Set (F.obj b).val.curve.N) (hS : IsOpen S) (hSU : S ⊆ C.U (pi D i)) (φ : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) D.r ∩ C.p (pi D i) ⁻¹' S)) :
    HolField S (fun x => φ (C.coord (pi D i) x) * factor C (pi D i) x) :=
  (holField_iff C (pi D i) S hS hSU _).2
    (hφ.congr fun _ hw => localField_coord C i φ hw.1)

private theorem holField_neg {S : Set (F.obj b).val.curve.N} {f : (F.obj b).val.curve.N → ℂ}
    (h : HolField S f) : HolField S (fun x => -f x) := by
  intro x hx
  obtain ⟨X, hX, hev⟩ := h x hx
  exact ⟨fun z => -X z, hX.neg, hev.mono fun z hz => by simp only [hz, neg_mul]⟩

private theorem holField_zero (S : Set (F.obj b).val.curve.N) :
    HolField S (fun _ => (0 : ℂ)) := fun _ _ =>
  ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun _ => (zero_mul _).symm⟩

/-- **Compatible data are exactly the Čech cocycles of the normalization cover.** -/
theorem cech_transport (C : NormalizationCharts D)
    (s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N)
    (hs : Set.range s = specialSet F b) :
    (∀ z : Dat D, D.DatOk z →
      ∃ θ, CechOk C s θ ∧ SameData z (readDat C θ)) ∧
    (∀ θ, CechOk C s θ → D.DatOk (readDat C θ)) := by
  constructor
  · intro z hz
    have hbr : ∀ (a c : Fin D.δ × Bool) (x : (F.obj b).val.curve.N),
        x ∈ C.U (.inr a) → x ∈ C.U (.inr c) → a = c := by
      intro a c x ha hc
      by_contra h
      exact Set.disjoint_left.1 (C.branch_disjoint h) ha hc
    have hbd : ∀ (i : Fin D.m) (a : Fin D.δ × Bool),
        DifferentiableOn ℂ (bval z i a) (bdom D i a) := by
      intro i a
      obtain ⟨k, e⟩ := a
      cases e
      · exact (hz.2.2.1 i k).2
      · exact (hz.2.2.1 i k).1
    have K1 : ∀ (i j k : Fin D.m) (x : (F.obj b).val.curve.N), x ∈ C.U (pi D i) →
        x ∈ C.U (pi D j) → x ∈ C.U (pi D k) →
        prodEdge C z i k x = prodEdge C z i j x + prodEdge C z j k x := by
      intro i j k x hi hj hk
      have hij := C.overlap_mem i j x hi hj
      have h := hz.2.1 i j k _ hij (C.overlap_mem i k x hi hk)
      have hne := D.G_deriv_ne hij
      unfold prodEdge
      rw [coord_overlap C i j x hi hj, h, factor_overlap C i j x hi hj]
      field_simp
      ring
    have K2 : ∀ (i j : Fin D.m) (a : Fin D.δ × Bool) (x : (F.obj b).val.curve.N),
        x ∈ C.U (pi D i) → x ∈ C.U (pi D j) → x ∈ C.U (.inr a) →
        branchEdge C z i a x = prodEdge C z i j x + branchEdge C z j a x := by
      intro i j a x hi hj ha
      have hij := C.overlap_mem i j x hi hj
      have hia := mem_bdom C i a x hi ha
      have hne := D.G_deriv_ne hij
      have h : z.θ i j (C.coord (pi D i) x) = bval z i a (C.coord (pi D i) x) -
          bval z j a (D.G i j (C.coord (pi D i) x)) / deriv (D.G i j) (C.coord (pi D i) x) := by
        obtain ⟨k, e⟩ := a
        cases e
        · exact hz.2.2.2.2 i j k _ hij hia
        · exact hz.2.2.2.1 i j k _ hij hia
      unfold prodEdge branchEdge
      rw [coord_overlap C i j x hi hj, h, factor_overlap C i j x hi hj]
      field_simp
      ring
    have hcoc : ∀ i j k, ∀ x ∈ C.U i ∩ C.U j ∩ C.U k,
        encode C z i k x = encode C z i j x + encode C z j k x := by
      rintro i j k x ⟨⟨hi, hj⟩, hk⟩
      rcases i with i | a <;> rcases j with j | c <;> rcases k with k | e <;>
        simp only [encode]
      · exact K1 i j k x hi hj hk
      · exact K2 i j e x hi hj hk
      · linear_combination -(K2 i k c x hi hk hj)
      · obtain rfl := hbr c e x hj hk
        rw [add_zero]
      · linear_combination (K2 j k a x hj hk hi)
      · obtain rfl := hbr a e x hi hk
        ring
      · obtain rfl := hbr a c x hi hj
        ring
      · ring
    have hself : ∀ i x, x ∈ C.U i → encode C z i i x = 0 := by
      intro i x hx
      have h := hcoc i i i x ⟨⟨hx, hx⟩, hx⟩
      linear_combination (-1 : ℂ) * h
    have hol : ∀ i j, HolField (C.U i ∩ C.U j) (encode C z i j) := by
      intro i j
      rcases i with i | a <;> rcases j with j | c
      · refine holField_coord C i _ ((C.isOpen _).inter (C.isOpen _)) inter_subset_left _
          ((hz.1 i j).mono fun w hw => ?_)
        have h := C.overlap_mem i j _ hw.2.1 hw.2.2
        rwa [C.coord_p (pi D i) w hw.1] at h
      · refine holField_coord C i _ ((C.isOpen _).inter (C.isOpen _)) inter_subset_left _
          ((hbd i c).mono fun w hw => ?_)
        have h := mem_bdom C i c _ hw.2.1 hw.2.2
        rwa [C.coord_p (pi D i) w hw.1] at h
      · refine holField_neg (holField_coord C j _ ((C.isOpen _).inter (C.isOpen _))
          inter_subset_right _ ((hbd j a).mono fun w hw => ?_))
        have h := mem_bdom C j a _ hw.2.2 hw.2.1
        rwa [C.coord_p (pi D j) w hw.1] at h
      · exact holField_zero _
    refine ⟨encode C z, ⟨fun i j => ⟨hol i j, fun k hk => ?_⟩, hcoc⟩, ?_, ?_, ?_⟩
    · have hij : i = j :=
        C.special_unique (s k) (hs ▸ mem_range_self k) i j hk.1 hk.2
      subst hij
      exact hself i (s k) hk.1
    · exact fun i j w hw => (localField_coord C i (z.θ i j) hw.1).symm
    · exact fun i j w hw => (localField_coord C i (z.θx i j) hw.1).symm
    · exact fun i j w hw => (localField_coord C i (z.θy i j) hw.1).symm
  · rintro τ ⟨hf, hc⟩
    have hself : ∀ i x, x ∈ C.U i → τ i i x = 0 := by
      intro i x hx
      have h := hc i i i x ⟨⟨hx, hx⟩, hx⟩
      linear_combination (-1 : ℂ) * h
    have hanti : ∀ i j x, x ∈ C.U i → x ∈ C.U j → τ j i x = -τ i j x := by
      intro i j x hi hj
      have h := hc i j i x ⟨⟨hi, hj⟩, hi⟩
      rw [hself i x hi] at h
      linear_combination (-1 : ℂ) * h
    have hd : ∀ (i : Fin D.m) (a : NI D),
        DifferentiableOn ℂ (localField C (pi D i) (τ (pi D i) a))
          (ball (0 : ℂ) D.r ∩ C.p (pi D i) ⁻¹' (C.U (pi D i) ∩ C.U a)) := fun i a =>
      (holField_iff C (pi D i) _ ((C.isOpen _).inter (C.isOpen _)) inter_subset_left _).1
        (hf (pi D i) a).1
    have branch : ∀ (i j : Fin D.m) (a : Fin D.δ × Bool), ∀ w ∈ D.Ov i j, w ∈ bdom D i a →
        localField C (pi D i) (τ (pi D i) (pi D j)) w =
          localField C (pi D i) (τ (pi D i) (.inr a)) w -
            localField C (pi D j) (τ (pi D j) (.inr a)) (D.G i j w) / deriv (D.G i j) w := by
      intro i j a w hij hia
      have hi : C.p (pi D i) w ∈ C.U (pi D i) := C.p_mem (pi D i) w hij.1
      have hj := ov_mem C hij
      have ha := bdom_mem C hia
      have hGj : C.p (pi D j) (D.G i j w) = C.p (pi D i) w := (C.overlap i j w hij).symm
      have ht := (normalization_transport C).2.2.1 i j w hij
      have hne := D.G_deriv_ne hij
      have hnz := factor_ne_zero C (pi D j) _ hj
      unfold localField
      rw [hGj, ht, hc (pi D i) (.inr a) (pi D j) _ ⟨⟨hi, ha⟩, hj⟩,
        hanti (pi D j) (.inr a) _ hj ha]
      field_simp
      ring
    refine ⟨fun i j => (hd i (pi D j)).mono fun w hw =>
        ⟨hw.1, C.p_mem (pi D i) w hw.1, ov_mem C hw⟩, ?_,
      fun i j => ⟨(hd i (xi D j)).mono fun w hw =>
          ⟨hw.1, C.p_mem (pi D i) w hw.1, bdom_mem C (a := (j, true)) hw⟩,
        (hd i (yi D j)).mono fun w hw =>
          ⟨hw.1, C.p_mem (pi D i) w hw.1, bdom_mem C (a := (j, false)) hw⟩⟩,
      fun i j k w hij hik => branch i j (k, true) w hij hik,
      fun i j k w hij hik => branch i j (k, false) w hij hik⟩
    intro i j k w hij hik
    have hi : C.p (pi D i) w ∈ C.U (pi D i) := C.p_mem (pi D i) w hij.1
    have hj := ov_mem C hij
    have hk := ov_mem C hik
    have hGj : C.p (pi D j) (D.G i j w) = C.p (pi D i) w := (C.overlap i j w hij).symm
    have ht := (normalization_transport C).2.2.1 i j w hij
    have hne := D.G_deriv_ne hij
    have hnz := factor_ne_zero C (pi D j) _ hj
    show localField C (pi D i) (τ (pi D i) (pi D k)) w =
      localField C (pi D i) (τ (pi D i) (pi D j)) w +
        localField C (pi D j) (τ (pi D j) (pi D k)) (D.G i j w) / deriv (D.G i j) w
    unfold localField
    rw [hGj, ht, hc (pi D i) (pi D j) (pi D k) _ ⟨⟨hi, hj⟩, hk⟩]
    field_simp
    ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end
