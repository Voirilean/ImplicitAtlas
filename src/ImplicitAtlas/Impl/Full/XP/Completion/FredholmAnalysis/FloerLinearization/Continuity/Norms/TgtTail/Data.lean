import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Nbhd

/-!
The data vector of the multiplier estimates for the pulled-back target norms, the multiplier built
from it, and the identity expressing the transported tail as this multiplier applied to the
reference tail.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff Topology

abbrev Idx (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)

abbrev dN (n : ℕ) : ℕ := Fintype.card (Idx n)

def ee (n : ℕ) : Idx n ≃ Fin (dN n) := Fintype.equivFin _

section Data

variable {n : ℕ}

def sc : (Fin (dN n) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (ee n (.inl ()))

def v0c : (Fin (dN n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ee n (.inr (.inl j)))

def v1c : (Fin (dN n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ee n (.inr (.inr (.inl j))))

def m1c : (Fin (dN n) → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ee n (.inr (.inr (.inr (.inl j)))))

def m2c : (Fin (dN n) → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (ee n (.inr (.inr (.inr (.inr (.inl j))))))

def m0c : (Fin (dN n) → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (ee n (.inr (.inr (.inr (.inr (.inr j))))))

def mk (s : ℝ) (v0 v1 : Fin n → ℝ) (m1 m2 m0 : Fin n × Fin n → ℝ) : Fin (dN n) → ℝ :=
  fun i => Sum.elim (fun _ => s) (Sum.elim v0 (Sum.elim v1 (Sum.elim m1 (Sum.elim m2 m0))))
    ((ee n).symm i)

variable (s : ℝ) (v0 v1 : Fin n → ℝ) (m1 m2 m0 : Fin n × Fin n → ℝ)

@[simp] theorem sc_mk : sc (mk s v0 v1 m1 m2 m0) = s := by
  simp [sc, mk]

@[simp] theorem v0c_mk : v0c (mk s v0 v1 m1 m2 m0) = v0 := by
  funext j; simp [v0c, mk]

@[simp] theorem v1c_mk : v1c (mk s v0 v1 m1 m2 m0) = v1 := by
  funext j; simp [v1c, mk]

@[simp] theorem m1c_mk : m1c (mk s v0 v1 m1 m2 m0) = m1 := by
  funext j; simp [m1c, mk]

@[simp] theorem m2c_mk : m2c (mk s v0 v1 m1 m2 m0) = m2 := by
  funext j; simp [m2c, mk]

@[simp] theorem m0c_mk : m0c (mk s v0 v1 m1 m2 m0) = m0 := by
  funext j; simp [m0c, mk]

theorem mk_sub (s' : ℝ) (v0' v1' : Fin n → ℝ) (m1' m2' m0' : Fin n × Fin n → ℝ) :
    mk s v0 v1 m1 m2 m0 - mk s' v0' v1' m1' m2' m0' =
      mk (s - s') (v0 - v0') (v1 - v1') (m1 - m1') (m2 - m2') (m0 - m0') := by
  funext i
  simp only [mk, Pi.sub_apply]
  rcases (ee n).symm i with a | a | a | a | a | a <;> simp

/-- Sums over the data vector split into the six blocks. -/
theorem sum_mk {M : Type*} [AddCommMonoid M] (F : ℝ → M) (s : ℝ) (v0 v1 : Fin n → ℝ)
    (m1 m2 m0 : Fin n × Fin n → ℝ) :
    ∑ i, F (mk s v0 v1 m1 m2 m0 i) =
      F s + ((∑ j, F (v0 j)) + ((∑ j, F (v1 j)) + ((∑ j, F (m1 j)) +
        ((∑ j, F (m2 j)) + ∑ j, F (m0 j))))) := by
  rw [← Equiv.sum_comp (ee n)]
  simp only [mk, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]

theorem sum_fun_mk {M : Type*} [AddCommMonoid M] {X : Type*} (F : (X → ℝ) → M) (s : X → ℝ)
    (v0 v1 : X → Fin n → ℝ) (m1 m2 m0 : X → Fin n × Fin n → ℝ) :
    ∑ i, F (fun y => mk (s y) (v0 y) (v1 y) (m1 y) (m2 y) (m0 y) i) =
      F s + ((∑ j, F (fun y => v0 y j)) + ((∑ j, F (fun y => v1 y j)) +
        ((∑ j, F (fun y => m1 y j)) + ((∑ j, F (fun y => m2 y j)) +
          ∑ j, F (fun y => m0 y j))))) := by
  rw [← Equiv.sum_comp (ee n)]
  simp only [mk, Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]

/-- The matrix with the given entries. -/
def matC : (Fin n × Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  ∑ ij : Fin n × Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ)
    ij).smulRight ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ij.2).smulRight
      (Pi.single ij.1 (1:ℝ) : Fin n → ℝ))

def entries (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : Fin n × Fin n → ℝ :=
  fun ij => B (Pi.single ij.2 1) ij.1

theorem matC_entries (B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : matC (entries B) = B := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  have hv : v = ∑ j, v j • (Pi.single j (1:ℝ) : Fin n → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Pi.single_smul]; simp
  have hB : B v k = ∑ j, v j * B (Pi.single j 1) k := by
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hB]
  simp only [matC, entries, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.single_eq_same]; ring
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne (Ne.symm hik)]; ring
  · intro h; exact absurd (Finset.mem_univ k) h

end Data

section Mult

variable {T : FloerTarget} {o : FloerEnd T} (A : FloerTube o) (Pm : FloerRealTransport T)

def PhiM (z : ℝ × (Fin (dN A.n) → ℝ)) : (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (1/2 : ℝ) • (Pt A Pm.map z.1 (v0c z.2) (v1c z.2) -
    (matC (m1c z.2 + m2c z.2)).comp
      ((Pt A Pm.map z.1 (v0c z.2) (v1c z.2)).comp (matC (m0c z.2))))

def domPair : Set (ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ)) :=
  {z | (z.1, z.2.1) ∈ domS A ∧ (z.1, z.2.2) ∈ domS A ∧
    (Ex A z.1 z.2.1, Ex A z.1 z.2.2) ∈ Pm.diagNbhd}

def piF : ℝ × (Fin (dN A.n) → ℝ) →L[ℝ] ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((v0c.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (v1c.comp (ContinuousLinearMap.snd ℝ _ _)))

def domF : Set (ℝ × (Fin (dN A.n) → ℝ)) := piF A ⁻¹' domPair A Pm

theorem isOpen_domPair : IsOpen (domPair A Pm) := by
  have h0 : Continuous fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) => (z.1, z.2.1) :=
    continuous_fst.prod_mk (continuous_fst.comp continuous_snd)
  have h1 : Continuous fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) => (z.1, z.2.2) :=
    continuous_fst.prod_mk (continuous_snd.comp continuous_snd)
  have hW := ((isOpen_domS A).preimage h0).inter ((isOpen_domS A).preimage h1)
  have hc0 := (Ex_smooth A).continuousOn.comp (h0.continuousOn (s :=
    (fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) => (z.1, z.2.1)) ⁻¹' domS A ∩
      (fun z => (z.1, z.2.2)) ⁻¹' domS A)) (fun z hz => hz.1)
  have hc1 := (Ex_smooth A).continuousOn.comp (h1.continuousOn (s :=
    (fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) => (z.1, z.2.1)) ⁻¹' domS A ∩
      (fun z => (z.1, z.2.2)) ⁻¹' domS A)) (fun z hz => hz.2)
  have h := (hc0.prod hc1).isOpen_inter_preimage hW Pm.isOpen_diagNbhd
  convert h using 1
  ext z
  simp only [domPair, mem_setOf_eq, mem_inter_iff, mem_preimage, Function.comp]
  tauto

theorem isOpen_domF : IsOpen (domF A Pm) := (isOpen_domPair A Pm).preimage (piF A).continuous

theorem Pt_smooth : ContDiffOn ℝ ∞
    (fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) => Pt A Pm.map z.1 z.2.1 z.2.2)
    (domPair A Pm) := by
  refine contDiffOn_of_locally_contDiffOn fun z0 hz0 => ?_
  obtain ⟨x1, hx1⟩ : ∃ x, x = Ex A z0.1 z0.2.1 := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = Ex A z0.1 z0.2.2 := ⟨_, rfl⟩
  have hs1 : x1 ∈ (extChartAt T.I x1).source := by simp
  have hs2 : x2 ∈ (extChartAt T.I x2).source := by simp
  have hd : (x1, x2) ∈ Pm.diagNbhd := by rw [hx1, hx2]; exact hz0.2.2
  obtain ⟨V1, V2, hV1, hV2, he1, he2, hPc⟩ := Pm.smooth_in_charts x1 x2 hd x1 x2 hs1 hs2
  have hl0 : ContDiff ℝ ∞ fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) => (z.1, z.2.1) :=
    contDiff_fst.prod (contDiff_fst.comp contDiff_snd)
  have hl1 : ContDiff ℝ ∞ fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) => (z.1, z.2.2) :=
    contDiff_fst.prod (contDiff_snd.comp contDiff_snd)
  obtain ⟨W0, hW0⟩ : ∃ W : Set (ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ)),
      W = (fun z => (z.1, z.2.1)) ⁻¹' (eS A x1 ∩ ex A x1 ⁻¹' V1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ W : Set (ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ)),
      W = (fun z => (z.1, z.2.2)) ⁻¹' (eS A x2 ∩ ex A x2 ⁻¹' V2) := ⟨_, rfl⟩
  have hW0o : IsOpen W0 := by
    rw [hW0]
    exact ((ex_smooth A x1).continuousOn.isOpen_inter_preimage (isOpen_eS A x1) hV1).preimage
      hl0.continuous
  have hW1o : IsOpen W1 := by
    rw [hW1]
    exact ((ex_smooth A x2).continuousOn.isOpen_inter_preimage (isOpen_eS A x2) hV2).preimage
      hl1.continuous
  refine ⟨W0 ∩ W1, hW0o.inter hW1o, ⟨?_, ?_⟩, ?_⟩
  · rw [hW0]
    refine ⟨⟨hz0.1, ?_⟩, ?_⟩
    · show Ex A z0.1 z0.2.1 ∈ (extChartAt T.I x1).source
      rw [← hx1]; exact hs1
    · show extChartAt T.I x1 (Ex A z0.1 z0.2.1) ∈ V1
      rw [← hx1]; exact he1
  · rw [hW1]
    refine ⟨⟨hz0.2.1, ?_⟩, ?_⟩
    · show Ex A z0.1 z0.2.2 ∈ (extChartAt T.I x2).source
      rw [← hx2]; exact hs2
    · show extChartAt T.I x2 (Ex A z0.1 z0.2.2) ∈ V2
      rw [← hx2]; exact he2
  have hmem : ∀ z ∈ domPair A Pm ∩ (W0 ∩ W1),
      (z.1, z.2.1) ∈ eS A x1 ∧ ex A x1 (z.1, z.2.1) ∈ V1 ∧
        (z.1, z.2.2) ∈ eS A x2 ∧ ex A x2 (z.1, z.2.2) ∈ V2 := by
    intro z hz
    have h0 := hz.2.1
    have h1 := hz.2.2
    rw [hW0] at h0
    rw [hW1] at h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  have ha : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      De A x1 (z.1, z.2.1)) (domPair A Pm ∩ (W0 ∩ W1)) :=
    (De_smooth A x1).comp hl0.contDiffOn fun z hz => (hmem z hz).1
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      Dl A x2 (z.1, ex A x2 (z.1, z.2.2))) (domPair A Pm ∩ (W0 ∩ W1)) := by
    have h : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
        (z.1, ex A x2 (z.1, z.2.2))) (domPair A Pm ∩ (W0 ∩ W1)) :=
      contDiffOn_fst.prod ((ex_smooth A x2).comp hl1.contDiffOn fun z hz => (hmem z hz).2.2.1)
    exact (Dl_smooth A x2).comp h fun z hz => ex_lS A x2 (hmem z hz).2.2.1
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ) =>
      (ex A x1 (z.1, z.2.1), ex A x2 (z.1, z.2.2))) (domPair A Pm ∩ (W0 ∩ W1)) :=
    ((ex_smooth A x1).comp hl0.contDiffOn fun z hz => (hmem z hz).1).prod
      ((ex_smooth A x2).comp hl1.contDiffOn fun z hz => (hmem z hz).2.2.1)
  have hP := (hPc.of_le (m := ∞) (by first | exact le_rfl | exact le_top)).comp hc
    (fun z hz => ⟨(hmem z hz).2.1, (hmem z hz).2.2.2⟩)
  refine (hb.clm_comp (hP.clm_comp ha)).congr fun z hz => ?_
  obtain ⟨h1, -, h2, -⟩ := hmem z hz
  have hu : Ex A z.1 z.2.2 ∈ (extChartAt T.I x2).source := h2.2
  have hi : Ex A z.1 z.2.2 ∈ A.image (z.1 : FloerTime) := Ex_mem A z.1 h2.1
  have e1 : (extChartAt T.I x1).symm (ex A x1 (z.1, z.2.1)) = Ex A z.1 z.2.1 :=
    (extChartAt T.I x1).left_inv h1.2
  have e2 : (extChartAt T.I x2).symm (ex A x2 (z.1, z.2.2)) = Ex A z.1 z.2.2 :=
    (extChartAt T.I x2).left_inv hu
  have f1 : extChartAt T.I x1 ((extChartAt T.I x1).symm (ex A x1 (z.1, z.2.1))) =
      ex A x1 (z.1, z.2.1) := by rw [e1]; rfl
  refine ContinuousLinearMap.ext fun w => ?_
  show Dlog A z.1 (Ex A z.1 z.2.2)
      (Pm.map (Ex A z.1 z.2.1) (Ex A z.1 z.2.2) (Dexp A z.1 z.2.1 w)) = _
  rw [Dlog_eq A x2 z.1 hu hi, Dexp_eq A x1 h1 w]
  show _ = Dl A x2 (z.1, ex A x2 (z.1, z.2.2))
    (T.toCoords x2 ((extChartAt T.I x2).symm (ex A x2 (z.1, z.2.2)))
      (Pm.map ((extChartAt T.I x1).symm (ex A x1 (z.1, z.2.1)))
        ((extChartAt T.I x2).symm (ex A x2 (z.1, z.2.2)))
        (T.fromCoords x1 ((extChartAt T.I x1).symm (ex A x1 (z.1, z.2.1)))
          (De A x1 (z.1, z.2.1) w))))
  unfold FloerTarget.toCoords FloerTarget.fromCoords
  rw [f1]
  generalize hy1 : (extChartAt T.I x1).symm (ex A x1 (z.1, z.2.1)) = y1
  generalize hy2 : (extChartAt T.I x2).symm (ex A x2 (z.1, z.2.2)) = y2
  rw [e1] at hy1
  rw [e2] at hy2
  subst hy1
  subst hy2
  rfl

theorem PhiM_smooth : ContDiffOn ℝ ∞ (PhiM A Pm) (domF A Pm) := by
  have hP : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin (dN A.n) → ℝ) =>
      Pt A Pm.map z.1 (v0c z.2) (v1c z.2)) (domF A Pm) :=
    (Pt_smooth A Pm).comp (piF A).contDiff.contDiffOn fun z hz => hz
  have h12 : ContDiff ℝ ∞ fun z : ℝ × (Fin (dN A.n) → ℝ) => matC (m1c z.2 + m2c z.2) :=
    matC.contDiff.comp ((m1c.contDiff.comp contDiff_snd).add (m2c.contDiff.comp contDiff_snd))
  have h0 : ContDiff ℝ ∞ fun z : ℝ × (Fin (dN A.n) → ℝ) => matC (m0c z.2) :=
    matC.contDiff.comp (m0c.contDiff.comp contDiff_snd)
  exact (hP.sub (h12.contDiffOn.clm_comp (hP.clm_comp h0.contDiffOn))).const_smul (1/2 : ℝ)

/-- The identity expressing the transported tail through the reference tail. -/
theorem PhiM_apply (J0 J1 : AlmostComplexStructure T.I T.M) (t s : ℝ) {v0 v1 : Fin A.n → ℝ}
    (hv0 : v0 ∈ A.dom (t : FloerTime)) (hv1 : v1 ∈ A.dom (t : FloerTime))
    (m1 m2 : Fin A.n × Fin A.n → ℝ) (hm : m1 + m2 = entries (Kj A J1 t v1))
    (g : Fin A.n → ℝ) :
    Dlog A t (Ex A t v1)
        (Pm.complexMap J0 J1 (Ex A t v0) (Ex A t v1) (Dexp A t v0 g)) =
      PhiM A Pm (t, mk s v0 v1 m1 m2 (entries (Kj A J0 t v0))) g := by
  have hu0 : Ex A t v0 ∈ A.image (t : FloerTime) := Ex_mem A t hv0
  have hu1 : Ex A t v1 ∈ A.image (t : FloerTime) := Ex_mem A t hv1
  have hl0 : A.log (t : FloerTime) (Ex A t v0) = v0 := (A.log_exp _ _ hv0).2
  have hl1 : A.log (t : FloerTime) (Ex A t v1) = v1 := (A.log_exp _ _ hv1).2
  have r0 : ∀ w : T.E, Dexp A t v0 (Dlog A t (Ex A t v0) w) = w := by
    intro w
    have h := Dexp_Dlog A t hu0 w
    rwa [hl0] at h
  have r1 : ∀ w : T.E, Dexp A t v1 (Dlog A t (Ex A t v1) w) = w := by
    intro w
    have h := Dexp_Dlog A t hu1 w
    rwa [hl1] at h
  have key : ∀ y : T.E,
      Dlog A t (Ex A t v1) ((show T.E →L[ℝ] T.E from J1.endo (Ex A t v1)) y) =
        Kj A J1 t v1 (Dlog A t (Ex A t v1) y) := by
    intro y
    show _ = Dlog A t (Ex A t v1) ((show T.E →L[ℝ] T.E from J1.endo (Ex A t v1))
      (Dexp A t v1 (Dlog A t (Ex A t v1) y)))
    rw [r1]
  have key0 : (show T.E →L[ℝ] T.E from J0.endo (Ex A t v0)) (Dexp A t v0 g) =
      Dexp A t v0 (Kj A J0 t v0 g) := by
    show _ = Dexp A t v0 (Dlog A t (Ex A t v0)
      ((show T.E →L[ℝ] T.E from J0.endo (Ex A t v0)) (Dexp A t v0 g)))
    rw [r0]
  have e1 : matC (m1 + m2) = Kj A J1 t v1 := by rw [hm, matC_entries]
  have e0 : matC (entries (Kj A J0 t v0)) = Kj A J0 t v0 := matC_entries _
  unfold PhiM
  simp only [v0c_mk, v1c_mk, m1c_mk, m2c_mk, m0c_mk, e1, e0]
  unfold FloerRealTransport.complexMap
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply]
  rw [map_smul, map_sub]
  congr 1
  congr 1
  rw [key, key0]
  rfl

end Mult

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
