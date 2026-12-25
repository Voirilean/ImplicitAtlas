import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

open CategoryTheory HomologicalComplex
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech ImplicitAtlas.Full.DR
noncomputable section
namespace ImplicitAtlas.Full.XP.TotalShift
variable {R X : Type} [CommRing R] [TopologicalSpace X]

private theorem sign_sq (p : ℤ) : shiftSign R p * shiftSign R p = (1 : R) := by
  unfold shiftSign
  split <;> simp

private theorem sign_twice {M : Type} [AddCommGroup M] [Module R M] (p : ℤ) (x : M) :
    shiftSign R p • (shiftSign R p • x) = x := by
  rw [smul_smul, sign_sq, one_smul]

private theorem sign_eq_zero {M : Type} [AddCommGroup M] [Module R M] (p : ℤ) (x : M)
    (h : shiftSign R p • x = 0) : x = 0 := by
  rw [← sign_twice (R := R) p x, h, smul_zero]

private theorem shifted_d (C : ComplexOf R) (p i j : ℤ) (e : j = i+1)
    (x : (shiftComplex C p).X i) :
    (shiftComplex C p).d i j x = shiftSign R p • C.d (i+p) (j+p) x := by
  subst j
  rw [shiftComplex_d, ModuleCat.comp_apply]
  rfl

private theorem shifted_obj_d (F : KComplex R X) (p : ℤ) (K : KSet X) (i j : ℤ)
    (e : j = i+1) (x : ((objectwiseShift F p).obj K).X i) :
    ((objectwiseShift F p).obj K).d i j x = shiftSign R p • (F.obj K).d (i+p) (j+p) x :=
  shifted_d (F.obj K) p i j e x

private theorem shifted_res (F : KComplex R X) (p i : ℤ) (K L : KSet X)
    (h : L.1 ⊆ K.1) (x : ((objectwiseShift F p).obj K).X i) :
    ((objectwiseShift F p).res K L h).f i x = (F.res K L h).f (i+p) x := rfl

private theorem shift_acyclicAt (C : ComplexOf R) (p q : ℤ) (h : AcyclicAt C (q+p)) :
    AcyclicAt (shiftComplex C p) q := by
  intro z hz
  rw [shifted_d C p q (q+1) rfl] at hz
  have hc := sign_eq_zero p _ hz
  unfold AcyclicAt at h
  rw [show q+p+1 = q+1+p by omega, show q+p-1=q-1+p by omega] at h
  obtain ⟨y, hy⟩ := h z hc
  refine ⟨shiftSign R p • y, ?_⟩
  rw [shifted_d C p (q-1) q (by omega), map_smul, hy, sign_twice]

private theorem shift_empty (F : KComplex R X) (p : ℤ) (h : emptyDescent F) :
    emptyDescent (objectwiseShift F p) := fun q =>
  shift_acyclicAt (F.obj ⟨∅, isCompact_empty⟩) p q (h (q+p))

private theorem shift_mv (F : KComplex R X) (p : ℤ) (h : mvDescent F) :
    mvDescent (objectwiseShift F p) := by
  intro A B U I hU hI ha hb ia ib n z a b t hz hza hzb ht
  rw [shifted_obj_d F p _ _ _ rfl] at hz
  rw [shifted_res, shifted_obj_d F p _ _ _ (by omega)] at hza hzb
  rw [shifted_res, shifted_res, shifted_obj_d F p _ _ _ (by omega)] at ht
  have h0 := sign_eq_zero p _ hz
  have hA : (F.res U A ha).f (n+p) z =
      (F.obj A).d (n-1+p) (n+p) (shiftSign R p • a) := by
    rw [map_smul]; exact hza
  have hB : (F.res U B hb).f (n+p) z =
      (F.obj B).d (n-1+p) (n+p) (shiftSign R p • b) := by
    rw [map_smul]; exact hzb
  have hT : (F.res A I ia).f (n-1+p) (shiftSign R p • a) -
      (F.res B I ib).f (n-1+p) (shiftSign R p • b) +
      (F.obj I).d (n-2+p) (n-1+p) t = 0 := by
    have h' := congrArg (fun x : (F.obj I).X (n-1+p) => shiftSign R p • x) ht
    simpa only [smul_add, smul_sub, sign_twice, smul_zero, map_smul] using h'
  have h' := h A B U I hU hI ha hb ia ib (n+p)
  rw [show n+p+1=n+1+p by omega, show n+p-1=n-1+p by omega,
    show n+p-2=n-2+p by omega, show n+p-3=n-3+p by omega] at h'
  obtain ⟨y,u,v,w,hy,hu,hv,hw⟩ := h' z (shiftSign R p • a) (shiftSign R p • b) t h0 hA hB hT
  refine ⟨shiftSign R p • y,u,v,shiftSign R p • w, ?_, ?_, ?_, ?_⟩
  · rw [shifted_obj_d F p _ _ _ (by omega), map_smul, hy, sign_twice]
  · rw [shifted_res, shifted_obj_d F p _ _ _ (by omega), map_smul, ← smul_sub, hu, sign_twice]
  · rw [shifted_res, shifted_obj_d F p _ _ _ (by omega), map_smul, ← smul_sub, hv, sign_twice]
  · rw [shifted_res, shifted_res, shifted_obj_d F p _ _ _ (by omega), map_smul, sign_twice, hw]

private theorem shift_continuity (F : KComplex R X) (p : ℤ) (h : compactContinuity F) :
    compactContinuity (objectwiseShift F p) := by
  intro K q
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, q = k+1 := ⟨q-1, by omega⟩
  constructor
  · apply (class_surj_cycles (objectwiseShift F p) K _ k).mpr
    intro z hz
    rw [shifted_obj_d F p _ _ _ rfl] at hz
    have hc := sign_eq_zero p _ hz
    have hsur := (class_surj_cycles F K {L | K.1 ⊆ interior L.1} (k+p)).mp (h K (k+p+1)).1
    rw [show k+p+1=k+1+p by omega, show k+1+p+1=k+1+1+p by omega] at hsur
    obtain ⟨L,hL,hKL,w,hw,t,ht⟩ := hsur z hc
    refine ⟨L,hL,hKL,w, ?_, shiftSign R p • t, ?_⟩
    · rw [shifted_obj_d F p _ _ _ rfl, hw, smul_zero]
    · rw [shifted_res, shifted_obj_d F p _ _ _ rfl, map_smul, sign_twice]
      exact ht
  · apply (class_inj_cycles (objectwiseShift F p) K _ k).mpr
    intro L hL hKL w hw ht
    rw [shifted_obj_d F p _ _ _ rfl] at hw
    have hc := sign_eq_zero p _ hw
    obtain ⟨t,ht⟩ := ht
    rw [shifted_res, shifted_obj_d F p _ _ _ rfl] at ht
    have hinj := (class_inj_cycles F K {L | K.1 ⊆ interior L.1} (k+p)).mp (h K (k+p+1)).2
    rw [show k+p+1=k+1+p by omega, show k+1+p+1=k+1+1+p by omega] at hinj
    obtain ⟨M,hM,g,y,hy⟩ := hinj L hL hKL w hc
      ⟨shiftSign R p • t, by rw [map_smul]; exact ht⟩
    refine ⟨M,hM,g,shiftSign R p • y, ?_⟩
    rw [shifted_res, shifted_obj_d F p _ _ _ rfl, map_smul, sign_twice]
    exact hy

private theorem acyclicAt_of_subsingleton (C : ComplexOf R) (q : ℤ)
    (h : Subsingleton ↥(C.homology q)) : AcyclicAt C q := by
  intro z hz
  obtain ⟨w, hw⟩ := HomProduct.lift_exists C q z hz
  have hz' : C.homologyπ q w = 0 := @Subsingleton.elim _ h _ _
  obtain ⟨y,hy⟩ := (HomProduct.kernel_iff C q w).mp hz'
  exact ⟨y,hy.trans hw⟩

private theorem subsingleton_of_acyclicAt (C : ComplexOf R) (q : ℤ)
    (h : AcyclicAt C q) : Subsingleton ↥(C.homology q) := by
  have hz : ∀ v : C.homology q, v = 0 := by
    intro v
    obtain ⟨z,rfl⟩ := class_surj_int C q v
    exact (HomProduct.kernel_iff C q z).mpr (h _ (cycle_closed_int C q z))
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem shift_lower (F : KComplex R X) (p : ℤ) (h : lowerVanishing F) :
    lowerVanishing (objectwiseShift F p) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N-p, fun K q hq => ?_⟩
  have hn := hN K (q+p) (by omega)
  exact subsingleton_of_acyclicAt _ q
    (shift_acyclicAt (F.obj K) p q (acyclicAt_of_subsingleton _ _ hn))

end ImplicitAtlas.Full.XP.TotalShift

namespace ImplicitAtlas.Full.XP
open TotalShift

/-- The actual signed shift preserves all three descent conditions and the uniform lower bound,
for every positive, zero or negative integer shift. -/
theorem pureTotalShift :
    ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (F : KComplex R X) (p : ℤ),
      (homK F → homK (objectwiseShift F p)) ∧
      ((emptyDescent F ∧ compactContinuity F ∧ lowerVanishing F) →
        emptyDescent (objectwiseShift F p) ∧ compactContinuity (objectwiseShift F p) ∧
        lowerVanishing (objectwiseShift F p)) := by
  intro R X _ _ _ _ F p
  exact ⟨fun h => ⟨shift_empty F p h.1, shift_mv F p h.2.1, shift_continuity F p h.2.2⟩,
    fun h => ⟨shift_empty F p h.1, shift_continuity F p h.2.1, shift_lower F p h.2.2⟩⟩
end ImplicitAtlas.Full.XP
