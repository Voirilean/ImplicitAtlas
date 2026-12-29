import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import VirtualFundamentalClass.Impl.Transversality.UniversalSectionChart
import VirtualFundamentalClass.Impl.Transversality.ParametricSard
import VirtualFundamentalClass.Impl.Comparison.HomotopyAux.JointToolkit
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Impl.Full.SA.SectionAtlas.Finite
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechNatural
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic

/-!
# Localized regularization for Proposition 5.3.4

Adapt the integrated Sign.Regularization construction to an assigned open set:
only choose bumps centred at zeros, and keep their supports inside the open set.
-/

open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Transport

section
open VFC
variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
  [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]

omit [IsManifold 𝓘(ℝ, Rn n) ∞ B] in
/-- Extend a weighted local frame and keep the vanishing locus of the weight. -/
private theorem weightedFrame (b : B) (ρ : B → ℝ)
    (hρ : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ ρ)
    (hs : tsupport ρ ⊆ (trivializationAt (Rn r) E b).baseSet) :
    ∃ L : Rn r →ₗ[ℝ] Sec n r E,
      (∀ x : B, ρ x ≠ 0 → Function.Surjective (fun v : Rn r => L v x)) ∧
      ∀ x : B, ρ x = 0 → ∀ v, L v x = 0 := by
  let e := trivializationAt (Rn r) E b
  let f (v : Rn r) (x : B) := e.symmL ℝ x (ρ x • v)
  have smooth (v : Rn r) : ContMDiff 𝓘(ℝ, Rn n) (𝓘(ℝ, Rn n).prod 𝓘(ℝ, Rn r)) ∞
      (fun y => TotalSpace.mk' (Rn r) y (f v y)) := by
    intro x
    by_cases hx : x ∈ tsupport ρ
    · have he : x ∈ e.baseSet := hs hx
      have hv : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn r) ∞ (fun y => ρ y • v) x :=
        (hρ x).smul contMDiffAt_const
      refine (Trivialization.contMDiffAt_iff (e := e)
        (f := fun y => TotalSpace.mk' (Rn r) y (f v y)) (x₀ := x)
        (by rw [e.source_eq]; exact he)).2 ⟨contMDiffAt_id, ?_⟩
      apply hv.congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds he] with y hy
      exact congrArg Prod.snd (e.apply_mk_symm hy (ρ y • v))
    · apply ((0 : Sec n r E).contMDiff_toFun x).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with y hy
      have hz : ρ y = 0 := by
        by_contra hn
        exact hy (subset_tsupport ρ hn)
      change TotalSpace.mk' (Rn r) y (e.symmL ℝ y (ρ y • v)) = TotalSpace.mk' (Rn r) y 0
      rw [hz, zero_smul, map_zero]
  let L : Rn r →ₗ[ℝ] Sec n r E :=
    { toFun := fun v => ⟨f v, smooth v⟩
      map_add' := by
        intro v w
        apply ContMDiffSection.ext
        intro x
        change f (v + w) x = f v x + f w x
        simp only [f, smul_add, map_add]
      map_smul' := by
        intro a v
        apply ContMDiffSection.ext
        intro x
        change f (a • v) x = a • f v x
        unfold f
        rw [smul_comm (ρ x) a, map_smul] }
  refine ⟨L, ?_, ?_⟩
  case refine_2 =>
    intro x hx v
    change e.symmL ℝ x (ρ x • v) = 0
    rw [hx, zero_smul, map_zero]
  intro x hx w
  have he : x ∈ e.baseSet := hs (subset_tsupport ρ hx)
  let T := e.continuousLinearEquivAt ℝ x he
  refine ⟨(ρ x)⁻¹ • T w, ?_⟩
  change T.symm (ρ x • ((ρ x)⁻¹ • T w)) = w
  rw [smul_inv_smul₀ hx, T.symm_apply_apply]

omit [IsManifold 𝓘(ℝ, Rn n) ∞ B] [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)] in
/-- Assemble independent frame parameters, with pointwise control where all
weights vanish. An empty family is allowed. -/
private theorem assemble {ι : Type} [Fintype ι] (F : ι → Rn r →ₗ[ℝ] Sec n r E) :
    ∃ (m : ℕ) (L : Rn m →ₗ[ℝ] Sec n r E),
      (∀ x : B, (∃ i, Function.Surjective (fun v => F i v x)) →
        Function.Surjective (fun t => L t x)) ∧
      ∀ x : B, (∀ i v, F i v x = 0) → ∀ t, L t x = 0 := by
  classical
  let m := Module.finrank ℝ (ι → Rn r)
  let e : Rn m ≃ₗ[ℝ] (ι → Rn r) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Rn, m])
  let L : (ι → Rn r) →ₗ[ℝ] Sec n r E :=
    { toFun := fun t => ∑ i, F i (t i)
      map_add' := by
        intro a b
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }

  refine ⟨m, L.comp e.toLinearMap, ?_, ?_⟩
  · rintro x ⟨i, hi⟩ y
    obtain ⟨v, hv⟩ := hi y
    let t : ι → Rn r := fun j => if j = i then v else 0
    have ht : L t = F i v := by
      change (∑ j, F j (t j)) = F i v
      rw [Finset.sum_eq_single i]
      · simp [t]
      · intro j _ hji
        simp [t, hji]
      · simp
    refine ⟨e.symm t, ?_⟩
    change L (e (e.symm t)) x = y
    rw [e.apply_symm_apply, ht]
    exact hv
  · intro x hx t
    let ev : Sec n r E →+ E x :=
      { toFun := fun s => s x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (∑ i, F i (e t i)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => hx i _)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- A regularizing family. Every evaluation is either zero or onto, and is
onto on the original zero set. Thus the same is true at all perturbed zeros. -/
private theorem compactFamily [T2Space B] (s : Sec n r E) (hs : IsCompact (zeros s))
    (U₀ : Opens B) (hU : ∀ x : ↥(zeros s), x.val ∈ U₀) :
    ∃ (m : ℕ) (L : Rn m →ₗ[ℝ] Sec n r E) (K : Set B), IsCompact K ∧ K ⊆ U₀ ∧
      (∀ t, zeros (s + L t) ⊆ K) ∧
      ∀ t x, x ∈ zeros (s + L t) → Function.Surjective (fun a => L a x) := by
  classical
  have bump (b : ↥(zeros s)) : ∃ ρ : SmoothBumpFunction 𝓘(ℝ, Rn n) b.val,
      tsupport (⇑ρ) ⊆ (trivializationAt (Rn r) E b.val).baseSet ∩ U₀.1 := by
    let e := trivializationAt (Rn r) E b.val
    obtain ⟨ρ, _, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Rn n)) b.val).mem_iff.mp
      (Filter.inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)) (U₀.isOpen.mem_nhds (hU b)))
    exact ⟨ρ, hρ⟩
  choose ρ hρ using bump
  let U (b : ↥(zeros s)) := {x : B | ρ b x ≠ 0}
  have hopen (b : ↥(zeros s)) : IsOpen (U b) := isOpen_ne_fun (ρ b).continuous continuous_const
  obtain ⟨fin, hfin⟩ := hs.elim_finite_subcover U hopen
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, show ρ ⟨x,hx⟩ x ≠ 0 by rw [(ρ ⟨x,hx⟩).eq_one]; exact one_ne_zero⟩)
  choose F hF using fun i : ↥fin =>
    weightedFrame (E := E) (n := n) (r := r) i.val.val (ρ i.val) (ρ i.val).contMDiff (fun _ h => (hρ i.val h).1)
  obtain ⟨m, L, hsurj, hvanish⟩ := assemble F
  have active (t : Rn m) (x : B) (hx : x ∈ zeros (s + L t)) :
      ∃ i : ↥fin, ρ i.val x ≠ 0 := by
    by_contra! h
    have hzero : L t x = 0 := hvanish x (fun i => (hF i).2 x (h i)) t
    change s x + L t x = 0 at hx
    rw [hzero, add_zero] at hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hfin hx)
    obtain ⟨hbf, hbx⟩ := Set.mem_iUnion.mp hb
    exact hbx (h ⟨b, hbf⟩)
  refine ⟨m, L, ⋃ i : ↥fin, tsupport (⇑(ρ i.val)),
    isCompact_iUnion (fun i => (ρ i.val).hasCompactSupport), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (hρ i.val hi).2
  · intro t x hx
    obtain ⟨i, hi⟩ := active t x hx
    exact Set.mem_iUnion.mpr ⟨i, subset_tsupport (⇑(ρ i.val)) hi⟩
  · intro t x hx
    obtain ⟨i, hi⟩ := active t x hx
    exact hsurj x ⟨i, (hF i).1 x hi⟩

open VFC.UniversalSectionChart in
/-- Local universal equation on a possibly noncompact base. -/
private theorem localEquation (s : Sec n r E) {m : ℕ} (L : Rn m →ₗ[ℝ] Sec n r E)
    (hL : ∀ t x, x ∈ zeros (s + L t) → Function.Surjective (fun a => L a x))
    (b : B) : ∃ W : Set B, IsOpen W ∧ b ∈ W ∧
        ∃ (U : Set (Rn n × Rn m)) (F : Rn n × Rn m → Rn r),
          IsOpen U ∧ ContDiffOn ℝ ∞ F U ∧
          (∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ F z)) ∧
          ∀ (t : Rn m) (x : B), x ∈ W → x ∈ zeros (s + L t) →
            ¬ Function.Surjective (vertical (s + L t) x) →
            (chartAt (Rn n) b x, t) ∈ U ∧ F (chartAt (Rn n) b x, t) = 0 ∧
            ¬ Function.Surjective
              (fderiv ℝ (fun u : Rn n => F (u, t)) (chartAt (Rn n) b x)) := by
  let c := chartAt (Rn n) b
  let e := trivializationAt (Rn r) E b
  refine ⟨c.source ∩ e.baseSet, c.open_source.inter e.open_baseSet,
    ⟨mem_chart_source _ _, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩,
    {p | p.1 ∈ c.target ∧ c.symm p.1 ∈ e.baseSet}, fun p => fibLin b p.1 (s + L p.2),
    (isOpen_goodSet b).preimage continuous_fst, family_contDiffOn b s L, ?_, ?_⟩
  · rintro ⟨u, t⟩ ⟨hu, hy⟩ hz
    have hz' : (s + L t) (c.symm u) = 0 := (fibLin_eq_zero_iff b u _ hy).mp hz
    exact family_fderiv_surjective b s L hu hy (hL t _ hz')
  · intro t x hxW hxz hns
    obtain ⟨hxc, hxe⟩ := hxW
    have e2 : c.symm (c x) = x := c.left_inv hxc
    have hzero : fibLin b (c x) (s + L t) = 0 :=
      (fibLin_eq_zero_iff b (c x) _ (by rw [e2]; exact hxe)).mpr (by rw [e2]; exact hxz)
    refine ⟨⟨c.map_source hxc, by rw [e2]; exact hxe⟩, hzero, fun hsurj => hns ?_⟩
    exact vertical_surjective_of_fibLin (s + L t) hxc hxe hxz hsurj

open MeasureTheory in
/-- A finite collection of charts suffices because all zeros of all sections
in the family lie in the same compact set. -/
private theorem regularParameters (s : Sec n r E) {m : ℕ} (L : Rn m →ₗ[ℝ] Sec n r E)
    (K : Set B) (hK : IsCompact K) (hsub : ∀ t, zeros (s + L t) ⊆ K)
    (hL : ∀ t x, x ∈ zeros (s + L t) → Function.Surjective (fun a => L a x)) :
    Dense {t : Rn m | regular (s + L t)} := by
  choose W hW using localEquation s L hL
  choose U F hUF using fun b => (hW b).2.2
  obtain ⟨fin, hfin⟩ := hK.elim_finite_subcover W (fun b => (hW b).1)
    (fun b _ => Set.mem_iUnion.mpr ⟨b, (hW b).2.1⟩)
  obtain ⟨N, hN⟩ : ∃ N : B → Set (Rn m), N = fun b =>
      {t : Rn m | ∃ x : Rn n, (x, t) ∈ U b ∧ F b (x, t) = 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun u : Rn n => F b (u, t)) x)} := ⟨_, rfl⟩
  have hNnull : ∀ b, volume (N b) = 0 := by
    intro b
    rw [hN]
    exact volume_bad_section_parameters_eq_zero (U b) (F b) (hUF b).1 (hUF b).2.1
      (hUF b).2.2.1
  have hUnull : volume (⋃ b ∈ fin, N b) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet fin)).2 (fun b _ => hNnull b)
  have hnull : volume {t : Rn m | ¬ regular (s + L t)} = 0 := by
    refine measure_mono_null ?_ hUnull
    intro t ht
    simp only [regular, not_forall] at ht
    obtain ⟨x, hx, hxs⟩ := ht
    have hxW : x ∈ ⋃ b ∈ fin, W b := hfin (hsub t hx)
    simp only [Set.mem_iUnion] at hxW
    obtain ⟨b, hb, hxb⟩ := hxW
    have key := (hUF b).2.2.2 t x hxb hx hxs
    simp only [Set.mem_iUnion]
    refine ⟨b, hb, ?_⟩
    rw [hN]
    exact ⟨chartAt (Rn n) b x, key⟩
  have hint : interior {t : Rn m | ¬ regular (s + L t)} = ∅ :=
    Measure.interior_eq_empty_of_null hnull
  have hd := interior_eq_empty_iff_dense_compl.1 hint
  convert hd using 1
  ext t
  simp

/-- Follow the segment from zero to the chosen parameter. The entire track
lies in a compact cylinder, and the section equation cuts out a closed set. -/
private theorem alongSegment (s : Sec n r E) {m : ℕ} (L : Rn m →ₗ[ℝ] Sec n r E)
    (K : Set B) (hK : IsCompact K) (hsub : ∀ t, zeros (s + L t) ⊆ K)
    (a : Rn m) (ha : regular (s + L a)) :
    ∃ d : RegularizedSectionData E s, ∀ b t, t ∈ Set.Icc (0 : ℝ) 1 →
      d.homotopy.val (b,t) = 0 → b ∈ K := by
  let Q : ℝ → Sec n r E := fun u => s + u • L a
  have hQ : JointToolkit.JS Q := by
    refine JointToolkit.js_comb (fun _ => s) (fun _ => L a) Q (fun _ => 1) Prod.fst
      contMDiff_const contMDiff_fst (JointToolkit.js_const s) (JointToolkit.js_const (L a)) ?_
    intro y
    rw [one_smul]
    rfl
  let H : SectionHomotopy r E := ⟨fun y => Q y.2 y.1,
    (ContMDiff.continuous hQ).comp (continuous_snd.prod_mk continuous_fst)⟩
  have track : compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r) := by
    have hc : IsClosed (zeroSectionSet r (E := E)) :=
      isOpen_compl_iff.mp (isOpen_compl_zeroSectionSet r)
    apply (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    · exact (isClosed_Icc.preimage continuous_snd).inter (hc.preimage (H.toMap r).continuous)
    · rintro ⟨x, u⟩ ⟨hu, hx⟩
      refine ⟨hsub (u • a) ?_, hu⟩
      rw [map_smul]
      exact hx
  have hstart : Q 0 = s := by simp only [Q, zero_smul, add_zero]
  have hfinish : Q 1 = s + L a := by simp only [Q, one_smul]
  refine ⟨⟨Q 1, H.isCompact_zeroSet r track 1 ⟨zero_le_one, le_rfl⟩, ?_, H, ?_, fun _ => rfl, track⟩, ?_⟩
  · rw [hfinish]
    exact ha
  · intro x
    change Q 0 x = s x
    rw [hstart]

  · intro b t _ h
    apply hsub (t • a)
    rw [map_smul]
    exact h

end


end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Transport
end

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.XP.CechOpenBasics
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data
open scoped DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Transport
set_option maxHeartbeats 1800000
variable {R X : Type} [CommRing R] [TopologicalSpace X]
/-- Alternating cochains are determined by their values on ordered simplices. -/
private theorem ordered_ext {H : HA.OpenModule R X} {V : HA.OpenCechCover X}
    [LinearOrder V.ι] {n : ℕ} {u v : HA.CechCochains H V n}
    (hu : u ∈ HA.cechAlt H V n) (hv : v ∈ HA.cechAlt H V n)
    (h : ∀ t, StrictMono t → u t = v t) : u = v := by
  funext t
  by_cases ht : Function.Injective t
  · have hs := (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have e := hu.2 (Tuple.sort t) t
    rw [h _ hs, hv.2 (Tuple.sort t) t] at e
    have e' := congrArg (fun y => ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) • y) e
    simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at e'
    exact e'.symm
  · exact (hu.1 t ht).trans (hv.1 t ht).symm

section Cup
variable {F G H : HA.OpenModule R X}
  (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
  (V : HA.OpenCechCover X) {p q m : ℕ} (hm : p + q = m)
  (a : HA.CechCochains F V p) (b : HA.CechCochains G V q)

variable [LinearOrder V.ι]

variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
  (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
include hpair

private theorem cupD_right (ha : HA.cechD F V p a = 0)
    (t : Fin (m+2) → V.ι) (ht : StrictMono t) :
    HA.cechD H V m (cupAlt pair V hm a b) t =
      ((-1 : ℤ) ^ p) • cupAlt pair V (show p + (q+1) = m+1 by omega) a (HA.cechD G V q b) t := by
  rw [cupAlt_strictMono _ _ _ _ _ _ ht]
  rw [cechD_apply]
  have hface : ∀ i : Fin (m+2), pull H V (cupAlt pair V hm a b) t i.succAbove =
      pair (HA.cechPatch V t) (pull F V a t (i.succAbove ∘ frontFace hm))
        (pull G V b t (i.succAbove ∘ backFace hm)) := by
    intro i
    have hi : StrictMono (t ∘ i.succAbove) := ht.comp (Fin.strictMono_succAbove i)
    have h0 := cupAlt_strictMono pair V hm a b _ hi
    unfold pull
    rw [h0]
    unfold cupRaw pull
    rw [hpair]
    refine congrArg₂ (fun x y => pair (HA.cechPatch V t) x y) ?_ ?_
    · exact F.res_res_apply _ _ _
    · exact G.res_res_apply _ _ _
  simp only [hface]
  subst hm
  have hn : (p+1) + (q+1) = p+q+2 := by omega
  let F' : Fin (p+2) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B'' : Fin (q+2) → Fin (p+q+2) := fun k => ⟨p + k.val, by omega⟩
  let F0 : Fin (p+1) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B' : Fin (q+1) → Fin (p+q+2) := fun k => ⟨p + 1 + k.val, by omega⟩
  have da : ∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • pull F V a t (F' ∘ k.succAbove) = 0 := by
    rw [← res_cechD, ha]
    exact map_zero _
  have db : ∑ k : Fin (q+2), ((-1 : ℤ) ^ (k : ℕ)) • pull G V b t (B'' ∘ k.succAbove) =
      pull G V (HA.cechD G V q b) t B'' := by rw [← res_cechD]
  have hlast : F' ∘ (Fin.last (p+1)).succAbove = F0 := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove_last, F', F0, Fin.coe_castSucc]
  have hzero : B'' ∘ (0 : Fin (q+2)).succAbove = B' := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.zero_succAbove, B'', B', Fin.val_succ]
    omega
  have da' : ∑ i : Fin (p+1), ((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove) =
      -(((-1 : ℤ) ^ (p+1)) • pull F V a t F0) := by
    have h := da
    rw [Fin.sum_univ_castSucc, hlast] at h
    simp only [Fin.coe_castSucc, Fin.val_last] at h
    exact eq_neg_of_add_eq_zero_left h
  have db' : ∑ j : Fin (q+1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
      pull G V b t (B'' ∘ j.succ.succAbove) = pull G V (HA.cechD G V q b) t B'' - pull G V b t B' := by
    have h := db
    rw [Fin.sum_univ_succ, hzero] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at h
    rw [← h, add_sub_cancel_left]
  rw [← Fin.sum_congr' _ hn, Fin.sum_univ_add]
  have s1 : ∀ i : Fin (p+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace rfl)) =
      (pair (HA.cechPatch V t)).flip (pull G V b t B')
        (((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove)) := by
    intro i
    have hv : ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ) = i.val := rfl
    have e1 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F' ∘ i.castSucc.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F', hv, Fin.coe_castSucc]
    have e2 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B' := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B', hv]
      have := i.isLt
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, LinearMap.flip_apply]
  have s2 : ∀ j : Fin (q+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace rfl)) =
      ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0)
        (((-1 : ℤ) ^ ((j : ℕ) + 1)) • pull G V b t (B'' ∘ j.succ.succAbove)) := by
    intro j
    have hv : ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ) = p + 1 + j.val := rfl
    have e1 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F0 := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F0, hv]
      have := k.isLt
      split_ifs <;> omega
    have e2 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B'' ∘ j.succ.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B'', hv, Fin.val_succ]
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, smul_smul, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl (fun i _ => s1 i), Finset.sum_congr rfl (fun j _ => s2 j),
    ← map_sum, da', ← Finset.smul_sum, ← map_sum, db']
  unfold cupRaw
  change _ = ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0)
      (pull G V (HA.cechD G V q b) t B'')
  simp only [map_sub, map_neg, map_zsmul, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, pow_succ, mul_neg_one, neg_smul, neg_neg, smul_neg, smul_sub]
  abel


private def cupL : HA.CechCochains G V q →ₗ[R] HA.CechCochains H V m where
  toFun := fun y => cupAlt pair V hm a y
  map_add' := by
    intro x y
    apply ordered_ext (cupAlt_mem _ _ _ _ _) (add_mem (cupAlt_mem _ _ _ _ _) (cupAlt_mem _ _ _ _ _))
    intro t ht
    simp only [Pi.add_apply, cupAlt_strictMono _ _ _ _ _ _ ht, cupRaw, pull, map_add]
  map_smul' := by
    intro x y
    simp only [RingHom.id_apply]
    apply ordered_ext (cupAlt_mem _ _ _ _ _) (Submodule.smul_mem _ _ (cupAlt_mem _ _ _ _ _))
    intro t ht
    simp only [Pi.smul_apply, cupAlt_strictMono _ _ _ _ _ _ ht, cupRaw, pull, map_smul]

private theorem cup_bound {A : Opens X} (W : PairCover X A) [LinearOrder W.cover.ι]
    (u : HA.CechCochains F W.cover p) (hu : HA.cechD F W.cover p u = 0)
    (v : HA.CechCochains G W.cover q) (hv : v ∈ relCoboundaries G W q) :
    cupAlt pair W.cover hm u v ∈ relCoboundaries H W m := by
  subst m
  cases q with
  | zero =>
    have he : v = 0 := (Submodule.mem_bot R).mp hv
    rw [he]
    rw [show cupAlt pair W.cover rfl u (0 : HA.CechCochains G W.cover 0) = 0 from
      map_zero (cupL pair W.cover rfl u (q := 0))]
    exact zero_mem _
  | succ q =>
    obtain ⟨v, ⟨_, hv⟩, rfl⟩ := hv
    refine ⟨((-1 : ℤ) ^ p) • cupAlt pair W.cover rfl u v,
      ⟨Submodule.smul_of_tower_mem _ _ (cupAlt_mem _ _ _ _ _),
       Submodule.smul_of_tower_mem _ _ (cupAlt_vanishing _ _ _ _ _ _ hv)⟩, ?_⟩
    rw [map_zsmul]
    have e : HA.cechD H W.cover (p+q) (cupAlt pair W.cover rfl u v) =
        ((-1 : ℤ) ^ p) • cupAlt pair W.cover rfl u (HA.cechD G W.cover q v) := by
      apply ordered_ext (cechD_alt H W.cover (cupAlt_mem _ _ _ _ _))
        (Submodule.smul_of_tower_mem _ _ (cupAlt_mem _ _ _ _ _))
      exact cupD_right pair W.cover rfl u v hpair hu
    change ((-1 : ℤ) ^ p) • HA.cechD H W.cover (p+q) (cupAlt pair W.cover rfl u v) = _
    rw [e, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

end Cup

section Refine

variable {A A' : Opens X} {V : PairCover X A} {W : PairCover X A'}
  {F G H : HA.OpenModule R X} {p q m : ℕ}

private theorem pull_comp {A'' : Opens X} {L : PairCover X A''}
    (f : PairCoverMap (ContinuousMap.id X) V W)
    (g : PairCoverMap (ContinuousMap.id X) W L)
    (h : PairCoverMap (ContinuousMap.id X) V L)
    (he : f.toFun ∘ g.toFun = h.toFun) (x : HA.CechCochains F V.cover p) :
    g.pull (idCoeff F) p (f.pull (idCoeff F) p x) = h.pull (idCoeff F) p x := by
  cases h with
  | mk k hk hsub =>
    change f.toFun ∘ g.toFun = k at he
    subst k
    funext t
    exact F.res_res_apply _ _ _

private def joined (V : PairCover X A) (W : PairCover X A') (le : A' ≤ A) : PairCover X A where
  cover := ⟨V.cover.ι ⊕ₗ W.cover.ι, fun i => Sum.elim V.cover.set W.cover.set (ofLex i),
    fun x => by obtain ⟨i, hi⟩ := V.cover.covers x; exact ⟨toLex (Sum.inl i), hi⟩⟩
  sub := {i | Sum.elim (· ∈ V.sub) (· ∈ W.sub) (ofLex i)}
  sub_le := by
    intro i
    change Sum.elim (· ∈ V.sub) (· ∈ W.sub) (ofLex i) → Sum.elim V.cover.set W.cover.set (ofLex i) ≤ A
    cases ofLex i with
    | inl a => exact V.sub_le a
    | inr b => exact fun h => (W.sub_le b h).trans le
  sub_covers := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := V.sub_covers x hx
    exact ⟨toLex (Sum.inl i), hi, hx⟩

private def joinL (V : PairCover X A) (W : PairCover X A') (le : A' ≤ A) :
    PairCoverMap (ContinuousMap.id X) (joined V W le) V :=
  ⟨fun i => toLex (Sum.inl i), fun _ _ h => h, fun _ h => h⟩

private def joinR (V : PairCover X A) (W : PairCover X A') (le : A' ≤ A) :
    PairCoverMap (ContinuousMap.id X) (joined V W le) W :=
  ⟨fun i => toLex (Sum.inr i), fun _ _ h => h, fun _ h => h⟩



private def joinMap (le : A' ≤ A) (f : PairCoverMap (ContinuousMap.id X) V W) :
    PairCoverMap (ContinuousMap.id X) V (joined V W le) where
  toFun := fun i => Sum.elim id f.toFun (ofLex i)
  le := by
    rintro (i | i)
    · exact fun _ h => h
    · exact f.le i
  maps_sub := by
    rintro (i | i)
    · exact id
    · exact f.maps_sub i

private def forgetMap (f : PairCoverMap (ContinuousMap.id X) V W) :
    PairCoverMap (ContinuousMap.id X) V.forget W.forget :=
  ⟨f.toFun, f.le, fun _ h => h.elim⟩

variable (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
  (hm : p + q = m)

private theorem pull_idCup [LinearOrder V.cover.ι] [LinearOrder W.cover.ι]
    (f : PairCoverMap (ContinuousMap.id X) V W)
    (hf : StrictMono f.toFun)
    (u : HA.CechCochains F V.cover p) (v : HA.CechCochains G V.cover q)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y)) :
    f.pull (idCoeff H) m (cupAlt pair V.cover hm u v) =
      cupAlt pair W.cover hm (f.pull (idCoeff F) p u) (f.pull (idCoeff G) q v) := by
  apply ordered_ext (pairPull_alt _ _ _ _ _ _ _ _ (cupAlt_mem _ _ _ _ _)) (cupAlt_mem _ _ _ _ _)
  intro t ht
  change (H.res (HA.cechPatch V.cover (f.toFun ∘ t)) (HA.cechPatch W.cover t) _).hom
    (cupAlt pair V.cover hm u v (f.toFun ∘ t)) = _
  rw [cupAlt_strictMono _ _ _ _ _ _ (hf.comp ht), cupAlt_strictMono _ _ _ _ _ _ ht]
  unfold cupRaw pull
  rw [hpair]
  refine congrArg₂ (fun x y => pair (HA.cechPatch W.cover t) x y) ?_ ?_
  · exact (F.res_res_apply _ _ _).trans (F.res_res_apply _ _ _).symm
  · exact (G.res_res_apply _ _ _).trans (G.res_res_apply _ _ _).symm

variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
  (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
include hpair

private theorem cup_cyc [LinearOrder V.cover.ι]
    {u : HA.CechCochains F V.cover p} {v : HA.CechCochains G V.cover q}
    (hu : u ∈ relCocycles F V.forget p) (hv : v ∈ relCocycles G V q) :
    cupAlt pair V.cover hm u v ∈ relCocycles H V m :=
  ⟨⟨cupAlt_mem _ _ _ _ _, cupAlt_cocycle pair V.cover hm u v hpair hu.1.2 hv.1.2⟩,
    cupAlt_vanishing _ _ _ _ _ _ hv.2⟩

/-- On two ordered covers a refinement need not preserve order. Pull both
cochains onto the disjoint union of the index sets. Its two inclusions
preserve order, so the products represent the same cohomology class. -/
private theorem cup_refine [T2Space X] {K K' : KSet X} (hk : K.1 ⊆ K'.1)
    {V : PairCover X (compactCompl K)} {W : PairCover X (compactCompl K')} [LinearOrder V.cover.ι] [LinearOrder W.cover.ι]
    (f : PairCoverMap (ContinuousMap.id X) V W)
    {u : HA.CechCochains F V.cover p} {v : HA.CechCochains G V.cover q}
    (hu : u ∈ relCocycles F V.forget p) (hv : v ∈ relCocycles G V q) :
    compactIn H m ⟨K',W⟩ (cupAlt pair W.cover hm (f.pull (idCoeff F) p u) (f.pull (idCoeff G) q v)) -
      compactIn H m ⟨K,V⟩ (cupAlt pair V.cover hm u v) ∈ compactB H m := by
  have le : compactCompl K' ≤ compactCompl K := fun _ h hx => h (hk hx)
  let J : PairCover X (compactCompl K) := joined V W le
  letI : LinearOrder J.cover.ι := inferInstanceAs (LinearOrder (V.cover.ι ⊕ₗ W.cover.ι))
  let g := joinMap le f
  let a := g.pull (idCoeff F) p u
  let b := g.pull (idCoeff G) q v
  have ha : a ∈ relCocycles F J.forget p := (forgetMap g).pull_cocycles (idCoeff F) p u hu
  have hb : b ∈ relCocycles G J q := g.pull_cocycles (idCoeff G) q v hv
  let c := cupAlt pair J.cover hm a b
  have hc : c ∈ relCocycles H J m := cup_cyc pair hm hpair ha hb
  have hL : StrictMono (joinL V W le).toFun := fun _ _ h => Sum.Lex.inl h
  have hR : StrictMono (joinR V W le).toFun := fun _ _ h => Sum.Lex.inr h
  have key {L : KSet X} (hL : K.1 ⊆ L.1) {P : PairCover X (compactCompl L)} (k : PairCoverMap (ContinuousMap.id X) J P) :
      compactIn H m ⟨L,P⟩ (k.pull (idCoeff H) m c) - compactIn H m ⟨K,J⟩ c ∈ compactB H m :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨⟨K,J⟩, ⟨L,P⟩, hL, k, c, hc, rfl⟩)
  have h := sub_mem (key hk (joinR V W le)) (key (L := K) (Set.Subset.refl _) (joinL V W le))
  rw [sub_sub_sub_cancel_right] at h
  have left {M : HA.OpenModule R X} {d : ℕ} (z : HA.CechCochains M V.cover d) :
      (joinL V W le).pull (idCoeff M) d (g.pull (idCoeff M) d z) = z := by
    let i : PairCoverMap (ContinuousMap.id X) V V := ⟨id, fun _ _ h => h, fun _ h => h⟩
    rw [pull_comp g (joinL V W le) i rfl z]
    funext t
    exact ConcreteCategory.congr_hom (M.res_id _) (z t)
  unfold c at h
  rw [pull_idCup pair hm (joinL V W le) hL a b hpair, pull_idCup pair hm (joinR V W le) hR a b hpair] at h
  unfold a b at h
  rw [left u, left v, pull_comp g (joinR V W le) f rfl u, pull_comp g (joinR V W le) f rfl v] at h
  exact h


end Refine


section Action
variable [T2Space X] {F G H : HA.OpenModule R X}
  (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
  {p q m : ℕ} (hm : p + q = m)
  {P : PairCover X ⊥} (u : HA.CechCochains F P.cover p)

private def refineIndex (P : PairCover X ⊥) (i : CompactIndex X) : CompactIndex X :=
  ⟨i.1, prodPair P.cover i.2⟩

private def ord (P : PairCover X ⊥) (i : CompactIndex X) :
    LinearOrder (prodPair P.cover i.2).cover.ι := IsWellOrder.linearOrder WellOrderingRel

private def coact (i : CompactIndex X) :
    HA.CechCochains G i.2.cover q →ₗ[R] HA.CechCochains H (prodPair P.cover i.2).cover m :=
  letI := ord P i
  (cupL pair (prodPair P.cover i.2).cover hm
    ((prodPairFst P i.2).pull (idCoeff F) p u)).comp
    ((prodPairSnd P.cover i.2).pull (idCoeff G) q)

private def action : CompactAmbient G q →ₗ[R] CompactAmbient H m :=
  DirectSum.toModule R (CompactIndex X) (CompactAmbient H m) fun i =>
    (compactIn H m (refineIndex P i)).comp (coact pair hm u i)

private theorem action_in (i : CompactIndex X) (v : HA.CechCochains G i.2.cover q) :
    action pair hm u (compactIn G q i v) =
      compactIn H m (refineIndex P i) (coact pair hm u i v) := by
  unfold action compactIn
  exact DirectSum.toModule_lof (R := R) _ _

variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
  (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
  (hu : u ∈ relCocycles F P p)
include hpair hu

private theorem action_mem (z : CompactAmbient G q) (hz : z ∈ compactB G q) :
    action pair hm u z ∈ compactB H m := by
  suffices compactB G q ≤ (compactB H m).comap (action pair hm u) from this hz
  refine sup_le (iSup_le fun i => ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_comap, action_in]
    letI := ord P i
    have ha := (prodPairFst P i.2).pull_cocycles (idCoeff F) p u hu
    have hb := (prodPairSnd P.cover i.2).pull_coboundaries (idCoeff G) q v hv
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (refineIndex P i)
      ⟨_, cup_bound pair hm hpair (prodPair P.cover i.2) _ ha.1.2 _ hb, rfl⟩)
  · rintro _ ⟨i, j, hk, f, v, hv, rfl⟩
    change action pair hm u (compactIn G q j (f.pull (idCoeff G) q v) - compactIn G q i v) ∈ compactB H m
    rw [map_sub, action_in, action_in]
    letI := ord P i
    letI := ord P j
    let g : PairCoverMap (ContinuousMap.id X) (prodPair P.cover i.2) (prodPair P.cover j.2) :=
      ⟨fun t => (t.1, f.toFun t.2), fun t _ h => ⟨h.1, f.le _ h.2⟩,
        fun t h => f.maps_sub t.2 h⟩
    have ha := (prodPairFst P i.2).pull_cocycles (idCoeff F) p u hu
    have hb := (prodPairSnd P.cover i.2).pull_cocycles (idCoeff G) q v hv
    have hh := cup_refine pair hm hpair (K := i.1) (K' := j.1) hk g ha hb
    have e : g.pull (idCoeff F) p ((prodPairFst P i.2).pull (idCoeff F) p u) =
        (prodPairFst P j.2).pull (idCoeff F) p u :=
      pull_comp (prodPairFst P i.2) (forgetMap g) (prodPairFst P j.2) rfl u
    let k : PairCoverMap (ContinuousMap.id X) i.2 (prodPair P.cover j.2) :=
      ⟨fun t => f.toFun t.2, fun t _ h => f.le _ h.2, fun t h => f.maps_sub t.2 h⟩
    rw [e, pull_comp (prodPairSnd P.cover i.2) g k rfl v,
      ← pull_comp f (prodPairSnd P.cover j.2) k rfl v] at hh
    exact hh

omit hu in
private theorem transfer_cup {K L : KSet X} {α : RelCechH F ⊥ p}
    {β : RelCechH G (compactCompl K) q} {γ : RelCechH G (compactCompl L) q}
    {c : RelCechH H (compactCompl K) m} (hc : IsCupProduct pair hm α β c)
    (heq : toCompactH G q K β = toCompactH G q L γ) :
    ∃ d, IsCupProduct pair hm α γ d ∧ toCompactH H m K c = toCompactH H m L d := by
  obtain ⟨V, o, a, ha, b, hb, z, hz, rfl, rfl, rfl, h⟩ := hc
  obtain ⟨W, b', hb', rfl⟩ := exists_relClass γ
  let i : CompactIndex X := ⟨K,V⟩
  let j : CompactIndex X := ⟨L,W⟩
  let Q := V.forget
  letI := ord Q j
  let a' := (prodPairFst Q W).pull (idCoeff F) p a
  let b'' := (prodPairSnd Q.cover W).pull (idCoeff G) q b'
  have ha' := (prodPairFst Q W).pull_cocycles (idCoeff F) p a ha
  have hb'' := (prodPairSnd Q.cover W).pull_cocycles (idCoeff G) q b' hb'
  have hd := cup_cyc pair hm hpair (V := prodPair Q.cover W) ha' hb''
  refine ⟨relClass H _ _ _ _ hd, ⟨_, ord Q j, a', ha', b'', hb'', _, hd,
    (relClass_pull (prodPairFst Q W) _ ha).symm, (relClass_pull (prodPairSnd Q.cover W) _ hb').symm, rfl,
    fun t ht => cupAlt_strictMono pair (prodPair Q.cover W).cover hm a' b'' t ht⟩, ?_⟩
  have he := (Submodule.Quotient.eq _).mp heq
  change toCompactAmbient G q K (relIn G _ q V b) -
    toCompactAmbient G q L (relIn G _ q W b') ∈ compactB G q at he
  rw [toCompactAmbient_in, toCompactAmbient_in] at he
  have hc' := action_mem pair hm (P := Q) a hpair ha _ he
  rw [map_sub, action_in, action_in] at hc'
  have ez : z = cupAlt pair V.cover hm a b := by
    apply ordered_ext hz.1.1 (cupAlt_mem _ _ _ _ _)
    intro t ht
    rw [cupAlt_strictMono _ _ _ _ _ _ ht]
    exact h t ht
  letI := ord Q i
  let f : PairCoverMap (ContinuousMap.id X) (prodPair Q.cover V) V :=
    ⟨fun x => (x,x), fun _ _ h => ⟨h,h⟩, fun _ h => h⟩
  have h₁ := (prodPairFst Q V).pull_cocycles (idCoeff F) p a ha
  have h₂ := (prodPairSnd Q.cover V).pull_cocycles (idCoeff G) q b hb
  have ht := cup_refine pair hm hpair (K := K) (K' := K) (Set.Subset.refl _) f h₁ h₂
  have ea : f.pull (idCoeff F) p ((prodPairFst Q V).pull (idCoeff F) p a) = a := by
    let k : PairCoverMap (ContinuousMap.id X) Q Q := ⟨id, fun _ _ h => h, fun _ h => h⟩
    change (forgetMap f).pull (idCoeff F) p _ = _
    rw [pull_comp _ _ k rfl a]
    funext t
    exact ConcreteCategory.congr_hom (F.res_id _) (a t)
  have eb : f.pull (idCoeff G) q ((prodPairSnd Q.cover V).pull (idCoeff G) q b) = b := by
    let k : PairCoverMap (ContinuousMap.id X) V V := ⟨id, fun _ _ h => h, fun _ h => h⟩
    rw [pull_comp _ _ k rfl b]
    funext t
    exact ConcreteCategory.congr_hom (G.res_id _) (b t)
  rw [ea, eb, ← ez] at ht
  refine (Submodule.Quotient.eq _).mpr ?_
  change toCompactAmbient H m K (relIn H _ m V z) -
    toCompactAmbient H m L (relIn H _ m _ _) ∈ compactB H m
  rw [toCompactAmbient_in, toCompactAmbient_in]
  change compactIn H m i z - compactIn H m (refineIndex Q j) (coact pair hm (P := Q) a j b') ∈ compactB H m
  rw [← sub_add_sub_cancel _ (compactIn H m (refineIndex Q i) (coact pair hm (P := Q) a i b)) _]
  exact add_mem ht hc' 

end Action


open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler

section Local
variable {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]

set_option synthInstance.maxHeartbeats 400000 in
/-- The supplied regularization suffices if its track stays in the chosen neighbourhood.
Otherwise perform the perturbation with the stricter support constraint. -/
private theorem localRegular (reg : SectionSignRegularization)
    (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) :
    ∃ d : RegularizedSectionData E s, ∀ b t, t ∈ Set.Icc (0 : ℝ) 1 →
      d.homotopy.val (b,t) = 0 → b ∈ U := by
  obtain ⟨d⟩ := reg B n r E s
  by_cases h : ∀ b t, t ∈ Set.Icc (0 : ℝ) 1 → d.homotopy.val (b,t) = 0 → b ∈ U
  · exact ⟨d, h⟩
  obtain ⟨m, L, K, hK, hKU, hsub, hL⟩ :=
    compactFamily s (isCompact_iff_compactSpace.mpr inferInstance) U hU
  obtain ⟨a, ha⟩ := (regularParameters s L K hK hsub hL).nonempty
  obtain ⟨d', hd'⟩ := alongSegment s L K hK hsub a ha
  exact ⟨d', fun b t ht h => hKU (hd' b t ht h)⟩

omit [MetrizableSpace B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- Restrict the relative representative of a supported Euler class to the same
compact set in the open subspace. -/
private theorem local_rep (τ : ThomGroup R r E) (U : Opens B)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) (D : KSet B) (K : KSet U)
    (hD : ∀ x ∈ compactCompl D, (asBundleSection s).toMap r x ∈ zeroComplement r (E := E))
    (hK : (zerosCompact s U hU).1 ⊆ K.1)
    (h : ∀ x ∈ compactCompl K, openIncl U x ∈ compactCompl D) :
    toCompactH _ r (zerosCompact s U hU) (eulerOn R s τ U hU) =
      toCompactH _ r K (relPull (openIncl U) h
        (orientationPull R r (E := E) (ContinuousMap.id B) (openIncl U)) r
        (sectionClass R r τ (asBundleSection s) (compactCompl D) hD)) := by
  let f := openIncl U
  let φ := orientationPull R r (E := E) (ContinuousMap.id B) f
  let G := orientationAlong R r (E := E) f
  have h₁ : ∀ x ∈ compactCompl K, ContinuousMap.id U x ∈ compactCompl (zerosCompact s U hU) :=
    fun _ h0 hz => h0 (hK hz)
  have h₂ : ∀ x ∈ compactCompl D, ContinuousMap.id B x ∈ (asBundleSection s).nonzeroOpen r := hD
  have h₃ : ∀ x ∈ compactCompl K, f x ∈ (asBundleSection s).nonzeroOpen r :=
    fun x hx => hD _ (h x hx)
  rw [← toCompactH_relPull_id (K := zerosCompact s U hU) (K' := K) hK h₁,
    ← relPull_id_eulerSupported R r τ (asBundleSection s) (compactCompl D) hD h₂]
  apply congrArg (toCompactH G r K)
  unfold eulerOn
  refine Eq.trans (relPull_relPull f (A := compactCompl (zerosCompact s U hU))
    (A' := (asBundleSection s).nonzeroOpen r) _ φ (ContinuousMap.id U)
    h₁ (idCoeff G) h₃ φ (fun _ _ => rfl) (eulerSupported R r τ (asBundleSection s))) ?_
  exact (relPull_relPull (ContinuousMap.id B) h₂ (idCoeff (orientationSheaf R r E))
    f h φ h₃ φ (fun _ _ => rfl) (eulerSupported R r τ (asBundleSection s))).symm

/-- The relative homotopy argument underlying compact Euler invariance is needed
before forgetting supports in B. Work relative to the complement of the track. -/
private theorem local_euler (τ : ThomGroup R r E) (U : Opens B)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (d : RegularizedSectionData E s) [CompactSpace ↥(VFC.zeros d.endpoint)]
    (ht : ∀ b t, t ∈ Set.Icc (0 : ℝ) 1 → d.homotopy.val (b,t) = 0 → b ∈ U)
    (hU' : ∀ x : ↥(VFC.zeros d.endpoint), x.val ∈ U) :
    toCompactH _ r (zerosCompact s U hU) (eulerOn R s τ U hU) =
      toCompactH _ r (zerosCompact d.endpoint U hU') (eulerOn R d.endpoint τ U hU') := by
  let H := d.homotopy
  let D : KSet B := ⟨Prod.fst '' {y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    H.toMap r y ∈ zeroSectionSet r (E := E)}, d.track_compact.image continuous_fst⟩
  have hDU : ∀ x : ↥D.1, x.val ∈ U := by
    rintro ⟨_, ⟨⟨b,t⟩, ⟨h,hz⟩, rfl⟩⟩
    exact ht b t h hz
  letI : CompactSpace ↥D.1 := isCompact_iff_compactSpace.mp D.2
  let j : C(↥D.1, U) := ⟨fun x => ⟨x.val, hDU x⟩, continuous_subtype_val.subtype_mk _⟩
  let K : KSet U := ⟨Set.range j, isCompact_range j.continuous⟩
  have h : ∀ x ∈ compactCompl K, openIncl U x ∈ compactCompl D :=
    fun x hx hz => hx ⟨⟨x.val, hz⟩, Subtype.ext rfl⟩
  have hA : ∀ x ∈ compactCompl D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      H.toMap r (x, t) ∈ zeroComplement r (E := E) :=
    fun x hx t ht hz => hx ⟨(x,t), ⟨ht,hz⟩, rfl⟩
  have e0 : H.slice r 0 = asBundleSection s := section_ext r (funext d.start)
  have e1 : H.slice r 1 = asBundleSection d.endpoint := section_ext r (funext d.finish)
  have h0 := fun x hx => hA x hx 0 (Set.left_mem_Icc.mpr zero_le_one)
  have h1 := fun x hx => hA x hx 1 (Set.right_mem_Icc.mpr zero_le_one)
  have he := sectionClass_homotopy R r τ H (compactCompl D) hA h0 h1
  have hD0 : ∀ x ∈ compactCompl D, (asBundleSection s).toMap r x ∈ zeroComplement r (E := E) := by
    rw [← e0]; exact h0
  have hD1 : ∀ x ∈ compactCompl D, (asBundleSection d.endpoint).toMap r x ∈ zeroComplement r (E := E) := by
    rw [← e1]; exact h1
  have eq : sectionClass R r τ (asBundleSection s) (compactCompl D) hD0 =
      sectionClass R r τ (asBundleSection d.endpoint) (compactCompl D) hD1 := by
    simpa only [e0, e1] using he
  have sub0 : (zerosCompact s U hU).1 ⊆ K.1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.val, by by_contra hn; exact hD0 x.val hn x.property⟩, Subtype.ext rfl⟩
  have sub1 : (zerosCompact d.endpoint U hU').1 ⊆ K.1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.val, by by_contra hn; exact hD1 x.val hn x.property⟩, Subtype.ext rfl⟩
  rw [local_rep s τ U hU D K hD0 sub0 h,
    local_rep d.endpoint τ U hU' D K hD1 sub1 h, eq]

end Local



open CategoryTheory.Limits
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle

section Negative

private theorem zero_module {M : ModuleCat.{0} R} (h : IsZero M) : Subsingleton M := by
  have e : (𝟙 M) = 0 := h.eq_of_src _ _
  refine ⟨fun a b => ?_⟩
  have ha := congrArg (fun f : M ⟶ M => f.hom a) e
  have hb := congrArg (fun f : M ⟶ M => f.hom b) e
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply]
    at ha hb
  rw [ha, hb]

/-- Concentration of the orientation coefficients in degree zero excludes
negative total degrees, even when the zero set is empty. -/
private theorem negative [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) (Z : Set X) (q : ℤ) (hq : q < 0) :
    Subsingleton (HA.compactCechH (VA.orientationComplex O Z) q) := by
  let M := VA.orientationComplex O Z
  have hS : Subsingleton (HA.sumCovers M q) := by
    refine ⟨fun a b => DFinsupp.ext fun U => ?_⟩
    have : Subsingleton ((HA.compactTotal U.2 M).homology q) := by
      have hX : IsZero ((HA.compactTotal U.2 M).X q) := by
        have : Subsingleton (HA.CompactCech.CechGraded U.2 M q) := by
          refine ⟨fun x y => funext fun p => funext fun S => ?_⟩
          have h0 : IsZero ((M.obj (U.2.overlap S.val)).X (q - (p : ℤ))) :=
            HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
          exact (zero_module h0).elim _ _
        exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (HA.CompactCech.CechGraded U.2 M q))
      exact zero_module (ShortComplex.isZero_homology_of_isZero_X₂ _ hX)
    exact Subsingleton.elim _ _
  exact (Submodule.mkQ_surjective _).subsingleton

end Negative

private theorem degree_change (M : ℤ → Type) {a b : ℤ} (h : a = b) (x : M a) :
    ∃ y : M b, HEq x y := by
  subst b
  exact ⟨x, HEq.rfl⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- The conditional transport step in Pardon, Proposition 5.3.4, for a single
fixed dimension-dependent choice of sign. -/
theorem proved : ∀ sign : ℕ → ℕ → ℤˣ, SectionSignTransport sign := by
  intro sign R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A hvirt _hcompact hreg hcase
    l O θ e hθ he hc h v hv
  constructor
  · intro hnr
    haveI := negative O A.toGA.boundary ((n : ℤ) - r) (by omega)
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  intro p hp U hU τ hτ μ hμ ψ hψ Φ hΦ α c hcup a b hab ha
  obtain ⟨d, ht⟩ := localRegular s hreg U hU
  letI : CompactSpace ↥(VFC.zeros d.endpoint) := isCompact_iff_compactSpace.mp d.endpoint_compact
  have hU' : ∀ x : ↥(VFC.zeros d.endpoint), x.val ∈ U := fun x =>
    ht x.val 1 (Set.right_mem_Icc.mpr zero_le_one) ((d.finish x.val).trans x.property)
  obtain ⟨k, ⟨A'⟩⟩ := exists_finite_sectionAtlas d.endpoint d.endpoint_compact
  obtain ⟨hloc, hcanon⟩ := CanonicalOrientation.proved R B n r E (Fin k) d.endpoint A'
  obtain ⟨O', θ', e', hθ', he', hc'⟩ := hcanon l
  have h' : GA.UnitsAt A'.toGA.lab R := fun a => by
    have h1 : @Fintype.card (A'.toGA.lab.Γ a) (A'.toGA.lab.finiteGroup a) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨(() : Unit), fun y => Subsingleton.elim (α := Unit) y ()⟩
    rw [h1, Nat.cast_one]
    exact isUnit_one
  obtain ⟨v', hv', -⟩ := (Functional.proved A'.toGA R h' O').1 hloc e' hc'
  obtain ⟨hdata, ⟨Φ', hΦ'⟩, -⟩ :=
    Data.proved R B n r E (Fin k) d.endpoint A' O' θ' hθ' p hp
  obtain ⟨ψ', hψ'⟩ := (hdata U hU').1
  have hbd : A'.toGA.boundary = ∅ := by
    ext x
    simp only [GA.Atlas.boundary, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact Set.not_mem_empty _
  obtain ⟨a', ha'⟩ := (Homotopy.Case.vanishingIncl_bijective O' A'.toGA.boundary hbd (p : ℤ)).2
    (Φ' (toOpenCechH O'.openModule ⊥ p
      (relPull (zerosInto d.endpoint U hU') (A := ⊥) (A' := ⊥) (fun _ h => h) ψ' p α)))
  obtain ⟨b', hab'⟩ := degree_change
    (fun q => HA.compactCechH (VA.orientationComplex O' A'.toGA.boundary) q)
    (show (p : ℤ) = (n : ℤ) - r by omega) a'
  have eqv := hvirt d.endpoint d.homotopy d.start d.finish d.track_compact
    (Fin k) A' l O θ e O' θ' e' hθ he hc hθ' he' hc' h h' v v' hv hv'
    p hp U ht hU hU' ψ ψ' Φ Φ' hψ hψ' hΦ hΦ' α a a' b b' ha ha' hab hab'
  have eqe := local_euler s τ U hU d ht hU'
  obtain ⟨c', hc'cup, heq⟩ :=
    transfer_cup (orientationPairing R n r (E := E) (openIncl U)) hp
      (fun _ _ _ _ _ => rfl) hcup eqe
  have hvreg := hcase R B n r E (Fin k) d.endpoint A' d.endpoint_regular
    l O' θ' e' hθ' he' hc' h' v' hv'
  rw [eqv, heq]
  exact hvreg.2 p hp U hU' τ hτ μ hμ ψ' hψ' Φ' hΦ' α c' hc'cup a' b' hab' ha'


end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Transport
end
