import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import VirtualFundamentalClass.Impl.Transversality.UniversalSectionChart
import VirtualFundamentalClass.Impl.Transversality.ParametricSard
import VirtualFundamentalClass.Impl.Comparison.HomotopyAux.JointToolkit

/-!
# Compactly supported regularization for Pardon, Proposition 5.3.4

The compact-base constructions in VirtualFundamentalClass.Impl.Perturbation (weighted frames, finite
assembly and regular parameters) are localized here to the zero set and a compact
neighbourhood. The only Sard input is the Euclidean parameter result.
-/

open Bundle VFC TopologicalSpace
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Regularization

section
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

/-- A regularizing family. Every evaluation is either zero or onto, and is
onto on the original zero set. Thus the same is true at all perturbed zeros. -/
private theorem compactFamily [T2Space B] (s : Sec n r E) (hs : IsCompact (zeros s)) :
    ∃ (m : ℕ) (L : Rn m →ₗ[ℝ] Sec n r E) (K : Set B), IsCompact K ∧
      (∀ t, zeros (s + L t) ⊆ K) ∧
      ∀ t x, x ∈ zeros (s + L t) → Function.Surjective (fun a => L a x) := by
  classical
  have bump (b : B) : ∃ ρ : SmoothBumpFunction 𝓘(ℝ, Rn n) b,
      tsupport (⇑ρ) ⊆ (trivializationAt (Rn r) E b).baseSet := by
    let e := trivializationAt (Rn r) E b
    obtain ⟨ρ, _, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Rn n)) b).mem_iff.mp
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
    exact ⟨ρ, hρ⟩
  choose ρ hρ using bump
  let U (b : B) := {x : B | ρ b x ≠ 0}
  have hopen (b : B) : IsOpen (U b) := isOpen_ne_fun (ρ b).continuous continuous_const
  obtain ⟨fin, hfin⟩ := hs.elim_finite_subcover U hopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, show ρ x x ≠ 0 by rw [(ρ x).eq_one]; exact one_ne_zero⟩)
  choose F hF using fun i : ↥fin =>
    weightedFrame (E := E) (n := n) (r := r) i.val (ρ i.val) (ρ i.val).contMDiff (hρ i.val)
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
    isCompact_iUnion (fun i => (ρ i.val).hasCompactSupport), ?_, ?_⟩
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
    (a : Rn m) (ha : regular (s + L a)) : Nonempty (RegularizedSectionData E s) := by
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
  refine ⟨⟨Q 1, H.isCompact_zeroSet r track 1 ⟨zero_le_one, le_rfl⟩, ?_, H, ?_, fun _ => rfl, track⟩⟩
  · rw [hfinish]
    exact ha
  · intro x
    change Q 0 x = s x
    rw [hstart]

end

/-- Pardon, Proposition 5.3.4, the compact-zero-track regularization step. -/
theorem proved : SectionSignRegularization := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ s hs
  obtain ⟨m, L, K, hK, hsub, hL⟩ := compactFamily s (isCompact_iff_compactSpace.mpr hs)
  obtain ⟨a, ha⟩ := (regularParameters s L K hK hsub hL).nonempty
  exact alongSegment s L K hK hsub a ha

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Regularization
end
