import ImplicitAtlas.Impl.Full.VA.PartialPurity.Geometry
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Relief
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Excision
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism

/-!
The cochain level stalk computation at a point of the base: for `N` either the atlas
boundary part or empty, the cone of `(N, N ∖ Z) → (X, X ∖ Z)` has cohomology only in
degree zero, where `Z` is the support of the point.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ## Vanishing chains and cochains -/

theorem pair_zero_of_univ {Y : Type} [TopologicalSpace Y] (A : Set Y) (hA : ∀ y, y ∈ A) (n : ℕ)
    (x : (singularPair R A).X n) : x = 0 := by
  obtain ⟨c, rfl⟩ := proj_surjective R A n x
  rw [proj_eq_zero]
  refine chain_induction R n
    (P := fun c => c ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R A n)
    (zero_mem _) (fun x y hx hy => add_mem hx hy) (fun σ a => ?_) c
  exact single_mem_supp R (fun y _ => hA y) a

theorem regrade_zero_of (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ)
    (h : ∀ n (x : K.X n), x = 0) (i : ℤ) (x : ((regradeFunctor R m).obj K).X i) : x = 0 := by
  by_cases hn : ∃ n : ℕ, m - (n : ℤ) = i
  · obtain ⟨n, hn⟩ := hn
    apply rIso_hom_injective m n i hn
    rw [h n ((rIso m K n i hn).hom x), map_zero]
  · have := regrade_subsingleton m K i hn
    exact Subsingleton.elim _ _

theorem ex_of_zero (C : CochainComplex (ModuleCat.{0} R) ℤ) (h : ∀ i (x : C.X i), x = 0)
    (q : ℤ) : Ex C q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  exact Ex_of_succ _ r fun z _ => ⟨0, by rw [map_zero, h _ z]⟩

theorem ex_cone_of_zero_source {V T : CochainComplex (ModuleCat.{0} R) ℤ} (u : V ⟶ T)
    (hV : ∀ i (x : V.X i), x = 0) (q : ℤ) (hT : Ex T q) : Ex (HA.cone u) q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  refine Ex_of_succ _ r fun z hz => ?_
  obtain ⟨x, y⟩ := (z : V.X (r + 1 + 1) × T.X (r + 1))
  have hz' := (cone_d_apply u (r + 1) x y).symm.trans hz
  have h2 : u.f (r + 1 + 1) x + T.d (r + 1) (r + 1 + 1) y = 0 := congrArg Prod.snd hz'
  rw [hV _ x, map_zero, zero_add] at h2
  obtain ⟨y', hy'⟩ := ex_get hT r (r + 1 + 1) rfl rfl y h2
  refine ⟨((0, y') : V.X (r + 1) × T.X r), (cone_d_apply u r 0 y').trans (Prod.ext ?_ ?_)⟩
  · show -(V.d (r + 1) (r + 1 + 1) 0) = x
    rw [map_zero, neg_zero, hV _ x]
  · show u.f (r + 1) 0 + T.d r (r + 1) y' = y
    rw [map_zero, zero_add, hy']

theorem ex_regrade_of (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (q : ℤ)
    (h : ∀ k : ℕ, m - (k : ℤ) = q → ∀ c : K.X k, K.d k (k - 1) c = 0 →
      ∃ c' : K.X (k + 1), K.d (k + 1) k c' = c) :
    Ex ((regradeFunctor R m).obj K) q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  refine Ex_of_succ _ r fun z hz => ?_
  by_cases hn : ∃ k : ℕ, m - (k : ℤ) = r + 1
  swap
  · have := regrade_subsingleton m K (r + 1) hn
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨k, hk⟩ := hn
  have hc : K.d k (k - 1) ((rIso m K k (r + 1) hk).hom z) = 0 := by
    cases k with
    | zero =>
      have e : K.d 0 (0 - 1) = 0 := K.shape _ _ (by simp)
      rw [e]
      rfl
    | succ l =>
      have h1 := rIso_d m K l (r + 1) (r + 1 + 1) hk (by push_cast at hk ⊢; omega) z
      rw [hz, map_zero] at h1
      exact h1.symm
  obtain ⟨c', hc'⟩ := h k hk _ hc
  have hk' : m - ((k + 1 : ℕ) : ℤ) = r := by push_cast; omega
  refine ⟨(rIso m K (k + 1) r hk').inv c', rIso_hom_injective m k (r + 1) hk ?_⟩
  rw [rIso_d m K k r (r + 1) hk' hk, iso_hom_inv]
  exact hc'

/-! ## Discrete spaces -/

theorem discrete_exact {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (A : Set Y) (j : ℕ)
    (c : (singularPair R A).X (j + 1)) (hc : (singularPair R A).d (j + 1) j c = 0) :
    ∃ c' : (singularPair R A).X (j + 1 + 1),
      (singularPair R A).d (j + 1 + 1) (j + 1) c' = c := by
  have hI : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have hconst : ∀ (a : ℕ) (σ : C(Pt a, Y)),
      σ = ContinuousMap.const (Pt a) (σ (vertexPt (0 : Fin (a + 1)))) := by
    intro a σ
    refine ContinuousMap.ext fun v => ?_
    have hmem : ∀ t : unitInterval, ∑ i : Fin (a + 1),
        (Real.toNNReal (1 - t.val) * (vertexPt (0 : Fin (a + 1))).val i +
          Real.toNNReal t.val * v.val i) = 1 := by
      intro t
      have hu : ∑ i : Fin (a + 1), (vertexPt (0 : Fin (a + 1))).val i = 1 :=
        (vertexPt (0 : Fin (a + 1))).property
      have hv : ∑ i : Fin (a + 1), v.val i = 1 := v.property
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu, hv, mul_one, mul_one,
        ← Real.toNNReal_add (sub_nonneg.2 t.2.2) t.2.1, sub_add_cancel, Real.toNNReal_one]
    let γ : unitInterval → Pt a := fun t => ⟨_, hmem t⟩
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      exact ((continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)).mul
        continuous_const).add ((continuous_real_toNNReal.comp continuous_subtype_val).mul
          continuous_const)
    have h0 : γ 0 = vertexPt (0 : Fin (a + 1)) := by
      refine Subtype.ext (funext fun i => ?_)
      simp [γ]
    have h1 : γ 1 = v := by
      refine Subtype.ext (funext fun i => ?_)
      simp [γ]
    have h := PreconnectedSpace.constant (α := unitInterval) hI (σ.continuous.comp hγ)
      (x := 1) (y := 0)
    change σ (γ 1) = σ (γ 0) at h
    rw [h0, h1] at h
    exact h
  let L : (a b : ℕ) → singularChain R Y a →ₗ[R] singularChain R Y b := fun a b =>
    Finsupp.lmapDomain R R (fun σ : C(Pt a, Y) =>
      ContinuousMap.const (Pt b) (σ (vertexPt (0 : Fin (a + 1)))))
  have Ls : ∀ a b (σ : C(Pt a, Y)) (r : R), L a b (single R σ r) =
      single R (ContinuousMap.const (Pt b) (σ (vertexPt (0 : Fin (a + 1))))) r := by
    intro a b σ r
    show Finsupp.lmapDomain R R _ (Finsupp.single σ r) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hL : ∀ a b (z : singularChain R Y a), L b a (L a b z) = z := by
    intro a b z
    refine chain_induction R a (P := fun z => L b a (L a b z) = z) (by simp only [map_zero])
      (fun x y hx hy => by simp only [map_add, hx, hy]) (fun σ r => ?_) z
    show L b a (L a b (single R σ r)) = single R σ r
    rw [Ls, Ls]
    exact congrArg (fun τ => single R τ r) (hconst a σ).symm
  have Lsupp : ∀ a b (z : singularChain R Y a),
      z ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R A a →
      L a b z ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R A b := by
    intro a b z hz
    refine supp_le_of_single R
      ((ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R A b).comap (L a b)) (fun σ hσ => ?_) hz
    rw [Submodule.mem_comap, Ls]
    refine single_mem_supp R ?_ 1
    rintro y ⟨t, rfl⟩
    exact hσ ⟨_, rfl⟩
  have hbd : ∀ (q : ℕ) (z : singularChain R Y (q + 1)),
      bd R q z = (if Even q then (0 : R) else 1) • L (q + 1) q z := by
    intro q z
    have hs : ∑ i : Fin (q + 2), ((-1 : R) ^ (i : ℕ)) = if Even q then 0 else 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : R) ^ i), neg_one_geom_sum]
      exact if_congr (by simp [Nat.even_add]) rfl rfl
    refine chain_induction R (q + 1)
      (P := fun z => bd R q z = (if Even q then (0 : R) else 1) • L (q + 1) q z)
      (by simp only [map_zero, smul_zero])
      (fun x y hx hy => by simp only [map_add, smul_add, hx, hy]) (fun σ r => ?_) z
    have hf : ∀ i : Fin (q + 2), σ.comp (coface q i) =
        ContinuousMap.const (Pt q) (σ (vertexPt (0 : Fin (q + 1 + 1)))) := by
      intro i
      conv_lhs => rw [hconst (q + 1) σ]
      rfl
    show bd R q (single R σ r) = (if Even q then (0 : R) else 1) • L (q + 1) q (single R σ r)
    rw [bd_single', Ls, ← hs, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf i, mul_smul, ← single_eq_smul]
  obtain ⟨z, rfl⟩ := proj_surjective R A (j + 1) c
  rcases Nat.even_or_odd j with hj | hj
  · refine ⟨(singularPairProj R A).f (j + 1 + 1) (L (j + 1) (j + 1 + 1) z), ?_⟩
    rw [proj_d, hbd, if_neg (fun h => (Nat.even_add_one.1 h) hj), one_smul, hL]
  · have hj' : ¬ Even j := Nat.not_even_iff_odd.2 hj
    rw [proj_d, proj_eq_zero, hbd, if_neg hj', one_smul] at hc
    have hz := Lsupp j (j + 1) _ hc
    rw [hL] at hz
    exact ⟨0, by rw [map_zero]; exact ((proj_eq_zero R A (j + 1) z).2 hz).symm⟩

/-! ## Deformation retractions of pairs -/

theorem homotopy_bij {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) (s : C(Y, X)) (r : C(X, Y)) (hs : MapsTo s B A) (hr : MapsTo r A B)
    (hrs : ∀ y, r (s y) = y) (H : C(X × unitInterval, X)) (h0 : ∀ x, H (x, 0) = x)
    (h1 : ∀ x, H (x, 1) = s (r x)) (hH : ∀ x ∈ A, ∀ t, H (x, t) ∈ A) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (pairMap R B A s hs) n) := by
  have e1 : pairMap R B A s hs ≫ pairMap R A B r hr = 𝟙 _ := by
    rw [pairMap_comp]
    have key : ∀ (f : C(Y, Y)) (hf : MapsTo f B B), f = ContinuousMap.id Y →
        pairMap R B B f hf = 𝟙 _ := by
      rintro f hf rfl
      exact pairMap_id R B hf
    exact key _ _ (ContinuousMap.ext hrs)
  have e2 : HomologicalComplex.homologyMap (pairMap R A B r hr ≫ pairMap R B A s hs) n = 𝟙 _ := by
    rw [pairMap_comp, ← ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.pairMap_homotopy R A A n H
      (ContinuousMap.id X) (s.comp r) (fun z => (h0 z).symm) (fun z => (h1 z).symm) hH
      (Set.mapsTo_id A) (hs.comp hr), pairMap_id, HomologicalComplex.homologyMap_id]
  have : IsIso (HomologicalComplex.homologyMap (pairMap R B A s hs) n) := by
    refine ⟨HomologicalComplex.homologyMap (pairMap R A B r hr) n, ?_, ?_⟩
    · rw [← HomologicalComplex.homologyMap_comp, e1, HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, e2]
  exact (asIso (HomologicalComplex.homologyMap (pairMap R B A s hs) n)).toLinearEquiv.bijective

theorem halfSpace_locallyCompact (n : ℕ) [NeZero n] :
    LocallyCompactSpace (EuclideanHalfSpace n) := by
  have h : IsClosed {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous
  exact h.locallyCompactSpace

/-! ## Pushing the parameters to one -/

section Push

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- The union of the orthant faces `t_α = 0`, `α ∈ I`. -/
def faces : Set ↥(VA.deform A I J) := ⋃ a ∈ I, VA.face A I J a

theorem mem_faces {p : ↥(VA.deform A I J)} : p ∈ faces A I J ↔ ∃ a ∈ I, p.val.2.1 a = 0 := by
  simp only [faces, mem_iUnion₂, VA.mem_face, exists_prop]

theorem isClosed_faces : IsClosed (faces A I J) := by
  refine isClosed_biUnion_finset (fun a _ => ?_)
  exact isClosed_eq ((continuous_apply a).comp (continuous_fst.comp
    (continuous_snd.comp continuous_subtype_val))) continuous_const

theorem time_pos (p : ↥(faces A I J)ᶜ) (a : ι) (ha : a ∈ I) : 0 < p.val.val.2.1 a :=
  lt_of_le_of_ne (VA.deform_nonneg A I J p.val a)
    (fun h => p.2 ((mem_faces A I J).2 ⟨a, ha, h.symm⟩))

theorem den_pos {s u : ℝ} (hs : 0 < s) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 < (1 - u) * s + u := by
  rcases h1.lt_or_eq with h | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hs) h0
  · simp

def pushT (t : ι → ℝ) (u : ℝ) : ι → ℝ := fun a => if a ∈ I then (1 - u) * t a + u else 0

def pushC (t : ι → ℝ) (u : ℝ) (a : ι) : ℝ := if a ∈ I then t a / ((1 - u) * t a + u) else 1

def pushE (t : ι → ℝ) (u : ℝ) (e : GA.E A.lab Finset.univ) : GA.E A.lab Finset.univ :=
  fun b => pushC I t u b.val • e b

theorem push_mem (p : ↥(faces A I J)ᶜ) (u : unitInterval) :
    (pushE A I p.val.val.2.1 u.val p.val.val.1, pushT I p.val.val.2.1 u.val, p.val.val.2.2) ∈
      VA.deform A I J := by
  have hIJ := VA.deform_subset A I J p.val
  have hp := (VA.mem_deform A I J).1 p.val.2
  have hpos : ∀ a ∈ I, 0 < pushT I p.val.val.2.1 u.val a := by
    intro a ha
    simp only [pushT, if_pos ha]
    exact den_pos (time_pos A I J p a ha) u.2.1 u.2.2
  have hidx : VA.positiveIndex (pushT I p.val.val.2.1 u.val) =
      VA.positiveIndex p.val.val.2.1 := by
    ext a
    rw [VA.mem_positiveIndex, VA.mem_positiveIndex]
    by_cases ha : a ∈ I
    · exact ⟨fun _ => time_pos A I J p a ha, fun _ => hpos a ha⟩
    · simp only [pushT, if_neg ha]
      rw [VA.deform_time_zero A I J p.val ha]
  refine (VA.mem_deform A I J).2 ⟨hIJ, hp.2.1, fun a => ?_, fun a ha => if_neg ha,
    fun a => ?_, ?_⟩
  · by_cases ha : a ∈ I
    · exact (hpos a ha).le
    · simp only [pushT, if_neg ha, le_refl]
  · show A.charts.coord J a p.val.val.2.2 = pushT I p.val.val.2.1 u.val a.val •
      pushE A I p.val.val.2.1 u.val p.val.val.1 ⟨a.val, Finset.mem_univ _⟩
    rw [VA.deform_coord A I J p.val a]
    by_cases ha : a.val ∈ I
    · simp only [pushT, pushE, pushC, if_pos ha, smul_smul]
      rw [mul_div_cancel₀ _ (den_pos (time_pos A I J p _ ha) u.2.1 u.2.2).ne']
    · rw [VA.deform_time_zero A I J p.val ha]
      simp only [pushT, if_neg ha, zero_smul]
  · show ∃ y ∈ A.charts.reg (VA.positiveIndex (pushT I p.val.val.2.1 u.val)),
      GA.Foot A.transitions (VA.positiveIndex (pushT I p.val.val.2.1 u.val)) J p.val.val.2.2 y
    rw [hidx]
    exact VA.deform_posFoot A I J p.val

def pushPoint (p : ↥(faces A I J)ᶜ) (u : unitInterval) : ↥(faces A I J)ᶜ :=
  ⟨⟨_, push_mem A I J p u⟩, fun h => by
    obtain ⟨a, ha, h0⟩ := (mem_faces A I J).1 h
    change pushT I p.val.val.2.1 u.val a = 0 at h0
    simp only [pushT, if_pos ha] at h0
    exact (den_pos (time_pos A I J p a ha) u.2.1 u.2.2).ne' h0⟩

theorem continuous_pushPoint :
    Continuous fun q : ↥(faces A I J)ᶜ × unitInterval => pushPoint A I J q.1 q.2 := by
  have hp : Continuous fun q : ↥(faces A I J)ᶜ × unitInterval => q.1.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have ht : ∀ a, Continuous fun q : ↥(faces A I J)ᶜ × unitInterval => q.1.val.val.2.1 a :=
    fun a => (continuous_apply a).comp (continuous_fst.comp (continuous_snd.comp hp))
  have hu : Continuous fun q : ↥(faces A I J)ᶜ × unitInterval => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk (Continuous.subtype_mk
    (Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)) _) _
  · refine continuous_pi fun b => ?_
    refine Continuous.smul ?_ ((continuous_apply b).comp (continuous_fst.comp hp))
    unfold pushC
    by_cases hb : b.val ∈ I
    · simp only [if_pos hb]
      exact (ht _).div (((continuous_const.sub hu).mul (ht _)).add hu)
        (fun q => (den_pos (time_pos A I J q.1 _ hb) q.2.2.1 q.2.2.2).ne')
    · simp only [if_neg hb]
      exact continuous_const
  · refine continuous_pi fun a => ?_
    unfold pushT
    by_cases ha : a ∈ I
    · simp only [if_pos ha]
      exact ((continuous_const.sub hu).mul (ht _)).add hu
    · simp only [if_neg ha]
      exact continuous_const
  · exact continuous_snd.comp (continuous_snd.comp hp)

theorem pushPoint_zero (p : ↥(faces A I J)ᶜ) : pushPoint A I J p 0 = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · funext b
    show pushC I p.val.val.2.1 (0 : unitInterval).val b.val • p.val.val.1 b = p.val.val.1 b
    have h : pushC I p.val.val.2.1 (0 : unitInterval).val b.val = 1 := by
      unfold pushC
      by_cases hb : b.val ∈ I
      · rw [if_pos hb, show ((0 : unitInterval).val : ℝ) = 0 from rfl, sub_zero, one_mul,
          add_zero, div_self (time_pos A I J p _ hb).ne']
      · rw [if_neg hb]
    rw [h, one_smul]
  · funext a
    show pushT I p.val.val.2.1 (0 : unitInterval).val a = p.val.val.2.1 a
    unfold pushT
    by_cases ha : a ∈ I
    · rw [if_pos ha, show ((0 : unitInterval).val : ℝ) = 0 from rfl, sub_zero, one_mul, add_zero]
    · rw [if_neg ha, VA.deform_time_zero A I J p.val ha]

theorem pushPoint_supp (K : KSet X) (p : ↥(faces A I J)ᶜ) (u : unitInterval) :
    (pushPoint A I J p u).val ∈ VA.supp A I J K ↔ p.val ∈ VA.supp A I J K := by
  rw [VA.mem_supp, VA.mem_supp]
  refine and_congr ?_ Iff.rfl
  show pushE A I p.val.val.2.1 u.val p.val.val.1 = 0 ↔ p.val.val.1 = 0
  have hc : ∀ a, pushC I p.val.val.2.1 u.val a ≠ 0 := by
    intro a
    unfold pushC
    by_cases ha : a ∈ I
    · rw [if_pos ha]
      exact (div_pos (time_pos A I J p _ ha)
        (den_pos (time_pos A I J p _ ha) u.2.1 u.2.2)).ne'
    · rw [if_neg ha]
      exact one_ne_zero
  constructor
  · intro h
    funext b
    exact (smul_eq_zero.1 (congrFun h b)).resolve_left (hc _)
  · intro h
    funext b
    show pushC I p.val.val.2.1 u.val b.val • p.val.val.1 b = 0
    rw [h]
    exact smul_zero _

theorem slice_not_face (w : Slice A I J) : w.val ∈ (faces A I J)ᶜ := fun h => by
  obtain ⟨a, ha, h0⟩ := (mem_faces A I J).1 h
  rw [w.2 a ha] at h0
  exact one_ne_zero h0

def toSlice (p : ↥(faces A I J)ᶜ) : Slice A I J :=
  ⟨(pushPoint A I J p 1).val, fun a ha => by
    show pushT I p.val.val.2.1 (1 : unitInterval).val a = 1
    unfold pushT
    rw [if_pos ha, show ((1 : unitInterval).val : ℝ) = 1 from rfl, sub_self, zero_mul,
      zero_add]⟩

theorem continuous_toSlice : Continuous (toSlice A I J) :=
  Continuous.subtype_mk (continuous_subtype_val.comp
    ((continuous_pushPoint A I J).comp (continuous_id.prod_mk continuous_const))) _

theorem toSlice_slice (w : Slice A I J) :
    toSlice A I J ⟨w.val, slice_not_face A I J w⟩ = w := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · funext b
    show pushC I w.val.val.2.1 (1 : unitInterval).val b.val • w.val.val.1 b = w.val.val.1 b
    have h : pushC I w.val.val.2.1 (1 : unitInterval).val b.val = 1 := by
      unfold pushC
      by_cases hb : b.val ∈ I
      · rw [if_pos hb, w.2 _ hb, show ((1 : unitInterval).val : ℝ) = 1 from rfl, sub_self,
          zero_mul, zero_add, div_one]
      · rw [if_neg hb]
    rw [h, one_smul]
  · funext a
    show pushT I w.val.val.2.1 (1 : unitInterval).val a = w.val.val.2.1 a
    rw [slice_time A I J w]
    unfold pushT timeOne
    by_cases ha : a ∈ I
    · rw [if_pos ha, if_pos ha, show ((1 : unitInterval).val : ℝ) = 1 from rfl, sub_self,
        zero_mul, zero_add]
    · rw [if_neg ha, if_neg ha]

/-! ## The stalk -/

def resMap {M : Type} [TopologicalSpace M] (N U : Set M) :
    C(↥(Subtype.val ⁻¹' U : Set ↥N), ↥U) :=
  ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

theorem slice_ex (hIJ : I ⊆ J) (x0 : X) (N : Set ↥(VA.deform A I J))
    (hN : N = VA.boundaryPart A I J ∨ N = ∅) (m' : ℕ)
    (hm' : (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (q : ℤ) (hq : q ≠ 0) :
    Ex (HA.cone ((regradeFunctor R (m' : ℤ)).map
      (pairArrow R (Subtype.val ⁻¹' N : Set (Slice A I J))
        (Subtype.val ⁻¹' VA.supp A I J ⟨{x0}, isCompact_singleton⟩ : Set (Slice A I J))))) q := by
  rcases Nat.eq_zero_or_pos m' with h0 | h0
  · subst h0
    obtain ⟨hdisc, hbd⟩ := slice_discrete A I J hIJ (by omega)
    have hN1 : IsEmpty ↥(Subtype.val ⁻¹' N : Set (Slice A I J)) := ⟨fun w => by
      rcases hN with rfl | rfl
      · have : w.val ∈ sliceBd A I J := w.property
        rw [hbd] at this
        exact this
      · exact w.property⟩
    refine ex_cone_of_zero_source _ (regrade_zero_of _ _ (fun n x => ?_)) q ?_
    · exact pair_zero_of_univ _ (fun y => isEmptyElim y) n x
    · refine ex_regrade_of _ _ q (fun k hk c hc => ?_)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact discrete_exact _ j c hc
  · have : NeZero m' := ⟨h0.ne'⟩
    obtain ⟨c, htame, hempty⟩ := exists_slice_manifold A I J hIJ m' hm'
    letI := c
    have : LocallyCompactSpace (EuclideanHalfSpace m') := halfSpace_locallyCompact m'
    have : LocallyCompactSpace (Slice A I J) :=
      ChartedSpace.locallyCompactSpace (EuclideanHalfSpace m') (Slice A I J)
    refine ex_cone_of_finite m' _ _ (finite_slice_supp A I J x0) ?_ q hq
    rcases hN with rfl | rfl
    · exact htame
    · rw [Set.preimage_empty]
      exact hempty

theorem open_ex (hIJ : I ⊆ J) (x0 : X) (N : Set ↥(VA.deform A I J))
    (hN : N = VA.boundaryPart A I J ∨ N = ∅) (m' : ℕ)
    (hm' : (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (q : ℤ) (hq : q ≠ 0)
    (Z P : Set ↥(VA.deform A I J))
    (hZ : Z = VA.supp A I J ⟨{x0}, isCompact_singleton⟩) (hP : P = (Z ∩ faces A I J)ᶜ)
    (h₅ : MapsTo (resMap N P)
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Zᶜ : Set ↥N) : Set (Subtype.val ⁻¹' P : Set ↥N))
      (Subtype.val ⁻¹' Zᶜ : Set P)) :
    Ex (HA.cone ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ (resMap N P) h₅))) q := by
  have hZc : IsClosed Z := hZ ▸ isClosed_supp_point A I J x0
  have hPo : IsOpen P := by
    rw [hP]
    exact (hZc.inter (isClosed_faces A I J)).isOpen_compl
  have hNx : ∀ p p' : ↥(VA.deform A I J), p.val.2.2 = p'.val.2.2 → p ∈ N → p' ∈ N := by
    intro p p' h hp
    rcases hN with rfl | rfl
    · show p'.val.2.2 ∈ A.charts.bd J
      rw [← h]
      exact hp
    · exact hp.elim
  have hsliceP : ∀ w : Slice A I J, w.val ∈ P := fun w => by
    rw [hP]
    exact fun h => slice_not_face A I J w h.2
  have hfaceP : ∀ p : ↥(faces A I J)ᶜ, p.val ∈ P := fun p => by
    rw [hP]
    exact fun h => p.2 h.2
  have hpush : ∀ (p : ↥(faces A I J)ᶜ) (u : unitInterval),
      (pushPoint A I J p u).val ∈ Z ↔ p.val ∈ Z := by
    intro p u
    rw [hZ]
    exact pushPoint_supp A I J _ p u
  let Zp : Set P := Subtype.val ⁻¹' Z
  let Up : Set P := Subtype.val ⁻¹' (faces A I J)ᶜ
  let NP : Set ↥N := Subtype.val ⁻¹' P
  let Zn : Set NP := resMap N P ⁻¹' Zp
  let Un : Set NP := resMap N P ⁻¹' Up
  have hZpc : IsClosed Zp := hZc.preimage continuous_subtype_val
  have hUpo : IsOpen Up := (isClosed_faces A I J).isOpen_compl.preimage continuous_subtype_val
  have hZUp : Zp ⊆ Up := fun x hx hf => by
    exact (Set.ext_iff.1 hP x.val).1 x.property ⟨hx, hf⟩
  let resU : C(Un, Up) := ⟨fun x => ⟨resMap N P x.val, x.property⟩,
    ((resMap N P).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hU : MapsTo resU (Subtype.val ⁻¹' Znᶜ : Set Un) (Subtype.val ⁻¹' Zpᶜ : Set Up) :=
    fun _ h => h
  have ha : MapsTo (incl Un) (Subtype.val ⁻¹' Znᶜ : Set Un) Znᶜ := fun _ h => h
  have hb : MapsTo (incl Up) (Subtype.val ⁻¹' Zpᶜ : Set Up) Zpᶜ := fun _ h => h
  refine ex_cone_of_square (u' := (regradeFunctor R (m' : ℤ)).map (pairMap R _ _ resU hU))
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ (incl Un) ha))
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ (incl Up) hb)) ?_
    (regrade_bijective _ _ (fun n => closedExcision R Un Zn (hUpo.preimage (resMap N P).continuous)
      (hZpc.preimage (resMap N P).continuous) (fun _ h => hZUp h) n ha))
    (regrade_bijective _ _ (fun n => closedExcision R Up Zp hUpo hZpc hZUp n hb)) q ?_
  · rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    refine (pairMap_comp R _ _ _ _ _ _ _).trans (Eq.trans ?_ (pairMap_comp R _ _ _ _ _ _ _).symm)
    rfl
  -- the homotopy equivalence with the slice
  let sU : C(Slice A I J, Up) := ⟨fun w => ⟨⟨w.val, hsliceP w⟩, slice_not_face A I J w⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let rU : C(Up, Slice A I J) := ⟨fun y => toSlice A I J ⟨y.val.val, y.property⟩,
    (continuous_toSlice A I J).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hHU : Continuous fun z : Up × unitInterval =>
      pushPoint A I J ⟨z.1.val.val, z.1.property⟩ z.2 :=
    (continuous_pushPoint A I J).comp
      ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk
        (fun z => z.1.property)).prod_mk continuous_snd)
  let HU : C(Up × unitInterval, Up) := ⟨fun z =>
    ⟨⟨(pushPoint A I J ⟨z.1.val.val, z.1.property⟩ z.2).val, hfaceP _⟩,
      (pushPoint A I J ⟨z.1.val.val, z.1.property⟩ z.2).property⟩,
    ((continuous_subtype_val.comp hHU).subtype_mk _).subtype_mk _⟩
  let NS : Set (Slice A I J) := Subtype.val ⁻¹' N
  have hsN : ∀ x : NS, x.val.val ∈ N := fun x => x.property
  let sN : C(NS, Un) := ⟨fun x =>
    ⟨⟨⟨x.val.val, hsN x⟩, hsliceP x.val⟩, slice_not_face A I J x.val⟩,
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk
      _⟩
  have hrN : ∀ y : Un, (toSlice A I J ⟨y.val.val.val, y.property⟩).val ∈ N := fun y =>
    hNx y.val.val.val _ rfl y.val.val.property
  have hyv : Continuous fun y : Un => y.val.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  let rN : C(Un, NS) := ⟨fun y => ⟨toSlice A I J ⟨y.val.val.val, y.property⟩, hrN y⟩,
    ((continuous_toSlice A I J).comp (hyv.subtype_mk (fun y => y.property))).subtype_mk _⟩
  have hHN : Continuous fun z : Un × unitInterval =>
      pushPoint A I J ⟨z.1.val.val.val, z.1.property⟩ z.2 :=
    (continuous_pushPoint A I J).comp
      (((hyv.comp continuous_fst).subtype_mk (fun z => z.1.property)).prod_mk continuous_snd)
  have hHNm : ∀ z : Un × unitInterval,
      (pushPoint A I J ⟨z.1.val.val.val, z.1.property⟩ z.2).val ∈ N := fun z =>
    hNx z.1.val.val.val _ rfl z.1.val.val.property
  let HN : C(Un × unitInterval, Un) := ⟨fun z =>
    ⟨⟨⟨(pushPoint A I J ⟨z.1.val.val.val, z.1.property⟩ z.2).val, hHNm z⟩, hfaceP _⟩,
      (pushPoint A I J ⟨z.1.val.val.val, z.1.property⟩ z.2).property⟩,
    (((continuous_subtype_val.comp hHN).subtype_mk _).subtype_mk _).subtype_mk _⟩
  let Z1 : Set (Slice A I J) := Subtype.val ⁻¹' Z
  have hs1 : MapsTo sU Z1ᶜ (Subtype.val ⁻¹' Zpᶜ : Set Up) := fun _ h => h
  have hs2 : MapsTo sN (Subtype.val ⁻¹' Z1ᶜ : Set NS) (Subtype.val ⁻¹' Znᶜ : Set Un) :=
    fun _ h => h
  have hbU : ∀ n, Function.Bijective
      (HomologicalComplex.homologyMap (pairMap R _ _ sU hs1) n) := by
    intro n
    refine homotopy_bij (Subtype.val ⁻¹' Zpᶜ : Set Up) Z1ᶜ sU rU hs1 ?_ ?_ HU ?_ ?_ ?_ n
    · intro y hy h
      exact hy ((hpush ⟨y.val.val, y.property⟩ 1).1 h)
    · exact fun w => toSlice_slice A I J w
    · intro y
      refine Subtype.ext (Subtype.ext ?_)
      exact congrArg (fun z : ↥(faces A I J)ᶜ => z.val)
        (pushPoint_zero A I J ⟨y.val.val, y.property⟩)
    · exact fun _ => rfl
    · intro y hy t h
      exact hy ((hpush ⟨y.val.val, y.property⟩ t).1 h)
  have haN : ∀ n, Function.Bijective
      (HomologicalComplex.homologyMap (pairMap R _ _ sN hs2) n) := by
    intro n
    refine homotopy_bij (Subtype.val ⁻¹' Znᶜ : Set Un) (Subtype.val ⁻¹' Z1ᶜ : Set NS) sN rN
      hs2 ?_ ?_ HN ?_ ?_ ?_ n
    · intro y hy h
      exact hy ((hpush ⟨y.val.val.val, y.property⟩ 1).1 h)
    · intro x
      exact Subtype.ext (toSlice_slice A I J x.val)
    · intro y
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      exact congrArg (fun z : ↥(faces A I J)ᶜ => z.val)
        (pushPoint_zero A I J ⟨y.val.val.val, y.property⟩)
    · exact fun _ => rfl
    · intro y hy t h
      exact hy ((hpush ⟨y.val.val.val, y.property⟩ t).1 h)
  have hsq : ∀ (h : MapsTo (Subtype.val : NS → Slice A I J)
      (Subtype.val ⁻¹' Z1ᶜ : Set NS) Z1ᶜ),
      pairMap R _ _ sN hs2 ≫ pairMap R _ _ resU hU =
        pairMap R _ _ ⟨Subtype.val, continuous_subtype_val⟩ h ≫ pairMap R _ _ sU hs1 := by
    intro h
    refine (pairMap_comp R _ _ _ _ _ _ _).trans (Eq.trans ?_ (pairMap_comp R _ _ _ _ _ _ _).symm)
    rfl
  have hfin := slice_ex (R := R) A I J hIJ x0 N hN m' hm' q hq
  rw [← hZ] at hfin
  refine ex_cone_of_square
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ sN hs2))
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ sU hs1)) ?_
    (regrade_bijective _ _ haN) (regrade_bijective _ _ hbU) q hfin
  unfold pairArrow
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (hsq _)

theorem faces_ex (hIJ : I ⊆ J) (x0 : X) (N : Set ↥(VA.deform A I J))
    (hN : N = VA.boundaryPart A I J ∨ N = ∅) (m' : ℕ)
    (hm' : (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (q : ℤ)
    (BZ : Set ↥(VA.deform A I J))
    (hBZ : BZ = VA.supp A I J ⟨{x0}, isCompact_singleton⟩ ∩ faces A I J) :
    Ex (HA.cone ((regradeFunctor R (m' : ℤ)).map (pairArrow R N BZ))) q := by
  have hBZc : IsClosed BZ := by
    rw [hBZ]
    exact (isClosed_supp_point A I J x0).inter (isClosed_faces A I J)
  have hsub : ∀ p ∈ BZ, p ∈ faces A I J := fun p hp => by
    rw [hBZ] at hp
    exact hp.2
  rcases BZ.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · have hz : ∀ p : ↥(VA.deform A I J), p ∈ BZᶜ := fun p => by
      rw [h]
      exact Set.not_mem_empty p
    refine ex_cone_of_zero_source _ (regrade_zero_of _ _ (fun n x => ?_)) q
      (ex_of_zero _ (regrade_zero_of _ _ (fun n x => ?_)) q)
    · exact pair_zero_of_univ (Y := ↥N) (Subtype.val ⁻¹' BZᶜ) (fun y => hz y.val) n x
    · exact pair_zero_of_univ (Y := ↥(VA.deform A I J)) BZᶜ hz n x
  · obtain ⟨a, ha, _⟩ := (mem_faces A I J).1 (hsub p hp)
    have hcard : I.card ≠ 0 := (Finset.card_pos.2 ⟨a, ha⟩).ne'
    have : NeZero (m' + I.card) := ⟨by omega⟩
    obtain ⟨c, hbp, htame⟩ := ImplicitAtlas.Impl.Full.VA.DeformationCharts.proved X ι d A I J hIJ
      (m' + I.card) (by push_cast; omega)
    letI := c
    have : LocallyCompactSpace (EuclideanHalfSpace (m' + I.card)) := halfSpace_locallyCompact _
    have : LocallyCompactSpace ↥(VA.deform A I J) :=
      ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m' + I.card)) _
    refine ex_cone_of_disjoint (m' + I.card) BZ N hBZc ?_ ?_ _ q
    · rcases hN with rfl | rfl
      · exact htame
      · refine ⟨empty_subset _, isClosed_empty, fun x => ?_⟩
        obtain ⟨e, he, hx, V, hV, hxV, hVs, _⟩ := htame.2.2 x
        exact ⟨e, he, hx, V, hV, hxV, hVs, ∅, Or.inl rfl,
          fun z _ => ⟨fun h => h.elim, fun h => h.elim⟩⟩
    · intro x hx hu
      obtain ⟨a', ha', h0⟩ := (mem_faces A I J).1 (hsub x hx)
      have hxb : x ∈ HA.boundaryPoints (m' + I.card) ↥(VA.deform A I J) := by
        rw [hbp]
        exact Or.inr (mem_iUnion₂.2 ⟨a', ha', h0⟩)
      rcases hu with hu | ⟨hxN, V, hV, hxV, hVN⟩
      · exact hxb hu
      · rcases hN with rfl | rfl
        · obtain ⟨z, hzV, hz0, hznb⟩ := exists_off_bd A I J x hxN a' h0 V hV hxV
          refine hznb (hVN ⟨hzV, ?_⟩)
          rw [hbp]
          exact Or.inr (mem_iUnion₂.2 ⟨a', ha', hz0⟩)
        · exact hxN

theorem stalk_ex (hIJ : I ⊆ J) (x0 : X) (N : Set ↥(VA.deform A I J))
    (hN : N = VA.boundaryPart A I J ∨ N = ∅) (q : ℤ) (hq : q ≠ 0) :
    Ex (HA.cone ((regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
      (pairArrow R N (VA.supp A I J ⟨{x0}, isCompact_singleton⟩)))) q := by
  rcases lt_or_le (d + (GA.dimE A.lab Finset.univ : ℤ)) 0 with hm0 | hm0
  · have hW : IsEmpty ↥(VA.deform A I J) := ⟨fun p => by
      obtain ⟨y, hy, _⟩ := VA.deform_posFoot A I J p
      have h1 := (A.regular_dimension _ y hy).1
      have h2 : GA.dimE A.lab (VA.positiveIndex p.val.2.1) ≤ GA.dimE A.lab Finset.univ :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega⟩
    refine ex_cone_of_zero_source _ (regrade_zero_of _ _ (fun n x => ?_)) q
      (ex_of_zero _ (regrade_zero_of _ _ (fun n x => ?_)) q)
    · exact pair_zero_of_univ _ (fun y => isEmptyElim y.val) n x
    · exact pair_zero_of_univ _ (fun y => isEmptyElim y) n x
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  rw [← hm']
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = VA.supp A I J ⟨{x0}, isCompact_singleton⟩ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (Z ∩ faces A I J)ᶜ := ⟨_, rfl⟩
  rw [← hZ]
  have hZP : Zᶜ ⊆ P := hP ▸ compl_subset_compl.2 inter_subset_left
  have h₁ : MapsTo (incl (Subtype.val ⁻¹' P : Set ↥N))
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Zᶜ : Set ↥N) : Set (Subtype.val ⁻¹' P : Set ↥N))
      (Subtype.val ⁻¹' Zᶜ : Set ↥N) := fun _ h => h
  have h₂ : MapsTo (ContinuousMap.id ↥N) (Subtype.val ⁻¹' Zᶜ) (Subtype.val ⁻¹' P) :=
    fun _ h => hZP h
  have h₃ : MapsTo (incl P) (Subtype.val ⁻¹' Zᶜ : Set P) Zᶜ := fun _ h => h
  have h₄ : MapsTo (ContinuousMap.id ↥(VA.deform A I J)) Zᶜ P := fun _ h => hZP h
  have h₅ : MapsTo (resMap N P)
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Zᶜ : Set ↥N) : Set (Subtype.val ⁻¹' P : Set ↥N))
      (Subtype.val ⁻¹' Zᶜ : Set P) := fun _ h => h
  have hB := faces_ex (R := R) A I J hIJ x0 N hN m' hm' q (Z ∩ faces A I J) (by rw [hZ])
  have hO := open_ex (R := R) A I J hIJ x0 N hN m' hm' q hq Z P hZ hP h₅
  subst hP
  refine ex_cone_of_ses
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ (incl _) h₁))
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ (incl _) h₃))
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ (ContinuousMap.id ↥N) h₂))
    ((regradeFunctor R (m' : ℤ)).map (pairMap R _ _ (ContinuousMap.id _) h₄))
    ?_ ?_ (regrade_injective _ _ (triple_injective R _ _ h₁))
    (regrade_injective _ _ (triple_injective R _ _ h₃))
    (regrade_surjective _ _ (triple_surjective R _ _ h₂))
    (regrade_surjective _ _ (triple_surjective R _ _ h₄))
    (regrade_exact _ _ _ (triple_exact R (Subtype.val ⁻¹' Zᶜ : Set ↥N)
      (Subtype.val ⁻¹' (Z ∩ faces A I J)ᶜ : Set ↥N) (fun _ h => hZP h) h₁ h₂))
    (regrade_exact _ _ _ (triple_exact R Zᶜ (Z ∩ faces A I J)ᶜ hZP h₃ h₄))
    (regrade_comp_zero _ _ _ (triple_zero R _ _ h₁ h₂)) q hO hB
  · unfold pairArrow
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ((pairMap_comp R _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (pairMap_comp R _ _ _ _ _ _ _).symm))
    rfl
  · unfold pairArrow
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ((pairMap_comp R _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (pairMap_comp R _ _ _ _ _ _ _).symm))
    rfl

end Push

end ImplicitAtlas.Full.VA.PartialPurity
