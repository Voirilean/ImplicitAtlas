import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

/-!
# The stalk criterion for quasi-isomorphisms of homotopy K-sheaves over a commutative ring

A map of homotopy K-sheaves `u : F ⟶ G` whose two ends have a uniform cohomological lower
bound, and which is bijective on the cohomology of every one-point stalk, is bijective on the
cohomology of every compact set.  The mapping cone of `u`, shifted to any degree, is pure, so
its cohomology below degree zero vanishes on every compact set.
-/

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

open ImplicitAtlas.Full.HA.PureGluingProof
  (Ex Ex_of_succ ex_of_subsingleton subsingleton_of_ex ex_get bijective_homologyMap_of
    cone_inj cone_surj cone_d_apply homologyπ_surjective homologyπ_eq_zero_iff exists_cycle
    map_homologyπ iCycles_map d_iCycles_apply)

/-! ## Exactness in one degree -/

section Exact

variable {R : Type} [CommRing R] {C D : CochainComplex (ModuleCat.{0} R) ℤ}

theorem sign_mul_sign (n : ℤ) : shiftSign R n * shiftSign R n = 1 := by
  unfold shiftSign
  split_ifs <;> simp

theorem sign_smul_sign {M : Type} [AddCommGroup M] [Module R M] (n : ℤ) (x : M) :
    shiftSign R n • (shiftSign R n • x) = x := by
  rw [smul_smul, sign_mul_sign, one_smul]

theorem eq_zero_of_sign_smul {M : Type} [AddCommGroup M] [Module R M] (n : ℤ) (x : M)
    (h : shiftSign R n • x = 0) : x = 0 := by
  rw [← sign_smul_sign (R := R) n x, h, smul_zero]

theorem d_target_zero (i j j' : ℤ) (h : j = j') (x : C.X i) (hx : C.d i j x = 0) :
    C.d i j' x = 0 := by
  subst h
  exact hx

theorem exists_pred_of (a m : ℤ) (ha : a + 1 = m) (z : C.X m) (y : C.X a)
    (hy : C.d a m y = z) : ∃ y' : C.X (m - 1), C.d (m - 1) m y' = z := by
  obtain rfl : a = m - 1 := by omega
  exact ⟨y, hy⟩

theorem shift_d_eq (n k : ℤ) (x : C.X (k + n)) :
    (shiftComplex C n).d k (k + 1) x = shiftSign R n • C.d (k + n) (k + 1 + n) x := by
  rw [shiftComplex_d]
  rfl

theorem ex_shift (n k : ℤ) (h : Ex C (k + 1 + n)) : Ex (shiftComplex C n) (k + 1) := by
  refine Ex_of_succ _ k fun z hz => ?_
  have hz1 := (shift_d_eq n (k + 1) z).symm.trans hz
  have hz' : C.d (k + 1 + n) (k + 1 + 1 + n) z = 0 := eq_zero_of_sign_smul (R := R) n _ hz1
  obtain ⟨y, hy⟩ := ex_get h (k + n) (k + 1 + 1 + n) (by ring) (by ring) z hz'
  refine ⟨(shiftSign R n • y : C.X (k + n)), (shift_d_eq n k _).trans ?_⟩
  rw [map_smul, sign_smul_sign]
  exact hy

theorem ex_unshift (n k m : ℤ) (hm : k + 1 + n = m) (h : Ex (shiftComplex C n) (k + 1)) :
    Ex C m := by
  subst hm
  intro z hz
  have h1 : C.d (k + 1 + n) (k + 1 + 1 + n) z = 0 :=
    d_target_zero _ _ _ (by ring) z hz
  have h2 : (shiftComplex C n).d (k + 1) (k + 1 + 1) z = 0 := by
    refine (shift_d_eq n (k + 1) z).trans ?_
    rw [h1, smul_zero]
  obtain ⟨y, hy⟩ := ex_get h k (k + 1 + 1) rfl rfl z h2
  have hy' := (shift_d_eq n k y).symm.trans hy
  refine exists_pred_of (k + n) _ (by ring) z (shiftSign R n • (show C.X (k + n) from y)) ?_
  rw [map_smul]
  exact hy'

theorem π_zero_of (i a : ℤ) (h : a + 1 = i) (c : C.cycles i) (y : C.X a)
    (hy : C.d a i y = C.iCycles i c) : C.homologyπ i c = 0 := by
  obtain rfl : a = i - 1 := by omega
  exact (homologyπ_eq_zero_iff i c).2 ⟨y, hy⟩

theorem d_of_π_zero (i a : ℤ) (h : a + 1 = i) (c : C.cycles i) (h0 : C.homologyπ i c = 0) :
    ∃ y : C.X a, C.d a i y = C.iCycles i c := by
  obtain rfl : a = i - 1 := by omega
  exact (homologyπ_eq_zero_iff i c).1 h0

/-- Injectivity on cohomology, on cochain level. -/
theorem cochain_inj (f : C ⟶ D) (i a : ℤ) (ha : a + 1 = i)
    (hf : Function.Injective (HomologicalComplex.homologyMap f i)) (z : C.X i)
    (hz : C.d i (i + 1) z = 0) (b : D.X a) (hb : D.d a i b = f.f i z) :
    ∃ z0 : C.X a, C.d a i z0 = z := by
  obtain ⟨c, hc⟩ := exists_cycle i z hz
  have h0 : HomologicalComplex.homologyMap f i (C.homologyπ i c) = 0 := by
    rw [map_homologyπ]
    refine π_zero_of i a ha _ b ?_
    rw [iCycles_map, hc]
    exact hb
  have h1 : C.homologyπ i c = 0 := hf (h0.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := d_of_π_zero i a ha c h1
  exact ⟨y, hy.trans hc⟩

/-- Surjectivity on cohomology, on cochain level. -/
theorem cochain_surj (f : C ⟶ D) (i a : ℤ) (ha : a + 1 = i)
    (hf : Function.Surjective (HomologicalComplex.homologyMap f i)) (z : D.X i)
    (hz : D.d i (i + 1) z = 0) :
    ∃ w : C.X i, C.d i (i + 1) w = 0 ∧ ∃ t : D.X a, z = f.f i w + D.d a i t := by
  obtain ⟨c, hc⟩ := exists_cycle i z hz
  obtain ⟨v, hv⟩ := hf (D.homologyπ i c)
  obtain ⟨c', rfl⟩ := homologyπ_surjective i v
  rw [map_homologyπ] at hv
  have h0 : D.homologyπ i (c - HomologicalComplex.cyclesMap f i c') = 0 := by
    rw [map_sub, hv, sub_self]
  obtain ⟨t, ht⟩ := d_of_π_zero i a ha _ h0
  refine ⟨C.iCycles i c', d_iCycles_apply _ _ _, t, ?_⟩
  rw [map_sub, hc, iCycles_map] at ht
  rw [ht]
  abel

end Exact

/-! ## Mapping cones -/

section Cone

variable {R : Type} [CommRing R] {V T : CochainComplex (ModuleCat.{0} R) ℤ} (u : V ⟶ T)

theorem cone_ex_of (q : ℤ)
    (hinj : ∀ a : V.X (q + 1 + 1), V.d (q + 1 + 1) (q + 1 + 1 + 1) a = 0 →
      ∀ b : T.X (q + 1), u.f (q + 1 + 1) a + T.d (q + 1) (q + 1 + 1) b = 0 →
      ∃ a₀ : V.X (q + 1), V.d (q + 1) (q + 1 + 1) a₀ = a)
    (hsurj : ∀ z : T.X (q + 1), T.d (q + 1) (q + 1 + 1) z = 0 →
      ∃ w : V.X (q + 1), V.d (q + 1) (q + 1 + 1) w = 0 ∧
        ∃ t : T.X q, z = u.f (q + 1) w + T.d q (q + 1) t) : Ex (HA.cone u) (q + 1) := by
  refine Ex_of_succ _ q fun z hz => ?_
  obtain ⟨a, b⟩ := (z : V.X (q + 1 + 1) × T.X (q + 1))
  have hz' := (cone_d_apply u (q + 1) a b).symm.trans hz
  have h1 : -(V.d (q + 1 + 1) (q + 1 + 1 + 1) a) = 0 := congrArg Prod.fst hz'
  have h2 : u.f (q + 1 + 1) a + T.d (q + 1) (q + 1 + 1) b = 0 := congrArg Prod.snd hz'
  obtain ⟨a₀, ha₀⟩ := hinj a (neg_eq_zero.1 h1) b h2
  have hcomm : ∀ x : V.X (q + 1),
      T.d (q + 1) (q + 1 + 1) (u.f (q + 1) x) = u.f (q + 1 + 1) (V.d (q + 1) (q + 1 + 1) x) := by
    intro x
    rw [← ModuleCat.comp_apply, u.comm, ModuleCat.comp_apply]
  have hcyc : T.d (q + 1) (q + 1 + 1) (b + u.f (q + 1) a₀) = 0 := by
    rw [map_add, hcomm, ha₀]
    exact (add_comm _ _).trans h2
  obtain ⟨w, hw, t, ht⟩ := hsurj _ hcyc
  refine ⟨((-a₀ + w, t) : V.X (q + 1) × T.X q), (cone_d_apply u q (-a₀ + w) t).trans ?_⟩
  refine Prod.ext ?_ ?_
  · show -(V.d (q + 1) (q + 1 + 1) (-a₀ + w)) = a
    rw [map_add, map_neg, hw, add_zero, neg_neg, ha₀]
  · show u.f (q + 1) (-a₀ + w) + T.d q (q + 1) t = b
    rw [map_add, map_neg, add_assoc, ← ht]
    abel

/-- The cone of a quasi-isomorphism is acyclic. -/
theorem cone_ex_qis (h : ∀ i : ℤ, Function.Bijective (HomologicalComplex.homologyMap u i))
    (i : ℤ) : Ex (HA.cone u) i := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
  refine cone_ex_of u q (fun a ha b hb => ?_) (fun z hz => ?_)
  · refine cochain_inj u (q + 1 + 1) (q + 1) rfl (h _).1 a ha (-b) ?_
    rw [map_neg, neg_eq_iff_add_eq_zero]
    exact (add_comm _ _).trans hb
  · exact cochain_surj u (q + 1) q rfl (h _).2 z hz

/-- The cone of a map between complexes vanishing in low degrees vanishes in low degrees. -/
theorem cone_ex_low (q : ℤ) (hV : Ex V (q + 1 + 1)) (hT : Ex T (q + 1)) :
    Ex (HA.cone u) (q + 1) := by
  refine cone_ex_of u q (fun a ha _ _ => ?_) (fun z hz => ?_)
  · exact ex_get hV (q + 1) _ rfl rfl a ha
  · obtain ⟨t, ht⟩ := ex_get hT q _ rfl rfl z hz
    exact ⟨0, map_zero _, t, by rw [map_zero, zero_add, ht]⟩

end Cone

/-! ## The stalk criterion -/

/-- A map of homotopy K-sheaves of `R`-modules with a uniform lower bound at both ends, which is
a quasi-isomorphism on every one-point stalk, is a quasi-isomorphism on every compact set. -/
theorem quasiIso_of_stalks_ring {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {R : Type} [CommRing R] {F G : KComplex R X} (u : KArrow F G)
    (hF : homK F) (hG : homK G)
    (lF : ImplicitAtlas.Full.HA.CompactCech.lowerVanishing F)
    (lG : ImplicitAtlas.Full.HA.CompactCech.lowerVanishing G)
    (hstalk : ∀ (x : X) (i : ℤ), Function.Bijective
      (HomologicalComplex.homologyMap (u.app ⟨{x}, isCompact_singleton⟩) i))
    (K : KSet X) (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (u.app K) i) := by
  obtain ⟨NF, hNF⟩ := lF
  obtain ⟨NG, hNG⟩ := lG
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℤ, N < NF ∧ N < NG := ⟨min NF NG - 1, by omega, by omega⟩
  have hlow : ∀ (L : KSet X) (j : ℤ), j ≤ N → Ex (F.obj L) j ∧ Ex (G.obj L) j := by
    intro L j hj
    have h1 := hNF L j (by omega)
    have h2 := hNG L j (by omega)
    exact ⟨ex_of_subsingleton (h := h1) _, ex_of_subsingleton (h := h2) _⟩
  have hC : homK (kCone u) :=
    (ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)).2.1 u hF hG
  have acyc : ∀ (j : ℤ) (L : KSet X), Ex ((kCone u).obj L) j := by
    intro j L
    have hC' : homK (objectwiseShift (kCone u) (j + 1)) :=
      ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R X _ (j + 1) hC
    have hpure : pureK (objectwiseShift (kCone u) (j + 1)) := by
      refine ⟨hC', fun x k _ => ?_, fun x => ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k' : ℤ, k = k' + 1 := ⟨k - 1, by ring⟩
        exact subsingleton_of_ex _ (ex_shift (j + 1) k' (cone_ex_qis _ (hstalk x) _))
      · refine ⟨Set.univ, N - (j + 1) - 1, isOpen_univ, Set.mem_univ _, fun L _ k hk => ?_⟩
        obtain ⟨k', rfl⟩ : ∃ k' : ℤ, k = k' + 1 := ⟨k - 1, by ring⟩
        obtain ⟨q, hq⟩ : ∃ q : ℤ, k' + 1 + (j + 1) = q + 1 := ⟨k' + (j + 1), by ring⟩
        have h1 : Ex (HA.cone (u.app L)) (q + 1) :=
          cone_ex_low _ q (hlow L _ (by omega)).1 (hlow L _ (by omega)).2
        rw [← hq] at h1
        exact subsingleton_of_ex _ (ex_shift (j + 1) k' h1)
    have := strongLower_of_pureK _ hpure L (-2 + 1) (by norm_num)
    exact ex_unshift (j + 1) (-2) j (by ring) (ex_of_subsingleton (h := this) _)
  refine bijective_homologyMap_of (u.app K) i (fun a ha hb => ?_) (fun z hz => ?_)
  · exact cone_inj (u.app K) (i - 2) (i - 1) i (i + 1) (by ring) (by ring) rfl
      (acyc _ K) a ha hb
  · exact cone_surj (u.app K) (i - 1) i (i + 1) (by ring) rfl (acyc _ K) z hz

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

end
