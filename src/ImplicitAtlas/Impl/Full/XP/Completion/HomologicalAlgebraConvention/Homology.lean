import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Algebra
import ImplicitAtlas.Specs.Full.HA.PureGluingDescent
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.RelativeDuality


/-!
# Elements of cohomology and mapping cones over a commutative ring
-/

open CategoryTheory
noncomputable section

namespace ImplicitAtlas.Full.HA.PureGluingProof

variable {R : Type} [CommRing R]

section Homology
variable {C D : CochainComplex (ModuleCat.{0} R) ℤ}

theorem exists_cycle (i : ℤ) (z : C.X i) (hz : C.d i (i + 1) z = 0) :
    ∃ c : C.cycles i, C.iCycles i c = z := by
  have hz' : (C.sc i).g z = 0 := by
    have e : (ComplexShape.up ℤ).next i = i + 1 := by simp
    show C.d i ((ComplexShape.up ℤ).next i) z = 0
    rw [e]
    exact hz
  refine ⟨(C.sc i).moduleCatCyclesIso.inv ⟨z, hz'⟩, ?_⟩
  exact congrArg (fun f => f ⟨z, hz'⟩) (C.sc i).moduleCatCyclesIso_inv_iCycles

theorem d_iCycles_apply (i j : ℤ) (c : C.cycles i) : C.d i j (C.iCycles i c) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  rfl

theorem homologyπ_eq_zero_iff (i : ℤ) (c : C.cycles i) :
    C.homologyπ i c = 0 ↔ ∃ y : C.X (i - 1), C.d (i - 1) i y = C.iCycles i c := by
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 := by simp
  have hex : (ShortComplex.mk (C.toCycles (i - 1) i) (C.homologyπ i)
      (C.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (i - 1) i hprev)
  have key : ∀ y : C.X (i - 1), C.iCycles i (C.toCycles (i - 1) i y) = C.d (i - 1) i y := by
    intro y
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c h
    exact ⟨y, (key y).symm.trans (congrArg _ hy)⟩
  · rintro ⟨y, hy⟩
    have hc : C.toCycles (i - 1) i y = c :=
      (ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance ((key y).trans hy)
    rw [← hc, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    rfl

theorem homologyπ_surjective (i : ℤ) : Function.Surjective (C.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem map_homologyπ (f : C ⟶ D) (i : ℤ) (c : C.cycles i) :
    HomologicalComplex.homologyMap f i (C.homologyπ i c) =
      D.homologyπ i (HomologicalComplex.cyclesMap f i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality]
  rfl

theorem iCycles_map (f : C ⟶ D) (i : ℤ) (c : C.cycles i) :
    D.iCycles i (HomologicalComplex.cyclesMap f i c) = f.f i (C.iCycles i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
  rfl

theorem subsingleton_of_ex (i : ℤ) (h : Ex C i) : Subsingleton ↥(C.homology i) := by
  have zero : ∀ a : C.homology i, a = 0 := by
    intro a
    obtain ⟨c, rfl⟩ := homologyπ_surjective i a
    exact (homologyπ_eq_zero_iff i c).2 (h _ (d_iCycles_apply _ _ _))
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem ex_of_subsingleton (i : ℤ) [h : Subsingleton ↥(C.homology i)] : Ex C i := by
  intro z hz
  obtain ⟨c, hc⟩ := exists_cycle i z hz
  obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff i c).1 (Subsingleton.elim _ _)
  exact ⟨y, hy.trans hc⟩

theorem ex_get {b : ℤ} (h : Ex C b) (a c : ℤ) (ha : a + 1 = b) (hc : b + 1 = c) (z : C.X b)
    (hz : C.d b c z = 0) : ∃ y : C.X a, C.d a b y = z := by
  obtain rfl : a = b - 1 := by omega
  subst hc
  exact h z hz

theorem bijective_homologyMap_of (f : C ⟶ D) (n : ℤ)
    (hinj : ∀ a : C.X n, C.d n (n + 1) a = 0 →
      (∃ b : D.X (n - 1), D.d (n - 1) n b = f.f n a) → ∃ a' : C.X (n - 1), C.d (n - 1) n a' = a)
    (hsurj : ∀ z : D.X n, D.d n (n + 1) z = 0 → ∃ w : C.X n, C.d n (n + 1) w = 0 ∧
      ∃ y : D.X (n - 1), z = f.f n w + D.d (n - 1) n y) :
    Function.Bijective (HomologicalComplex.homologyMap f n) := by
  constructor
  · intro a b hab
    obtain ⟨c, rfl⟩ := homologyπ_surjective n a
    obtain ⟨c', rfl⟩ := homologyπ_surjective n b
    have h0 : HomologicalComplex.homologyMap f n (C.homologyπ n (c - c')) = 0 := by
      rw [map_sub, map_sub, hab, sub_self]
    rw [map_homologyπ, homologyπ_eq_zero_iff, iCycles_map] at h0
    have : C.homologyπ n (c - c') = 0 :=
      (homologyπ_eq_zero_iff n _).2 (hinj _ (d_iCycles_apply _ _ _) h0)
    rwa [map_sub, sub_eq_zero] at this
  · intro b
    obtain ⟨c, rfl⟩ := homologyπ_surjective n b
    obtain ⟨w, hw, y, hy⟩ := hsurj _ (d_iCycles_apply n (n + 1) c)
    obtain ⟨c', hc'⟩ := exists_cycle n w hw
    refine ⟨C.homologyπ n c', ?_⟩
    rw [map_homologyπ, eq_comm, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
    refine ⟨y, ?_⟩
    rw [map_sub, iCycles_map, hc', hy, add_sub_cancel_left]

theorem surj_of_bijective (f : C ⟶ D) (n : ℤ)
    (h : Function.Bijective (HomologicalComplex.homologyMap f n)) (w : D.X n)
    (hw : D.d n (n + 1) w = 0) :
    ∃ u : C.X n, C.d n (n + 1) u = 0 ∧ ∃ v : D.X (n - 1), f.f n u = w + D.d (n - 1) n v := by
  obtain ⟨c, hc⟩ := exists_cycle n w hw
  obtain ⟨a, ha⟩ := h.2 (D.homologyπ n c)
  obtain ⟨c', rfl⟩ := homologyπ_surjective n a
  rw [map_homologyπ, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff] at ha
  obtain ⟨v, hv⟩ := ha
  rw [map_sub, iCycles_map, hc] at hv
  refine ⟨C.iCycles n c', d_iCycles_apply _ _ _, v, ?_⟩
  rw [hv, add_sub_cancel]

theorem inj_of_bijective (f : C ⟶ D) (n : ℤ)
    (h : Function.Bijective (HomologicalComplex.homologyMap f n)) (u : C.X n)
    (hu : C.d n (n + 1) u = 0) (hv : ∃ v : D.X (n - 1), D.d (n - 1) n v = f.f n u) :
    ∃ v : C.X (n - 1), C.d (n - 1) n v = u := by
  obtain ⟨c, hc⟩ := exists_cycle n u hu
  have h0 : HomologicalComplex.homologyMap f n (C.homologyπ n c) = 0 := by
    rw [map_homologyπ, homologyπ_eq_zero_iff, iCycles_map, hc]
    exact hv
  have h1 : C.homologyπ n c = 0 := h.1 (h0.trans (map_zero _).symm)
  obtain ⟨v, hv'⟩ := (homologyπ_eq_zero_iff n c).1 h1
  exact ⟨v, hv'.trans hc⟩

end Homology

/-! ## Mapping cones -/

section Cone
variable {V T : CochainComplex (ModuleCat.{0} R) ℤ} (u : V ⟶ T)

theorem cone_d_apply (m : ℤ) (a : V.X (m + 1)) (b : T.X m) :
    (HA.cone u).d m (m + 1) (a, b) =
      ((-(V.d (m + 1) (m + 1 + 1) a), u.f (m + 1) a + T.d m (m + 1) b) :
        V.X (m + 1 + 1) × T.X (m + 1)) := by
  rw [HA.cone_d]
  refine (HA.coneD_apply u m a b).trans ?_
  rw [HA.shiftSign_one, neg_one_smul]

theorem cone_ex (q : ℤ)
    (hV : ∀ a : V.X (q + 1 + 1), V.d (q + 1 + 1) (q + 1 + 1 + 1) a = 0 →
      (∃ b : T.X (q + 1), u.f (q + 1 + 1) a + T.d (q + 1) (q + 1 + 1) b = 0) →
      ∃ a₀ : V.X (q + 1), V.d (q + 1) (q + 1 + 1) a₀ = a)
    (hT : Ex T (q + 1)) : Ex (HA.cone u) (q + 1) := by
  refine Ex_of_succ _ q fun z hz => ?_
  obtain ⟨a, b⟩ := (z : V.X (q + 1 + 1) × T.X (q + 1))
  have hz' := (cone_d_apply u (q + 1) a b).symm.trans hz
  have h1 : -(V.d (q + 1 + 1) (q + 1 + 1 + 1) a) = 0 := congrArg Prod.fst hz'
  have h2 : u.f (q + 1 + 1) a + T.d (q + 1) (q + 1 + 1) b = 0 := congrArg Prod.snd hz'
  obtain ⟨a₀, ha₀⟩ := hV a (neg_eq_zero.1 h1) ⟨b, h2⟩
  have hcomm : ∀ x : V.X (q + 1),
      T.d (q + 1) (q + 1 + 1) (u.f (q + 1) x) = u.f (q + 1 + 1) (V.d (q + 1) (q + 1 + 1) x) := by
    intro x
    rw [← ModuleCat.comp_apply, u.comm, ModuleCat.comp_apply]
  have hcyc : T.d (q + 1) (q + 1 + 1) (b + u.f (q + 1) a₀) = 0 := by
    rw [map_add, hcomm, ha₀]
    exact (add_comm _ _).trans h2
  obtain ⟨b', hb'⟩ := ex_get hT q _ rfl rfl _ hcyc
  refine ⟨((-a₀, b') : V.X (q + 1) × T.X q), (cone_d_apply u q (-a₀) b').trans ?_⟩
  refine Prod.ext ?_ ?_
  · show -(V.d (q + 1) (q + 1 + 1) (-a₀)) = a
    rw [map_neg, neg_neg, ha₀]
  · show u.f (q + 1) (-a₀) + T.d q (q + 1) b' = b
    rw [map_neg, hb']
    abel

/-- Injectivity of `H⁰(u)` from the vanishing of `H⁻¹` of the cone.  The degrees are
variables; the lemma is used with `(r, m, n, p) = (-2, -1, 0, 1)`. -/
theorem cone_inj (r m n p : ℤ) (h1 : r + 1 = m) (h2 : m + 1 = n) (h3 : n + 1 = p)
    (h : Ex (HA.cone u) m) (a : V.X n) (ha : V.d n p a = 0)
    (hb : ∃ b : T.X m, T.d m n b = u.f n a) : ∃ a' : V.X m, V.d m n a' = a := by
  subst h3 h2 h1
  obtain ⟨b, hb⟩ := hb
  have hz : (HA.cone u).d (r + 1) (r + 1 + 1) ((a, -b) : V.X (r + 1 + 1) × T.X (r + 1)) = 0 := by
    refine (cone_d_apply u (r + 1) a (-b)).trans (Prod.ext ?_ ?_)
    · show -(V.d (r + 1 + 1) (r + 1 + 1 + 1) a) = 0
      rw [ha, neg_zero]
    · show u.f (r + 1 + 1) a + T.d (r + 1) (r + 1 + 1) (-b) = 0
      rw [map_neg, hb, add_neg_cancel]
  obtain ⟨y, hy⟩ := ex_get h r (r + 1 + 1) rfl rfl _ hz
  obtain ⟨a', b'⟩ := (y : V.X (r + 1) × T.X r)
  have hy' := (cone_d_apply u r a' b').symm.trans hy
  have h4 : -(V.d (r + 1) (r + 1 + 1) a') = a := congrArg Prod.fst hy'
  exact ⟨-a', by rw [map_neg]; exact h4⟩

/-- Surjectivity of `H⁰(u)` from the vanishing of `H⁰` of the cone. -/
theorem cone_surj (m n p : ℤ) (h1 : m + 1 = n) (h2 : n + 1 = p) (h : Ex (HA.cone u) n)
    (z : T.X n) (hz : T.d n p z = 0) :
    ∃ w : V.X n, V.d n p w = 0 ∧ ∃ y : T.X m, z = u.f n w + T.d m n y := by
  subst h2 h1
  have hz' : (HA.cone u).d (m + 1) (m + 1 + 1) ((0, z) : V.X (m + 1 + 1) × T.X (m + 1)) = 0 := by
    refine (cone_d_apply u (m + 1) 0 z).trans (Prod.ext ?_ ?_)
    · show -(V.d (m + 1 + 1) (m + 1 + 1 + 1) 0) = 0
      rw [map_zero, neg_zero]
    · show u.f (m + 1 + 1) 0 + T.d (m + 1) (m + 1 + 1) z = 0
      rw [map_zero, zero_add, hz]
  obtain ⟨y, hy⟩ := ex_get h m (m + 1 + 1) rfl rfl _ hz'
  obtain ⟨a', b'⟩ := (y : V.X (m + 1) × T.X m)
  have hy' := (cone_d_apply u m a' b').symm.trans hy
  have h3 : -(V.d (m + 1) (m + 1 + 1) a') = 0 := congrArg Prod.fst hy'
  have h4 : u.f (m + 1) a' + T.d m (m + 1) b' = z := congrArg Prod.snd hy'
  exact ⟨a', neg_eq_zero.1 h3, b', h4.symm⟩

/-- `H⁰` of the cone vanishes when `u` is onto on `H⁰` and `H¹` of the source vanishes. -/
theorem cone_ex_zero (m n p : ℤ) (h1 : m + 1 = n) (h2 : n + 1 = p) (hV : Ex V p)
    (hsurj : ∀ z : T.X n, T.d n p z = 0 → ∃ w : V.X n, V.d n p w = 0 ∧
      ∃ y : T.X m, z = u.f n w + T.d m n y) : Ex (HA.cone u) n := by
  subst h2 h1
  refine Ex_of_succ _ m fun z hz => ?_
  obtain ⟨a, b⟩ := (z : V.X (m + 1 + 1) × T.X (m + 1))
  have hz' := (cone_d_apply u (m + 1) a b).symm.trans hz
  have h3 : -(V.d (m + 1 + 1) (m + 1 + 1 + 1) a) = 0 := congrArg Prod.fst hz'
  have h4 : u.f (m + 1 + 1) a + T.d (m + 1) (m + 1 + 1) b = 0 := congrArg Prod.snd hz'
  obtain ⟨a₀, ha₀⟩ := ex_get hV (m + 1) (m + 1 + 1 + 1) rfl rfl a (neg_eq_zero.1 h3)
  have hcomm : T.d (m + 1) (m + 1 + 1) (u.f (m + 1) a₀) =
      u.f (m + 1 + 1) (V.d (m + 1) (m + 1 + 1) a₀) := by
    rw [← ModuleCat.comp_apply, u.comm, ModuleCat.comp_apply]
  have hcyc : T.d (m + 1) (m + 1 + 1) (b + u.f (m + 1) a₀) = 0 := by
    rw [map_add, hcomm, ha₀]
    exact (add_comm _ _).trans h4
  obtain ⟨w, hw, y, hy⟩ := hsurj _ hcyc
  refine ⟨((w - a₀, y) : V.X (m + 1) × T.X m),
    (cone_d_apply u m (w - a₀) y).trans (Prod.ext ?_ ?_)⟩
  · show -(V.d (m + 1) (m + 1 + 1) (w - a₀)) = a
    rw [map_sub, hw, zero_sub, neg_neg, ha₀]
  · show u.f (m + 1) (w - a₀) + T.d m (m + 1) y = b
    rw [map_sub, sub_add_eq_add_sub, ← hy, add_sub_cancel_right]

end Cone

end ImplicitAtlas.Full.HA.PureGluingProof
