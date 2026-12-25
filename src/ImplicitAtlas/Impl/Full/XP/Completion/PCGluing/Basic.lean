import ImplicitAtlas.Specs.Full.XP.Completion.PureComparisonParts
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.FlagFiltration
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.PCGluing.Algebra

/-!
# Pardon, Lemmas A.8.1 and A.8.2

arXiv:1309.2370, pp. 129–130.  The homotopy colimit of a homotopy diagram of pure homotopy
K-sheaves over the finite subsets of `ι`, whose degree zero stalks are supported on a gluing
cover, is a pure homotopy K-sheaf; the vertex inclusions are isomorphisms on `H⁰` over
compact subsets of the corresponding open sets.
-/

open CategoryTheory
open ImplicitAtlas.Full
open scoped Classical DirectSum
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCGluing

/-! ## Elements of cohomology -/

section Homology
variable {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ}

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

/-! ## K-presheaves as complexes of K-presheaves with rational coefficients -/

variable {X : Type} [TopologicalSpace X]

def toHA (F : KPresheaf X) : HA.KComplex ℚ X where
  obj := F.obj
  res := F.res
  res_id := F.res_id
  res_comp := F.res_comp

theorem compactContinuity_of (F : KPresheaf X) (h : F.continuousOnCompacts) :
    HA.compactContinuity (toHA F) := by
  intro K i
  constructor
  · intro a
    obtain ⟨c, rfl⟩ := homologyπ_surjective i (C := F.obj K) a
    obtain ⟨L, hint, hKL, a', y, ha', hy⟩ :=
      (h K i).1 ((F.obj K).iCycles i c) (d_iCycles_apply _ _ _)
    obtain ⟨c', hc'⟩ := exists_cycle i a' ha'
    refine ⟨L, hint, hKL, (F.obj L).homologyπ i c', ?_⟩
    show HomologicalComplex.homologyMap (F.res L K hKL) i ((F.obj L).homologyπ i c') =
      (F.obj K).homologyπ i c
    rw [map_homologyπ, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
    refine ⟨y, ?_⟩
    rw [map_sub, iCycles_map, hc']
    exact hy.symm
  · intro L hint hKL b hb
    obtain ⟨c, rfl⟩ := homologyπ_surjective i (C := F.obj L) b
    have hb' : HomologicalComplex.homologyMap (F.res L K hKL) i ((F.obj L).homologyπ i c) = 0 := hb
    rw [map_homologyπ, homologyπ_eq_zero_iff] at hb'
    obtain ⟨y, hy⟩ := hb'
    rw [iCycles_map] at hy
    obtain ⟨M, hintM, g, b', hb''⟩ :=
      (h K i).2 L hint hKL ((F.obj L).iCycles i c) (d_iCycles_apply _ _ _) ⟨y, hy⟩
    refine ⟨M, hintM, g, ?_⟩
    show HomologicalComplex.homologyMap (F.res L M g) i ((F.obj L).homologyπ i c) = 0
    rw [map_homologyπ, homologyπ_eq_zero_iff]
    exact ⟨b', by rw [iCycles_map]; exact hb''⟩

theorem continuousOnCompacts_of (F : KPresheaf X) (h : HA.compactContinuity (toHA F)) :
    F.continuousOnCompacts := by
  intro K i
  constructor
  · intro z hz
    obtain ⟨c, hc⟩ := exists_cycle i z hz
    obtain ⟨L, hint, hKL, b, hb⟩ := (h K i).1 ((F.obj K).homologyπ i c)
    obtain ⟨c', rfl⟩ := homologyπ_surjective i (C := F.obj L) b
    have hb' : HomologicalComplex.homologyMap (F.res L K hKL) i ((F.obj L).homologyπ i c') =
        (F.obj K).homologyπ i c := hb
    rw [map_homologyπ, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff] at hb'
    obtain ⟨y, hy⟩ := hb'
    rw [map_sub, iCycles_map, hc] at hy
    exact ⟨L, hint, hKL, (F.obj L).iCycles i c', y, d_iCycles_apply _ _ _, hy.symm⟩
  · intro L hint hKL a ha ⟨y, hy⟩
    obtain ⟨c, hc⟩ := exists_cycle i a ha
    have h0 : HomologicalComplex.homologyMap (F.res L K hKL) i ((F.obj L).homologyπ i c) = 0 := by
      rw [map_homologyπ, homologyπ_eq_zero_iff, iCycles_map, hc]
      exact ⟨y, hy⟩
    obtain ⟨M, hintM, g, hM⟩ := (h K i).2 L hint hKL ((F.obj L).homologyπ i c) h0
    have hM' : HomologicalComplex.homologyMap (F.res L M g) i ((F.obj L).homologyπ i c) = 0 := hM
    rw [map_homologyπ, homologyπ_eq_zero_iff, iCycles_map, hc] at hM'
    obtain ⟨b, hb⟩ := hM'
    exact ⟨M, hintM, g, b, hb⟩

theorem homK_of [T2Space X] [LocallyCompactSpace X] (F : KPresheaf X) (h : F.isHomotopyKSheaf) :
    HA.homK (toHA F) :=
  ⟨fun i => h.1 i, h.2.1, compactContinuity_of F h.2.2⟩

theorem isHomotopyKSheaf_of [T2Space X] [LocallyCompactSpace X] (F : KPresheaf X)
    (h : HA.homK (toHA F)) : F.isHomotopyKSheaf :=
  ⟨fun i => h.1 i, h.2.1, continuousOnCompacts_of F h.2.2⟩

theorem pure_toHA [T2Space X] [LocallyCompactSpace X] (F : KPresheaf X) (h : F.isPure) :
    HA.pureK (toHA F) := by
  refine ⟨homK_of F h.1, fun x i hi => subsingleton_of_ex i (h.2.1 x i hi), fun x => ?_⟩
  obtain ⟨U, N, hU, hx, hv⟩ := h.2.2 x
  exact ⟨U, N, hU, hx, fun K hK i hi => subsingleton_of_ex i (hv K hK i hi)⟩

/-- A pure complex has no cohomology in negative degrees. -/
theorem ex_neg [T2Space X] [LocallyCompactSpace X] (F : KPresheaf X) (h : F.isPure) (K : KSet X)
    (i : ℤ) (hi : i < 0) : Ex (F.obj K) i := by
  have := (ImplicitAtlas.Full.XP.purity_proved.1 (toHA F) (pure_toHA F h)).1 K i hi
  exact ex_of_subsingleton (h := this) i

/-! ## Mapping cones -/

section Cone
variable {V T : CochainComplex (ModuleCat.{0} ℚ) ℤ} (u : V ⟶ T)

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

/-! ## A sheaf in degree zero with vanishing stalks has no sections -/

theorem resH_resH (C : HA.KComplex ℚ X) (i : ℤ) (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1)
    (a : (C.obj K).homology i) :
    HA.resH C i L M g (HA.resH C i K L h a) = HA.resH C i K M (g.trans h) a := by
  unfold HA.resH
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, C.res_comp]

theorem resH_self (C : HA.KComplex ℚ X) (i : ℤ) (K : KSet X) (h : K.1 ⊆ K.1)
    (a : (C.obj K).homology i) : HA.resH C i K K h a = a := by
  unfold HA.resH
  rw [C.res_id, HomologicalComplex.homologyMap_id]
  rfl

theorem homology_zero_of_stalks [T2Space X] [LocallyCompactSpace X] (C : HA.KComplex ℚ X)
    (hC : HA.sheafH C 0) (K : KSet X)
    (hstalk : ∀ x ∈ K.1, Subsingleton ↥((C.obj ⟨{x}, isCompact_singleton⟩).homology 0)) :
    Subsingleton ↥((C.obj K).homology 0) := by
  obtain ⟨hempty, hglue, hcont⟩ := hC
  have zero : ∀ h : (C.obj K).homology 0, h = 0 := by
    intro h
    obtain ⟨L, hint, hKL, b, hb⟩ := (hcont K).1 h
    have local' : ∀ x : K.1, ∃ (M : KSet X) (g : M.1 ⊆ L.1), x.1 ∈ interior M.1 ∧
        HA.resH C 0 L M g b = 0 := by
      intro x
      have hxL : ({x.1} : Set X) ⊆ L.1 := Set.singleton_subset_iff.2 (hKL x.2)
      have hbx : HA.resH C 0 L ⟨{x.1}, isCompact_singleton⟩ hxL b = 0 := by
        have hxK : ({x.1} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 x.2
        have := resH_resH C 0 L K ⟨{x.1}, isCompact_singleton⟩ hKL hxK b
        rw [hb] at this
        rw [← this]
        exact @Subsingleton.elim _ (hstalk x.1 x.2) _ _
      obtain ⟨M, hM, g, hg⟩ := (hcont ⟨{x.1}, isCompact_singleton⟩).2 L
        (Set.singleton_subset_iff.2 (hint x.2)) hxL b hbx
      exact ⟨M, g, Set.singleton_subset_iff.1 hM, hg⟩
    choose M g hxM hM using local'
    obtain ⟨t, ht⟩ := K.2.elim_finite_subcover (fun x : K.1 => interior (M x).1)
      (fun _ => isOpen_interior) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxM _⟩)
    have hclosed : ∀ s : Finset K.1, IsClosed (⋃ x ∈ s, (M x).1) := fun s =>
      s.finite_toSet.isClosed_biUnion fun x _ => (M x).2.isClosed
    let part : Finset K.1 → KSet X := fun s => ⟨K.1 ∩ ⋃ x ∈ s, (M x).1, K.2.inter_right (hclosed s)⟩
    have step : ∀ s : Finset K.1, HA.resH C 0 K (part s) Set.inter_subset_left h = 0 := by
      intro s
      induction s using Finset.induction with
      | empty =>
        have e : part ∅ = ⟨∅, isCompact_empty⟩ := Subtype.ext (by simp [part])
        have : Subsingleton ↥((C.obj (part ∅)).homology 0) := by
          rw [e]
          exact hempty
        exact Subsingleton.elim _ _
      | insert hx ih =>
        rename_i x s
        let B : KSet X := ⟨K.1 ∩ (M x).1, K.2.inter_right (M x).2.isClosed⟩
        let I : KSet X := ⟨(part s).1 ∩ B.1, (part s).2.inter_right B.2.isClosed⟩
        have hU : (part (insert x s)).1 = (part s).1 ∪ B.1 := by
          show K.1 ∩ (⋃ y ∈ insert x s, (M y).1) =
            (K.1 ∩ ⋃ y ∈ s, (M y).1) ∪ (K.1 ∩ (M x).1)
          rw [Finset.set_biUnion_insert, Set.inter_union_distrib_left, Set.union_comm]
        have ha : (part s).1 ⊆ (part (insert x s)).1 := hU ▸ Set.subset_union_left
        have hbs : B.1 ⊆ (part (insert x s)).1 := hU ▸ Set.subset_union_right
        have huniq := hglue (part s) B (part (insert x s)) I hU rfl ha hbs
          Set.inter_subset_left Set.inter_subset_right 0 0 (by rw [map_zero, map_zero])
        refine huniq.unique ⟨?_, ?_⟩ ⟨map_zero _, map_zero _⟩
        · rw [resH_resH]
          exact ih
        · rw [resH_resH]
          have hBM : B.1 ⊆ (M x).1 := Set.inter_subset_right
          have hBK : B.1 ⊆ K.1 := Set.inter_subset_left
          have e1 := resH_resH C 0 L K B hKL hBK b
          rw [hb] at e1
          have e2 := resH_resH C 0 L (M x) B (g x) hBM b
          rw [hM x, map_zero] at e2
          exact e1.trans e2.symm
    have hK : K.1 ⊆ (part t).1 := by
      intro y hy
      refine ⟨hy, ?_⟩
      have := ht hy
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨x, hx, hyx⟩ := this
      exact ⟨x, hx, interior_subset hyx⟩
    have e : part t = K := Subtype.ext (Set.Subset.antisymm Set.inter_subset_left hK)
    have hres := congrArg (HA.resH C 0 (part t) K hK) (step t)
    rwa [resH_resH, resH_self, map_zero] at hres
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

/-! ## The diagram -/

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  (D : ImplicitAtlas.Full.XP.PureComparisonParts.KDiagram X ι)

/-- The same diagram in the form used by Lemma A.8.1. -/
def haDiagram : HA.KDiagram ℚ X (Finset ι) where
  obj a b h := toHA (D.vertex a b h)
  map h i l r :=
    { app := fun K => (D.diag K).map h i l r
      naturality := fun K L g => ((D.res K L g).naturality h i l r).symm }
  map_id K _ _ h := (D.diag K).map_id h
  map_comp K _ _ _ _ _ _ h i j l r l' r' := (D.diag K).map_comp h i j l r l' r'

theorem haTotal_eq : HA.totalKDiagram (haDiagram D) = toHA D.total := rfl

/-- Lemma A.8.1. -/
theorem total_homK [T2Space X] [LocallyCompactSpace X]
    (h : ∀ (a b : Finset ι) (hab : a ≤ b), (D.vertex a b hab).isHomotopyKSheaf) :
    HA.homK (toHA D.total) := by
  rw [← haTotal_eq]
  obtain ⟨n, P, hP⟩ :=
    ImplicitAtlas.Impl.Full.HA.HocolimSupport.bar_flag_filtration ℚ X (Finset ι) (haDiagram D)
  obtain ⟨_, _, hExt⟩ := ImplicitAtlas.Full.XP.mv_proved (R := ℚ) (X := X)
  refine hExt P fun j => ?_
  obtain ⟨p, σ, hg⟩ := hP j
  rw [hg]
  exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general ℚ X _ (p : ℤ)
    (homK_of _ (h _ _ _))

/-! ## The vertex inclusion -/

section Vertex
variable {S : Type} [PartialOrder S] [Fintype S] {F G : HomDiagram S}

def castCol (F : HomDiagram S) (p : ℕ) {a b : ℤ} (e : a = b) :
    BarColumn F p a →ₗ[ℚ] BarColumn F p b := by
  subst e
  exact LinearMap.id

theorem castCol_eq (F : HomDiagram S) (p : ℕ) {a b : ℤ} (e : a = b) (x : BarColumn F p a) :
    castCol F p e x = cast (congrArg (BarColumn F p) e) x := by
  subst e
  rfl

theorem zero_deg (q : ℤ) : q = q + ((0 : ℕ) : ℤ) := by simp

def vlin (F : HomDiagram S) (σ : BarFlag S 0) (q : ℤ) : (barTerm F σ).X q →ₗ[ℚ] BarGraded F q :=
  (barTotalIn F 0 q).comp ((castCol F 0 (zero_deg q)).comp (barIn F 0 q σ))

theorem vlin_d (F : HomDiagram S) (σ : BarFlag S 0) (q : ℤ) (x : (barTerm F σ).X q) :
    (barTotal F).d q (q + 1) (vlin F σ q x) = vlin F σ (q + 1) ((barTerm F σ).d q (q + 1) x) := by
  have key : ∀ (a : ℤ) (ea : q = a) (b : ℤ) (eb : q + 1 = b),
      ∃ x' : (barTerm F σ).X a, castCol F 0 ea (barIn F 0 q σ x) = barIn F 0 a σ x' ∧
        barIn F 0 b σ ((barTerm F σ).d a b x') =
          castCol F 0 eb (barIn F 0 (q + 1) σ ((barTerm F σ).d q (q + 1) x)) := by
    intro a ea b eb
    subst ea eb
    exact ⟨x, rfl, rfl⟩
  obtain ⟨x', h1, h2⟩ := key _ (zero_deg q) _ (zero_deg (q + 1))
  show (barTotal F).d q (q + 1) (barTotalIn F 0 q (castCol F 0 (zero_deg q) (barIn F 0 q σ x))) =
    barTotalIn F 0 (q + 1) (castCol F 0 (zero_deg (q + 1))
      (barIn F 0 (q + 1) σ ((barTerm F σ).d q (q + 1) x)))
  rw [h1, ← h2]
  exact barTotal_zero F q σ x'

/-- The inclusion of the vertex `σ` into the total complex. -/
def vincl (F : HomDiagram S) (σ : BarFlag S 0) : barTerm F σ ⟶ barTotal F where
  f q := ModuleCat.ofHom (vlin F σ q)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact vlin_d F σ i x

theorem vincl_apply (F : HomDiagram S) (σ : BarFlag S 0) (q : ℤ) (x : (barTerm F σ).X q) :
    (vincl F σ).f q x = barTotalIn F 0 q
      (cast (congrArg (BarColumn F 0) (show q = q + ((0 : ℕ) : ℤ) by simp)) (barIn F 0 q σ x)) := by
  rw [← castCol_eq]
  rfl

theorem castCol_map (φ : HomDiagramMap F G) (p : ℕ) {a b : ℤ} (e : a = b) (x : BarColumn F p a) :
    barColumnMap φ p b (castCol F p e x) = castCol G p e (barColumnMap φ p a x) := by
  subst e
  rfl

theorem vlin_map (φ : HomDiagramMap F G) (σ : BarFlag S 0) (q : ℤ) (x : (barTerm F σ).X q) :
    barGradedMap φ q (vlin F σ q x) = vlin G σ q ((φ.term σ).f q x) := by
  show barGradedMap φ q (barTotalIn F 0 q (castCol F 0 (zero_deg q) (barIn F 0 q σ x))) =
    barTotalIn G 0 q (castCol G 0 (zero_deg q) (barIn G 0 q σ ((φ.term σ).f q x)))
  rw [barGradedMap_in, castCol_map, barColumnMap_in]

end Vertex

/-- The vertex inclusions, natural in the compact set. -/
def vertexArrow (σ : BarFlag (Finset ι) 0) :
    HA.KArrow (toHA (D.vertex (σ 0) (σ (Fin.last 0)) (σ.monotone (Fin.zero_le _))))
      (toHA D.total) where
  app K := vincl (D.diag K) σ
  naturality K L h := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (vlin_map (D.res K L h) σ q x).symm

/-! ## Lemma A.8.2 -/

section Gluing
variable [CompactSpace X] [T2Space X] (U : Finset ι → Set X)
  (hconv : ∀ I J K : Finset ι, I ⊆ J → J ⊆ K → U I ∩ U K ⊆ U J)
  (hunion : ∀ I J : Finset ι, U I ∩ U J ⊆ U (I ∪ J))
  (hpure : ∀ (I J : Finset ι) (h : I ≤ J), (D.vertex I J h).isPure)
  (hzero : ∀ (x : X) (I J : Finset ι) (h : I ≤ J), x ∉ U I ∩ U J →
    (D.vertex I J h).vanishes ⟨{x}, isCompact_singleton⟩ 0)
  (hbij : ∀ (x : X) (a b c d : Finset ι) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b),
    x ∈ U a ∩ U b → x ∈ U c ∩ U d →
    Function.Bijective (HomologicalComplex.homologyMap
      ((D.diag ⟨{x}, isCompact_singleton⟩).map h i l r) 0))

omit [CompactSpace X] [T2Space X] in
include hconv hunion hzero hbij in
theorem local_at (x : X) :
    Local (D.diag ⟨{x}, isCompact_singleton⟩) {I : Finset ι | x ∈ U I} where
  convex a b c hab hbc ha hc := hconv a b c hab hbc ⟨ha, hc⟩
  top := by
    rintro ⟨I, hI⟩
    set s := Finset.univ.filter fun J : Finset ι => x ∈ U J with hs
    have hne : s.Nonempty := ⟨I, by simpa [hs] using hI⟩
    refine ⟨s.sup' hne id, ?_, fun a ha => ?_⟩
    · show x ∈ U (s.sup' hne id)
      refine Finset.sup'_induction hne id (p := fun J => x ∈ U J)
        (fun a ha b hb => hunion a b ⟨ha, hb⟩) fun J hJ => ?_
      simpa [hs] using hJ
    · exact Finset.le_sup' id (by simpa [hs] using ha)
  zero a b h hn z hz := hzero x a b h hn z hz
  surj a b c d h i l r ha hb hc hd w hw :=
    surj_of_bijective _ 0 (hbij x a b c d h i l r ⟨ha, hb⟩ ⟨hc, hd⟩) w hw
  inj a b c d h i l r ha hb hc hd u hu hv :=
    inj_of_bijective _ 0 (hbij x a b c d h i l r ⟨ha, hb⟩ ⟨hc, hd⟩) u hu hv

include hconv hunion hpure hzero hbij in
theorem total_pure : D.total.isPure := by
  refine ⟨isHomotopyKSheaf_of _ (total_homK D fun a b h => (hpure a b h).1), fun x i hi => ?_,
    fun x => ?_⟩
  · exact stalk_acyclic (D.diag ⟨{x}, isCompact_singleton⟩)
      (local_at D U hconv hunion hzero hbij x)
      (fun a b h j hj => (hpure a b h).2.1 x j hj) i hi
  · have hlow := fun p : {p : Finset ι × Finset ι // p.1 ≤ p.2} =>
      (hpure p.1.1 p.1.2 p.2).2.2 x
    choose V N hV hx hN using hlow
    have hne : (Finset.univ : Finset {p : Finset ι × Finset ι // p.1 ≤ p.2}).Nonempty :=
      ⟨⟨(∅, ∅), le_rfl⟩, Finset.mem_univ _⟩
    refine ⟨⋂ p, V p, Finset.univ.inf' hne N - Fintype.card (Finset ι),
      isOpen_iInter_of_finite hV, Set.mem_iInter.2 hx, fun K hK i hi => ?_⟩
    refine total_ex (D.diag K) i fun p hp σ => ?_
    let P : {p : Finset ι × Finset ι // p.1 ≤ p.2} :=
      ⟨(σ 0, σ (Fin.last p)), σ.monotone (Fin.zero_le _)⟩
    have hP : Finset.univ.inf' hne N ≤ N P := Finset.inf'_le _ (Finset.mem_univ _)
    exact hN P K (hK.trans (Set.iInter_subset _ _)) _ (by omega)

include hconv hunion hpure hzero hbij in
theorem vertex_bijective (σ : BarFlag (Finset ι) 0) (K : KSet X) (hK : K.1 ⊆ U (σ 0)) :
    Function.Bijective (HomologicalComplex.homologyMap (vincl (D.diag K) σ) 0) := by
  set V := D.vertex (σ 0) (σ (Fin.last 0)) (σ.monotone (Fin.zero_le _)) with hVdef
  have hV : V.isPure := hpure _ _ _
  have htot : D.total.isPure := total_pure D U hconv hunion hpure hzero hbij
  set u := vertexArrow D σ with hu
  have hloc := local_at D U hconv hunion hzero hbij
  have hne : ∀ (x : X) (a b : Finset ι) (h : a ≤ b) (i : ℤ), i ≠ 0 →
      Ex ((D.diag ⟨{x}, isCompact_singleton⟩).obj a b h) i :=
    fun x a b h i hi => (hpure a b h).2.1 x i hi
  -- injectivity of the vertex inclusion at every point
  have hinj : ∀ (x : X) (a : (V.obj ⟨{x}, isCompact_singleton⟩).X 0),
      (V.obj ⟨{x}, isCompact_singleton⟩).d 0 1 a = 0 →
      (∃ b : (D.total.obj ⟨{x}, isCompact_singleton⟩).X (-1),
        (D.total.obj ⟨{x}, isCompact_singleton⟩).d (-1) 0 b =
          (u.app ⟨{x}, isCompact_singleton⟩).f 0 a) →
      ∃ a' : (V.obj ⟨{x}, isCompact_singleton⟩).X (-1),
        (V.obj ⟨{x}, isCompact_singleton⟩).d (-1) 0 a' = a := by
    intro x a ha ⟨b, hb⟩
    by_cases hx : x ∈ U (σ 0)
    · refine stalk_inj (D.diag ⟨{x}, isCompact_singleton⟩) (hloc x) (hne x) σ hx a ha b ?_
      have hb' : barD (D.diag ⟨{x}, isCompact_singleton⟩) (-2 + 1) b =
          (u.app ⟨{x}, isCompact_singleton⟩).f 0 a := by
        have e := barTotal_d (D.diag ⟨{x}, isCompact_singleton⟩) (-2 + 1)
        exact (congrArg (fun f => f b) e).symm.trans hb
      exact hb'
    · exact hzero x _ _ _ (fun h => hx h.1) a ha
  have hsurj : ∀ x ∈ U (σ 0), ∀ z : ((toHA D.total).obj ⟨{x}, isCompact_singleton⟩).X 0,
      ((toHA D.total).obj ⟨{x}, isCompact_singleton⟩).d 0 1 z = 0 →
      ∃ w : (V.obj ⟨{x}, isCompact_singleton⟩).X 0,
        (V.obj ⟨{x}, isCompact_singleton⟩).d 0 1 w = 0 ∧
        ∃ y : ((toHA D.total).obj ⟨{x}, isCompact_singleton⟩).X (-1),
          z = (u.app ⟨{x}, isCompact_singleton⟩).f 0 w +
            ((toHA D.total).obj ⟨{x}, isCompact_singleton⟩).d (-1) 0 y := by
    intro x hx z hz
    have hz' : barD (D.diag ⟨{x}, isCompact_singleton⟩) (-1 + 1) z = 0 := by
      have e := barTotal_d (D.diag ⟨{x}, isCompact_singleton⟩) (-1 + 1)
      exact (congrArg (fun f => f z) e).symm.trans hz
    obtain ⟨w, hw, s, hs⟩ :=
      stalk_surj (D.diag ⟨{x}, isCompact_singleton⟩) (hloc x) (hne x) σ hx z hz'
    refine ⟨w, hw, s, hs.trans ?_⟩
    have e := barTotal_d (D.diag ⟨{x}, isCompact_singleton⟩) (-1)
    exact congrArg _ (congrArg (fun f => f s) e).symm
  -- the cone of the vertex inclusion is pure
  have hC : HA.pureK (HA.kCone u) := by
    refine ⟨(ImplicitAtlas.Full.XP.mv_proved (R := ℚ) (X := X)).2.1 u (homK_of V hV.1)
      (homK_of D.total htot.1), fun x i hi => subsingleton_of_ex i ?_, fun x => ?_⟩
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
      refine cone_ex (u.app ⟨{x}, isCompact_singleton⟩) q (fun a ha hb => ?_)
        (htot.2.1 x _ hi)
      by_cases h : q + 1 + 1 = 0
      · obtain rfl : q = -2 := by omega
        obtain ⟨b, hb⟩ := hb
        refine hinj x a ha ⟨-b, ?_⟩
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left hb).symm
      · exact ex_get (hV.2.1 x _ h) _ _ rfl rfl a ha
    · refine ⟨Set.univ, -2, isOpen_univ, trivial, fun L _ i hi => subsingleton_of_ex i ?_⟩
      obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
      refine cone_ex (u.app L) q (fun a ha _ => ?_) (ex_neg D.total htot L _ (by omega))
      exact ex_get (ex_neg V hV L _ (by omega)) _ _ rfl rfl a ha
  obtain ⟨hlow, hsheaf⟩ := ImplicitAtlas.Full.XP.purity_proved.1 (HA.kCone u) hC
  have hzeroH : Subsingleton ↥(((HA.kCone u).obj K).homology 0) := by
    refine homology_zero_of_stalks (HA.kCone u) hsheaf K fun x hx => subsingleton_of_ex 0 ?_
    exact cone_ex_zero (u.app ⟨{x}, isCompact_singleton⟩) (-1) 0 1 (by norm_num) (by norm_num)
      (hV.2.1 x 1 one_ne_zero) (hsurj x (hK hx))
  refine bijective_homologyMap_of (u.app K) 0 (fun a ha hb => ?_) (fun z hz => ?_)
  · have : Subsingleton ↥(((HA.kCone u).obj K).homology (-1)) := hlow K (-1) (by omega)
    exact cone_inj (u.app K) (-2) (-1) 0 1 (by norm_num) (by norm_num) (by norm_num)
      (ex_of_subsingleton (C := (HA.kCone u).obj K) (-1)) a ha hb
  · exact cone_surj (u.app K) (-1) 0 1 (by norm_num) (by norm_num)
      (ex_of_subsingleton (h := hzeroH) 0) z hz

end Gluing

/-- Lemmas A.8.1 and A.8.2. -/
theorem proved : ImplicitAtlas.Full.XP.PureComparisonParts.GluingStatement := by
  intro X _ _ _ ι _ _ D U _ hconv hunion hpure hzero hbij
  refine ⟨total_pure D U hconv hunion hpure hzero hbij, fun σ K => ?_⟩
  exact ⟨vincl (D.diag K) σ, fun q x => vincl_apply (D.diag K) σ q x,
    fun hK => vertex_bijective D U hconv hunion hpure hzero hbij σ K hK⟩

end ImplicitAtlas.Impl.Full.XP.Completion.PCGluing
end
