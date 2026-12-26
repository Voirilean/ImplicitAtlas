import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment.Rigid
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.Truncation.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof

/-!
# The rigid Čech augmentation followed by the truncation of the virtual cochains

The relative virtual cochain presheaf is pure, so its truncation `τ≥0` is a homotopy
K-sheaf which is objectwise quasi-isomorphic to it.  The augmentation into the rigid Čech
complex of a homotopy K-sheaf is a quasi-isomorphism, which gives the statement.

Purity uses local orientability over `ℤ`.  A virtual input only records identifications over
the coefficient ring `R`; for a nontrivial `R` satisfying Convention 4.0.1 the integral
condition follows, because both sides are signs which agree in `R`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment

/-! ### Local orientability over `ℤ` from a compatible identification over `R` -/

section Orientability

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]

theorem chart_generator (J : Finset ι) (x : A.Regular J) :
    ∃ b : GA.chartLine A J x R, Function.Bijective (fun r : R => r • b) := by
  by_cases hx : x.val ∈ A.charts.bd J
  · obtain ⟨e, he⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.boundary_chart A J x hx
    obtain ⟨_, b, _, _, hb⟩ := ImplicitAtlas.Full.GA.Impl.ScalarOrient.good_chart ℤ R
      (GA.regDim A J - 1) e ⟨x, hx⟩ he
    rw [GA.chartLine_of_bd A J x hx R]
    exact ⟨b, hb⟩
  · obtain ⟨e, he⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.interior_chart A J x hx
    obtain ⟨_, b, _, _, hb⟩ := ImplicitAtlas.Full.GA.Impl.ScalarOrient.good_chart ℤ R
      (GA.regDim A J) e x he
    rw [GA.chartLine_of_not_bd A J x hx R]
    exact ⟨b, hb⟩

theorem over_of_compatible (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e) :
    GA.LocallyOrientableOver A R := by
  intro J x hx g hg f
  have p : GA.Foot A.transitions ∅ J x.val
      (A.base (A.base.symm (A.transitions.psi ∅ J (Finset.empty_subset J) ⟨x.val, hx⟩).val)) :=
    ⟨Finset.empty_subset J, hx, by rw [A.base.apply_symm_apply]⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have hs := he.2.1.2 J _ x p g hg ((e J _ x p).symm f.hom) w
  rw [LinearEquiv.apply_symm_apply] at hs
  exact hs

theorem act_pow_fixed (J : Finset ι) (x : A.charts.space J) (g : GA.Gamma A.lab J)
    (hg : A.charts.act J g x = x) (n : ℕ) : A.charts.act J (g ^ n) x = x := by
  induction n with
  | zero => rw [pow_zero]; exact A.charts.act_one J x
  | succ n ih => rw [pow_succ, A.charts.act_mul, hg, ih]

theorem obs_pow (J : Finset ι) (g : GA.Gamma A.lab J) (m : ℤ)
    (hm : ∀ a : GA.ObsLine A.lab J ℤ, (GA.obsLineAction A.lab J g).hom a = m • a) (n : ℕ) :
    ∀ a : GA.ObsLine A.lab J ℤ, (GA.obsLineAction A.lab J (g ^ n)).hom a = m ^ n • a := by
  induction n with
  | zero =>
    intro a
    rw [pow_zero, pow_zero, one_smul, GA.obsLineAction_one]
    rfl
  | succ n ih =>
    intro a
    rw [pow_succ, GA.obsLineAction_mul, ModuleCat.comp_apply]
    change (GA.obsLineAction A.lab J (g ^ n)).hom ((GA.obsLineAction A.lab J g).hom a) = _
    rw [hm, map_zsmul, ih, smul_smul, ← pow_succ']

theorem chart_pow (J : Finset ι) (x : A.Regular J) (g : GA.Gamma A.lab J)
    (hg : A.charts.act J g x.val = x.val) (k : ℤ)
    (hk : ∀ a : GA.chartLine A J x ℤ, (GA.chartLineAction A J x g hg).hom a = k • a) :
    ∀ (n : ℕ) (z : GA.Gamma A.lab J) (hz : A.charts.act J z x.val = x.val), z = g ^ n →
      ∀ a : GA.chartLine A J x ℤ, (GA.chartLineAction A J x z hz).hom a = k ^ n • a := by
  intro n
  induction n with
  | zero =>
    intro z hz e a
    rw [pow_zero] at e
    subst e
    rw [GA.chartLineAction_one, pow_zero, one_smul]
    rfl
  | succ n ih =>
    intro z hz e a
    rw [pow_succ] at e
    subst e
    rw [GA.chartLineAction_mul A J x (g ^ n) g (act_pow_fixed A J x.val g hg n) hg hz]
    change (GA.chartLineAction A J x (g ^ n) (act_pow_fixed A J x.val g hg n)).hom
      ((GA.chartLineAction A J x g hg).hom a) = _
    rw [hk, map_zsmul, ih _ _ rfl, smul_smul, ← pow_succ']

theorem orientable_of_over [Nontrivial R] (hu : GA.UnitsAt A.lab R)
    (hR : GA.LocallyOrientableOver A R) : GA.LocallyOrientable A := by
  intro J x hx g hg f
  obtain ⟨m, hmK, hmR⟩ := ImplicitAtlas.Full.GA.Impl.ScalarOrient.scalar_of_good ℤ R
    (0 : GA.E A.lab J) (GA.dimE A.lab J)
    (ImplicitAtlas.Full.GA.Impl.ScalarOrient.good_obs ℤ R A.lab J)
    (GA.rhoMap A.lab J g) (GA.rhoMap_mapsTo A.lab J g)
  obtain ⟨k, ⟨c0, hc0⟩, hkK, hkR⟩ :=
    ImplicitAtlas.Full.GA.Impl.ScalarOrient.chart_data ℤ R A J x g hg
  obtain ⟨o0, o1, _, ho0, ho1⟩ := ImplicitAtlas.Full.GA.Impl.ScalarOrient.good_obs ℤ R A.lab J
  obtain ⟨c1, hc1⟩ := chart_generator A R J x
  have hobsZ : ∀ a : GA.ObsLine A.lab J ℤ, (GA.obsLineAction A.lab J g).hom a = m • a :=
    fun a => (hmK a).trans (int_smul_eq_zsmul _ m a)
  have hchZ : ∀ a : GA.chartLine A J x ℤ, (GA.chartLineAction A J x g hg).hom a = k • a :=
    fun a => (hkK a).trans (int_smul_eq_zsmul _ k a)
  have hobsR : ∀ b : GA.ObsLine A.lab J R,
      (GA.obsLineAction A.lab J g).hom b = (m : R) • b := by
    intro b
    rw [← eq_intCast (algebraMap ℤ R) m]
    exact hmR b
  have hchR : ∀ b : GA.chartLine A J x R,
      (GA.chartLineAction A J x g hg).hom b = (k : R) • b := by
    intro b
    rw [← eq_intCast (algebraMap ℤ R) k]
    exact hkR b
  -- the two scalars agree in `R`
  have hmk : (m : R) = (k : R) := by
    let e1 : R ≃ₗ[R] GA.ObsLine A.lab J R :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (GA.ObsLine A.lab J R) o1) ho1
    let e2 : R ≃ₗ[R] GA.chartLine A J x R :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (GA.chartLine A J x R) c1) hc1
    let φ : GA.ObsLine A.lab J R →ₗ[R] GA.chartLine A J x R :=
      e2.toLinearMap ∘ₗ e1.symm.toLinearMap
    have hφ : φ o1 = c1 := by
      have h1 : e1.symm o1 = 1 := by
        rw [LinearEquiv.symm_apply_eq]
        exact (one_smul R o1).symm
      change e2 (e1.symm o1) = c1
      rw [h1]
      exact one_smul R c1
    have h2 := congrArg (fun w => w.hom o1) (hR J x hx g hg (ModuleCat.ofHom φ))
    change φ ((GA.obsLineAction A.lab J g).hom o1) =
      (GA.chartLineAction A J x g hg).hom (φ o1) at h2
    rw [hobsR, map_smul, hφ, hchR] at h2
    exact hc1.1 h2
  -- both are signs
  have hN : 0 < orderOf g := orderOf_pos g
  have hmN : m ^ orderOf g = 1 := by
    have h1 := obs_pow A J g m hobsZ (orderOf g) o0
    rw [pow_orderOf_eq_one, GA.obsLineAction_one] at h1
    have h2 : m ^ orderOf g • o0 = (1 : ℤ) • o0 := by
      rw [one_smul]
      exact h1.symm
    exact ho0.1 ((int_smul_eq_zsmul _ _ _).trans (h2.trans (int_smul_eq_zsmul _ _ _).symm))
  have hkN : k ^ orderOf g = 1 := by
    have h1 := chart_pow A J x g hg k hchZ (orderOf g) 1 (A.charts.act_one J x.val)
      (pow_orderOf_eq_one g).symm c0
    rw [GA.chartLineAction_one] at h1
    have h2 : k ^ orderOf g • c0 = (1 : ℤ) • c0 := by
      rw [one_smul]
      exact h1.symm
    exact hc0.1 ((int_smul_eq_zsmul _ _ _).trans (h2.trans (int_smul_eq_zsmul _ _ _).symm))
  have sign : ∀ n : ℤ, n ^ orderOf g = 1 → n = 1 ∨ n = -1 := by
    intro n hn
    have h1 : n.natAbs ^ orderOf g = 1 := by
      rw [← Int.natAbs_pow, hn]
      rfl
    have h2 := (pow_eq_one_iff_of_nonneg (Nat.zero_le _) hN.ne').1 h1
    omega
  have hm1 := sign m hmN
  have hk1 := sign k hkN
  have heq : m = k := by
    by_contra hne
    have h2 : (2 : R) = 0 := by
      rcases hm1 with rfl | rfl <;> rcases hk1 with rfl | rfl
      · exact absurd rfl hne
      · rw [Int.cast_neg, Int.cast_one] at hmk
        rw [← one_add_one_eq_two]
        nth_rewrite 2 [hmk]
        exact add_neg_cancel 1
      · rw [Int.cast_neg, Int.cast_one] at hmk
        rw [← one_add_one_eq_two]
        nth_rewrite 1 [← hmk]
        exact neg_add_cancel 1
      · exact absurd rfl hne
    have heven : Even (orderOf g) := by
      have h3 : (-1 : ℤ) ^ orderOf g = 1 := by
        rcases hm1 with rfl | rfl
        · rcases hk1 with rfl | rfl
          · exact absurd rfl hne
          · exact hkN
        · exact hmN
      exact (neg_one_pow_eq_one_iff_even (by decide)).1 h3
    have hdvd : 2 ∣ Fintype.card (GA.Gamma A.lab J) :=
      (even_iff_two_dvd.1 heven).trans orderOf_dvd_card
    obtain ⟨t, ht⟩ := hdvd
    have hcard := ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab J R hu
    have h0 : ((Fintype.card (GA.Gamma A.lab J) : ℕ) : R) = 0 := by
      rw [ht, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
    rw [h0] at hcard
    exact not_isUnit_zero hcard
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  change f.hom ((GA.obsLineAction A.lab J g).hom a) =
    (GA.chartLineAction A J x g hg).hom (f.hom a)
  rw [hobsZ, hchZ, map_zsmul, heq]

end Orientability

/-! ### The augmentation on cohomology -/

section Elements

variable {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℤ}

theorem inj_elt (f : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k)
    (h : Function.Injective (HomologicalComplex.homologyMap f j).hom)
    (z : K.X j) (hz : K.d j k z = 0) (x : L.X i) (hx : L.d i j x = f.f j z) :
    ∃ y : K.X i, K.d i j y = z := by
  have h0 : (HomologicalComplex.homologyMap f j).hom
      ((K.homologyπ j).hom (SelfProof.mkCyc j k hjk z hz)) = 0 := by
    rw [SelfProof.homologyMap_mkCyc, SelfProof.homologyπ_eq_zero_iff i j hij]
    exact ⟨x, by rw [SelfProof.iCycles_mkCyc, hx]⟩
  have h1 : (K.homologyπ j).hom (SelfProof.mkCyc j k hjk z hz) = 0 :=
    h (h0.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := (SelfProof.homologyπ_eq_zero_iff i j hij _).1 h1
  exact ⟨y, by rw [← hy, SelfProof.iCycles_mkCyc]⟩

theorem surj_elt (f : K ⟶ L) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k)
    (h : Function.Surjective (HomologicalComplex.homologyMap f j).hom)
    (x : L.X j) (hx : L.d j k x = 0) :
    ∃ (y : K.X j) (x' : L.X i), K.d j k y = 0 ∧ L.d i j x' + f.f j y = x := by
  obtain ⟨t, ht⟩ := h ((L.homologyπ j).hom (SelfProof.mkCyc j k hjk x hx))
  obtain ⟨y, hy, rfl⟩ := SelfProof.exists_mkCyc j k hjk t
  rw [SelfProof.homologyMap_mkCyc] at ht
  have h2 : (L.homologyπ j).hom (SelfProof.mkCyc j k hjk x hx -
      SelfProof.mkCyc j k hjk (f.f j y) (SelfProof.map_cocycle f j k y hy)) = 0 := by
    rw [map_sub, ht, sub_self]
  obtain ⟨x', hx'⟩ := (SelfProof.homologyπ_eq_zero_iff i j hij _).1 h2
  rw [map_sub, SelfProof.iCycles_mkCyc, SelfProof.iCycles_mkCyc] at hx'
  exact ⟨y, x', hy, by rw [← hx', sub_add_cancel]⟩

end Elements

section Augmentation

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem kCech_exists_rep (G : KComplex R X) (n : ℤ) (x : (RigidCech.kCech G).X n) :
    ∃ (V : RigidCover X) (y : (RigidCech.kSystem G V).total.X n),
      (RigidCech.kCechIn G V).f n y = x := by
  have hc := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R)
    (ComplexShape.up ℤ) n) (colimit.isColimit (RigidCech.kCechFunctor G))
  exact Concrete.isColimit_exists_rep _ hc x

theorem kCech_eq_of_rep (G : KComplex R X) (n : ℤ) (V : RigidCover X)
    (a b : (RigidCech.kSystem G V).total.X n)
    (h : (RigidCech.kCechIn G V).f n a = (RigidCech.kCechIn G V).f n b) :
    ∃ (W : RigidCover X) (hVW : V ≤ W),
      (RigidCech.kRefine G hVW).total.f n a = (RigidCech.kRefine G hVW).total.f n b := by
  have hc := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R)
    (ComplexShape.up ℤ) n) (colimit.isColimit (RigidCech.kCechFunctor G))
  obtain ⟨W, u, v, huv⟩ := Concrete.isColimit_exists_of_rep_eq _ hc a b h
  exact ⟨W, leOfHom u, huv⟩

theorem kCechIn_refine_apply (G : KComplex R X) {V W : RigidCover X} (h : V ≤ W) (n : ℤ)
    (a : (RigidCech.kSystem G V).total.X n) :
    (RigidCech.kCechIn G W).f n ((RigidCech.kRefine G h).total.f n a) =
      (RigidCech.kCechIn G V).f n a :=
  congrArg (fun w : (RigidCech.kSystem G V).total ⟶ RigidCech.kCech G => w.f n a)
    (RigidCech.kCechIn_refine G h)

theorem kAugV_in_apply (G : KComplex R X) (V : RigidCover X) (n : ℤ)
    (z : (G.obj (globalK X)).X n) :
    (RigidCech.kCechIn G V).f n ((kAugV G V).f n z) = (kAug G).f n z :=
  congrArg (fun w : G.obj (globalK X) ⟶ RigidCech.kCech G => w.f n z) (kAugV_in G V)

theorem comm_apply {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (i j : ℤ)
    (x : K.X i) : L.d i j (f.f i x) = f.f j (K.d i j x) :=
  congrArg (fun g : K.X i ⟶ L.X j => g.hom x) (f.comm i j)

theorem kAug_bijective (G : KComplex R X) (hE : emptyDescent G) (hM : mvDescent G) (q : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (kAug G) q).hom := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  refine SelfProof.homologyMap_bijective_of_elements _ p (p + 1) (p + 1 + 1) rfl rfl ?_ ?_
  · rintro z hz ⟨x, hx⟩
    obtain ⟨V, y, rfl⟩ := kCech_exists_rep G p x
    rw [comm_apply, ← kAugV_in_apply G V] at hx
    obtain ⟨W, hVW, h⟩ := kCech_eq_of_rep G (p + 1) V _ _ hx
    have h1 : (RigidCech.kRefine G hVW).total.f (p + 1) ((kAugV G V).f (p + 1) z) =
        (kAugV G W).f (p + 1) z :=
      congrArg (fun w : G.obj (globalK X) ⟶ (RigidCech.kSystem G W).total => w.f (p + 1) z)
        (kAugV_refine G hVW)
    rw [h1, ← comm_apply] at h
    exact inj_elt (kAugV G W) p (p + 1) (p + 1 + 1) rfl rfl
      (kAugV_bijective G W hE hM (p + 1)).1 z hz _ h
  · intro x hx
    obtain ⟨V, y, rfl⟩ := kCech_exists_rep G (p + 1) x
    rw [comm_apply] at hx
    have hx0 : (RigidCech.kCechIn G V).f (p + 1 + 1)
          ((RigidCech.kSystem G V).total.d (p + 1) (p + 1 + 1) y) =
        (RigidCech.kCechIn G V).f (p + 1 + 1) 0 := by
      rw [hx, map_zero]
    obtain ⟨W, hVW, h⟩ := kCech_eq_of_rep G (p + 1 + 1) V _ _ hx0
    rw [map_zero, ← comm_apply] at h
    obtain ⟨z, x', hz, he⟩ := surj_elt (kAugV G W) p (p + 1) (p + 1 + 1) rfl rfl
      (kAugV_bijective G W hE hM (p + 1)).2 _ h
    refine ⟨z, (RigidCech.kCechIn G W).f p x', hz, ?_⟩
    rw [comm_apply, ← kAugV_in_apply G W, ← map_add, he, kCechIn_refine_apply]

/-- The augmentation is natural in the coefficient presheaf. -/
theorem kAug_kMap {F G : KComplex R X} (u : KArrow F G) :
    kAug F ≫ kMap u = u.app (globalK X) ≫ kAug G := by
  have h : kAugV F RigidCover.whole ≫
        (faceMap u (rigidFaces RigidCover.whole) (rigidFaces_antitone RigidCover.whole)).total =
      u.app (globalK X) ≫ kAugV G RigidCover.whole := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (faceMap u (rigidFaces RigidCover.whole)
        (rigidFaces_antitone RigidCover.whole)).total.f q ((kAugV F RigidCover.whole).f q z) =
      (kAugV G RigidCover.whole).f q ((u.app (globalK X)).f q z)
    unfold kAugV
    rw [ImplicitAtlas.Full.SA.augment_f, ImplicitAtlas.Full.SA.augment_f]
    refine (FaceSystem.Hom.total_lof _ _ _ _).trans ?_
    refine congrArg _ ?_
    have col : ∀ (j : ℤ) (e : q = j),
        (faceMap u (rigidFaces RigidCover.whole)
          (rigidFaces_antitone RigidCover.whole)).column 0 j
          (augColumn (RigidCech.kSystem F RigidCover.whole)
            (fun S => F.res (globalK X) (rigidFace RigidCover.whole S) (Set.subset_univ _))
            q j e z) =
        augColumn (RigidCech.kSystem G RigidCover.whole)
          (fun S => G.res (globalK X) (rigidFace RigidCover.whole S) (Set.subset_univ _))
          q j e ((u.app (globalK X)).f q z) := by
      intro j e
      subst e
      funext T
      exact congrArg (fun w : F.obj (globalK X) ⟶ G.obj (rigidFace RigidCover.whole T.1) =>
        w.f q z) (u.naturality (globalK X) (rigidFace RigidCover.whole T.1) (Set.subset_univ _))
    exact col _ _
  unfold kAug
  rw [Category.assoc, kCechIn_kMap, ← Category.assoc, h, Category.assoc]

end Augmentation

/-! ### The locked statement -/

theorem proved :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O),
      HA.isQuasiIso (kAug (VA.virtualRel A R h) ≫
        kMap (HA.CompactCech.truncArrow (VA.virtualRel A R h))) := by
  intro R _ X _ _ _ ι _ _ d A h O _ I q
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hs : ∀ M : ModuleCat.{0} R, Subsingleton M := fun M => Module.subsingleton R M
    exact ⟨fun a b _ => (hs _).elim a b, fun b => ⟨0, (hs _).elim _ _⟩⟩
  · have hlo : GA.LocallyOrientable A :=
      orientable_of_over A R h (over_of_compatible A R O I.e I.compatible)
    have hrel : HA.pureK (VA.virtualRel A R h) :=
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved X ι d A R h hlo).2.1
    haveI : LocallyCompactSpace X := inferInstance
    obtain ⟨ht, _, ⟨hEτ, _, _⟩, _⟩ :=
      ImplicitAtlas.Full.XP.pure_truncation_data R X _ hrel
    have hMτ := ((ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)).1 _ ht).2.1.mp hrel.1.2.1
    rw [kAug_kMap, HomologicalComplex.homologyMap_comp]
    exact (kAug_bijective _ hEτ hMτ q).comp (ht (globalK X) q)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment
