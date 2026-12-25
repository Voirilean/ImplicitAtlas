import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Empty.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

noncomputable section
namespace ImplicitAtlas.Full.XP.ReliefStalks

variable {R : Type} [CommRing R]

/-! ## Index arithmetic for the standard shapes -/

lemma up_prev (q : ℤ) : (ComplexShape.up ℤ).prev q = q - 1 := by
  have h : ∃ i, (ComplexShape.up ℤ).Rel i q := ⟨q-1, by rw [ComplexShape.up_Rel]; omega⟩
  rw [ComplexShape.prev, dif_pos h]
  have hspec := h.choose_spec
  rw [ComplexShape.up_Rel] at hspec
  omega

lemma up_next (q : ℤ) : (ComplexShape.up ℤ).next q = q + 1 := by
  have h : ∃ j, (ComplexShape.up ℤ).Rel q j := ⟨q+1, by rw [ComplexShape.up_Rel]⟩
  rw [ComplexShape.next, dif_pos h]
  have hspec := h.choose_spec
  rw [ComplexShape.up_Rel] at hspec
  exact hspec.symm

lemma down_prev (k : ℕ) : (ComplexShape.down ℕ).prev k = k + 1 := by
  have h : ∃ i, (ComplexShape.down ℕ).Rel i k := ⟨k+1, by rw [ComplexShape.down_Rel]⟩
  rw [ComplexShape.prev, dif_pos h]
  have hspec := h.choose_spec
  rw [ComplexShape.down_Rel] at hspec
  exact hspec.symm

lemma down_next (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k

/-! ## Negation is an isomorphism -/

def negIso (M : ModuleCat.{0} R) : M ≅ M :=
  ⟨-𝟙 M, -𝟙 M, by simp, by simp⟩

@[simp] lemma negIso_hom (M : ModuleCat.{0} R) : (negIso M).hom = -𝟙 M := rfl

lemma neg_one_comp {M N : ModuleCat.{0} R} (f : M ⟶ N) : (-𝟙 M) ≫ f = -f := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  have h1 : ConcreteCategory.hom (-𝟙 M) x = -x := rfl
  have h2 : ConcreteCategory.hom (-f) x = -(ConcreteCategory.hom f x) := rfl
  rw [ModuleCat.comp_apply, h1, h2]
  exact map_neg (ConcreteCategory.hom f) x

lemma neg_comp_eq {M N P : ModuleCat.{0} R} (f : M ⟶ N) (g : N ⟶ P) :
    (-f) ≫ g = -(f ≫ g) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  have h1 : ConcreteCategory.hom (-f) x = -(ConcreteCategory.hom f x) := rfl
  have h2 : ConcreteCategory.hom (-(f ≫ g)) x = -(ConcreteCategory.hom (f ≫ g) x) := rfl
  rw [ModuleCat.comp_apply, h1, h2]
  change ConcreteCategory.hom g (-(ConcreteCategory.hom f x)) =
    -(ConcreteCategory.hom g (ConcreteCategory.hom f x))
  exact map_neg (ConcreteCategory.hom g) _

lemma iso_hom_injective {M N : ModuleCat.{0} R} (e : M ≅ N) :
    Function.Injective (ConcreteCategory.hom e.hom) := by
  intro a b hab
  have h := congrArg (ConcreteCategory.hom e.inv) hab
  have h1 : ConcreteCategory.hom e.inv (ConcreteCategory.hom e.hom a) = a :=
    Iso.hom_inv_id_apply e a
  have h2 : ConcreteCategory.hom e.inv (ConcreteCategory.hom e.hom b) = b :=
    Iso.hom_inv_id_apply e b
  rw [h1, h2] at h
  exact h

/-! ## Short complexes and differentials of shifts -/

@[simp] lemma sc'_f {C : ComplexOf R} (i j k : ℤ) : (C.sc' i j k).f = C.d i j := rfl
@[simp] lemma sc'_g {C : ComplexOf R} (i j k : ℤ) : (C.sc' i j k).g = C.d j k := rfl

lemma shift_d (C : ComplexOf R) (n a b : ℤ) (h : a + 1 = b) (x : C.X (a + n)) :
    (shiftComplex C n).d a b x = shiftSign R n • C.d (a + n) (b + n) x := by
  subst h
  rw [shiftComplex_d]
  rfl

lemma shift_d_eq (C : ComplexOf R) (n a b : ℤ) (h : a + 1 = b) :
    (shiftComplex C n).d a b =
      C.d (a + n) (b + n) ≫ scalarHom (shiftSign R n) (C.X (b + n)) := by
  subst h
  exact shiftComplex_d C n a

/-! ## Homology in degree `j` as the homology of the short complex at `j` -/

lemma subsingleton_homology_iff (C : ComplexOf R) (i j k : ℤ) (hi : i + 1 = j) (hk : j + 1 = k) :
    Subsingleton ↥(C.homology j) ↔
      ∀ z : C.X j, C.d j k z = 0 → ∃ y : C.X i, C.d i j y = z := by
  have hz : Subsingleton ↥(C.homology j) ↔ IsZero (C.homology j) :=
    ⟨fun _ => ModuleCat.isZero_of_subsingleton _, fun h => ⟨fun a b => by
      have h0 : ∀ c : C.homology j, c = 0 := fun c =>
        congrArg (fun φ : C.homology j ⟶ C.homology j => φ c) (h.eq_of_src (𝟙 _) 0)
      rw [h0 a, h0 b]⟩⟩
  have hprev : (ComplexShape.up ℤ).prev j = i := by rw [up_prev]; omega
  have hnext : (ComplexShape.up ℤ).next j = k := by rw [up_next]; omega
  rw [hz, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' C i j k hprev hnext,
    ShortComplex.moduleCat_exact_iff]
  rfl

/-! ## Cycle-boundary predicate -/

/-- Every cycle in degree `j` bounds from degree `i`. -/
def CB (C : ComplexOf R) (i j k : ℤ) : Prop :=
  ∀ z : C.X j, C.d j k z = 0 → ∃ y : C.X i, C.d i j y = z

lemma cb_iff (C : ComplexOf R) (i j k : ℤ) (hi : i + 1 = j) (hk : j + 1 = k) :
    CB C i j k ↔ Subsingleton ↥(C.homology j) :=
  (subsingleton_homology_iff C i j k hi hk).symm

/-! ## The shift by `-1` and homology -/

def shiftShortIso (C : ComplexOf R) (n : ℤ) (hs : shiftSign R n = -1) (q : ℤ) :
    ((shiftComplex C n).sc' (q-1) q (q+1)) ≅
      (C.sc' (q + n - 1) (q + n) (q + n + 1)) := by
  have h1 : q - 1 + n = q + n - 1 := by omega
  have h3 : q + 1 + n = q + n + 1 := by omega
  refine ShortComplex.isoMk (C.XIsoOfEq h1) (negIso (C.X (q + n))) (C.XIsoOfEq h3) ?_ ?_
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    simp only [ModuleCat.comp_apply, sc'_f, sc'_g]
    have hcomp := congrArg (fun f => f x)
      (HomologicalComplex.XIsoOfEq_hom_comp_d (K := C) h1 (q + n))
    simp only [ModuleCat.comp_apply] at hcomp
    have hd := shift_d C n (q-1) q (by omega) x
    rw [hs] at hd
    simp only [ModuleCat.comp_apply] at hd
    refine hcomp.trans ?_
    have hy : (ConcreteCategory.hom ((shiftComplex C n).d (q - 1) q)) x
        = - (ConcreteCategory.hom (C.d (q - 1 + n) (q + n))) x := by
      rw [hd]; simp [scalarHom_apply]
    calc (ConcreteCategory.hom (C.d (q - 1 + n) (q + n))) x
        = - (- (ConcreteCategory.hom (C.d (q - 1 + n) (q + n))) x) := (neg_neg _).symm
      _ = - ((ConcreteCategory.hom ((shiftComplex C n).d (q - 1) q)) x) :=
            (congrArg Neg.neg hy).symm
      _ = (ConcreteCategory.hom (negIso (C.X (q + n))).hom)
            ((ConcreteCategory.hom ((shiftComplex C n).d (q - 1) q)) x) := rfl
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    simp only [ModuleCat.comp_apply, sc'_f, sc'_g]
    have hdw := congrArg (fun f => f x)
      (HomologicalComplex.d_comp_XIsoOfEq_hom (K := C) h3 (q + n))
    simp only [ModuleCat.comp_apply] at hdw
    have hd := shift_d C n q (q+1) rfl x
    rw [hs] at hd
    simp only [ModuleCat.comp_apply] at hd
    have hL : (ConcreteCategory.hom (C.d (q + n) (q + n + 1)))
        ((ConcreteCategory.hom (negIso (C.X (q + n))).hom) x)
        = - (ConcreteCategory.hom (C.d (q + n) (q + n + 1))) x := by
      rw [show (ConcreteCategory.hom (negIso (C.X (q + n))).hom) x = -x from rfl, map_neg]
    have hR : (ConcreteCategory.hom (HomologicalComplex.XIsoOfEq C h3).hom)
        ((ConcreteCategory.hom ((shiftComplex C n).d q (q + 1))) x)
        = - (ConcreteCategory.hom (C.d (q + n) (q + n + 1))) x := by
      have e1 : (ConcreteCategory.hom ((shiftComplex C n).d q (q + 1))) x
          = - (ConcreteCategory.hom (C.d (q + n) (q + 1 + n))) x := by
        rw [hd]
        simp [scalarHom_apply]
      rw [e1, map_neg, hdw]
    exact hL.trans hR.symm

def shiftHomologyIso (C : ComplexOf R) (n : ℤ) (hs : shiftSign R n = -1) (q : ℤ) :
    (shiftComplex C n).homology q ≅ C.homology (q + n) :=
  (HomologicalComplex.homologyIsoSc' (shiftComplex C n) (q-1) q (q+1)
      (up_prev q) (up_next q)) ≪≫
    (ShortComplex.homologyMapIso (shiftShortIso C n hs q)) ≪≫
    (HomologicalComplex.homologyIsoSc' C (q + n - 1) (q + n) (q + n + 1)
      (by rw [up_prev]) (by rw [up_next])).symm

lemma subsingleton_shift_homology_iff (C : ComplexOf R) (n : ℤ) (hs : shiftSign R n = -1)
    (q : ℤ) :
    Subsingleton ↥((shiftComplex C n).homology q) ↔
      Subsingleton ↥(C.homology (q + n)) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have hh : (shiftHomologyIso C n hs q).inv a = (shiftHomologyIso C n hs q).inv b :=
      h.allEq _ _
    exact iso_hom_injective (shiftHomologyIso C n hs q).symm hh
  · intro h
    refine ⟨fun a b => ?_⟩
    have hh : (shiftHomologyIso C n hs q).hom a = (shiftHomologyIso C n hs q).hom b :=
      h.allEq _ _
    exact iso_hom_injective (shiftHomologyIso C n hs q) hh

/-! ## Regrading and homology -/

def regradeHomologyIso (K : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ) (k : ℕ) :
    ((regradeFunctor R m).obj K).homology (m - (k : ℤ)) ≅ K.homology k :=
  HomologicalComplex.extendHomologyIso K (ImplicitAtlas.chainIndex m)
    (show (ImplicitAtlas.chainIndex m).f k = m - (k : ℤ) from rfl)

lemma regrade_subsingleton_iff (K : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ) (k : ℕ) :
    Subsingleton ↥(((regradeFunctor R m).obj K).homology (m - (k : ℤ))) ↔
      Subsingleton ↥(K.homology k) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have hh : (regradeHomologyIso K m k).inv a = (regradeHomologyIso K m k).inv b :=
      h.allEq _ _
    exact iso_hom_injective (regradeHomologyIso K m k).symm hh
  · intro h
    refine ⟨fun a b => ?_⟩
    have hh : (regradeHomologyIso K m k).hom a = (regradeHomologyIso K m k).hom b :=
      h.allEq _ _
    exact iso_hom_injective (regradeHomologyIso K m k) hh

lemma subsingleton_homology_of_isZero_X (C : ComplexOf R) (q : ℤ) (h : IsZero (C.X q)) :
    Subsingleton ↥(C.homology q) := by
  rw [subsingleton_homology_iff C (q-1) q (q+1) (by omega) (by omega)]
  intro z _
  have h1 : 𝟙 (C.X q) = 0 := h.eq_of_src _ _
  have hz : z = 0 := by
    have h2 := congrArg (fun f : C.X q ⟶ C.X q => ConcreteCategory.hom f z) h1
    simpa using h2
  exact ⟨0, by rw [hz]; exact map_zero _⟩

lemma subsingleton_regrade_homology_of_lt (K : ChainComplex (ModuleCat.{0} R) ℕ) (m q : ℤ)
    (h : m < q) : Subsingleton ↥(((regradeFunctor R m).obj K).homology q) :=
  subsingleton_homology_of_isZero_X _ q (regrade_isZero_of_lt R m q K h)

/-! ## The cycle-boundary predicate is invariant under index equalities -/

lemma CB_congr {C : ComplexOf R} {i i' j j' k k' : ℤ} (hi : i = i') (hj : j = j')
    (hk : k = k') (h : CB C i' j' k') : CB C i j k := by
  subst hi; subst hj; subst hk; exact h

/-- `CB` formulated with explicit indices and successor hypotheses. -/
def AcyclicCB (C : ComplexOf R) : Prop :=
  ∀ i j k : ℤ, i + 1 = j → j + 1 = k → CB C i j k

lemma acyclicCB_iff_acyclic (C : ComplexOf R) : AcyclicCB C ↔ Acyclic C := by
  constructor
  · intro h q
    exact h (q-1) q (q+1) (by omega) rfl
  · intro h i j k hij hjk
    subst hij; subst hjk
    exact CB_congr (C := C) (i := i) (i' := (i+1)-1) (j := i+1) (j' := i+1)
      (k := i+1+1) (k' := (i+1)+1) (by omega) rfl rfl (h (i+1))

lemma acyclicCB_apply {C : ComplexOf R} (h : AcyclicCB C) {i j k : ℤ} (hij : i + 1 = j)
    (hjk : j + 1 = k) : CB C i j k := h i j k hij hjk

lemma acyclicCB_of_acyclic {C : ComplexOf R} (h : Acyclic C) : AcyclicCB C :=
  (acyclicCB_iff_acyclic C).mpr h

lemma acyclic_of_acyclicCB {C : ComplexOf R} (h : AcyclicCB C) : Acyclic C :=
  (acyclicCB_iff_acyclic C).mp h

/-! ## Mapping cone computations -/

lemma shiftSign_one_eq : shiftSign R 1 = -1 := shiftSign_one R

lemma cone_cb {A B : ComplexOf R} (u : A ⟶ B) {i j k : ℤ} (hi : i + 1 = j) (hk : j + 1 = k)
    (hA : CB A j (j+1) (j+1+1)) (hB : CB B i j k) :
    CB (cone u) i j k := by
  subst hi
  subst hk
  intro z hz
  obtain ⟨a, b⟩ := z
  rw [cone_d] at hz
  change (shiftSign R 1 • A.d (i+1+1) (i+1+1+1) a,
    u.f (i+1+1) a + B.d (i+1) (i+1+1) b) = 0 at hz
  rw [shiftSign_one] at hz
  have hz1 : A.d (i+1+1) (i+1+1+1) a = 0 := by
    have h := congrArg Prod.fst hz
    simp only [Prod.fst_zero] at h
    simpa using h
  have hz2 : u.f (i+1+1) a + B.d (i+1) (i+1+1) b = 0 := by
    have h := congrArg Prod.snd hz
    simp only [Prod.snd_zero] at h
    simpa using h
  obtain ⟨a₀, ha₀⟩ := hA a hz1
  have hc : B.d (i+1) (i+1+1) (b + u.f (i+1) a₀) = 0 := by
    rw [map_add]
    have hcomm : B.d (i+1) (i+1+1) (u.f (i+1) a₀) =
        u.f (i+1+1) (A.d (i+1) (i+1+1) a₀) :=
      congrArg (fun f : A.X (i+1) ⟶ B.X (i+1+1) => ConcreteCategory.hom f a₀)
        (u.comm (i+1) (i+1+1))
    have hb : B.d (i+1) (i+1+1) b = - u.f (i+1+1) a :=
      eq_neg_of_add_eq_zero_right hz2
    rw [hcomm, ha₀, hb]
    abel
  obtain ⟨yB, hyB⟩ := hB (b + u.f (i+1) a₀) hc
  refine ⟨(-a₀, yB), ?_⟩
  rw [cone_d]
  change (shiftSign R 1 • A.d (i+1) (i+1+1) (-a₀),
    u.f (i+1) (-a₀) + B.d i (i+1) yB) = (a, b)
  rw [shiftSign_one]
  simp only [Prod.mk.injEq]
  constructor
  · simp [ha₀]
  · have h2 : u.f (i+1) (-a₀) + B.d i (i+1) yB =
        - (u.f (i+1) a₀) + (b + u.f (i+1) a₀) := by
      rw [hyB, map_neg]
    rw [h2]; abel

lemma cone_acyclicCB {A B : ComplexOf R} (u : A ⟶ B) (hA : AcyclicCB A)
    (hB : AcyclicCB B) : AcyclicCB (cone u) := by
  intro i j k hij hjk
  subst hij; subst hjk
  exact cone_cb u (by omega) rfl (hA (i+1) (i+1+1) (i+1+1+1) rfl rfl)
    (hB i (i+1) (i+1+1) rfl rfl)

lemma cone_acyclic {A B : ComplexOf R} (u : A ⟶ B) (hA : Acyclic A)
    (hB : Acyclic B) : Acyclic (cone u) :=
  acyclic_of_acyclicCB (cone_acyclicCB u (acyclicCB_of_acyclic hA) (acyclicCB_of_acyclic hB))

/-! ## Bijective morphisms of modules give isomorphisms -/

def moduleIsoOfBijective {M N : ModuleCat.{0} R} (f : M ⟶ N)
    (hf : Function.Bijective (ConcreteCategory.hom f)) : M ≅ N :=
  (LinearEquiv.ofBijective f.hom hf).toModuleIso

/-! ## The cycle criterion with explicit indices -/

lemma quasi_iff_CB {A B : ComplexOf R} (u : A ⟶ B) :
    isQuasiIso u ↔
      (∀ (i j k : ℤ), i + 1 = j → j + 1 = k →
        ∀ (a : A.X j), A.d j k a = 0 →
          (∃ b : B.X i, B.d i j b = u.f j a) → ∃ a' : A.X i, A.d i j a' = a) ∧
      (∀ (i j k : ℤ), i + 1 = j → j + 1 = k →
        ∀ (b : B.X j), B.d j k b = 0 →
          ∃ a : A.X j, A.d j k a = 0 ∧ ∃ b' : B.X i, u.f j a + B.d i j b' = b) := by
  rw [quasi_iff_cycle_criteria]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j k hij hjk a ha hb => ?_, fun i j k hij hjk b hb => ?_⟩
    · have h : i = j - 1 := by omega
      have ha' : A.d j (j+1) a = 0 := by rw [hjk]; exact ha
      obtain ⟨b, hb⟩ := hb
      have hb' : ∃ b' : B.X (j-1), B.d (j-1) j b' = u.f j a := by
        refine ⟨(B.XIsoOfEq h).hom b, ?_⟩
        have e := congrArg (fun f => f b)
          (HomologicalComplex.XIsoOfEq_hom_comp_d (K := B) h j)
        simp only [ModuleCat.comp_apply] at e
        rw [e]; exact hb
      obtain ⟨a'', ha''⟩ := h1 j a ha' hb'
      refine ⟨(A.XIsoOfEq h).inv a'', ?_⟩
      have e := congrArg (fun f => f ((A.XIsoOfEq h).inv a''))
        (HomologicalComplex.XIsoOfEq_hom_comp_d (K := A) h j)
      simp only [ModuleCat.comp_apply] at e
      have hc : ConcreteCategory.hom (A.XIsoOfEq h).hom ((A.XIsoOfEq h).inv a'') = a'' :=
        Iso.inv_hom_id_apply (A.XIsoOfEq h) a''
      refine e.symm.trans ?_
      rw [hc]
      exact ha''
    · have h : i = j - 1 := by omega
      have hb' : B.d j (j+1) b = 0 := by rw [hjk]; exact hb
      obtain ⟨a, ha, b', hb'⟩ := h2 j b hb'
      refine ⟨a, by rw [← hjk]; exact ha, (B.XIsoOfEq h).inv b', ?_⟩
      have e := congrArg (fun f => f ((B.XIsoOfEq h).inv b'))
        (HomologicalComplex.XIsoOfEq_hom_comp_d (K := B) h j)
      simp only [ModuleCat.comp_apply] at e
      have hc : ConcreteCategory.hom (B.XIsoOfEq h).hom ((B.XIsoOfEq h).inv b') = b' :=
        Iso.inv_hom_id_apply (B.XIsoOfEq h) b'
      have hcalc : ConcreteCategory.hom (B.d i j) ((B.XIsoOfEq h).inv b')
          = ConcreteCategory.hom (B.d (j-1) j) b' :=
        e.symm.trans (congrArg (ConcreteCategory.hom (B.d (j-1) j)) hc)
      rw [hcalc]
      exact hb'
  · rintro ⟨h1, h2⟩
    refine ⟨fun n a ha hb => h1 (n-1) n (n+1) (by omega) (by omega) a ha ?_,
      fun n b hb => h2 (n-1) n (n+1) (by omega) (by omega) b hb⟩
    obtain ⟨b, hb⟩ := hb
    exact ⟨b, hb⟩

/-! ## The inclusion `B → cone u` and the projection `cone u → A[1]` -/

lemma coneIncl_isQuasiIso {A B : ComplexOf R} (u : A ⟶ B) (hA : AcyclicCB A) :
    isQuasiIso (coneIncl u) := by
  rw [quasi_iff_CB]
  constructor
  · intro i j k hij hjk b hb hbd
    subst hij; subst hjk
    obtain ⟨β, hβ⟩ := hbd
    obtain ⟨a', b'⟩ := β
    rw [cone_d] at hβ
    change (shiftSign R 1 • A.d (i+1) (i+1+1) a',
      u.f (i+1) a' + B.d i (i+1) b') = (coneIncl u).f (i+1) b at hβ
    rw [shiftSign_one] at hβ
    rw [coneIncl_apply] at hβ
    simp only [Prod.mk.injEq] at hβ
    obtain ⟨h0a, h0b⟩ := hβ
    have hcyc : A.d (i+1) (i+1+1) a' = 0 := by
      have h := h0a
      simp only [neg_one_smul] at h
      exact neg_eq_zero.mp h
    obtain ⟨a'', ha''⟩ := hA i (i+1) (i+1+1) rfl rfl a' hcyc
    refine ⟨u.f i a'' + b', ?_⟩
    have hcomm : B.d i (i+1) (u.f i a'') = u.f (i+1) (A.d i (i+1) a'') :=
      congrArg (fun f : A.X i ⟶ B.X (i+1) => ConcreteCategory.hom f a'')
        (u.comm i (i+1))
    rw [map_add, hcomm, ha'']
    have hb' : u.f (i+1) a' + B.d i (i+1) b' = b := h0b
    rw [hb']
  · intro i j k hij hjk z hz
    subst hij; subst hjk
    obtain ⟨x, y⟩ := z
    rw [cone_d] at hz
    change (shiftSign R 1 • A.d (i+1+1) (i+1+1+1) x,
      u.f (i+1+1) x + B.d (i+1) (i+1+1) y) = 0 at hz
    rw [shiftSign_one] at hz
    have hz1 : (-1 : R) • A.d (i+1+1) (i+1+1+1) x = 0 := by
      have h := congrArg Prod.fst hz; simpa using h
    have hz2 : u.f (i+1+1) x + B.d (i+1) (i+1+1) y = 0 := by
      have h := congrArg Prod.snd hz; simpa using h
    have hxcyc : A.d (i+1+1) (i+1+1+1) x = 0 := by
      have h := hz1
      simp only [neg_one_smul] at h
      exact neg_eq_zero.mp h
    obtain ⟨x₀, hx₀⟩ := hA (i+1) (i+1+1) (i+1+1+1) rfl rfl x hxcyc
    refine ⟨y + u.f (i+1) x₀, ?_, ⟨(-x₀, 0), ?_⟩⟩
    · have hcomm : B.d (i+1) (i+1+1) (u.f (i+1) x₀) =
          u.f (i+1+1) (A.d (i+1) (i+1+1) x₀) :=
        congrArg (fun f : A.X (i+1) ⟶ B.X (i+1+1) => ConcreteCategory.hom f x₀)
          (u.comm (i+1) (i+1+1))
      rw [map_add, hcomm, hx₀]
      have hy : B.d (i+1) (i+1+1) y = - u.f (i+1+1) x :=
        eq_neg_of_add_eq_zero_right hz2
      rw [hy]; abel
    · rw [cone_d]
      show ((0 : ↥(A.X (i+1+1))), y + u.f (i+1) x₀) +
          (shiftSign R 1 • A.d (i+1) (i+1+1) (-x₀),
            u.f (i+1) (-x₀) + B.d i (i+1) 0) = (x, y)
      rw [shiftSign_one, Prod.mk_add_mk]
      simp only [Prod.mk.injEq]
      constructor
      · simp only [zero_add, neg_one_smul, map_neg, neg_neg]
        exact hx₀
      · simp only [map_neg, map_zero, add_zero]
        abel

lemma coneProj_isQuasiIso {A B : ComplexOf R} (u : A ⟶ B) (hB : AcyclicCB B) :
    isQuasiIso (coneProj u) := by
  rw [quasi_iff_CB]
  constructor
  · intro i j k hij hjk z hz hbd
    subst hij; subst hjk
    obtain ⟨x, y⟩ := z
    rw [cone_d] at hz
    change (shiftSign R 1 • A.d (i+1+1) (i+1+1+1) x,
      u.f (i+1+1) x + B.d (i+1) (i+1+1) y) = 0 at hz
    rw [shiftSign_one] at hz
    have hz2 : u.f (i+1+1) x + B.d (i+1) (i+1+1) y = 0 := by
      have h := congrArg Prod.snd hz; simpa using h
    obtain ⟨w, hw⟩ := hbd
    rw [coneProj_apply] at hw
    have hstep : shiftSign R 1 • ConcreteCategory.hom (A.d (i+1) (i+1+1)) w = x := by
      rw [← shift_d A 1 i (i+1) rfl w]
      exact hw
    have hw' : ConcreteCategory.hom (A.d (i+1) (i+1+1)) w = -x := by
      rw [shiftSign_one] at hstep
      have h : - (ConcreteCategory.hom (A.d (i+1) (i+1+1)) w) = x := by
        simpa using hstep
      exact neg_eq_iff_eq_neg.mp h
    have hcomm : B.d (i+1) (i+1+1) (u.f (i+1) w) =
        u.f (i+1+1) (A.d (i+1) (i+1+1) w) :=
      congrArg (fun f : A.X (i+1) ⟶ B.X (i+1+1) => ConcreteCategory.hom f w)
        (u.comm (i+1) (i+1+1))
    have hy : B.d (i+1) (i+1+1) y = - u.f (i+1+1) x :=
      eq_neg_of_add_eq_zero_right hz2
    have hcycle : B.d (i+1) (i+1+1) (y - u.f (i+1) w) = 0 := by
      rw [map_sub, hcomm, hw', map_neg, hy]
      abel
    obtain ⟨b', hb'⟩ := hB i (i+1) (i+1+1) rfl rfl (y - u.f (i+1) w) hcycle
    refine ⟨(w, b'), ?_⟩
    rw [cone_d]
    change (shiftSign R 1 • A.d (i+1) (i+1+1) w, u.f (i+1) w + B.d i (i+1) b') = (x, y)
    rw [shiftSign_one]
    simp only [Prod.mk.injEq]
    constructor
    · rw [neg_one_smul, hw', neg_neg]
    · rw [hb']; abel
  · intro i j k hij hjk w hw
    subst hij; subst hjk
    have hwcyc : A.d (i+1+1) (i+1+1+1) w = 0 := by
      have h := hw
      rw [shift_d A 1 (i+1) (i+1+1) rfl w, shiftSign_one] at h
      simp only [neg_one_smul] at h
      exact neg_eq_zero.mp h
    have hcc : B.d (i+1+1) (i+1+1+1) (u.f (i+1+1) w) = 0 := by
      have hcomm : B.d (i+1+1) (i+1+1+1) (u.f (i+1+1) w) =
          u.f (i+1+1+1) (A.d (i+1+1) (i+1+1+1) w) :=
        congrArg (fun f : A.X (i+1+1) ⟶ B.X (i+1+1+1) => ConcreteCategory.hom f w)
          (u.comm (i+1+1) (i+1+1+1))
      rw [hcomm, hwcyc, map_zero]
    obtain ⟨y₀, hy₀⟩ := hB (i+1) (i+1+1) (i+1+1+1) rfl rfl (u.f (i+1+1) w) hcc
    refine ⟨(w, -y₀), ?_, ⟨0, ?_⟩⟩
    · rw [cone_d]
      change (shiftSign R 1 • A.d (i+1+1) (i+1+1+1) w,
        u.f (i+1+1) w + B.d (i+1) (i+1+1) (-y₀)) = 0
      rw [shiftSign_one]
      have hc2 : u.f (i+1+1) w + B.d (i+1) (i+1+1) (-y₀) = 0 := by
        rw [map_neg, hy₀]; abel
      rw [hc2]
      simp [hwcyc]
    · rw [coneProj_apply]
      simp

/-! ## Homology isomorphisms for mapping cones -/

def coneInclHomologyIso {A B : ComplexOf R} (u : A ⟶ B) (hA : AcyclicCB A) (m : ℤ) :
    B.homology m ≅ (cone u).homology m :=
  moduleIsoOfBijective (HomologicalComplex.homologyMap (coneIncl u) m)
    ((coneIncl_isQuasiIso u hA) m)

def coneProjHomologyIso {A B : ComplexOf R} (u : A ⟶ B) (hB : AcyclicCB B) (m : ℤ) :
    (cone u).homology m ≅ A.homology (m + 1) :=
  (moduleIsoOfBijective (HomologicalComplex.homologyMap (coneProj u) m)
    ((coneProj_isQuasiIso u hB) m)) ≪≫
    shiftHomologyIso A 1 (shiftSign_one R) m

end ImplicitAtlas.Full.XP.ReliefStalks
