import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Result
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-!
# Homological algebra for the point stalks

Elementwise descriptions of homology, the transfer through `chainRegrade`, the mapping cone,
and the triangular comparison for the signed two-chart arrow.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.PhaseOne
open ImplicitAtlas.Full.HA.Impl.LocalExcision

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

abbrev CC := ChainComplex (ModuleCat.{0} ℚ) ℕ

/-! ### Elementwise homology for an arbitrary complex shape -/

section Generic

variable {ι : Type} {c : ComplexShape ι}

theorem lift_cyc (K : HomologicalComplex (ModuleCat.{0} ℚ) c) (i j : ι) (hj : c.next i = j)
    (x : K.X i) (hx : K.d i j x = 0) : ∃ z : K.cycles i, K.iCycles i z = x := by
  let S := ShortComplex.mk (K.iCycles i) (K.d i j) (K.iCycles_d i j)
  exact (ShortComplex.moduleCat_exact_iff S).mp
    (S.exact_of_f_is_kernel (K.cyclesIsKernel i j hj)) x hx

theorem π_zero (K : HomologicalComplex (ModuleCat.{0} ℚ) c) (h i : ι) (hh : c.prev i = h)
    (z : K.cycles i) : K.homologyπ i z = 0 ↔ ∃ b : K.X h, K.d h i b = K.iCycles i z := by
  let S := ShortComplex.mk (K.toCycles h i) (K.homologyπ i) (K.toCycles_comp_homologyπ h i)
  have hi (b : K.X h) : K.iCycles i (K.toCycles h i b) = K.d h i b :=
    congrArg (fun f : K.X h ⟶ K.X i => f b) (K.toCycles_i h i)
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp
      (S.exact_of_g_is_cokernel (K.homologyIsCokernel h i hh)) z hz
    change K.toCycles h i b = z at hb
    exact ⟨b, by rw [← hb, hi]⟩
  · rintro ⟨b, hb⟩
    have hz : K.toCycles h i b = z :=
      (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles i)) ((hi b).trans hb)
    rw [← hz]
    exact congrArg (fun f : K.X h ⟶ K.homology i => f b) (K.toCycles_comp_homologyπ h i)

theorem cyc_d (K : HomologicalComplex (ModuleCat.{0} ℚ) c) (i j : ι) (z : K.cycles i) :
    K.d i j (K.iCycles i z) = 0 :=
  congrArg (fun g : K.cycles i ⟶ K.X j => g z) (K.iCycles_d i j)

variable {K L : HomologicalComplex (ModuleCat.{0} ℚ) c} (φ : K ⟶ L)

theorem map_π (i : ι) (z : K.cycles i) :
    HomologicalComplex.homologyMap φ i (K.homologyπ i z) =
      L.homologyπ i (HomologicalComplex.cyclesMap φ i z) :=
  congrArg (fun g : K.cycles i ⟶ L.homology i => g z) (HomologicalComplex.homologyπ_naturality φ i)

theorem map_cyc (i : ι) (z : K.cycles i) :
    L.iCycles i (HomologicalComplex.cyclesMap φ i z) = φ.f i (K.iCycles i z) :=
  congrArg (fun g : K.cycles i ⟶ L.X i => g z) (HomologicalComplex.cyclesMap_i φ i)

theorem elt_comm (i j : ι) (x : K.X i) : φ.f j (K.d i j x) = L.d i j (φ.f i x) :=
  (congrArg (fun g : K.X i ⟶ L.X j => g x) (φ.comm i j)).symm

theorem elt_inj (h i j : ι) (hh : c.prev i = h) (hj : c.next i = j)
    (H : Function.Injective (HomologicalComplex.homologyMap φ i))
    (a : K.X i) (ha : K.d i j a = 0) (hb : ∃ b : L.X h, L.d h i b = φ.f i a) :
    ∃ a' : K.X h, K.d h i a' = a := by
  obtain ⟨z, rfl⟩ := lift_cyc K i j hj a ha
  refine (π_zero K h i hh z).mp (H ?_)
  rw [map_zero, map_π, π_zero L h i hh, map_cyc]
  exact hb

theorem elt_surj (h i j : ι) (hh : c.prev i = h) (hj : c.next i = j)
    (H : Function.Surjective (HomologicalComplex.homologyMap φ i))
    (b : L.X i) (hb : L.d i j b = 0) :
    ∃ s : K.X i, K.d i j s = 0 ∧ ∃ w : L.X h, b = φ.f i s + L.d h i w := by
  obtain ⟨y, rfl⟩ := lift_cyc L i j hj b hb
  obtain ⟨a, ha⟩ := H (L.homologyπ i y)
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (K.homologyπ i)) a
  rw [map_π, eq_comm, ← sub_eq_zero, ← map_sub, π_zero L h i hh] at ha
  obtain ⟨w, hw⟩ := ha
  refine ⟨K.iCycles i z, cyc_d K i j z, w, ?_⟩
  rw [hw, map_sub, map_cyc]
  abel

end Generic

/-! ### Chain complexes: exactness and transfer to the regraded complex -/

/-- Every cycle of degree `n` is a boundary. -/
def Ex (K : CC) (n : ℕ) : Prop :=
  ∀ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 → ∃ v : K.X (n+1), K.d (n+1) n v = x

theorem ex_iff (K : CC) (n : ℕ) : Ex K n ↔ IsZero (K.homology n) := by
  constructor
  · intro h
    refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun a b => ?_⟩
    have key : ∀ a : K.homology n, a = 0 := by
      intro a
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi (K.homologyπ n)) a
      exact (homologyπ_eq_zero K n z).mpr (h _ (cyc_d K n _ z))
    rw [key a, key b]
  · intro h x hx
    obtain ⟨z, rfl⟩ := lift_cycle K n x hx
    refine (homologyπ_eq_zero K n z).mp ?_
    exact congrArg (fun g : K.homology n ⟶ K.homology n => g (K.homologyπ n z))
      (h.eq_of_src (𝟙 _) 0)

/-- The homology map is bijective in every degree. -/
def QIso {K L : CC} (φ : K ⟶ L) : Prop :=
  ∀ n, Function.Bijective (HomologicalComplex.homologyMap φ n)

theorem qiso_surj {K L : CC} {φ : K ⟶ L} (h : QIso φ) (n : ℕ) (y : L.X n)
    (hy : L.d n ((ComplexShape.down ℕ).next n) y = 0) :
    ∃ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 ∧
      ∃ w : L.X (n+1), y = φ.f n x + L.d (n+1) n w :=
  elt_surj φ (n+1) n _ (ChainComplex.prev ℕ n) rfl (h n).2 y hy

theorem qiso_inj {K L : CC} {φ : K ⟶ L} (h : QIso φ) (n : ℕ) (x : K.X n)
    (hx : K.d n ((ComplexShape.down ℕ).next n) x = 0) (w : L.X (n+1))
    (hw : L.d (n+1) n w = φ.f n x) : ∃ v : K.X (n+1), K.d (n+1) n v = x :=
  elt_inj φ (n+1) n _ (ChainComplex.prev ℕ n) rfl (h n).1 x hx ⟨w, hw⟩

/-- A complex all of whose chains vanish. -/
def Triv (K : CC) : Prop := ∀ n, ∀ x : K.X n, x = 0

theorem Triv.ex {K : CC} (h : Triv K) (n : ℕ) : Ex K n := fun x _ =>
  ⟨0, by rw [map_zero]; exact (h n x).symm⟩

theorem qiso_triv {K L : CC} (φ : K ⟶ L) (hK : Triv K) (hL : Triv L) : QIso φ := by
  intro n
  refine homology_bijective φ n (fun y _ => ⟨0, map_zero _, 0, ?_⟩) (fun x _ _ => ?_)
  · rw [map_zero, map_zero, sub_zero]
    exact (hL n y).symm
  · exact hK.ex n x (by rw [hK n x, map_zero])

theorem ex_of_qiso {K L : CC} {φ : K ⟶ L} (h : QIso φ) (n : ℕ) (hL : Ex L n) : Ex K n := by
  rw [ex_iff] at hL ⊢
  haveI : IsIso (HomologicalComplex.homologyMap φ n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h n)
  exact hL.of_iso (asIso (HomologicalComplex.homologyMap φ n))

theorem ex_of_qiso' {K L : CC} {φ : K ⟶ L} (h : QIso φ) (n : ℕ) (hK : Ex K n) : Ex L n := by
  rw [ex_iff] at hK ⊢
  haveI : IsIso (HomologicalComplex.homologyMap φ n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h n)
  exact hK.of_iso (asIso (HomologicalComplex.homologyMap φ n)).symm

section Regrade

variable (m : ℤ)

theorem regrade_map_bijective {P Q : CC} (ψ : P ⟶ Q) (j : ℤ)
    (h : ∀ n : ℕ, m - (n : ℤ) = j → Function.Bijective (HomologicalComplex.homologyMap ψ n)) :
    Function.Bijective (HomologicalComplex.homologyMap ((chainRegrade m).map ψ) j) := by
  change Function.Bijective
    (HomologicalComplex.homologyMap (HomologicalComplex.extendMap ψ (chainIndex m)) j)
  by_cases hj : ∃ n : ℕ, (chainIndex m).f n = j
  · obtain ⟨n, hn⟩ := hj
    have nat := HomologicalComplex.extendHomologyIso_hom_naturality ψ (chainIndex m) hn
    haveI : IsIso (HomologicalComplex.homologyMap ψ n) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (h n hn)
    have e : HomologicalComplex.homologyMap (HomologicalComplex.extendMap ψ (chainIndex m)) j =
        (P.extendHomologyIso (chainIndex m) hn).hom ≫ HomologicalComplex.homologyMap ψ n ≫
          (Q.extendHomologyIso (chainIndex m) hn).inv := by
      rw [← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have : IsIso (HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap ψ (chainIndex m)) j) := by
      rw [e]
      infer_instance
    exact (ConcreteCategory.isIso_iff_bijective _).mp this
  · have hP : IsZero ((P.extend (chainIndex m)).homology j) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        (P.extend_exactAt (chainIndex m) j (fun n hn => hj ⟨n, hn⟩))
    have hQ : IsZero ((Q.extend (chainIndex m)).homology j) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        (Q.extend_exactAt (chainIndex m) j (fun n hn => hj ⟨n, hn⟩))
    have : IsIso (HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap ψ (chainIndex m)) j) :=
      ⟨0, hP.eq_of_src _ _, hQ.eq_of_src _ _⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mp this

theorem regrade_exact (P : CC) (j : ℤ) (h : ∀ n : ℕ, m - (n : ℤ) = j → Ex P n) :
    IsZero (((chainRegrade m).obj P).homology j) := by
  change IsZero ((P.extend (chainIndex m)).homology j)
  by_cases hj : ∃ n : ℕ, (chainIndex m).f n = j
  · obtain ⟨n, hn⟩ := hj
    exact ((ex_iff P n).1 (h n hn)).of_iso (P.extendHomologyIso (chainIndex m) hn)
  · exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (P.extend_exactAt (chainIndex m) j (fun n hn => hj ⟨n, hn⟩))

theorem regrade_boundary (P : CC) (h j k : ℤ) (hh : h + 1 = j) (hk : j + 1 = k)
    (H : ∀ n : ℕ, m - (n : ℤ) = j → Ex P n) (a : ((chainRegrade m).obj P).X j)
    (ha : ((chainRegrade m).obj P).d j k a = 0) :
    ∃ a' : ((chainRegrade m).obj P).X h, ((chainRegrade m).obj P).d h j a' = a := by
  have hz := regrade_exact m P j H
  obtain ⟨z, rfl⟩ := lift_cyc ((chainRegrade m).obj P) j k
    (by rw [CochainComplex.next]; exact hk) a ha
  refine (π_zero ((chainRegrade m).obj P) h j (by rw [CochainComplex.prev]; omega) z).mp ?_
  exact congrArg (fun g : ((chainRegrade m).obj P).homology j ⟶
    ((chainRegrade m).obj P).homology j => g (((chainRegrade m).obj P).homologyπ j z))
    (hz.eq_of_src (𝟙 _) 0)

end Regrade

/-! ### Elements of biproducts -/

section Biprod

variable {P Q W : CC} (n : ℕ)

theorem bi_total (x : (P ⊞ Q).X n) :
    (biprod.inl : P ⟶ P ⊞ Q).f n ((biprod.fst : P ⊞ Q ⟶ P).f n x) +
      (biprod.inr : Q ⟶ P ⊞ Q).f n ((biprod.snd : P ⊞ Q ⟶ Q).f n x) = x :=
  congrArg (fun g : P ⊞ Q ⟶ P ⊞ Q => g.f n x) (biprod.total (X := P) (Y := Q))

theorem bi_ext (x y : (P ⊞ Q).X n)
    (h1 : (biprod.fst : P ⊞ Q ⟶ P).f n x = (biprod.fst : P ⊞ Q ⟶ P).f n y)
    (h2 : (biprod.snd : P ⊞ Q ⟶ Q).f n x = (biprod.snd : P ⊞ Q ⟶ Q).f n y) : x = y := by
  rw [← bi_total n x, ← bi_total n y, h1, h2]

@[simp] theorem fst_inl (x : P.X n) :
    (biprod.fst : P ⊞ Q ⟶ P).f n ((biprod.inl : P ⟶ P ⊞ Q).f n x) = x :=
  congrArg (fun g : P ⟶ P => g.f n x) (biprod.inl_fst (X := P) (Y := Q))

@[simp] theorem snd_inl (x : P.X n) :
    (biprod.snd : P ⊞ Q ⟶ Q).f n ((biprod.inl : P ⟶ P ⊞ Q).f n x) = 0 :=
  congrArg (fun g : P ⟶ Q => g.f n x) (biprod.inl_snd (X := P) (Y := Q))

@[simp] theorem fst_inr (x : Q.X n) :
    (biprod.fst : P ⊞ Q ⟶ P).f n ((biprod.inr : Q ⟶ P ⊞ Q).f n x) = 0 :=
  congrArg (fun g : Q ⟶ P => g.f n x) (biprod.inr_fst (X := P) (Y := Q))

@[simp] theorem snd_inr (x : Q.X n) :
    (biprod.snd : P ⊞ Q ⟶ Q).f n ((biprod.inr : Q ⟶ P ⊞ Q).f n x) = x :=
  congrArg (fun g : Q ⟶ Q => g.f n x) (biprod.inr_snd (X := P) (Y := Q))

theorem desc_elt (u : P ⟶ W) (v : Q ⟶ W) (x : (P ⊞ Q).X n) :
    (biprod.desc u v).f n x = u.f n ((biprod.fst : P ⊞ Q ⟶ P).f n x) +
      v.f n ((biprod.snd : P ⊞ Q ⟶ Q).f n x) := by
  have e : biprod.desc u v = biprod.fst ≫ u + biprod.snd ≫ v := by
    apply biprod.hom_ext' <;> simp
  rw [e]
  rfl

theorem fst_lift (u : W ⟶ P) (v : W ⟶ Q) (x : W.X n) :
    (biprod.fst : P ⊞ Q ⟶ P).f n ((biprod.lift u v).f n x) = u.f n x :=
  congrArg (fun g : W ⟶ P => g.f n x) (biprod.lift_fst u v)

theorem snd_lift (u : W ⟶ P) (v : W ⟶ Q) (x : W.X n) :
    (biprod.snd : P ⊞ Q ⟶ Q).f n ((biprod.lift u v).f n x) = v.f n x :=
  congrArg (fun g : W ⟶ Q => g.f n x) (biprod.lift_snd u v)

theorem ex_biprod (hP : Ex P n) (hQ : Ex Q n) : Ex (P ⊞ Q) n := by
  intro x hx
  obtain ⟨v, hv⟩ := hP ((biprod.fst : P ⊞ Q ⟶ P).f n x) (by
    rw [← elt_comm, hx, map_zero])
  obtain ⟨w, hw⟩ := hQ ((biprod.snd : P ⊞ Q ⟶ Q).f n x) (by
    rw [← elt_comm, hx, map_zero])
  refine ⟨(biprod.inl : P ⟶ P ⊞ Q).f (n+1) v + (biprod.inr : Q ⟶ P ⊞ Q).f (n+1) w, ?_⟩
  rw [map_add, ← elt_comm, ← elt_comm, hv, hw]
  exact bi_total n x

end Biprod

/-! ### The signed arrow -/

section Arrow

variable {L M R A B : CC} (U : A ⟶ L) (α : A ⟶ M) (β : B ⟶ M) (V : B ⟶ R)

/-- The signed matrix of (2.3.12) between arbitrary complexes. -/
def arr : A ⊞ B ⟶ L ⊞ (M ⊞ R) :=
  biprod.desc (biprod.lift U (biprod.lift (-α) 0)) (biprod.lift 0 (biprod.lift β (-V)))

variable (n : ℕ)

theorem arr_one (x : (A ⊞ B).X n) :
    (biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f n ((arr U α β V).f n x) =
      U.f n ((biprod.fst : A ⊞ B ⟶ A).f n x) := by
  unfold arr
  rw [desc_elt, map_add, fst_lift, fst_lift]
  change _ + (0 : B.X n ⟶ L.X n) _ = _
  exact add_zero _

theorem arr_two (x : (A ⊞ B).X n) :
    (biprod.fst : M ⊞ R ⟶ M).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n ((arr U α β V).f n x)) =
      -(α.f n ((biprod.fst : A ⊞ B ⟶ A).f n x)) + β.f n ((biprod.snd : A ⊞ B ⟶ B).f n x) := by
  unfold arr
  rw [desc_elt, map_add, map_add, snd_lift, snd_lift, fst_lift, fst_lift]
  rfl

theorem arr_three (x : (A ⊞ B).X n) :
    (biprod.snd : M ⊞ R ⟶ R).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n ((arr U α β V).f n x)) =
      -(V.f n ((biprod.snd : A ⊞ B ⟶ B).f n x)) := by
  unfold arr
  rw [desc_elt, map_add, map_add, snd_lift, snd_lift, snd_lift, snd_lift]
  change (0 : A.X n ⟶ R.X n) _ + _ = _
  exact zero_add _

theorem tri_ext (y z : (L ⊞ (M ⊞ R)).X n)
    (h1 : (biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f n y = (biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f n z)
    (h2 : (biprod.fst : M ⊞ R ⟶ M).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y) =
      (biprod.fst : M ⊞ R ⟶ M).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n z))
    (h3 : (biprod.snd : M ⊞ R ⟶ R).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y) =
      (biprod.snd : M ⊞ R ⟶ R).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n z)) : y = z :=
  bi_ext n y z h1 (bi_ext n _ _ h2 h3)

variable {U α β V}

theorem cyc_map {P Q : CC} (f : P ⟶ Q) {n : ℕ} {x : P.X n}
    (hx : P.d n ((ComplexShape.down ℕ).next n) x = 0) :
    Q.d n ((ComplexShape.down ℕ).next n) (f.f n x) = 0 := by
  rw [← elt_comm, hx, map_zero]

/-- The two-component source injects on homology. -/
theorem arr_inj (hα : QIso α) (hV : QIso V) (x : (A ⊞ B).X n)
    (hx : (A ⊞ B).d n ((ComplexShape.down ℕ).next n) x = 0) (w : (L ⊞ (M ⊞ R)).X (n+1))
    (hw : (L ⊞ (M ⊞ R)).d (n+1) n w = (arr U α β V).f n x) :
    ∃ v : (A ⊞ B).X (n+1), (A ⊞ B).d (n+1) n v = x := by
  have h2 := congrArg (fun y => (biprod.fst : M ⊞ R ⟶ M).f n
    ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y)) hw
  have h3 := congrArg (fun y => (biprod.snd : M ⊞ R ⟶ R).f n
    ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y)) hw
  simp only [elt_comm, arr_two, arr_three] at h2 h3
  have hs1 := cyc_map (biprod.fst : A ⊞ B ⟶ A) hx
  have hs0 := cyc_map (biprod.snd : A ⊞ B ⟶ B) hx
  obtain ⟨σ0, hσ0⟩ := qiso_inj hV n _ hs0 (-((biprod.snd : M ⊞ R ⟶ R).f (n+1)
    ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f (n+1) w))) (by rw [map_neg, h3, neg_neg])
  obtain ⟨σ1, hσ1⟩ := qiso_inj hα n _ hs1
    (β.f (n+1) σ0 - (biprod.fst : M ⊞ R ⟶ M).f (n+1)
      ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f (n+1) w)) (by
      rw [map_sub, h2, ← elt_comm, hσ0]
      abel)
  refine ⟨(biprod.inl : A ⟶ A ⊞ B).f (n+1) σ1 + (biprod.inr : B ⟶ A ⊞ B).f (n+1) σ0, ?_⟩
  rw [map_add, ← elt_comm, ← elt_comm, hσ1, hσ0]
  exact bi_total n x

/-- Left comparison: `L ⊕ (A ⊕ B) → L ⊕ M ⊕ R`. -/
def psiL : L ⊞ (A ⊞ B) ⟶ L ⊞ (M ⊞ R) := biprod.desc biprod.inl (arr U α β V)

/-- Right comparison: `R ⊕ (A ⊕ B) → L ⊕ M ⊕ R`. -/
def psiR : R ⊞ (A ⊞ B) ⟶ L ⊞ (M ⊞ R) := biprod.desc (biprod.inr ≫ biprod.inr) (arr U α β V)

theorem qiso_psiL (hα : QIso α) (hV : QIso V) : QIso (psiL (U := U) (α := α) (β := β) (V := V)) := by
  intro n
  refine homology_bijective _ n (fun y hy => ?_) (fun x hx hw => ?_)
  · have c1 := cyc_map (biprod.fst : L ⊞ (M ⊞ R) ⟶ L) hy
    have c2 := cyc_map (biprod.fst : M ⊞ R ⟶ M) (cyc_map (biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R) hy)
    have c3 := cyc_map (biprod.snd : M ⊞ R ⟶ R) (cyc_map (biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R) hy)
    set l0 := (biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f n y with hl0
    set μ := (biprod.fst : M ⊞ R ⟶ M).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y) with hμ
    set ρ := (biprod.snd : M ⊞ R ⟶ R).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y) with hρ
    obtain ⟨t, ht, w1, hw1⟩ := qiso_surj hV n ρ c3
    have cμ : M.d n ((ComplexShape.down ℕ).next n) (-(μ - β.f n (-t))) = 0 := by
      rw [map_neg, map_sub, c2, cyc_map β (by rw [map_neg, ht, neg_zero]), sub_zero, neg_zero]
    obtain ⟨s1, hs1, w2, hw2⟩ := qiso_surj hα n _ cμ
    set s : (A ⊞ B).X n := (biprod.inl : A ⟶ A ⊞ B).f n s1 + (biprod.inr : B ⟶ A ⊞ B).f n (-t)
      with hs
    have cs : (A ⊞ B).d n ((ComplexShape.down ℕ).next n) s = 0 := by
      rw [hs, map_add, cyc_map biprod.inl hs1, cyc_map biprod.inr (by rw [map_neg, ht, neg_zero]),
        add_zero]
    have s_fst : (biprod.fst : A ⊞ B ⟶ A).f n s = s1 := by
      rw [hs, map_add, fst_inl, fst_inr, add_zero]
    have s_snd : (biprod.snd : A ⊞ B ⟶ B).f n s = -t := by
      rw [hs, map_add, snd_inl, snd_inr, zero_add]
    set x : (L ⊞ (A ⊞ B)).X n := (biprod.inl : L ⟶ L ⊞ (A ⊞ B)).f n (l0 - U.f n s1) +
      (biprod.inr : A ⊞ B ⟶ L ⊞ (A ⊞ B)).f n s with hxdef
    have cx : (L ⊞ (A ⊞ B)).d n ((ComplexShape.down ℕ).next n) x = 0 := by
      rw [hxdef, map_add, cyc_map biprod.inl (by rw [map_sub, c1, cyc_map U hs1, sub_zero]),
        cyc_map biprod.inr cs, add_zero]
    have hx : (psiL (U := U) (α := α) (β := β) (V := V)).f n x =
        (biprod.inl : L ⟶ L ⊞ (M ⊞ R)).f n (l0 - U.f n s1) + (arr U α β V).f n s := by
      rw [psiL, desc_elt, hxdef]
      simp only [map_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]
    set w : (L ⊞ (M ⊞ R)).X (n+1) := (biprod.inr : M ⊞ R ⟶ L ⊞ (M ⊞ R)).f (n+1)
      ((biprod.inl : M ⟶ M ⊞ R).f (n+1) (-w2) + (biprod.inr : R ⟶ M ⊞ R).f (n+1) w1) with hwdef
    refine ⟨x, cx, w, ?_⟩
    have dw : (L ⊞ (M ⊞ R)).d (n+1) n w = (biprod.inr : M ⊞ R ⟶ L ⊞ (M ⊞ R)).f n
        ((biprod.inl : M ⟶ M ⊞ R).f n (-(M.d (n+1) n w2)) +
          (biprod.inr : R ⟶ M ⊞ R).f n (R.d (n+1) n w1)) := by
      rw [hwdef, ← elt_comm, map_add, ← elt_comm, ← elt_comm, map_neg]
    rw [dw, hx, eq_sub_iff_add_eq]
    refine tri_ext n _ _ ?_ ?_ ?_
    · simp only [map_add, fst_inr, fst_inl, arr_one, s_fst, zero_add, sub_add_cancel]
      exact hl0
    · simp only [map_add, snd_inr, snd_inl, fst_inr, fst_inl, arr_two, s_fst, s_snd, add_zero,
        zero_add]
      have e : M.d (n+1) n w2 = -(μ - β.f n (-t)) - α.f n s1 :=
        eq_sub_of_add_eq' hw2.symm
      rw [← hμ, e]
      abel
    · simp only [map_add, snd_inr, snd_inl, fst_inr, fst_inl, arr_three, s_snd, add_zero,
        zero_add, map_neg, neg_neg]
      rw [← hρ, hw1, add_comm]
      simp
  · obtain ⟨w, hw⟩ := hw
    have cl := cyc_map (biprod.fst : L ⊞ (A ⊞ B) ⟶ L) hx
    have cs := cyc_map (biprod.snd : L ⊞ (A ⊞ B) ⟶ A ⊞ B) hx
    set l0 := (biprod.fst : L ⊞ (A ⊞ B) ⟶ L).f n x with hl0
    set s := (biprod.snd : L ⊞ (A ⊞ B) ⟶ A ⊞ B).f n x with hs
    have e : (L ⊞ (M ⊞ R)).d (n+1) n w =
        (biprod.inl : L ⟶ L ⊞ (M ⊞ R)).f n l0 + (arr U α β V).f n s := by
      rw [hw, psiL, desc_elt]
    have h2 := congrArg (fun y => (biprod.fst : M ⊞ R ⟶ M).f n
      ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y)) e
    have h3 := congrArg (fun y => (biprod.snd : M ⊞ R ⟶ R).f n
      ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y)) e
    have h1 := congrArg (fun y => (biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f n y) e
    simp only [elt_comm, map_add, fst_inl, snd_inl, map_zero, zero_add, arr_one, arr_two,
      arr_three] at h1 h2 h3
    have hs1 := cyc_map (biprod.fst : A ⊞ B ⟶ A) cs
    have hs0 := cyc_map (biprod.snd : A ⊞ B ⟶ B) cs
    obtain ⟨σ0, hσ0⟩ := qiso_inj hV n _ hs0 (-((biprod.snd : M ⊞ R ⟶ R).f (n+1)
      ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f (n+1) w))) (by rw [map_neg, h3, neg_neg])
    obtain ⟨σ1, hσ1⟩ := qiso_inj hα n _ hs1
      (β.f (n+1) σ0 - (biprod.fst : M ⊞ R ⟶ M).f (n+1)
        ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f (n+1) w)) (by
        rw [map_sub, h2, ← elt_comm, hσ0]
        abel)
    refine ⟨(biprod.inl : L ⟶ L ⊞ (A ⊞ B)).f (n+1)
      ((biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f (n+1) w - U.f (n+1) σ1) +
      (biprod.inr : A ⊞ B ⟶ L ⊞ (A ⊞ B)).f (n+1)
        ((biprod.inl : A ⟶ A ⊞ B).f (n+1) σ1 + (biprod.inr : B ⟶ A ⊞ B).f (n+1) σ0), ?_⟩
    have d1 : L.d (n+1) n ((biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f (n+1) w - U.f (n+1) σ1) = l0 := by
      rw [map_sub, h1, ← elt_comm, hσ1]
      abel
    have d2 : (A ⊞ B).d (n+1) n
        ((biprod.inl : A ⟶ A ⊞ B).f (n+1) σ1 + (biprod.inr : B ⟶ A ⊞ B).f (n+1) σ0) = s := by
      rw [map_add, ← elt_comm, ← elt_comm, hσ1, hσ0]
      exact bi_total n s
    rw [map_add, ← elt_comm, ← elt_comm, d1, d2]
    exact bi_total n x

theorem qiso_psiR (hU : QIso U) (hβ : QIso β) : QIso (psiR (U := U) (α := α) (β := β) (V := V)) := by
  intro n
  refine homology_bijective _ n (fun y hy => ?_) (fun x hx hw => ?_)
  · have c1 := cyc_map (biprod.fst : L ⊞ (M ⊞ R) ⟶ L) hy
    have c2 := cyc_map (biprod.fst : M ⊞ R ⟶ M) (cyc_map (biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R) hy)
    have c3 := cyc_map (biprod.snd : M ⊞ R ⟶ R) (cyc_map (biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R) hy)
    set l0 := (biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f n y with hl0
    set μ := (biprod.fst : M ⊞ R ⟶ M).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y) with hμ
    set ρ := (biprod.snd : M ⊞ R ⟶ R).f n ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y) with hρ
    obtain ⟨s1, hs1, w1, hw1⟩ := qiso_surj hU n l0 c1
    have cμ : M.d n ((ComplexShape.down ℕ).next n) (μ + α.f n s1) = 0 := by
      rw [map_add, c2, cyc_map α hs1, add_zero]
    obtain ⟨s0, hs0, w2, hw2⟩ := qiso_surj hβ n _ cμ
    set s : (A ⊞ B).X n := (biprod.inl : A ⟶ A ⊞ B).f n s1 + (biprod.inr : B ⟶ A ⊞ B).f n s0
      with hs
    have cs : (A ⊞ B).d n ((ComplexShape.down ℕ).next n) s = 0 := by
      rw [hs, map_add, cyc_map biprod.inl hs1, cyc_map biprod.inr hs0, add_zero]
    have s_fst : (biprod.fst : A ⊞ B ⟶ A).f n s = s1 := by
      rw [hs, map_add, fst_inl, fst_inr, add_zero]
    have s_snd : (biprod.snd : A ⊞ B ⟶ B).f n s = s0 := by
      rw [hs, map_add, snd_inl, snd_inr, zero_add]
    set x : (R ⊞ (A ⊞ B)).X n := (biprod.inl : R ⟶ R ⊞ (A ⊞ B)).f n (ρ + V.f n s0) +
      (biprod.inr : A ⊞ B ⟶ R ⊞ (A ⊞ B)).f n s with hxdef
    have cx : (R ⊞ (A ⊞ B)).d n ((ComplexShape.down ℕ).next n) x = 0 := by
      rw [hxdef, map_add, cyc_map biprod.inl (by rw [map_add, c3, cyc_map V hs0, add_zero]),
        cyc_map biprod.inr cs, add_zero]
    have hx : (psiR (U := U) (α := α) (β := β) (V := V)).f n x =
        (biprod.inr : M ⊞ R ⟶ L ⊞ (M ⊞ R)).f n
          ((biprod.inr : R ⟶ M ⊞ R).f n (ρ + V.f n s0)) + (arr U α β V).f n s := by
      rw [psiR, desc_elt, hxdef]
      simp only [map_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]
      rfl
    set w : (L ⊞ (M ⊞ R)).X (n+1) := (biprod.inl : L ⟶ L ⊞ (M ⊞ R)).f (n+1) w1 +
      (biprod.inr : M ⊞ R ⟶ L ⊞ (M ⊞ R)).f (n+1) ((biprod.inl : M ⟶ M ⊞ R).f (n+1) w2) with hwdef
    refine ⟨x, cx, w, ?_⟩
    have dw : (L ⊞ (M ⊞ R)).d (n+1) n w =
        (biprod.inl : L ⟶ L ⊞ (M ⊞ R)).f n (L.d (n+1) n w1) +
        (biprod.inr : M ⊞ R ⟶ L ⊞ (M ⊞ R)).f n
          ((biprod.inl : M ⟶ M ⊞ R).f n (M.d (n+1) n w2)) := by
      rw [hwdef, map_add, ← elt_comm, ← elt_comm, ← elt_comm]
    rw [dw, hx, eq_sub_iff_add_eq]
    refine tri_ext n _ _ ?_ ?_ ?_
    · simp only [map_add, fst_inr, fst_inl, arr_one, s_fst, zero_add, add_zero]
      rw [← hl0, hw1, add_comm]
    · simp only [map_add, snd_inr, snd_inl, fst_inr, fst_inl, arr_two, s_fst, s_snd, add_zero,
        zero_add, map_zero]
      have e : M.d (n+1) n w2 = μ + α.f n s1 - β.f n s0 := eq_sub_of_add_eq' hw2.symm
      rw [← hμ, e]
      abel
    · simp only [map_add, snd_inr, snd_inl, fst_inr, fst_inl, arr_three, s_snd, add_zero,
        zero_add, map_zero]
      rw [← hρ, add_neg_cancel_right]
  · obtain ⟨w, hw⟩ := hw
    have cr := cyc_map (biprod.fst : R ⊞ (A ⊞ B) ⟶ R) hx
    have cs := cyc_map (biprod.snd : R ⊞ (A ⊞ B) ⟶ A ⊞ B) hx
    set r0 := (biprod.fst : R ⊞ (A ⊞ B) ⟶ R).f n x with hr0
    set s := (biprod.snd : R ⊞ (A ⊞ B) ⟶ A ⊞ B).f n x with hs
    have e : (L ⊞ (M ⊞ R)).d (n+1) n w =
        (biprod.inr : M ⊞ R ⟶ L ⊞ (M ⊞ R)).f n ((biprod.inr : R ⟶ M ⊞ R).f n r0) +
          (arr U α β V).f n s := by
      rw [hw, psiR, desc_elt]
      rfl
    have h1 := congrArg (fun y => (biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f n y) e
    have h2 := congrArg (fun y => (biprod.fst : M ⊞ R ⟶ M).f n
      ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y)) e
    have h3 := congrArg (fun y => (biprod.snd : M ⊞ R ⟶ R).f n
      ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f n y)) e
    simp only [elt_comm, map_add, fst_inl, snd_inl, fst_inr, snd_inr, map_zero, zero_add, arr_one,
      arr_two, arr_three] at h1 h2 h3
    have hs1 := cyc_map (biprod.fst : A ⊞ B ⟶ A) cs
    have hs0 := cyc_map (biprod.snd : A ⊞ B ⟶ B) cs
    obtain ⟨σ1, hσ1⟩ := qiso_inj hU n _ hs1
      ((biprod.fst : L ⊞ (M ⊞ R) ⟶ L).f (n+1) w) h1
    obtain ⟨σ0, hσ0⟩ := qiso_inj hβ n _ hs0
      ((biprod.fst : M ⊞ R ⟶ M).f (n+1)
        ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f (n+1) w) + α.f (n+1) σ1) (by
        rw [map_add, h2, ← elt_comm, hσ1]
        abel)
    refine ⟨(biprod.inl : R ⟶ R ⊞ (A ⊞ B)).f (n+1)
      ((biprod.snd : M ⊞ R ⟶ R).f (n+1)
        ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f (n+1) w) + V.f (n+1) σ0) +
      (biprod.inr : A ⊞ B ⟶ R ⊞ (A ⊞ B)).f (n+1)
        ((biprod.inl : A ⟶ A ⊞ B).f (n+1) σ1 + (biprod.inr : B ⟶ A ⊞ B).f (n+1) σ0), ?_⟩
    have d1 : R.d (n+1) n ((biprod.snd : M ⊞ R ⟶ R).f (n+1)
        ((biprod.snd : L ⊞ (M ⊞ R) ⟶ M ⊞ R).f (n+1) w) + V.f (n+1) σ0) = r0 := by
      rw [map_add, h3, ← elt_comm, hσ0]
      abel
    have d2 : (A ⊞ B).d (n+1) n
        ((biprod.inl : A ⟶ A ⊞ B).f (n+1) σ1 + (biprod.inr : B ⟶ A ⊞ B).f (n+1) σ0) = s := by
      rw [map_add, ← elt_comm, ← elt_comm, hσ1, hσ0]
      exact bi_total n s
    rw [map_add, ← elt_comm, ← elt_comm, d1, d2]
    exact bi_total n x

end Arrow

end ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

end
