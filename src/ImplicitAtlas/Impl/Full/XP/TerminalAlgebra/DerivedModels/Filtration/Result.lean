import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Bounded.Result

/-!
Pardon, arXiv:1309.2370v6, proof of Lemma A.9.12 (Spaltenstein [Spa88, p.131, 2.8 Corollary]):
a complex with a well-ordered continuous exhaustive filtration whose successive quotients are
bounded above complexes of free modules is K-projective.

Null homotopies of the restrictions of `f : P ⟶ D` to the stages are built by transfinite
recursion so that each extends all earlier ones.  At a successor the remaining chain map factors
through the quotient complex, which is K-projective by the bounded above case.  At a limit, and
for the whole complex, the compatible homotopies are glued along the directed union.
-/

noncomputable section

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

universe u

namespace ImplicitAtlas.Full.DR.Filtration

variable {R : Type} [CommRing R]

/-- Compatible linear maps on a chain of submodules glue on any submodule of their union. -/
theorem glue_chain {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ι : Type*} [LinearOrder ι] (S : ι → Submodule R M) (hmono : ∀ ⦃j k⦄, j ≤ k → S j ≤ S k)
    (T : Submodule R M) (s : Set ι) (hT : T ≤ ⨆ j ∈ s, S j) (φ : ∀ j, j ∈ s → S j →ₗ[R] N)
    (compat : ∀ (j k) (hj : j ∈ s) (hk : k ∈ s) (hjk : j ≤ k) (x : S j),
      φ k hk ⟨x.1, hmono hjk x.2⟩ = φ j hj x) :
    ∃ ψ : T →ₗ[R] N, ∀ (j) (hj : j ∈ s) (x : T) (hx : x.1 ∈ S j), ψ x = φ j hj ⟨x.1, hx⟩ := by
  by_cases hs : s.Nonempty
  · have : Nonempty s := hs.to_subtype
    have mem : ∀ x : T, ∃ j : s, x.1 ∈ S j.1 := by
      intro x
      have h1 : x.1 ∈ ⨆ j : s, S j.1 := by
        have h2 := hT x.2
        rwa [iSup_subtype'] at h2
      exact (Submodule.mem_iSup_of_directed (fun j : s => S j.1)
        (Monotone.directed_le fun a b hab => hmono hab)).1 h1
    choose c hc using mem
    have key : ∀ (x : T) (j) (hj : j ∈ s) (hx : x.1 ∈ S j),
        φ (c x).1 (c x).2 ⟨x.1, hc x⟩ = φ j hj ⟨x.1, hx⟩ := by
      intro x j hj hx
      rcases le_total (c x).1 j with h | h
      · exact (compat _ _ (c x).2 hj h ⟨x.1, hc x⟩).symm
      · exact compat _ _ hj (c x).2 h ⟨x.1, hx⟩
    refine ⟨{ toFun := fun x => φ (c x).1 (c x).2 ⟨x.1, hc x⟩, map_add' := ?_, map_smul' := ?_ },
      fun j hj x hx => key x j hj hx⟩
    · intro x y
      obtain ⟨m, hm, hx, hy⟩ : ∃ m, m ∈ s ∧ x.1 ∈ S m ∧ y.1 ∈ S m := by
        rcases le_total (c x).1 (c y).1 with h | h
        · exact ⟨(c y).1, (c y).2, hmono h (hc x), hc y⟩
        · exact ⟨(c x).1, (c x).2, hc x, hmono h (hc y)⟩
      have hxy : (x + y).1 ∈ S m := add_mem hx hy
      dsimp only
      rw [key (x + y) m hm hxy, key x m hm hx, key y m hm hy, ← map_add]
      rfl
    · intro r x
      have hrx : (r • x).1 ∈ S (c x).1 := Submodule.smul_mem _ r (hc x)
      dsimp only
      rw [key (r • x) _ (c x).2 hrx, RingHom.id_apply, ← map_smul]
      rfl
  · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ hs⟩

variable {P D : Cochains R} {I : Type u} [LinearOrder I] [WellFoundedLT I] [OrderBot I]
  (F : WellOrderedFiltration P I) (f : P ⟶ D)

/-- The differential of the `i`-th subcomplex. -/
def dSub (i : I) (a : ℤ) : F.sub i a →ₗ[R] F.sub i (a + 1) :=
  ((P.d a (a + 1)).hom ∘ₗ (F.sub i a).subtype).codRestrict (F.sub i (a + 1))
    (fun x => F.d_mem i a x.1 x.2)

/-- Candidate homotopy components on the `i`-th stage. -/
abbrev StageFamily (D : Cochains R) (i : I) := ∀ a b : ℤ, F.sub i a →ₗ[R] D.X b

/-- The components form a null homotopy of `f` on the `i`-th stage. -/
def Solves (i : I) (h : StageFamily F D i) : Prop :=
  ∀ (a : ℤ) (x : F.sub i a),
    f.f a x.1 = D.d (a - 1) a (h a (a - 1) x) + h (a + 1) a (dSub F i a x)

/-- `h'` restricts to `h` on an earlier stage. -/
def Extends {k i : I} (hki : k ≤ i) (h' : StageFamily F D i) (h : StageFamily F D k) : Prop :=
  ∀ (a b : ℤ) (x : F.sub k a), h' a b ⟨x.1, F.mono hki a x.2⟩ = h a b x

/-- Extension over a successor step. -/
theorem successor_step (hq : F.FreeBoundedQuotients)
    (hD : ∀ i : ℤ, Subsingleton ↥(D.homology i)) {i j : I} (hji : j ⋖ i)
    (h : StageFamily F D j) (hh : Solves F f j h) :
    ∃ h' : StageFamily F D i, Solves F f i h' ∧ Extends F hji.le h' h := by
  let S : ∀ a, Submodule R (F.sub i a) := fun a => (F.sub j a).comap (F.sub i a).subtype
  have hfree : ∀ a, Module.Free R (F.sub i a ⧸ S a) := (hq i j hji).1
  obtain ⟨N, hN⟩ := (hq i j hji).2
  have hsec : ∀ a, ∃ s : (F.sub i a ⧸ S a) →ₗ[R] F.sub i a, (S a).mkQ ∘ₗ s = LinearMap.id := by
    intro a
    have := hfree a
    exact Module.projective_lifting_property (S a).mkQ LinearMap.id (Submodule.mkQ_surjective _)
  choose s hs using hsec
  have hmem : ∀ a (x : F.sub i a), (x - s a ((S a).mkQ x)).1 ∈ F.sub j a := by
    intro a x
    have h0 : (S a).mkQ (x - s a ((S a).mkQ x)) = 0 := by
      have h1 := LinearMap.congr_fun (hs a) ((S a).mkQ x)
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
      rw [map_sub, h1, sub_self]
    exact (Submodule.Quotient.mk_eq_zero (S a)).1 h0
  let π : ∀ a, F.sub i a →ₗ[R] F.sub j a := fun a =>
    LinearMap.codRestrict (F.sub j a)
      ((F.sub i a).subtype ∘ₗ (LinearMap.id - s a ∘ₗ (S a).mkQ))
      (fun x => by simpa using hmem a x)
  have hπ : ∀ a (x : F.sub i a) (hx : x.1 ∈ F.sub j a), π a x = ⟨x.1, hx⟩ := by
    intro a x hx
    apply Subtype.ext
    have h0 : (S a).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
    show (x - s a ((S a).mkQ x)).1 = x.1
    rw [h0, map_zero, sub_zero]
  let H : ∀ a b : ℤ, F.sub i a →ₗ[R] D.X b := fun a b => h a b ∘ₗ π a
  let g : ∀ a : ℤ, F.sub i a →ₗ[R] D.X a := fun a =>
    (f.f a).hom ∘ₗ (F.sub i a).subtype - (D.d (a - 1) a).hom ∘ₗ H a (a - 1) -
      H (a + 1) a ∘ₗ dSub F i a
  have g_apply : ∀ a (x : F.sub i a), g a x =
      f.f a x.1 - D.d (a - 1) a (H a (a - 1) x) - H (a + 1) a (dSub F i a x) := fun _ _ => rfl
  have hdmem : ∀ a (x : F.sub i a), x ∈ S a → dSub F i a x ∈ S (a + 1) :=
    fun a x hx => F.d_mem j a x.1 hx
  have g_zero : ∀ a (x : F.sub i a), x ∈ S a → g a x = 0 := by
    intro a x hx
    have hx' : x.1 ∈ F.sub j a := hx
    have hdx : (dSub F i a x).1 ∈ F.sub j (a + 1) := hdmem a x hx
    have e : f.f a x.1 = D.d (a - 1) a (h a (a - 1) ⟨x.1, hx'⟩) +
        h (a + 1) a ⟨(dSub F i a x).1, hdx⟩ := hh a ⟨x.1, hx'⟩
    have e1 : H a (a - 1) x = h a (a - 1) ⟨x.1, hx'⟩ := congrArg (h a (a - 1)) (hπ a x hx')
    have e2 : H (a + 1) a (dSub F i a x) = h (a + 1) a ⟨(dSub F i a x).1, hdx⟩ :=
      congrArg (h (a + 1) a) (hπ (a + 1) _ hdx)
    rw [g_apply, e1, e2, e]
    abel
  have dd : ∀ a (x : F.sub i a), dSub F i (a + 1) (dSub F i a x) = 0 := by
    intro a x
    apply Subtype.ext
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (P.d_comp_d a (a + 1) (a + 1 + 1))) x.1
  have g_chain : ∀ a (x : F.sub i a), D.d a (a + 1) (g a x) = g (a + 1) (dSub F i a x) := by
    intro a x
    have hcomm : D.d a (a + 1) (f.f a x.1) = f.f (a + 1) (P.d a (a + 1) x.1) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm a (a + 1))) x.1
    have hdd : ∀ y : D.X (a - 1), D.d a (a + 1) (D.d (a - 1) a y) = 0 := fun y =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (D.d_comp_d (a - 1) a (a + 1))) y
    have htr : ∀ c : ℤ, c = a → ∀ y : F.sub i (a + 1),
        D.d c (a + 1) (H (a + 1) c y) = D.d a (a + 1) (H (a + 1) a y) := by
      rintro c rfl y
      rfl
    rw [g_apply, g_apply, map_sub, map_sub, hdd, hcomm, htr (a + 1 - 1) (by ring), dd, map_zero,
      sub_zero, sub_zero]
    rfl
  let gQ : ∀ a, (F.sub i a ⧸ S a) →ₗ[R] D.X a := fun a =>
    (S a).liftQ (g a) (fun x hx => LinearMap.mem_ker.2 (g_zero a x hx))
  let dQ : ∀ a, (F.sub i a ⧸ S a) →ₗ[R] (F.sub i (a + 1) ⧸ S (a + 1)) := fun a =>
    (S a).mapQ (S (a + 1)) (dSub F i a) (fun x hx => hdmem a x hx)
  have dQ_sq : ∀ a, ModuleCat.ofHom (dQ a) ≫ ModuleCat.ofHom (dQ (a + 1)) = 0 := by
    intro a
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro x
    show Submodule.Quotient.mk (dSub F i (a + 1) (dSub F i a x)) = 0
    rw [dd]
    rfl
  let Q : Cochains R := CochainComplex.of (fun a => ModuleCat.of R (F.sub i a ⧸ S a))
    (fun a => ModuleCat.ofHom (dQ a)) dQ_sq
  have Qd : ∀ a, Q.d a (a + 1) = ModuleCat.ofHom (dQ a) := fun a => by
    simp only [Q, CochainComplex.of_d]
  let G : Q ⟶ D :=
    { f := fun a => ModuleCat.ofHom (gQ a)
      comm' := by
        intro a b hab
        obtain rfl : a + 1 = b := hab
        rw [Qd]
        apply ModuleCat.hom_ext
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro x
        exact g_chain a x }
  have hK : isKProjective Q := by
    refine Bounded.bounded_main R Q ⟨N, fun n hn => hN n hn⟩ (fun n => ?_)
    have := hfree n
    exact (Module.Projective.of_free : Module.Projective R (F.sub i n ⧸ S n))
  obtain ⟨k, hk⟩ := hK D hD G
  let kQ : ∀ a b : ℤ, (F.sub i a ⧸ S a) →ₗ[R] D.X b := fun a b => k a b
  refine ⟨fun a b => H a b + kQ a b ∘ₗ (S a).mkQ, ?_, ?_⟩
  · intro a x
    have e : g a x = D.d (a - 1) a (kQ a (a - 1) ((S a).mkQ x)) +
        kQ (a + 1) a ((S (a + 1)).mkQ (dSub F i a x)) := by
      have h1 := hk a ((S a).mkQ x)
      rw [Qd] at h1
      exact h1
    show f.f a x.1 = D.d (a - 1) a (H a (a - 1) x + kQ a (a - 1) ((S a).mkQ x)) +
      (H (a + 1) a (dSub F i a x) + kQ (a + 1) a ((S (a + 1)).mkQ (dSub F i a x)))
    rw [g_apply, sub_sub, sub_eq_iff_eq_add] at e
    rw [map_add, e]
    abel
  · intro a b x
    have hx : (⟨x.1, F.mono hji.le a x.2⟩ : F.sub i a).1 ∈ F.sub j a := x.2
    have h0 : (S a).mkQ ⟨x.1, F.mono hji.le a x.2⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hx
    have h1 : H a b ⟨x.1, F.mono hji.le a x.2⟩ = h a b x := congrArg (h a b) (hπ a _ hx)
    have h2 : kQ a b ((S a).mkQ ⟨x.1, F.mono hji.le a x.2⟩) = 0 := by
      rw [h0, map_zero]
    show H a b ⟨x.1, _⟩ + kQ a b ((S a).mkQ ⟨x.1, _⟩) = h a b x
    rw [h1, h2, add_zero]

/-- Gluing at a stage without a predecessor. -/
theorem limit_step (i : I) (hlim : ¬ ∃ j, j ⋖ i) (Φ : ∀ j, j < i → StageFamily F D j)
    (hΦ : ∀ j hj, Solves F f j (Φ j hj))
    (hc : ∀ (j k) (hj : j < i) (hk : k < i) (hjk : j < k), Extends F hjk.le (Φ k hk) (Φ j hj)) :
    ∃ h' : StageFamily F D i, Solves F f i h' ∧ ∀ j (hj : j < i), Extends F hj.le h' (Φ j hj) := by
  have glue : ∀ a b : ℤ, ∃ ψ : F.sub i a →ₗ[R] D.X b,
      ∀ (j) (hj : j < i) (x : F.sub i a) (hx : x.1 ∈ F.sub j a), ψ x = Φ j hj a b ⟨x.1, hx⟩ := by
    intro a b
    refine glue_chain (fun j => F.sub j a) (fun j k h => F.mono h a) (F.sub i a) (Set.Iio i)
      (F.limit_eq i hlim a).le (fun j hj => Φ j hj a b) ?_
    intro j k hj hk hjk x
    rcases eq_or_lt_of_le hjk with rfl | h
    · rfl
    · exact hc j k hj hk h a b x
  choose ψ hψ using glue
  refine ⟨ψ, ?_, fun j hj a b x => hψ a b j hj ⟨x.1, F.mono hj.le a x.2⟩ x.2⟩
  intro a x
  by_cases hne : ∃ j, j < i
  · obtain ⟨j, hj, hx⟩ : ∃ j, j < i ∧ x.1 ∈ F.sub j a := by
      have : Nonempty {j // j < i} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have h1 : x.1 ∈ ⨆ j : {j // j < i}, F.sub j.1 a := by
        have h2 := (F.limit_eq i hlim a).le x.2
        rwa [iSup_subtype'] at h2
      obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed (fun j : {j // j < i} => F.sub j.1 a)
        (Monotone.directed_le fun p q h => F.mono h a)).1 h1
      exact ⟨j.1, j.2, hj⟩
    have hdx : (dSub F i a x).1 ∈ F.sub j (a + 1) := F.d_mem j a x.1 hx
    rw [hψ a (a - 1) j hj x hx, hψ (a + 1) a j hj (dSub F i a x) hdx]
    exact hΦ j hj a ⟨x.1, hx⟩
  · have h0 : F.sub i a = ⊥ := by
      rw [F.limit_eq i hlim a]
      exact le_antisymm (iSup₂_le fun j hj => absurd ⟨j, hj⟩ hne) bot_le
    have hx : x.1 ∈ (⊥ : Submodule R (P.X a)) := h0 ▸ x.2
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot R).1 hx)
    rw [hx0]
    simp

open Classical in
/-- The homotopies chosen by transfinite recursion. -/
def stage (i : I) : StageFamily F D i :=
  (wellFounded_lt (α := I)).fix (C := fun i => StageFamily F D i)
    (fun i ih =>
      if e : ∃ h : StageFamily F D i, Solves F f i h ∧ ∀ j (hj : j < i), Extends F hj.le h (ih j hj)
      then e.choose else 0) i

theorem stage_spec (hq : F.FreeBoundedQuotients) (hD : ∀ i : ℤ, Subsingleton ↥(D.homology i))
    (i : I) : Solves F f i (stage F f i) ∧
      ∀ j (hj : j < i), Extends F hj.le (stage F f i) (stage F f j) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ex : ∃ h : StageFamily F D i, Solves F f i h ∧
        ∀ j (hj : j < i), Extends F hj.le h (stage F f j) := by
      by_cases hs : ∃ j, j ⋖ i
      · obtain ⟨j, hji⟩ := hs
        obtain ⟨h', hh', he⟩ := successor_step F f hq hD hji (stage F f j) (ih j hji.lt).1
        refine ⟨h', hh', fun k hk => ?_⟩
        have hkj : k ≤ j := le_of_not_lt (fun hjk => hji.2 hjk hk)
        intro a b x
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact he a b x
        · exact (he a b ⟨x.1, F.mono hlt.le a x.2⟩).trans ((ih j hji.lt).2 k hlt a b x)
      · exact limit_step F f i hs (fun j _ => stage F f j) (fun j hj => (ih j hj).1)
          (fun j k _ hk hjk => (ih k hk).2 j hjk)
    have e : stage F f i = ex.choose := by
      unfold stage
      rw [WellFounded.fix_eq]
      exact dif_pos ex
    rw [e]
    exact ex.choose_spec

/-- Pardon (A.9.17) via Spaltenstein: the filtration criterion for K-projectivity. -/
theorem freeFiltration_main (R : Type) [CommRing R] :
    FreeFiltrationKProjectiveStatement.{u} R := by
  intro P I _ _ _ F _ hq D hD f
  have compat : ∀ (j k : I) (hjk : j ≤ k), Extends F hjk (stage F f k) (stage F f j) := by
    intro j k hjk a b x
    rcases eq_or_lt_of_le hjk with rfl | h
    · rfl
    · exact (stage_spec F f hq hD k).2 j h a b x
  have glue : ∀ a b : ℤ, ∃ ψ : (⊤ : Submodule R (P.X a)) →ₗ[R] D.X b,
      ∀ (i : I) (x : (⊤ : Submodule R (P.X a))) (hx : x.1 ∈ F.sub i a),
        ψ x = stage F f i a b ⟨x.1, hx⟩ := by
    intro a b
    obtain ⟨ψ, hψ⟩ := glue_chain (fun i => F.sub i a) (fun i j h => F.mono h a) ⊤ Set.univ
      (by simp [F.exhaust a]) (fun i _ => stage F f i a b)
      (fun j k _ _ hjk x => compat j k hjk a b x)
    exact ⟨ψ, fun i x hx => hψ i trivial x hx⟩
  choose ψ hψ using glue
  refine ⟨fun a b => ψ a b ∘ₗ (Submodule.topEquiv (R := R) (M := P.X a)).symm.toLinearMap,
    fun a x => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x ∈ F.sub i a := by
    have h1 : x ∈ ⨆ i, F.sub i a := by
      rw [F.exhaust a]
      trivial
    exact (Submodule.mem_iSup_of_directed (fun i => F.sub i a)
      (Monotone.directed_le fun i j h => F.mono h a)).1 h1
  have hdx := F.d_mem i a x hi
  show f.f a x = D.d (a - 1) a (ψ a (a - 1) ⟨x, trivial⟩) + ψ (a + 1) a ⟨P.d a (a + 1) x, trivial⟩
  rw [hψ a (a - 1) i ⟨x, trivial⟩ hi, hψ (a + 1) a i ⟨P.d a (a + 1) x, trivial⟩ hdx]
  exact (stage_spec F f hq hD i).1 a ⟨x, hi⟩

end ImplicitAtlas.Full.DR.Filtration
