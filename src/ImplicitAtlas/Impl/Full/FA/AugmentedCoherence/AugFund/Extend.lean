import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Closure
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Algebra

/-! Extension of null-homotopies of compatible functionals over a finite poset. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.CofibrantExists

variable {R : Type} [CommRing R]

/-- No homology in positive degrees, in the two forms used by the induction. -/
structure Acyc (C : SuperComplex R) : Prop where
  factor : ∀ j k : ℤ, 0 ≤ j → j + 1 = k → ∀ γ : C.X j →ₗ[R] R,
    (∀ x, (C.d j k).hom x = 0 → γ x = 0) →
    ∃ h : C.X k →ₗ[R] R, ∀ x, h ((C.d j k).hom x) = γ x
  exact : ∀ i j k : ℤ, 1 ≤ j → i + 1 = j → j + 1 = k → ∀ x : C.X j,
    (C.d j k).hom x = 0 → ∃ v : C.X i, (C.d i j).hom v = x

theorem Retr.acyc {C : SuperComplex R} (ρ : Retr C) : Acyc C where
  factor j k hj hk γ hγ := by
    refine ⟨γ ∘ₗ ρ.h k j, fun x => ?_⟩
    have hx := ρ.htpy_all (j - 1) j k (by omega) hk x
    have h1 : γ (ρ.eps j) = 0 := hγ _ (ρ.d_eps j k hk)
    have h2 : γ ((C.d (j - 1) j).hom (ρ.h j (j - 1) x)) = 0 := by
      refine hγ _ ?_
      exact congrArg (fun φ => φ.hom (ρ.h j (j - 1) x)) (C.d_comp_d (j - 1) j k)
    have := congrArg γ hx
    rw [map_add, map_add, map_smul, h1, h2, smul_zero, zero_add, zero_add] at this
    exact this.symm
  exact i j k hj hij hjk x hx := by
    have h := ρ.htpy i j k (by omega) hij hjk x
    rw [hx, map_zero, add_zero] at h
    exact ⟨_, h.symm⟩

theorem acyc_of_isZero {C : SuperComplex R} (hC : IsZero C) : Acyc C := by
  have h0 : ∀ j : ℤ, Subsingleton (C.X j) := fun j =>
    ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.sub_of_isZero hC j
  refine ⟨fun j k _ _ γ _ => ⟨0, fun x => ?_⟩, fun i j k _ _ _ x _ => ⟨0, ?_⟩⟩
  · have := h0 j
    simp [Subsingleton.elim x 0]
  · have := h0 j
    exact Subsingleton.elim _ _

theorem hom_d_comm {C D : SuperComplex R} (f : C ⟶ D) (i j : ℤ) (x : C.X i) :
    (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) :=
  congrArg (fun φ => φ.hom x) (f.comm i j)

variable {I : Type} [PartialOrder I]

theorem map_apply_trans (C : I ⥤ SuperComplex R) {a b c : I} (h : a ≤ b) (h' : b ≤ c)
    (n : ℤ) (x : (C.obj a).X n) :
    ((C.map (homOfLE h')).f n).hom (((C.map (homOfLE h)).f n).hom x) =
      ((C.map (homOfLE (h.trans h'))).f n).hom x := by
  have e : C.map (homOfLE h) ≫ C.map (homOfLE h') = C.map (homOfLE (h.trans h')) := by
    rw [← C.map_comp]
    rfl
  exact congrArg (fun φ => (φ.f n).hom x) e

theorem map_apply_refl (C : I ⥤ SuperComplex R) (a : I) (h : a ≤ a) (n : ℤ)
    (x : (C.obj a).X n) : ((C.map (homOfLE h)).f n).hom x = x := by
  have e : C.map (homOfLE h) = 𝟙 (C.obj a) := by
    rw [show homOfLE h = 𝟙 a from Subsingleton.elim _ _, C.map_id]
  exact congrArg (fun φ => (φ.f n).hom x) e

theorem extend_null [Finite I] (C : I ⥤ SuperComplex R) (T : Set I) (hT : IsLowerSet T)
    (hA : ∀ y ∈ T, Acyc (C.obj y))
    (hL : ∀ y ∈ T, ∀ n : ℤ, Latch (C ⋙ HomologicalComplex.eval _ _ n) y)
    (n n' : ℤ) (hn : 0 ≤ n) (hn' : n + 1 = n') (γ : ∀ y, (C.obj y).X n →ₗ[R] R)
    (hγ : ∀ y z (h : y ≤ z), z ∈ T → ∀ x, γ z (((C.map (homOfLE h)).f n).hom x) = γ y x)
    (h0 : ∀ y ∈ T, ∀ x, ((C.obj y).d n n').hom x = 0 → γ y x = 0) :
    ∃ g : ∀ y, (C.obj y).X n' →ₗ[R] R,
      (∀ y z (h : y ≤ z), z ∈ T → ∀ x, g z (((C.map (homOfLE h)).f n').hom x) = g y x) ∧
      (∀ y ∈ T, ∀ x, g y (((C.obj y).d n n').hom x) = γ y x) := by
  classical
  generalize hN : T.ncard = N
  induction N using Nat.strong_induction_on generalizing T n n' with
  | _ N ih =>
    by_cases he : T = ∅
    · subst he
      exact ⟨fun _ => 0, fun _ _ _ h => h.elim, fun _ h => h.elim⟩
    have hne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr he
    obtain ⟨m, hm, hmax⟩ := Set.Finite.exists_maximal_wrt id T (Set.toFinite _) hne
    have hmax' : ∀ z ∈ T, m ≤ z → z = m := fun z hz hmz => (hmax z hz hmz).symm
    have h1 : IsLowerSet (T \ {m}) := fun a b hab ha => ⟨hT hab ha.1, fun hb => by
      have hbm : b = m := hb
      subst hbm
      exact ha.2 (hmax' a ha.1 hab)⟩
    have hlt1 : (T \ {m}).ncard < N := hN ▸ Set.ncard_diff_singleton_lt_of_mem hm (Set.toFinite _)
    obtain ⟨g', c', d'⟩ := ih _ hlt1 (T \ {m}) h1 (fun y hy => hA y hy.1)
      (fun y hy => hL y hy.1) n n' hn hn' γ (fun y z h hz => hγ y z h hz.1)
      (fun y hy => h0 y hy.1) rfl
    have hS : IsLowerSet (Set.Iio m) := isLowerSet_Iio m
    have hST : ∀ y ∈ Set.Iio m, y ∈ T \ {m} := fun y (hy : y < m) =>
      ⟨hT hy.le hm, ne_of_lt hy⟩
    obtain ⟨b, hb⟩ := (hA m hm).factor n n' hn hn' (γ m) (h0 m hm)
    let e : ∀ y, (C.obj y).X n' →ₗ[R] R := fun y =>
      if hy : y ≤ m then g' y - b ∘ₗ ((C.map (homOfLE hy)).f n').hom else 0
    have e_at : ∀ y (hy : y ≤ m) x, e y x = g' y x - b (((C.map (homOfLE hy)).f n').hom x) := by
      intro y hy x
      simp only [e, dif_pos hy, LinearMap.sub_apply, LinearMap.comp_apply]
    have e_compat : ∀ y z (h : y ≤ z), z ∈ Set.Iio m →
        ∀ x, e z (((C.map (homOfLE h)).f n').hom x) = e y x := by
      intro y z h (hz : z < m) x
      rw [e_at z hz.le, e_at y (h.trans hz.le), c' y z h (hST z hz), map_apply_trans]
    have e_cyc : ∀ y ∈ Set.Iio m, ∀ x, ((C.obj y).d n' (n' + 1)).hom x = 0 → e y x = 0 := by
      intro y (hy : y < m) x hx
      obtain ⟨v, hv⟩ := (hA y (hT hy.le hm)).exact n n' (n' + 1) (by omega) hn' rfl x hx
      rw [e_at y hy.le, ← hv, d' y (hST y hy), ← hom_d_comm, hb, hγ y m hy.le hm, sub_self]
    have hlt2 : (Set.Iio m).ncard < N := by
      refine lt_of_le_of_lt (Set.ncard_le_ncard ?_ (Set.toFinite _)) hlt1
      exact fun y hy => hST y hy
    obtain ⟨e', c'', d''⟩ := ih _ hlt2 (Set.Iio m) hS
      (fun y (hy : y < m) => hA y (hT hy.le hm))
      (fun y (hy : y < m) => hL y (hT hy.le hm)) n' (n' + 1) (by omega) rfl e e_compat e_cyc rfl
    obtain ⟨k, hk, -⟩ := hL m hm (n' + 1) (ModuleCat.of R R) (ModuleCat.of R PUnit) 0
      (fun x => ⟨0, Subsingleton.elim _ _⟩) (fun y => ModuleCat.ofHom (e' y)) 0
      (fun y z h (hz : z < m) => by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => c'' y z h hz x)
      (fun y hy => by rw [comp_zero, comp_zero])
    have hk' : ∀ y (hy : y < m) (x : (C.obj y).X (n' + 1)),
        k.hom (((C.map (homOfLE hy.le)).f (n' + 1)).hom x) = e' y x := fun y hy x =>
      congrArg (fun φ => φ.hom x) (hk y hy)
    let am : (C.obj m).X n' →ₗ[R] R := b + k.hom ∘ₗ ((C.obj m).d n' (n' + 1)).hom
    have am_at : ∀ x, am x = b x + k.hom (((C.obj m).d n' (n' + 1)).hom x) := fun x => rfl
    let g := Function.update g' m am
    have gm : g m = am := Function.update_self m am g'
    have gne : ∀ y, y ≠ m → g y = g' y := fun y hy => Function.update_of_ne hy am g'
    refine ⟨g, ?_, ?_⟩
    · intro y z h hz x
      by_cases hzm : z = m
      · subst hzm
        by_cases hym : y = z
        · subst hym
          rw [map_apply_refl]
        · have hy : y < z := lt_of_le_of_ne h hym
          have h2 := d'' y hy x
          rw [gm, gne y hym, am_at, hom_d_comm, hk' y hy, h2, e_at y hy.le]
          abel
      · have hym : y ≠ m := fun e => hzm (hmax' z hz (e ▸ h))
        rw [gne z hzm, gne y hym]
        exact c' y z h ⟨hz, hzm⟩ x
    · intro y hy x
      by_cases hym : y = m
      · subst hym
        have hdd : ((C.obj y).d n' (n' + 1)).hom (((C.obj y).d n n').hom x) = 0 :=
          congrArg (fun φ => φ.hom x) ((C.obj y).d_comp_d n n' (n' + 1))
        rw [gm, am_at, hdd, map_zero, add_zero, hb]
      · rw [gne y hym]
        exact d' y ⟨hy, hym⟩ x

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
end
