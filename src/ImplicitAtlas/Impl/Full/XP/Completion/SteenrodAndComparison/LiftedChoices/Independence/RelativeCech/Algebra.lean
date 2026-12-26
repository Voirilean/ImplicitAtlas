import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.CompactDual.Gamma

/-!
# A criterion for the comparison into a homotopy fibre

For cochain maps `ι : E ⟶ C` and `ρ : C ⟶ D` with `ι ≫ ρ = 0`, the map from `E`
into the homotopy fibre of `ρ` is a quasi-isomorphism once `ι` is injective and two
lifting properties hold on the chain level.  Degreewise surjectivity of `ρ` is not
needed.
-/

noncomputable section
open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

variable {R : Type} [CommRing R] {C D E : DR.Cochains R}

theorem comm_apply {A B : DR.Cochains R} (u : A ⟶ B) (i j : ℤ) (x : A.X i) :
    B.d i j (u.f i x) = u.f j (A.d i j x) :=
  congrArg (fun f : A.X i ⟶ B.X j => f x) (u.comm i j)

theorem sq_apply (A : DR.Cochains R) (i j k : ℤ) (x : A.X i) : A.d j k (A.d i j x) = 0 :=
  congrArg (fun f : A.X i ⟶ A.X k => f x) (A.d_comp_d i j k)

theorem fiber_d_apply (u : C ⟶ D) (i j : ℤ) (h : i + 1 = j) (x : C.X i) (y : D.X (i - 1)) :
    (relativeFiber u).d i j (x, y) =
      (C.d i j x, HomProduct.move D (by omega : i = j - 1) (u.f i x - D.d (i - 1) i y)) := by
  subst j
  rw [relativeFiber_d]
  rfl

theorem move_eq_zero {a b : ℤ} (h : a = b) (z : D.X a) (hz : HomProduct.move D h z = 0) :
    z = 0 := by
  subst h
  exact hz

theorem toFiber_isQuasiIso (ρ : C ⟶ D) (ι : E ⟶ C) (h : ι ≫ ρ = 0)
    (inj : ∀ n, Function.Injective (ι.f n))
    (lift : ∀ l m n : ℤ, l + 1 = m → m + 1 = n → ∀ (y : D.X m) (c : C.X n),
      D.d m n y = ρ.f n c → ∃ (c₀ : C.X m) (w : D.X l), y = ρ.f m c₀ + D.d l m w)
    (exact : ∀ l m n : ℤ, l + 1 = m → m + 1 = n → ∀ x : C.X m, ρ.f m x = 0 → ∀ e : E.X n,
      C.d m n x = ι.f n e →
        ∃ (f : E.X m) (g : C.X l), ρ.f l g = 0 ∧ x = ι.f m f + C.d l m g) :
    HA.isQuasiIso (toFiber ρ ι h) := by
  intro n
  refine DR.CompactDual.Gamma.bijective_homologyMap_of (toFiber ρ ι h) n ?_ ?_
  · intro a _ ⟨b, hb⟩
    obtain ⟨b1, b2⟩ := b
    rw [fiber_d_apply ρ (n - 1) n (by omega)] at hb
    have hb1 : C.d (n - 1) n b1 = ι.f n a := congrArg Prod.fst hb
    have hb2 : ρ.f (n - 1) b1 - D.d (n - 1 - 1) (n - 1) b2 = 0 :=
      move_eq_zero _ _ (congrArg Prod.snd hb)
    rw [sub_eq_zero] at hb2
    obtain ⟨c₀, w, hw⟩ := lift (n - 1 - 1 - 1) (n - 1 - 1) (n - 1) (by omega) (by omega)
      b2 b1 hb2.symm
    have hρ : ρ.f (n - 1) (b1 - C.d (n - 1 - 1) (n - 1) c₀) = 0 := by
      rw [map_sub, ← comm_apply ρ, hb2, hw, map_add, sq_apply, add_zero, sub_self]
    have hd : C.d (n - 1) n (b1 - C.d (n - 1 - 1) (n - 1) c₀) = ι.f n a := by
      rw [map_sub, sq_apply, sub_zero, hb1]
    obtain ⟨f, g, -, hfg⟩ := exact (n - 1 - 1) (n - 1) n (by omega) (by omega) _ hρ a hd
    refine ⟨f, inj n ?_⟩
    rw [← comm_apply ι, ← hd, hfg, map_add, sq_apply, add_zero]
  · intro z hz
    obtain ⟨x, y⟩ := z
    rw [fiber_d_apply ρ n (n + 1) rfl] at hz
    have hx : C.d n (n + 1) x = 0 := congrArg Prod.fst hz
    have hy : ρ.f n x - D.d (n - 1) n y = 0 := move_eq_zero _ _ (congrArg Prod.snd hz)
    rw [sub_eq_zero] at hy
    obtain ⟨c₀, w, hw⟩ := lift (n - 1 - 1) (n - 1) n (by omega) (by omega) y x hy.symm
    have hρ : ρ.f n (x - C.d (n - 1) n c₀) = 0 := by
      rw [map_sub, ← comm_apply ρ, hy, hw, map_add, sq_apply, add_zero, sub_self]
    have hd : C.d n (n + 1) (x - C.d (n - 1) n c₀) = ι.f (n + 1) 0 := by
      rw [map_sub, sq_apply, sub_zero, hx, map_zero]
    obtain ⟨f, g, hg, hfg⟩ := exact (n - 1) n (n + 1) (by omega) rfl _ hρ 0 hd
    have hf : E.d n (n + 1) f = 0 := by
      refine inj (n + 1) ?_
      rw [map_zero, ← comm_apply ι]
      have e : ι.f n f = x - C.d (n - 1) n c₀ - C.d (n - 1) n g := by
        rw [hfg, add_sub_cancel_right]
      rw [e, map_sub, map_sub, sq_apply, sq_apply, hx, sub_zero, sub_zero]
    refine ⟨f, hf, (c₀ + g, -w), ?_⟩
    rw [fiber_d_apply ρ (n - 1) n (by omega)]
    change ((x, y) : C.X n × D.X (n - 1)) = (ι.f n f, (0 : D.X (n - 1))) +
      (C.d (n - 1) n (c₀ + g), ρ.f (n - 1) (c₀ + g) - D.d (n - 1 - 1) (n - 1) (-w))
    refine Prod.ext ?_ ?_
    · change x = ι.f n f + C.d (n - 1) n (c₀ + g)
      have e : x = C.d (n - 1) n c₀ + (ι.f n f + C.d (n - 1) n g) := by
        rw [← hfg, add_sub_cancel]
      rw [map_add]
      conv_lhs => rw [e]
      abel
    · change y = 0 + (ρ.f (n - 1) (c₀ + g) - D.d (n - 1 - 1) (n - 1) (-w))
      rw [zero_add, map_add, hg, add_zero, map_neg, sub_neg_eq_add]
      exact hw

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech
