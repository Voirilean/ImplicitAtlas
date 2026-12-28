import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology

/-!
# The diagram chase of the augmentation

`A` is a split cone of `u : Bd ⟶ Rl`, `T` contains `Rl` as the image of `top` with complement the
image of `φ`, and `g : T ⟶ A` is a quasi-isomorphism extending the inclusion.  Then the maps
`aug = π ∘ g ∘ φ` are surjective on the first cohomology and injective on the second.
-/

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full.HA.PureGluingProof

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

variable {R : Type} [CommRing R] {C T A Bd Rl : CochainComplex (ModuleCat.{0} R) ℤ}

theorem chain_d (f : T ⟶ A) (i j : ℤ) (x : T.X i) : A.d i j (f.f i x) = f.f j (T.d i j x) :=
  ConcreteCategory.congr_hom (f.comm i j) x

/-- Injectivity on cohomology, with explicit degrees. -/
theorem lift_boundary (g : T ⟶ A) (a b c : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c)
    (H : Function.Bijective (HomologicalComplex.homologyMap g b)) (u : T.X b)
    (hu : T.d b c u = 0) (v : A.X a) (hv : A.d a b v = g.f b u) :
    ∃ s : T.X a, T.d a b s = u := by
  subst hbc
  obtain rfl : a = b - 1 := by omega
  exact inj_of_bijective g b H u hu ⟨v, hv⟩

/-- Surjectivity on cohomology, with explicit degrees. -/
theorem lift_cycle (g : T ⟶ A) (a b c : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c)
    (H : Function.Bijective (HomologicalComplex.homologyMap g b)) (y : A.X b)
    (hy : A.d b c y = 0) :
    ∃ z : T.X b, T.d b c z = 0 ∧ ∃ v : A.X a, g.f b z = y + A.d a b v := by
  subst hbc
  obtain rfl : a = b - 1 := by omega
  exact surj_of_bijective g b H y hy

/-- The data of the chase. -/
structure ChaseData (C T A Bd Rl : CochainComplex (ModuleCat.{0} R) ℤ) where
  g : T ⟶ A
  top : Rl ⟶ T
  inc : Rl ⟶ A
  u : Bd ⟶ Rl
  π : ∀ m n : ℤ, m + 1 = n → (A.X m →ₗ[R] Bd.X n)
  ι : ∀ m n : ℤ, m + 1 = n → (Bd.X n →ₗ[R] A.X m)
  ρ : ∀ m : ℤ, A.X m →ₗ[R] Rl.X m
  φ : ∀ m n : ℤ, m + 1 = n → (C.X n →ₗ[R] T.X m)
  t : ∀ n : ℤ, C.X n →ₗ[R] Rl.X n
  aug : ∀ n : ℤ, C.X n →ₗ[R] Bd.X n
  πι : ∀ m n h y, π m n h (ι m n h y) = y
  πinc : ∀ m n h r, π m n h (inc.f m r) = 0
  dec : ∀ m n h (x : A.X m), x = ι m n h (π m n h x) + inc.f m (ρ m x)
  ρinc : ∀ m r, ρ m (inc.f m r) = r
  πd : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c) (x : A.X a),
    π b c hbc (A.d a b x) = -(Bd.d b c (π a b hab x))
  dι : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c) (y : Bd.X b),
    A.d a b (ι a b hab y) = -(ι b c hbc (Bd.d b c y)) + inc.f b (u.f b y)
  gtop : ∀ m r, g.f m (top.f m r) = inc.f m r
  dφ : ∀ a b c (hab : a + 1 = b) (hbc : b + 1 = c) (x : C.X b),
    T.d a b (φ a b hab x) = φ b c hbc (C.d b c x) + top.f b (t b x)
  φtop : ∀ m n h x r, φ m n h x = top.f m r → x = 0
  decT : ∀ m n h (s : T.X m), ∃ x : C.X n, ∃ r : Rl.X m, s = φ m n h x + top.f m r
  haug : ∀ m n h x, π m n h (g.f m (φ m n h x)) = aug n x
  quasi : ∀ i, Function.Bijective (HomologicalComplex.homologyMap g i)

variable (D : ChaseData C T A Bd Rl)

include D

/-- The augmentation is injective on cohomology. -/
theorem aug_inj (a b c e f : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c) (hce : c + 1 = e)
    (hef : e + 1 = f) (x : C.X e) (hx : C.d e f x = 0) (y : Bd.X c)
    (hy : D.aug e x = Bd.d c e y) :
    ∃ x' : C.X c, C.d c e x' = x := by
  have hds : T.d c e (D.φ c e hce x) = D.top.f e (D.t e x) := by
    rw [D.dφ c e f hce hef, hx, map_zero, zero_add]
  have hg : D.g.f c (D.φ c e hce x) = D.ι c e hce (Bd.d c e y) +
      D.inc.f c (D.ρ c (D.g.f c (D.φ c e hce x))) := by
    conv_lhs => rw [D.dec c e hce (D.g.f c (D.φ c e hce x)), D.haug, hy]
  set z := D.ρ c (D.g.f c (D.φ c e hce x)) with hz
  have hdd : Bd.d e f (Bd.d c e y) = 0 := by
    change (Bd.d c e ≫ Bd.d e f).hom y = 0
    rw [Bd.d_comp_d]
    rfl
  have htx : D.t e x = Rl.d c e (D.u.f c y + z) := by
    have key : D.inc.f e (D.t e x) = D.inc.f e (Rl.d c e (D.u.f c y + z)) := by
      rw [← D.gtop, ← hds, ← chain_d D.g, hg, map_add, D.dι c e f hce hef, hdd, map_zero,
        neg_zero, zero_add, ← chain_d D.u, chain_d D.inc, ← map_add, ← map_add]
    have := congrArg (D.ρ e) key
    rwa [D.ρinc, D.ρinc] at this
  have hds1 : T.d c e (D.φ c e hce x - D.top.f c (D.u.f c y + z)) = 0 := by
    rw [map_sub, hds, chain_d D.top, ← htx, sub_self]
  have hgs1 : D.g.f c (D.φ c e hce x - D.top.f c (D.u.f c y + z)) =
      A.d b c (-(D.ι b c hbc y)) := by
    rw [map_sub, D.gtop, hg, map_add, map_neg, D.dι b c e hbc hce]
    abel
  obtain ⟨s2, hs2⟩ := lift_boundary D.g b c e hbc hce (D.quasi c) _ hds1 _ hgs1.symm
  obtain ⟨x', r', hx'⟩ := D.decT b c hbc s2
  refine ⟨x', ?_⟩
  have e1 := hs2
  rw [hx', map_add, D.dφ b c e hbc hce, chain_d D.top] at e1
  have e2 : D.φ c e hce (x - C.d c e x') =
      D.top.f c (D.u.f c y + z + D.t c x' + Rl.d b c r') := by
    have e3 : D.φ c e hce x = D.φ c e hce (C.d c e x') + D.top.f c (D.t c x') +
        D.top.f c (Rl.d b c r') + D.top.f c (D.u.f c y + z) := by
      rw [e1, sub_add_cancel]
    rw [map_sub, e3]
    simp only [map_add]
    abel
  have := D.φtop c e hce _ _ e2
  exact (sub_eq_zero.1 this).symm

/-- The augmentation is surjective on cohomology. -/
theorem aug_surj (a b c e : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c) (hce : c + 1 = e)
    (y : Bd.X c) (hy : Bd.d c e y = 0) :
    ∃ x : C.X c, C.d c e x = 0 ∧ ∃ w : Bd.X b, D.aug c x = y + Bd.d b c w := by
  have huy : Rl.d c e (D.u.f c y) = 0 := by
    rw [chain_d D.u, hy, map_zero]
  have hD : A.d b c (D.ι b c hbc y) = D.inc.f c (D.u.f c y) := by
    rw [D.dι b c e hbc hce, hy, map_zero, neg_zero, zero_add]
  have htop : T.d c e (D.top.f c (D.u.f c y)) = 0 := by
    rw [chain_d D.top, huy, map_zero]
  obtain ⟨s, hs⟩ := lift_boundary D.g b c e hbc hce (D.quasi c) (D.top.f c (D.u.f c y)) htop
    (D.ι b c hbc y) (by rw [hD, D.gtop])
  have hcyc : A.d b c (D.g.f b s - D.ι b c hbc y) = 0 := by
    rw [map_sub, chain_d D.g, hs, D.gtop, hD, sub_self]
  obtain ⟨z, hz, v, hv⟩ := lift_cycle D.g a b c hab hbc (D.quasi b) _ hcyc
  have hds : T.d b c (s - z) = D.top.f c (D.u.f c y) := by
    rw [map_sub, hs, hz, sub_zero]
  have hgs : D.g.f b (s - z) = D.ι b c hbc y - A.d a b v := by
    rw [map_sub, hv]
    abel
  obtain ⟨x, r, hx⟩ := D.decT b c hbc (s - z)
  refine ⟨x, ?_, D.π a b hab v, ?_⟩
  · have e1 := hds
    rw [hx, map_add, D.dφ b c e hbc hce, chain_d D.top] at e1
    refine D.φtop c e hce _ (D.u.f c y - D.t c x - Rl.d b c r) ?_
    rw [map_sub, map_sub, ← e1]
    abel
  · have e1 : D.π b c hbc (D.g.f b (s - z)) = D.aug c x := by
      rw [hx, map_add, map_add, D.haug, D.gtop, D.πinc, add_zero]
    rw [← e1, hgs, map_sub]
    rw [D.πι, D.πd a b c hab hbc, sub_neg_eq_add]

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
