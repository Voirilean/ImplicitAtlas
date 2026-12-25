import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Cls
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Support

/-!
# Stalks of a shifted cone on chain level
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.XP.ReliefStalks

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

variable {R : Type} [CommRing R]

/-- A cocycle class is a free generator: the chain level criterion. -/
theorem cls_bij (C : ComplexOf R) (k q : ℤ) (h : k + 1 = q) (z : C.X q)
    (hz : C.d q (q+1) z = 0)
    (hs : ∀ w : C.X q, C.d q (q+1) w = 0 → ∃ r : R, ∃ x : C.X k, C.d k q x = w - r • z)
    (hi : ∀ r : R, ∀ x : C.X k, C.d k q x = r • z → r = 0) :
    Function.Bijective (fun r : R => r • cls C q z hz) := by
  have hzr : ∀ r : R, C.d q (q+1) (r • z) = 0 := fun r => by rw [map_smul, hz, smul_zero]
  constructor
  · intro r r' e
    have h0 : cls C q ((r - r') • z) (hzr _) = 0 := by
      rw [cls_smul C q _ z hz, sub_smul]
      exact sub_eq_zero.2 e
    obtain ⟨x, hx⟩ := (cls_eq_zero C k q h _ _).1 h0
    exact sub_eq_zero.1 (hi _ x hx)
  · intro v
    obtain ⟨w, hw, rfl⟩ := cls_surj C q v
    obtain ⟨r, x, hx⟩ := hs w hw
    refine ⟨r, ?_⟩
    show r • cls C q z hz = cls C q w hw
    have hsub : C.d q (q+1) (w - r • z) = 0 := by rw [map_sub, hw, hzr, sub_zero]
    have h0 : cls C q (w - r • z) hsub = 0 := (cls_eq_zero C k q h _ _).2 ⟨x, hx⟩
    have hsum : C.d q (q+1) ((w - r • z) + r • z) = 0 := by rw [sub_add_cancel]; exact hw
    have e := cls_add C q (w - r • z) (r • z) hsub (hzr r) hsum
    rw [h0, zero_add, cls_smul C q r z hz] at e
    rw [← e]
    exact cls_congr C q _ _ (sub_add_cancel _ _)

/-! ### The differentials of the shifted cone in low degrees -/

variable {A B : ComplexOf R} (u : A ⟶ B)

def sh0 (α : A.X 0) (β : B.X (-1)) : (shiftComplex (cone u) (-1)).X 0 :=
  show (cone u).X (-1) from ((α, β) : A.X 0 × B.X (-1))

def sh1 (α : A.X (-1)) (β : B.X (-2)) : (shiftComplex (cone u) (-1)).X (-1) :=
  show (cone u).X (-2) from ((α, β) : A.X (-1) × B.X (-2))

def sh2 (α : A.X 1) (β : B.X 0) : (shiftComplex (cone u) (-1)).X 1 :=
  show (cone u).X 0 from ((α, β) : A.X 1 × B.X 0)

theorem sh0_surj (w : (shiftComplex (cone u) (-1)).X 0) : ∃ α β, w = sh0 u α β :=
  ⟨Prod.fst (show A.X 0 × B.X (-1) from w), Prod.snd (show A.X 0 × B.X (-1) from w), rfl⟩

theorem sh1_surj (w : (shiftComplex (cone u) (-1)).X (-1)) : ∃ α β, w = sh1 u α β :=
  ⟨Prod.fst (show A.X (-1) × B.X (-2) from w), Prod.snd (show A.X (-1) × B.X (-2) from w), rfl⟩

theorem sh0_inj {α α' : A.X 0} {β β' : B.X (-1)} (h : sh0 u α β = sh0 u α' β') :
    α = α' ∧ β = β' :=
  Prod.ext_iff.1 (show ((α, β) : A.X 0 × B.X (-1)) = (α', β') from h)

theorem sh2_eq_zero {α : A.X 1} {β : B.X 0} (h : sh2 u α β = 0) : α = 0 ∧ β = 0 :=
  Prod.ext_iff.1 (show ((α, β) : A.X 1 × B.X 0) = 0 from h)

theorem sh2_zero : sh2 u 0 0 = 0 := rfl

theorem sh0_smul (r : R) (α : A.X 0) (β : B.X (-1)) : r • sh0 u α β = sh0 u (r • α) (r • β) := rfl

theorem sh0_add (α α' : A.X 0) (β β' : B.X (-1)) :
    sh0 u α β + sh0 u α' β' = sh0 u (α + α') (β + β') := rfl

theorem sh0_sub (α α' : A.X 0) (β β' : B.X (-1)) :
    sh0 u α β - sh0 u α' β' = sh0 u (α - α') (β - β') := rfl

theorem sh_d0 (α : A.X 0) (β : B.X (-1)) :
    (shiftComplex (cone u) (-1)).d 0 1 (sh0 u α β) =
      sh2 u (A.d 0 1 α) (-(u.f 0 α + B.d (-1) 0 β)) := by
  have e : (cone u).d (-1) 0 = coneD u (-1) := cone_d u (-1)
  show shiftSign R (-1) • ((cone u).d (-1) 0 (show (cone u).X (-1) from sh0 u α β)) = _
  rw [e]
  show shiftSign R (-1) • ((shiftSign R 1 • A.d 0 1 α, u.f 0 α + B.d (-1) 0 β) :
    A.X 1 × B.X 0) = ((A.d 0 1 α, -(u.f 0 α + B.d (-1) 0 β)) : A.X 1 × B.X 0)
  rw [shiftSign_neg_one, shiftSign_one]
  refine Prod.ext ?_ ?_
  · show (-1 : R) • (-1 : R) • A.d 0 1 α = A.d 0 1 α
    rw [smul_smul, neg_one_mul, neg_neg, one_smul]
  · show (-1 : R) • (u.f 0 α + B.d (-1) 0 β) = -(u.f 0 α + B.d (-1) 0 β)
    rw [neg_one_smul]

theorem sh_dm (α : A.X (-1)) (β : B.X (-2)) :
    (shiftComplex (cone u) (-1)).d (-1) 0 (sh1 u α β) =
      sh0 u (A.d (-1) 0 α) (-(u.f (-1) α + B.d (-2) (-1) β)) := by
  have e : (cone u).d (-2) (-1) = coneD u (-2) := cone_d u (-2)
  show shiftSign R (-1) • ((cone u).d (-2) (-1) (show (cone u).X (-2) from sh1 u α β)) = _
  rw [e]
  show shiftSign R (-1) • ((shiftSign R 1 • A.d (-1) 0 α, u.f (-1) α + B.d (-2) (-1) β) :
    A.X 0 × B.X (-1)) = ((A.d (-1) 0 α, -(u.f (-1) α + B.d (-2) (-1) β)) : A.X 0 × B.X (-1))
  rw [shiftSign_neg_one, shiftSign_one]
  refine Prod.ext ?_ ?_
  · show (-1 : R) • (-1 : R) • A.d (-1) 0 α = A.d (-1) 0 α
    rw [smul_smul, neg_one_mul, neg_neg, one_smul]
  · show (-1 : R) • (u.f (-1) α + B.d (-2) (-1) β) = -(u.f (-1) α + B.d (-2) (-1) β)
    rw [neg_one_smul]

theorem map_d (i j : ℤ) (x : A.X i) : B.d i j (u.f i x) = u.f j (A.d i j x) := by
  have := congrArg (fun f => f x) (u.comm i j)
  simpa only [ModuleCat.comp_apply] using this

/-- Cocycle condition of a pair. -/
theorem sh0_cocycle (α : A.X 0) (β : B.X (-1)) :
    (shiftComplex (cone u) (-1)).d 0 (0+1) (sh0 u α β) = 0 ↔
      A.d 0 1 α = 0 ∧ u.f 0 α + B.d (-1) 0 β = 0 := by
  change (shiftComplex (cone u) (-1)).d 0 1 (sh0 u α β) = 0 ↔ _
  rw [sh_d0]
  constructor
  · intro h
    exact ⟨(sh2_eq_zero u h).1, neg_eq_zero.1 (sh2_eq_zero u h).2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, neg_zero, sh2_zero]

/-- Generator of the shifted cone when the source column vanishes. -/
theorem cone_free_right (hA : ∀ (m : ℤ) (x : A.X m), x = 0) (α0 : A.X 0) (β0 : B.X (-1))
    (hz : (shiftComplex (cone u) (-1)).d 0 (0+1) (sh0 u α0 β0) = 0)
    (hs : ∀ β : B.X (-1), B.d (-1) 0 β = 0 → ∃ r : R, ∃ β' : B.X (-2),
      B.d (-2) (-1) β' = β - r • β0)
    (hi : ∀ r : R, ∀ β' : B.X (-2), B.d (-2) (-1) β' = r • β0 → r = 0) :
    Function.Bijective (fun r : R => r • cls (shiftComplex (cone u) (-1)) 0 (sh0 u α0 β0) hz) := by
  refine cls_bij _ (-1) 0 (by norm_num) _ hz ?_ ?_
  · intro w hw
    obtain ⟨α, β, rfl⟩ := sh0_surj u w
    have hα : α = 0 := hA _ α
    have h2 := ((sh0_cocycle u α β).1 hw).2
    rw [hα, map_zero, zero_add] at h2
    obtain ⟨r, β', h3⟩ := hs β h2
    refine ⟨r, sh1 u 0 (-β'), ?_⟩
    rw [sh_dm, sh0_smul, sh0_sub]
    refine congrArg₂ (sh0 u) ?_ ?_
    · rw [map_zero, hα, hA _ α0, smul_zero, sub_zero]
    · rw [map_zero, zero_add, map_neg, neg_neg, h3]
  · intro r x hx
    obtain ⟨α', β', rfl⟩ := sh1_surj u x
    rw [sh_dm, sh0_smul] at hx
    have h2 := (sh0_inj u hx).2
    rw [hA _ α', map_zero, zero_add] at h2
    exact hi r (-β') (by rw [map_neg, h2])

/-- Generator of the shifted cone when the target column is acyclic. -/
theorem cone_free_left (hB : AcyclicCB B) (α0 : A.X 0) (β0 : B.X (-1))
    (hz : (shiftComplex (cone u) (-1)).d 0 (0+1) (sh0 u α0 β0) = 0)
    (hs : ∀ α : A.X 0, A.d 0 1 α = 0 → ∃ r : R, ∃ α' : A.X (-1), A.d (-1) 0 α' = α - r • α0)
    (hi : ∀ r : R, ∀ α' : A.X (-1), A.d (-1) 0 α' = r • α0 → r = 0) :
    Function.Bijective (fun r : R => r • cls (shiftComplex (cone u) (-1)) 0 (sh0 u α0 β0) hz) := by
  have h0' := ((sh0_cocycle u α0 β0).1 hz).2
  refine cls_bij _ (-1) 0 (by norm_num) _ hz ?_ ?_
  · intro w hw
    obtain ⟨α, β, rfl⟩ := sh0_surj u w
    obtain ⟨hw1, hw2⟩ := (sh0_cocycle u α β).1 hw
    obtain ⟨r, α', hα'⟩ := hs α hw1
    let y : B.X (-1) := r • β0 - β - u.f (-1) α'
    have hy : B.d (-1) 0 y = 0 := by
      have e1 : B.d (-1) 0 (u.f (-1) α') = u.f 0 α - r • u.f 0 α0 := by
        rw [map_d, hα', map_sub, map_smul]
      have e2 : B.d (-1) 0 β = -(u.f 0 α) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hw2
      have e3 : B.d (-1) 0 β0 = -(u.f 0 α0) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h0'
      simp only [y, map_sub, map_smul, e1, e2, e3, smul_neg]
      abel
    obtain ⟨β', hβ'⟩ := hB (-2) (-1) 0 (by norm_num) (by norm_num) y hy
    refine ⟨r, sh1 u α' β', ?_⟩
    rw [sh_dm, sh0_smul, sh0_sub]
    refine congrArg₂ (sh0 u) hα' ?_
    rw [hβ']
    simp only [y]
    abel
  · intro r x hx
    obtain ⟨α', β', rfl⟩ := sh1_surj u x
    rw [sh_dm, sh0_smul] at hx
    exact hi r α' (sh0_inj u hx).1

/-! ### Regraded relative chains -/

section Pair

variable {X : Type} [TopologicalSpace X] (S : Set X) (mm q p : ℤ) (k : ℕ)
  (h : mm - (k:ℤ) = q) (hp : p + 1 = q)

theorem rg_d_rel (q' : ℤ) (hq : q + 1 = q') (c : singularChain R X k) (hc : Rel R S k c) :
    ((regradeFunctor R mm).obj (singularPair R S)).d q q'
      (rg (singularPair R S) mm q k h (pr R S k c)) = 0 := by
  cases k with
  | zero => exact regrade_above _ _ _ (by simp at h; omega) _
  | succ k =>
    have h1 : mm - (k:ℤ) = q' := by push_cast at h; omega
    rw [rg_d (singularPair R S) mm q k q' h h1, d_pr,
      (pr_eq_zero S k _).mpr ((rel_succ S k c).1 hc), map_zero]

theorem rel_of_rg_d (q' : ℤ) (hq : q + 1 = q') (c : singularChain R X k)
    (hd : ((regradeFunctor R mm).obj (singularPair R S)).d q q'
      (rg (singularPair R S) mm q k h (pr R S k c)) = 0) : Rel R S k c := by
  cases k with
  | zero => exact rel_zero S c
  | succ k =>
    have h1 : mm - (k:ℤ) = q' := by push_cast at h; omega
    rw [rg_d (singularPair R S) mm q k q' h h1, d_pr] at hd
    rw [rel_succ]
    exact (pr_eq_zero S k _).mp ((rg_inj _ _ _ _ h1) (by rw [hd, map_zero]))

include hp in
/-- A free generator of relative homology is a chain level free generator after regrading. -/
theorem pair_gen (c : singularChain R X k) (hc : Rel R S k c)
    (hg : Function.Bijective (fun r : R => r • cl R S k c)) (q' : ℤ) (hq : q + 1 = q') :
    (∀ β : ((regradeFunctor R mm).obj (singularPair R S)).X q,
      ((regradeFunctor R mm).obj (singularPair R S)).d q q' β = 0 →
      ∃ r : R, ∃ β' : ((regradeFunctor R mm).obj (singularPair R S)).X p,
        ((regradeFunctor R mm).obj (singularPair R S)).d p q β' =
          β - r • rg (singularPair R S) mm q k h (pr R S k c)) ∧
    (∀ r : R, ∀ β' : ((regradeFunctor R mm).obj (singularPair R S)).X p,
      ((regradeFunctor R mm).obj (singularPair R S)).d p q β' =
        r • rg (singularPair R S) mm q k h (pr R S k c) → r = 0) := by
  have h' : mm - ((k+1 : ℕ):ℤ) = p := by push_cast; omega
  have hsm : ∀ (r : R) (e : singularChain R X k), Rel R S k e → Rel R S k (r • e) :=
    fun r e he => rel_smul r he
  constructor
  · intro β hβ
    obtain ⟨x, rfl⟩ := rg_surj (singularPair R S) mm q k h β
    obtain ⟨w, rfl⟩ := pr_surj (R := R) S k x
    have hw : Rel R S k w := rel_of_rg_d S mm q k h q' hq w hβ
    obtain ⟨r, hr⟩ := hg.surjective (cl R S k w)
    change r • cl R S k c = cl R S k w at hr
    have hrel : Rel R S k (w - r • c) := by
      have e : w - r • c = w + (-r) • c := by rw [neg_smul, sub_eq_add_neg]
      rw [e]
      exact rel_add hw (rel_smul (-r) hc)
    have h0 : cl R S k (w - r • c) = 0 := by
      have e : w - r • c = w + (-r) • c := by rw [neg_smul, sub_eq_add_neg]
      rw [e, cl_add hw (rel_smul (-r) hc), cl_smul (-r) hc, neg_smul, hr, add_neg_cancel]
    obtain ⟨e, he⟩ := (cl_eq_zero_iff hrel).1 h0
    refine ⟨r, rg (singularPair R S) mm p (k+1) h' (pr R S (k+1) e), ?_⟩
    rw [rg_d (singularPair R S) mm p k q h' h, d_pr]
    have e2 : pr R S k (bd R k e) = pr R S k w - r • pr R S k c := by
      rw [← map_smul, ← map_sub]
      symm
      rw [← sub_eq_zero, ← map_sub, pr_eq_zero]
      exact he
    rw [e2, map_sub, map_smul]
  · intro r β' hβ'
    obtain ⟨x, rfl⟩ := rg_surj (singularPair R S) mm p (k+1) h' β'
    obtain ⟨e, rfl⟩ := pr_surj (R := R) S (k+1) x
    rw [rg_d (singularPair R S) mm p k q h' h, d_pr, ← map_smul] at hβ'
    have e2 := rg_inj _ _ _ _ h hβ'
    rw [← map_smul] at e2
    have h0 : cl R S k (r • c) = 0 := by
      refine (cl_eq_zero_iff (rel_smul r hc)).2 ⟨e, ?_⟩
      rw [← pr_eq_zero, map_sub, e2, sub_self]
    rw [cl_smul r hc] at h0
    exact hg.injective (a₁ := r) (a₂ := 0) (by
      show r • cl R S k c = (0:R) • cl R S k c
      rw [h0, zero_smul])

end Pair

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end
