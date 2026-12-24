import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof

/-!
# Homology of the mapping cone: the long exact sequence at chain level

For any morphism `v : A ⟶ B` of cochain complexes of `R`-modules, the three exactness
statements of Pardon's equation (A.4.9) at the homology level:
`H^q(A) → H^q(B) → H^q(cone v) → H^q(A[1]) → H^q(B[1])`.
-/

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

variable {R : Type} [CommRing R]

/-- Homology classes are equal exactly when the difference of cycles is a boundary. -/
theorem homologyπ_eq_iff_boundary (C : ComplexOf R) (n : ℤ) (z w : C.cycles n) :
    C.homologyπ n z = C.homologyπ n w ↔
      ∃ x : C.X (n - 1), C.d (n - 1) n x = C.iCycles n z - C.iCycles n w := by
  constructor
  · intro h
    have h0 : C.homologyπ n (z - w) = 0 := by
      rw [map_sub, h, sub_self]
    rw [HomProduct.kernel_iff] at h0
    obtain ⟨x, hx⟩ := h0
    refine ⟨x, ?_⟩
    rw [hx, map_sub]
  · rintro ⟨x, hx⟩
    have h0 : C.homologyπ n (z - w) = 0 := by
      rw [HomProduct.kernel_iff]
      refine ⟨x, ?_⟩
      rw [map_sub]
      exact hx
    rw [map_sub, sub_eq_zero] at h0
    exact h0

/-- Kernel criterion for a cycle in degree `m + 1`. -/
theorem kernel_iff_succ (C : ComplexOf R) (m : ℤ) (z : C.cycles (m + 1)) :
    C.homologyπ (m + 1) z = 0 ↔
      ∃ x : C.X m, C.d m (m + 1) x = C.iCycles (m + 1) z := by
  have h := HomProduct.kernel_iff C (m + 1) z
  have e : m + 1 - 1 = m := by omega
  rw [e] at h
  exact h

/-- Boundary criterion for two cycles in degree `m + 1`. -/
theorem homologyπ_eq_iff_boundary_succ (C : ComplexOf R) (m : ℤ)
    (z w : C.cycles (m + 1)) :
    C.homologyπ (m + 1) z = C.homologyπ (m + 1) w ↔
      ∃ x : C.X m, C.d m (m + 1) x = C.iCycles (m + 1) z - C.iCycles (m + 1) w := by
  have h := homologyπ_eq_iff_boundary C (m + 1) z w
  have e : m + 1 - 1 = m := by omega
  rw [e] at h
  exact h

/-- Differential of a once-shifted complex, evaluated. -/
theorem shiftComplex_d_one_apply (C : ComplexOf R) (a : ℤ) (x : C.X (a + 1)) :
    (shiftComplex C 1).d a (a + 1) x = - C.d (a + 1) (a + 1 + 1) x := by
  rw [shiftComplex_d]
  show scalarHom (shiftSign R 1) (C.X (a + 1 + 1)) (C.d (a + 1) (a + 1 + 1) x) =
    - C.d (a + 1) (a + 1 + 1) x
  rw [shiftSign_one, scalarHom_apply, neg_one_smul]

/-- First exactness: `H^q(A) → H^q(B) → H^q(cone v)` is exact at `H^q(B)`. -/
theorem cone_incl_exact {A B : ComplexOf R} (v : A ⟶ B) (q : ℤ) :
    Function.Exact (HomologicalComplex.homologyMap v q)
      (HomologicalComplex.homologyMap (coneIncl v) q) := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  intro y
  constructor
  · -- a class killed by `coneIncl` comes from `H^q(v)`
    intro hy
    obtain ⟨z, rfl⟩ := class_surj_int B (a + 1) y
    rw [map_class_int] at hy
    rw [kernel_iff_succ] at hy
    obtain ⟨c, hc⟩ := hy
    set p : ↥(A.X (a + 1)) := c.1
    set q' : ↥(B.X a) := c.2
    have hc' : (cone v).d a (a + 1) (p, q') = (0, B.iCycles (a + 1) z) := by
      have h1 : (cone v).iCycles (a + 1)
          (HomologicalComplex.cyclesMap (coneIncl v) (a + 1) z) =
          ((0 : ↥(A.X (a + 1 + 1))), B.iCycles (a + 1) z) := by
        rw [map_cycle_int]
        rfl
      rw [← h1]
      exact hc
    rw [cone_d_pair] at hc'
    have hp : A.d (a + 1) (a + 1 + 1) p = 0 := by
      have := congrArg Prod.fst hc'
      simpa using this
    have hvq : v.f (a + 1) p + B.d a (a + 1) q' = B.iCycles (a + 1) z := by
      have := congrArg Prod.snd hc'
      simpa using this
    obtain ⟨w, hw⟩ := HomProduct.lift_exists A (a + 1) p hp
    refine ⟨A.homologyπ (a + 1) w, ?_⟩
    rw [map_class_int]
    have hbound : ∃ x : B.X a, B.d a (a + 1) x =
        B.iCycles (a + 1) (HomologicalComplex.cyclesMap v (a + 1) w) -
          B.iCycles (a + 1) z := by
      refine ⟨-q', ?_⟩
      rw [map_cycle_int, map_neg, hw]
      rw [← hvq]
      abel
    exact (homologyπ_eq_iff_boundary_succ B a _ z).mpr hbound
  · -- the image of `H^q(v)` is killed by `coneIncl`
    rintro ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := class_surj_int A (a + 1) x
    rw [map_class_int, map_class_int]
    rw [kernel_iff_succ]
    refine ⟨(A.iCycles (a + 1) w, 0), ?_⟩
    have hw : A.d (a + 1) (a + 1 + 1) (A.iCycles (a + 1) w) = 0 :=
      cycle_closed_int A (a + 1) w
    rw [cone_d_pair, hw, map_zero, add_zero]
    rw [map_cycle_int, map_cycle_int]
    simp [coneIncl_apply]

/-- Second exactness: `H^q(B) → H^q(cone v) → H^q(A[1])` is exact at `H^q(cone v)`. -/
theorem cone_proj_exact {A B : ComplexOf R} (v : A ⟶ B) (q : ℤ) :
    Function.Exact (HomologicalComplex.homologyMap (coneIncl v) q)
      (HomologicalComplex.homologyMap (coneProj v) q) := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  intro y
  constructor
  · -- a class killed by `coneProj` comes from `H^q(B)`
    intro hy
    obtain ⟨z, rfl⟩ := class_surj_int (cone v) (a + 1) y
    rw [map_class_int] at hy
    rw [kernel_iff_succ] at hy
    obtain ⟨c, hc⟩ := hy
    -- write `z` as `(p, q')`
    set zc : (cone v).X (a + 1) := (cone v).iCycles (a + 1) z
    set p : ↥(A.X (a + 1 + 1)) := zc.1
    set q' : ↥(B.X (a + 1)) := zc.2
    have hzval : zc = (p, q') := rfl
    have hzc : (cone v).d (a + 1) (a + 1 + 1) zc = 0 :=
      cycle_closed_int (cone v) (a + 1) z
    have hzcycle : (cone v).d (a + 1) (a + 1 + 1) (p, q') = 0 := by
      rw [← hzval]; exact hzc
    rw [cone_d_pair] at hzcycle
    have hp : A.d (a + 1 + 1) (a + 1 + 1 + 1) p = 0 := by
      have := congrArg Prod.fst hzcycle
      simpa using this
    have hvq : v.f (a + 1 + 1) p + B.d (a + 1) (a + 1 + 1) q' = 0 := by
      have := congrArg Prod.snd hzcycle
      simpa using this
    -- `c` is the preimage in `(shiftComplex A 1).X a = A.X (a + 1)`
    have hc' : (shiftComplex A 1).d a (a + 1) c = p := by
      have h1 : (shiftComplex A 1).iCycles (a + 1)
          (HomologicalComplex.cyclesMap (coneProj v) (a + 1) z) = p := by
        rw [map_cycle_int]
        change (coneProj v).f (a + 1) zc = p
        rfl
      rw [← h1]
      exact hc
    rw [shiftComplex_d_one_apply] at hc'
    -- so `d_A c = -p`
    have hdc : A.d (a + 1) (a + 1 + 1) c = -p := by
      have := congrArg Neg.neg hc'
      simpa using this
    -- build the cycle in `B` at `a + 1`
    have hcyc : B.d (a + 1) (a + 1 + 1) (q' - v.f (a + 1) c) = 0 := by
      have hcomm : B.d (a + 1) (a + 1 + 1) (v.f (a + 1) c) =
          v.f (a + 1 + 1) (A.d (a + 1) (a + 1 + 1) c) := by
        have h := v.comm (a + 1) (a + 1 + 1)
        exact congrArg (fun φ : A.X (a + 1) ⟶ B.X (a + 1 + 1) =>
          (ModuleCat.Hom.hom φ) c) h
      rw [map_sub, hcomm, hdc, map_neg]
      rw [← hvq]
      abel
    obtain ⟨w, hw⟩ := HomProduct.lift_exists B (a + 1) (q' - v.f (a + 1) c) hcyc
    refine ⟨B.homologyπ (a + 1) w, ?_⟩
    rw [map_class_int]
    have hbound : ∃ x : (cone v).X a,
        (cone v).d a (a + 1) x =
          (cone v).iCycles (a + 1)
            (HomologicalComplex.cyclesMap (coneIncl v) (a + 1) w) -
          (cone v).iCycles (a + 1) z := by
      refine ⟨(-c, 0), ?_⟩
      have hd : (cone v).d a (a + 1) (-c, 0) = (-p, - v.f (a + 1) c) := by
        rw [cone_d_pair, map_neg, map_neg, map_zero, add_zero]
        rw [hdc]
        simp
      have hiL : (cone v).iCycles (a + 1)
          (HomologicalComplex.cyclesMap (coneIncl v) (a + 1) w) =
          ((0 : ↥(A.X (a + 1 + 1))), q' - v.f (a + 1) c) := by
        rw [map_cycle_int, hw]
        rfl
      have hiR : (cone v).iCycles (a + 1) z = (p, q') := hzval
      rw [hd, hiL, hiR]
      apply Prod.ext
      · show -p = (0 : ↥(A.X (a + 1 + 1))) - p
        abel
      · show -v.f (a + 1) c = (q' - v.f (a + 1) c) - q'
        abel
    exact (homologyπ_eq_iff_boundary_succ (cone v) a _ z).mpr hbound
  · -- the composite is zero on homology
    rintro ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := class_surj_int B (a + 1) x
    have hcomp : HomologicalComplex.homologyMap (coneIncl v) (a + 1) ≫
        HomologicalComplex.homologyMap (coneProj v) (a + 1) = 0 := by
      rw [← HomologicalComplex.homologyMap_comp, coneIncl_comp_coneProj,
        HomologicalComplex.homologyMap_zero]
    have h := congrArg (fun φ => (ModuleCat.Hom.hom φ)
      ((B.homologyπ (a + 1)) w)) hcomp
    simpa [ModuleCat.comp_apply] using h

/-- Third exactness: `H^q(cone v) → H^q(A[1]) → H^q(B[1])` is exact at `H^q(A[1])`. -/
theorem cone_shift_exact {A B : ComplexOf R} (v : A ⟶ B) (q : ℤ) :
    Function.Exact (HomologicalComplex.homologyMap (coneProj v) q)
      (HomologicalComplex.homologyMap (shiftMap v 1) q) := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  intro y
  constructor
  · -- a class killed by `shiftMap v` comes from `H^q(coneProj)`
    intro hy
    obtain ⟨z, rfl⟩ := class_surj_int (shiftComplex A 1) (a + 1) y
    rw [map_class_int] at hy
    rw [kernel_iff_succ] at hy
    obtain ⟨b, hb⟩ := hy
    -- `z` has underlying `p ∈ A.X (a+1+1)`, a cycle in `A`
    set zc : (shiftComplex A 1).X (a + 1) := (shiftComplex A 1).iCycles (a + 1) z
    set p : ↥(A.X (a + 1 + 1)) := zc
    have hp : A.d (a + 1 + 1) (a + 1 + 1 + 1) p = 0 := by
      have h := cycle_closed_int (shiftComplex A 1) (a + 1) z
      have h2 : (shiftComplex A 1).d (a + 1) (a + 1 + 1) p = 0 := h
      rw [shiftComplex_d_one_apply] at h2
      exact neg_eq_zero.mp h2
    have hbi : (shiftComplex B 1).iCycles (a + 1)
        (HomologicalComplex.cyclesMap (shiftMap v 1) (a + 1) z) =
        v.f (a + 1 + 1) p := by
      rw [map_cycle_int]
      rfl
    rw [hbi] at hb
    rw [shiftComplex_d_one_apply] at hb
    have hdb : B.d (a + 1) (a + 1 + 1) b = - v.f (a + 1 + 1) p := by
      have := congrArg Neg.neg hb
      simpa using this
    -- build a cycle in `cone v` at degree `a + 1`
    have hcycle : (cone v).d (a + 1) (a + 1 + 1)
        ((p, b) : (cone v).X (a + 1)) = 0 := by
      rw [cone_d_pair, hp, hdb]
      simp
    obtain ⟨c, hc⟩ := HomProduct.lift_exists (cone v) (a + 1) (p, b) hcycle
    refine ⟨(cone v).homologyπ (a + 1) c, ?_⟩
    rw [map_class_int]
    have hi : (shiftComplex A 1).iCycles (a + 1)
        (HomologicalComplex.cyclesMap (coneProj v) (a + 1) c) =
        (shiftComplex A 1).iCycles (a + 1) z := by
      rw [map_cycle_int]
      change (coneProj v).f (a + 1) ((cone v).iCycles (a + 1) c) = p
      rw [hc]
      exact coneProj_apply v (a + 1) p b
    apply (homologyπ_eq_iff_boundary_succ (shiftComplex A 1) a _ z).mpr
    refine ⟨0, ?_⟩
    rw [map_zero, hi, sub_self]
  · -- the image of `H^q(coneProj)` is killed by `H^q(shiftMap v)`
    rintro ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := class_surj_int (cone v) (a + 1) x
    rw [map_class_int, map_class_int]
    rw [kernel_iff_succ]
    -- the cycle `w` has underlying `(p, q')`, with `v p = -d_B q'`
    set wc : (cone v).X (a + 1) := (cone v).iCycles (a + 1) w
    set p : ↥(A.X (a + 1 + 1)) := wc.1
    set q' : ↥(B.X (a + 1)) := wc.2
    have hwval : wc = (p, q') := rfl
    have hwcycle : (cone v).d (a + 1) (a + 1 + 1) (p, q') = 0 := by
      rw [← hwval]; exact cycle_closed_int (cone v) (a + 1) w
    rw [cone_d_pair] at hwcycle
    have hp : A.d (a + 1 + 1) (a + 1 + 1 + 1) p = 0 := by
      have := congrArg Prod.fst hwcycle
      simpa using this
    have hvq : v.f (a + 1 + 1) p + B.d (a + 1) (a + 1 + 1) q' = 0 := by
      have := congrArg Prod.snd hwcycle
      simpa using this
    -- the iCycles of the shifted cycle is `v p`
    have hcycval : (shiftComplex B 1).iCycles (a + 1)
        (HomologicalComplex.cyclesMap (shiftMap v 1) (a + 1)
          (HomologicalComplex.cyclesMap (coneProj v) (a + 1) w)) =
        v.f (a + 1 + 1) p := by
      rw [map_cycle_int, map_cycle_int]
      change (shiftMap v 1).f (a + 1) ((coneProj v).f (a + 1) wc) = v.f (a + 1 + 1) p
      rfl
    rw [hcycval]
    refine ⟨q', ?_⟩
    have hdb : B.d (a + 1) (a + 1 + 1) q' = - v.f (a + 1 + 1) p := by
      calc B.d (a + 1) (a + 1 + 1) q' =
            (v.f (a + 1 + 1) p + B.d (a + 1) (a + 1 + 1) q') - v.f (a + 1 + 1) p := by
              abel
        _ = 0 - v.f (a + 1 + 1) p := by rw [hvq]
        _ = - v.f (a + 1 + 1) p := by simp
    rw [shiftComplex_d_one_apply, hdb, neg_neg]

end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
end
