import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedQuasiIso.Column

noncomputable section
open CategoryTheory HomologicalComplex
namespace ImplicitAtlas.Full.HA.CompactCech.NormalizedQuasiIso

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F G : KComplex R X} {n : ℕ}
  (C : CompactCover X n) (u : KArrow F G)

abbrev totalCone := cone (cechCoeffMap C u)

/-- The actual cone of the actual coefficient map, in total degree. -/
theorem totalCone_d (q : ℤ) (z : (totalCone C u).X q) :
    (totalCone C u).d q (q+1) z =
      (-cechD C F (q+1) z.1, coeffGraded C u (q+1) z.1 + cechD C G q z.2) := by
  rcases z with ⟨a,b⟩
  rw [cone_d_pair,cechTotal_d,cechTotal_d]
  rfl

def LowZero (q : ℤ) (p : ℕ) (z : (totalCone C u).X q) : Prop :=
  ∀ k < p, z.1 k = 0 ∧ z.2 k = 0

theorem cone_d_lowZero (q : ℤ) (p : ℕ) (z : (totalCone C u).X q)
    (h : LowZero C u q p z) :
    LowZero C u (q+1) p ((totalCone C u).d q (q+1) z) := by
  intro k hk
  rw [totalCone_d]
  constructor
  · change -(cechD C F (q+1) z.1 k) = 0
    rw [d_lowZero C F (q+1) z.1 p (fun j hj => (h j hj).1) k hk,neg_zero]
  · change (coeffGraded C u (q+1) z.1 k) + (cechD C G q z.2 k) = 0
    rw [coeffGraded_apply,(h k hk).1,map_zero,
      d_lowZero C G q z.2 p (fun j hj => (h j hj).2) k hk,add_zero]

/-- Kill the first remaining Čech column using actual objectwise cone acyclicity;
higher columns can be changed but no lower column is reintroduced. -/
theorem eliminateColumn (hu : objectwiseIso u) (m : ℤ) (p : ℕ)
    (z : (totalCone C u).X (m+1))
    (hz : (totalCone C u).d (m+1) (m+1+1) z = 0)
    (hlow : LowZero C u (m+1) p z) :
    ∃ w : (totalCone C u).X m,
      LowZero C u (m+1) (p+1) (z - (totalCone C u).d m (m+1) w) := by
  classical
  rw [totalCone_d] at hz
  have hA : cechD C F (m+1+1) z.1 = 0 :=
    neg_eq_zero.mp (congrArg Prod.fst hz)
  have hB : coeffGraded C u (m+1+1) z.1 + cechD C G (m+1) z.2 = 0 :=
    congrArg Prod.snd hz
  let s : R := (-1 : R)^p
  have hs : s*s=1 := sign_sq (R:=R) p
  have hrow : ∀ T : {T : Finset (Fin n) // T.card = p+1},
      ∃ c : (F.obj (C.overlap T.val)).X (m+1-p),
      ∃ d : (G.obj (C.overlap T.val)).X (m-p),
        -(s • (F.obj (C.overlap T.val)).d (m+1-p) (m+1+1-p) c) = z.1 p T ∧
        (u.app (C.overlap T.val)).f (m+1-p) c +
          s • (G.obj (C.overlap T.val)).d (m-p) (m+1-p) d = z.2 p T := by
    intro T
    have ha : s • (F.obj (C.overlap T.val)).d (m+1+1-p) (m+1+1+1-p) (z.1 p T) = 0 := by
      rw [← vertical_at C F (m+1+1) z.1 p (fun j hj => (hlow j hj).1) T,hA]
      rfl
    have hb : (u.app (C.overlap T.val)).f (m+1+1-p) (z.1 p T) +
        s • (G.obj (C.overlap T.val)).d (m+1-p) (m+1+1-p) (z.2 p T) = 0 := by
      have h := congrFun (congrFun hB p) T
      change coeffGraded C u (m+1+1) z.1 p T + cechD C G (m+1) z.2 p T = 0 at h
      rw [coeffGraded_apply, coeffCol_apply,
        vertical_at C G (m+1) z.2 p (fun j hj => (hlow j hj).2) T] at h
      exact h
    exact signedColumnLift (u.app (C.overlap T.val)) (hu _) s hs
      (m-p) (m+1-p) (m+1+1-p) (m+1+1+1-p) (by omega) (by omega) (by omega)
      (z.1 p T) (z.2 p T) ha hb
  choose c d hc hd using hrow
  let wA : CechGraded C F (m+1) := Function.update 0 p c
  let wB : CechGraded C G m := Function.update 0 p d
  let w : (totalCone C u).X m := (wA,wB)
  have hwpA : w.1 p = c := by
    change wA p = c
    simp [wA]
  have hwpB : w.2 p = d := by
    change wB p = d
    simp [wB]
  have hwlow : LowZero C u m p w := by
    intro k hk
    constructor
    · change wA k=0
      simp [wA, Function.update_of_ne (Nat.ne_of_lt hk)]
    · change wB k=0
      simp [wB, Function.update_of_ne (Nat.ne_of_lt hk)]
  have hDlow := cone_d_lowZero C u m p w hwlow
  have hpA : ((totalCone C u).d m (m+1) w).1 p = z.1 p := by
    rw [totalCone_d]
    funext T
    change -(cechD C F (m+1) w.1 p T) = z.1 p T
    rw [vertical_at C F (m+1) w.1 p (fun j hj => (hwlow j hj).1) T, hwpA]
    exact hc T
  have hpB : ((totalCone C u).d m (m+1) w).2 p = z.2 p := by
    rw [totalCone_d]
    funext T
    change coeffGraded C u (m+1) w.1 p T + cechD C G m w.2 p T = z.2 p T
    rw [coeffGraded_apply, coeffCol_apply,
      vertical_at C G m w.2 p (fun j hj => (hwlow j hj).2) T,hwpA,hwpB]
    exact hd T
  refine ⟨w, ?_⟩
  intro k hk
  have hkle : k ≤ p := Nat.lt_succ_iff.mp hk
  rcases lt_or_eq_of_le hkle with hlt|rfl
  · constructor
    · change z.1 k - ((totalCone C u).d m (m+1) w).1 k = 0
      rw [(hlow k hlt).1,(hDlow k hlt).1,sub_zero]
    · change z.2 k - ((totalCone C u).d m (m+1) w).2 k = 0
      rw [(hlow k hlt).2,(hDlow k hlt).2,sub_zero]
  · constructor
    · change z.1 k - ((totalCone C u).d m (m+1) w).1 k = 0
      rw [hpA,sub_self]
    · change z.2 k - ((totalCone C u).d m (m+1) w).2 k = 0
      rw [hpB,sub_self]

/-- Finite Čech filtration: successively remove columns 0 through n-1.
All columns p ≥ n are zero by the finite-simplex cardinality bound. -/
theorem totalCone_acyclic (hu : objectwiseIso u) : Acyclic (totalCone C u) := by
  apply (acyclic_step_iff _).mpr
  intro m z hz
  have hstep : ∀ (p : ℕ), ∃ w : (totalCone C u).X m,
      LowZero C u (m+1) p (z - (totalCone C u).d m (m+1) w) := by
    intro p
    induction p with
    | zero =>
        exact ⟨0, fun k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ p ih =>
        obtain ⟨w,hw⟩ := ih
        have hcycle : (totalCone C u).d (m+1) (m+1+1)
            (z - (totalCone C u).d m (m+1) w) = 0 := by
          rw [map_sub,hz,← ModuleCat.comp_apply,HomologicalComplex.d_comp_d]
          simp
        obtain ⟨v,hv⟩ := eliminateColumn C u hu m p _ hcycle hw
        refine ⟨w+v,?_⟩
        rw [map_add,sub_add_eq_sub_sub]
        exact hv
  obtain ⟨w,hw⟩ := hstep n
  let r := z - (totalCone C u).d m (m+1) w
  have hr : r=0 := by
    apply Prod.ext
    · funext p
      by_cases hp : p<n
      · exact (hw p hp).1
      · exact cechColumn_high C F p (m+1+1-p) (Nat.le_of_not_gt hp) (r.1 p)
    · funext p
      by_cases hp : p<n
      · exact (hw p hp).2
      · exact cechColumn_high C G p (m+1-p) (Nat.le_of_not_gt hp) (r.2 p)
  exact ⟨w,(sub_eq_zero.mp hr).symm⟩

theorem finiteCoverQuasiIso (hu : objectwiseIso u) : isQuasiIso (cechCoeffMap C u) :=
  (cone_acyclic_proof _).mpr (totalCone_acyclic C u hu)

end ImplicitAtlas.Full.HA.CompactCech.NormalizedQuasiIso
