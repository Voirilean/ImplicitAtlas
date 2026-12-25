import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP

set_option maxHeartbeats 1000000
variable {R X : Type} [CommRing R] [TopologicalSpace X]

private theorem local_primitive {C E : ComplexOf R} (g : C ⟶ E)
    (hg : isQuasiIso g) (s : R) (hs : s*s=1)
    (i j k l : ℤ) (hij : i+1=j) (hjk : j+1=k) (hkl : k+1=l)
    (a : C.X k) (b : E.X j)
    (ha : s • C.d k l a = 0) (hb : g.f k a + s • E.d j k b = 0) :
    ∃ c : C.X j, ∃ d : E.X i,
      -(s • C.d j k c) = a ∧ g.f j c + s • E.d i j d = b := by
  subst j
  subst k
  subst l
  have hA : C.d (i+1+1) (i+1+1+1) a = 0 := by
    have hs' := congrArg (fun x : C.X (i+1+1+1) => s • x) ha
    simpa only [smul_smul,hs,one_smul,smul_zero] using hs'
  have cz : (cone g).d (i+1) (i+1+1) (a,s • b) = 0 := by
    rw [cone_d_pair,hA,neg_zero,map_smul,hb]
    rfl
  obtain ⟨⟨c,d⟩,h⟩ := (acyclic_step_iff _).mp ((cone_acyclic_proof g).mp hg) i _ cz
  rw [cone_d_pair] at h
  have h1 : -C.d (i+1) (i+1+1) c = a := congrArg Prod.fst h
  have h2 : g.f (i+1) c + E.d i (i+1) d = s • b := congrArg Prod.snd h
  refine ⟨s • c,d,?_,?_⟩
  · rw [map_smul, smul_smul, hs, one_smul]
    exact h1
  · rw [map_smul, ← smul_add, h2,smul_smul,hs,one_smul]

private theorem total_diag (A : KColumns R X) (n : ℕ) (K : KSet X) (m : ℤ)
    (x : (A.totalAt n K).X m) (p : Fin (n+1))
    (hx : ∀ q : Fin (n+1), q.val < p.val → x q=0) :
    (A.totalAt n K).d m (m+1) x p =
      ((-1 : R) ^ p.val) • ((A.col p.val).obj K).d
        (m - (p.val : ℤ)) (m+1 - (p.val : ℤ)) (x p) := by
  rw [KColumns.totalAt_d_apply]
  have hhor : ColTot.hor (fun p => (A.col p).obj K) (fun p => (A.v p).app K) n m p x = 0 := by
    obtain ⟨q,hq⟩ := p
    cases q with
    | zero => rw [ColTot.hor_zero]
    | succ q =>
      rw [ColTot.hor_succ, hx ⟨q,by omega⟩ (by simp), map_zero]
  rw [hhor,add_zero]

section
variable (A B : KColumns R X) (φ : KColumnsHom A B) (n : ℕ) (K : KSet X)

private abbrev totalCone := cone ((φ.totalMap n).app K)

private def startsZero (j : ℕ) (m : ℤ) (z : (totalCone A B φ n K).X m) : Prop :=
  ∀ p : Fin (n+1), p.val < j → z.1 p=0 ∧ z.2 p=0

private theorem cone_diag (m : ℤ) (z : (totalCone A B φ n K).X m)
    (p : Fin (n+1)) (hz : startsZero A B φ n K p.val m z) :
    let d := (totalCone A B φ n K).d m (m+1) z
    d.1 p = -(((-1 : R)^p.val) • ((A.col p.val).obj K).d
      (m+1-(p.val : ℤ)) (m+1+1-(p.val : ℤ)) (z.1 p)) ∧
    d.2 p = ((φ.app p.val).app K).f (m+1-(p.val : ℤ)) (z.1 p) +
      ((-1 : R)^p.val) • ((B.col p.val).obj K).d
         (m-(p.val : ℤ)) (m+1-(p.val : ℤ)) (z.2 p) := by
  obtain ⟨a,b⟩ := z
  dsimp only [totalCone]
  rw [cone_d_pair]
  change -((A.totalAt n K).d (m+1) (m+1+1) a p) = _ ∧
     ((φ.totalMap n).app K).f (m+1) a p + (B.totalAt n K).d m (m+1) b p = _
  rw [total_diag A n K _ a p (fun q h => (hz q h).1),
    total_diag B n K _ b p (fun q h => (hz q h).2), KColumnsHom.totalMap_apply]
  exact ⟨rfl,rfl⟩

private theorem clear_column (m : ℤ) (z : (totalCone A B φ n K).X (m+1))
    (hz : (totalCone A B φ n K).d (m+1) (m+1+1) z=0)
    (p : Fin (n+1)) (hprev : startsZero A B φ n K p.val (m+1) z)
    (hφ : isQuasiIso ((φ.app p.val).app K)) :
    ∃ y : (totalCone A B φ n K).X m,
      startsZero A B φ n K (p.val+1) (m+1)
        (z - (totalCone A B φ n K).d m (m+1) y) := by
  have hd := cone_diag A B φ n K (m+1) z p hprev
  rw [hz] at hd
  let s : R := (-1 : R)^p.val
  have hs : s*s=1 := by
    dsimp [s]
    rw [← mul_pow, neg_mul_neg, one_mul,one_pow]
  have ha : s • ((A.col p.val).obj K).d (m+1+1-(p.val : ℤ))
      (m+1+1+1-(p.val : ℤ)) (z.1 p)=0 :=
    neg_eq_zero.mp hd.1.symm
  have hb : ((φ.app p.val).app K).f (m+1+1-(p.val : ℤ)) (z.1 p) +
      s • ((B.col p.val).obj K).d (m+1-(p.val : ℤ)) (m+1+1-(p.val : ℤ)) (z.2 p)=0 :=
    hd.2.symm
  obtain ⟨c,d,hc,hd⟩ := local_primitive ((φ.app p.val).app K) hφ s hs
    (m-(p.val : ℤ)) (m+1-(p.val : ℤ)) (m+1+1-(p.val : ℤ)) (m+1+1+1-(p.val : ℤ))
    (by omega) (by omega) (by omega) (z.1 p) (z.2 p) ha hb
  let y : (totalCone A B φ n K).X m :=
    (Pi.single p c, Pi.single p d)
  have hy : startsZero A B φ n K p.val m y := by
    intro q hq
    have hne : q ≠ p := by intro e; subst q; exact (Nat.lt_irrefl _) hq
    change (Pi.single (f := fun q : Fin (n+1) => ↥(((A.col q.val).obj K).X (m+1-(q.val : ℤ)))) p c q = 0) ∧
      (Pi.single (f := fun q : Fin (n+1) => ↥(((B.col q.val).obj K).X (m-(q.val : ℤ)))) p d q = 0)
    exact ⟨Pi.single_eq_of_ne (f := fun q : Fin (n+1) => ↥(((A.col q.val).obj K).X (m+1-(q.val : ℤ)))) hne c,
      Pi.single_eq_of_ne (f := fun q : Fin (n+1) => ↥(((B.col q.val).obj K).X (m-(q.val : ℤ)))) hne d⟩
  refine ⟨y,?_⟩
  intro q hq
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | he
  · have hqy : startsZero A B φ n K q.val m y := fun u hu => hy u (hu.trans hlt)
    have hdy := cone_diag A B φ n K m y q hqy
    have hyq := hy q hlt
    rw [hyq.1,hyq.2,map_zero,map_zero,map_zero,smul_zero,smul_zero,neg_zero,add_zero] at hdy
    have hzq := hprev q hlt
    change z.1 q - ((totalCone A B φ n K).d m (m+1) y).1 q = 0 ∧
      z.2 q - ((totalCone A B φ n K).d m (m+1) y).2 q = 0
    rw [hzq.1,hzq.2,hdy.1,hdy.2,sub_zero,sub_zero]
    exact ⟨rfl,rfl⟩
  · have he' : q=p := Fin.ext he
    subst q
    have hdy := cone_diag A B φ n K m y p hy
    have hy1 : y.1 p=c := by
      change Pi.single (f := fun q : Fin (n+1) => ↥(((A.col q.val).obj K).X (m+1-(q.val : ℤ)))) p c p = c
      exact Pi.single_eq_same (f := fun q : Fin (n+1) => ↥(((A.col q.val).obj K).X (m+1-(q.val : ℤ)))) p c
    have hy2 : y.2 p=d := by
      change Pi.single (f := fun q : Fin (n+1) => ↥(((B.col q.val).obj K).X (m-(q.val : ℤ)))) p d p = d
      exact Pi.single_eq_same (f := fun q : Fin (n+1) => ↥(((B.col q.val).obj K).X (m-(q.val : ℤ)))) p d
    rw [hy1,hy2,hc,hd] at hdy
    change z.1 p - ((totalCone A B φ n K).d m (m+1) y).1 p = 0 ∧
      z.2 p - ((totalCone A B φ n K).d m (m+1) y).2 p = 0
    rw [hdy.1,hdy.2,sub_self,sub_self]
    exact ⟨rfl,rfl⟩

private theorem total_quasi (hφ : ∀ p : ℕ, p≤n → isQuasiIso ((φ.app p).app K)) :
    isQuasiIso ((φ.totalMap n).app K) := by
  apply (cone_acyclic_proof _).mpr
  apply (acyclic_step_iff _).mpr
  intro m z hz
  let C := totalCone A B φ n K
  have hbuild : ∀ j : ℕ, j≤n+1 → ∃ y : C.X m,
      startsZero A B φ n K j (m+1) (z - C.d m (m+1) y) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨0, fun p hp => (Nat.not_lt_zero _ hp).elim⟩
    | succ j ih =>
      intro hj
      obtain ⟨y,hy⟩ := ih (by omega)
      let z' := z - C.d m (m+1) y
      have hzz : C.d (m+1) (m+1+1) z'=0 := by
        dsimp [z']
        rw [map_sub,hz,← ModuleCat.comp_apply,HomologicalComplex.d_comp_d]
        simp
      let p : Fin (n+1) := ⟨j,by omega⟩
      obtain ⟨y',h'⟩ := clear_column A B φ n K m z' hzz p hy (hφ j (by omega))
      refine ⟨y+y',?_⟩
      rw [map_add]
      change startsZero A B φ n K (j+1) (m+1) (z - (C.d m (m+1) y + C.d m (m+1) y'))
      rw [← sub_sub]
      exact h'
  obtain ⟨y,hy⟩ := hbuild (n+1) le_rfl
  refine ⟨y,?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  change (z - C.d m (m+1) y) = 0
  apply Prod.ext
  · funext p
    exact (hy p p.isLt).1
  · funext p
    exact (hy p p.isLt).2

end

theorem pure_total_maps :
  ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (A B : KColumns R X) (φ : KColumnsHom A B) (n : ℕ),
     ((∀ p : ℕ, p ≤ n → objectwiseIso (φ.app p)) → objectwiseIso (φ.totalMap n)) ∧
     ((∀ p : ℕ, p ≤ n → stalkQuasiIso (φ.app p)) → stalkQuasiIso (φ.totalMap n)) := by
  intro R X _ _ _ _ A B φ n
  constructor
  · intro h K
    exact total_quasi A B φ n K (fun p hp => h p hp K)
  · intro h x
    exact total_quasi A B φ n ⟨{x}, isCompact_singleton⟩ (fun p hp => h p hp x)

end ImplicitAtlas.Full.XP
