import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 1000000
variable {R : Type} [CommRing R]

-- Name the predicates with both indices before reindexing; this avoids
-- rewriting an index under a dependent variable binder.
private def AcyclicPair (C : ComplexOf R) (i j : ℤ) : Prop :=
  ∀ z : C.X j, C.d j (j+1) z = 0 → ∃ y : C.X i, C.d i j y = z

/-- The same acyclicity criterion, indexed by the previous degree. -/
theorem acyclic_step_iff (C : ComplexOf R) : Acyclic C ↔
    ∀ m (z : C.X (m+1)), C.d (m+1) (m+1+1) z = 0 →
      ∃ y : C.X m, C.d m (m+1) y = z := by
  change (∀ q, AcyclicPair C (q-1) q) ↔ ∀ m, AcyclicPair C m (m+1)
  constructor
  · intro h m
    have h' := h (m+1)
    rw [show m+1-1=m by omega] at h'
    exact h'
  · intro h q
    have h' := h (q-1)
    rw [show q-1+1=q by omega] at h'
    exact h'

private def InjectPair {A B : ComplexOf R} (u : A ⟶ B) (i j : ℤ) : Prop :=
  ∀ a : A.X j, A.d j (j+1) a = 0 →
    (∃ b : B.X i, B.d i j b = u.f j a) →
    ∃ a' : A.X i, A.d i j a' = a

private def SurjPair {A B : ComplexOf R} (u : A ⟶ B) (i j : ℤ) : Prop :=
  ∀ b : B.X j, B.d j (j+1) b = 0 →
    ∃ a : A.X j, A.d j (j+1) a = 0 ∧
      ∃ b' : B.X i, u.f j a + B.d i j b' = b

/-- Reindexing the genuine cycle criteria aligns degrees with the cone. -/
theorem quasi_iff_cone_steps {A B : ComplexOf R} (u : A ⟶ B) :
    isQuasiIso u ↔
      (∀ (m : ℤ) (a : A.X (m+1+1)), A.d (m+1+1) (m+1+1+1) a = 0 →
        (∃ b : B.X (m+1), B.d (m+1) (m+1+1) b = u.f (m+1+1) a) →
        ∃ a' : A.X (m+1), A.d (m+1) (m+1+1) a' = a) ∧
      (∀ (m : ℤ) (b : B.X (m+1)), B.d (m+1) (m+1+1) b = 0 →
        ∃ a : A.X (m+1), A.d (m+1) (m+1+1) a = 0 ∧
          ∃ b' : B.X m, u.f (m+1) a + B.d m (m+1) b' = b) := by
  rw [quasi_iff_cycle_criteria]
  change ((∀ n, InjectPair u (n-1) n) ∧ (∀ n, SurjPair u (n-1) n)) ↔
    ((∀ m, InjectPair u (m+1) (m+1+1)) ∧ (∀ m, SurjPair u m (m+1)))
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro m
      have h := hi (m+1+1)
      rw [show m+1+1-1=m+1 by omega] at h
      exact h
    · intro m
      have h := hs (m+1)
      rw [show m+1-1=m by omega] at h
      exact h
  · rintro ⟨hi,hs⟩
    constructor
    · intro n
      have h := hi (n-1-1)
      rw [show n-1-1+1=n-1 by omega, show n-1+1=n by omega] at h
      exact h
    · intro n
      have h := hs (n-1)
      rw [show n-1+1=n by omega] at h
      exact h

/-- The differential is the actual cone differential with the minus
sign in the shifted source component. -/
theorem cone_d_pair {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ)
    (a : A.X (m+1)) (b : B.X m) :
    (cone u).d m (m+1) (a,b) =
      ((-A.d (m+1) (m+1+1) a, u.f (m+1) a + B.d m (m+1) b) :
        A.X (m+1+1) × B.X (m+1)) := by
  rw [cone_d]
  calc
    coneD u m (a,b) = (shiftSign R 1 • A.d (m+1) (m+1+1) a,
      u.f (m+1) a + B.d m (m+1) b) := coneD_apply u m a b
    _ = _ := by rw [shiftSign_one,neg_one_smul]

/-- Pardon A.0.2: a quasi-isomorphism iff its actual shifted mapping
cone is acyclic. The proof uses the cycle and boundary representatives
of mathlib homology; the two directions are direct cone chases. -/
theorem cone_acyclic_proof {A B : ComplexOf R} (u : A ⟶ B) : cone_acyclic_iff u := by
  unfold cone_acyclic_iff
  rw [quasi_iff_cone_steps,acyclic_step_iff]
  constructor
  · rintro ⟨hi,hs⟩ m ⟨a,b⟩ hab
    rw [cone_d_pair] at hab
    have ha : A.d (m+1+1) (m+1+1+1) a = 0 :=
      neg_eq_zero.mp (congrArg Prod.fst hab)
    have hb : u.f (m+1+1) a + B.d (m+1) (m+1+1) b = 0 := congrArg Prod.snd hab
    have hba : B.d (m+1) (m+1+1) (-b) = u.f (m+1+1) a := by
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hb).symm
    obtain ⟨c,hc⟩ := hi m a ha ⟨-b,hba⟩
    have hcl : B.d (m+1) (m+1+1) (b + u.f (m+1) c) = 0 := by
      rw [map_add,differential_map_int]
      calc
        B.d (m+1) (m+1+1) b + u.f (m+1+1) (A.d (m+1) (m+1+1) c) =
          B.d (m+1) (m+1+1) b + u.f (m+1+1) a :=
            congrArg (fun z : A.X (m+1+1) => B.d (m+1) (m+1+1) b + u.f (m+1+1) z) hc
        _ = 0 := (add_comm _ _).trans hb
    obtain ⟨e,he,y,hy⟩ := hs m _ hcl
    refine ⟨(-c+e,y), ?_⟩
    rw [cone_d_pair]
    apply Prod.ext
    · simp [map_add,map_neg,hc,he]
    · change u.f (m+1) (-c+e) + B.d m (m+1) y = b
      rw [map_add,map_neg]
      calc
        -u.f (m+1) c + u.f (m+1) e + B.d m (m+1) y =
            -u.f (m+1) c + (u.f (m+1) e + B.d m (m+1) y) := by abel
        _ = b := by rw [hy]; abel
  · intro h
    constructor
    · intro m a ha
      rintro ⟨b,hb⟩
      have hz : (cone u).d (m+1) (m+1+1) (a,-b) = 0 := by
        rw [cone_d_pair,ha,map_neg,hb]
        simp
      obtain ⟨⟨c,y⟩,he⟩ := h m (a,-b) hz
      rw [cone_d_pair] at he
      refine ⟨-c, ?_⟩
      rw [map_neg]
      exact congrArg Prod.fst he
    · intro m b hb
      have hz : (cone u).d (m+1) (m+1+1) (0,b) = 0 := by
        rw [cone_d_pair,hb]
        simp
      obtain ⟨⟨a,y⟩,he⟩ := h m (0,b) hz
      rw [cone_d_pair] at he
      exact ⟨a,neg_eq_zero.mp (congrArg Prod.fst he),y,congrArg Prod.snd he⟩

theorem objectwise_cone_proof {X : Type} [TopologicalSpace X]
    {F G : KComplex R X} (u : KArrow F G) : objectwiseIso_iff_cone u := by
  constructor
  · intro h K
    exact (cone_acyclic_proof (u.app K)).mp (h K)
  · intro h K
    exact (cone_acyclic_proof (u.app K)).mpr (h K)

end ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP
open HA

/-- The five actual A.0–A.1 conclusions, for every commutative ring. -/
theorem signs_cones_proved :
    ∀ (R : Type) [CommRing R],
      SuperFlipPureTensor R ∧
      (∀ {A B : ComplexOf R} (f : A ⟶ B), cone_exact f ∧ cone_acyclic_iff f) ∧
      (∀ C : ComplexOf R, acyclic_iff_homology_isZero C) ∧
      (∀ {X : Type} [TopologicalSpace X] {F G : KComplex R X} (u : KArrow F G),
        objectwiseIso_iff_cone u) :=
  fun R _ => ⟨superFlip_proof R,fun f => ⟨cone_exact_proof f,cone_acyclic_proof f⟩,
    acyclic_zero_proof,objectwise_cone_proof⟩

end ImplicitAtlas.Full.XP
end
