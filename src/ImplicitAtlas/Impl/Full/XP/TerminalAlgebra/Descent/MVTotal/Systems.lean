import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof

/-!
# Systems of cochain complexes

A system is a family of complexes with transition maps along a preorder. It is
acyclic when every cocycle bounds after passing to a smaller index. One-point
systems give ordinary acyclicity, and the restriction cones over compact
neighbourhoods encode compact continuity (Pardon A.2.5). This file proves the
two-out-of-three property and shift invariance once for all of them.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R]

theorem d_d_int (C : ComplexOf R) (i j k : ℤ) (x : C.X i) : C.d j k (C.d i j x) = 0 :=
  congrArg (fun f : C.X i ⟶ C.X k => f x) (C.d_comp_d i j k)

/-- Degreewise short exactness of two chain maps. -/
def DegExact {A B C : ComplexOf R} (u : A ⟶ B) (v : B ⟶ C) : Prop :=
  ∀ n : ℤ, Function.Injective (u.f n) ∧ Function.Exact (u.f n) (v.f n) ∧
    Function.Surjective (v.f n)

/-- Cochain complexes indexed by a preorder, with transitions to smaller indices. -/
structure CSystem (R : Type) [CommRing R] (ι : Type) [Preorder ι] where
  obj : ι → ComplexOf R
  res : ∀ {L M : ι}, M ≤ L → (obj L ⟶ obj M)
  res_res : ∀ {L M N : ι} (h : M ≤ L) (g : N ≤ M) (n : ℤ) (x : (obj L).X n),
    (res g).f n ((res h).f n x) = (res (g.trans h)).f n x

namespace CSystem

variable {ι : Type} [Preorder ι]

/-- Levelwise chain maps commuting with the transitions. -/
structure Hom (S T : CSystem R ι) where
  app : ∀ L : ι, S.obj L ⟶ T.obj L
  naturality : ∀ {L M : ι} (h : M ≤ L) (n : ℤ) (x : (S.obj L).X n),
    (app M).f n ((S.res h).f n x) = (T.res h).f n ((app L).f n x)

/-- Levelwise degreewise short exactness. -/
def ShortExact {A B C : CSystem R ι} (f : Hom A B) (g : Hom B C) : Prop :=
  ∀ L : ι, DegExact (f.app L) (g.app L)

/-- Every cocycle bounds after passing to a smaller index. -/
def Acyclic (S : CSystem R ι) : Prop :=
  ∀ (m : ℤ) (L : ι) (z : (S.obj L).X (m+1)), (S.obj L).d (m+1) (m+1+1) z = 0 →
    ∃ (M : ι) (h : M ≤ L) (y : (S.obj M).X m),
      (S.obj M).d m (m+1) y = (S.res h).f (m+1) z

/-- Extensions of acyclic systems are acyclic. -/
theorem acyclic_middle {A B C : CSystem R ι} {f : Hom A B} {g : Hom B C}
    (h : ShortExact f g) (hA : A.Acyclic) (hC : C.Acyclic) : B.Acyclic := by
  intro m L b hb
  have hgb : (C.obj L).d (m+1) (m+1+1) ((g.app L).f (m+1) b) = 0 := by
    rw [differential_map_int, hb, map_zero]
  obtain ⟨M, hML, c, hc⟩ := hC m L _ hgb
  obtain ⟨b1, hb1⟩ := (h M m).2.2 c
  have hker : (g.app M).f (m+1) ((B.res hML).f (m+1) b - (B.obj M).d m (m+1) b1) = 0 := by
    rw [map_sub, ← differential_map_int, hb1, hc, g.naturality, sub_self]
  obtain ⟨a, ha⟩ := ((h M (m+1)).2.1 _).mp hker
  have hda : (A.obj M).d (m+1) (m+1+1) a = 0 := by
    apply (h M (m+1+1)).1
    rw [map_zero, ← differential_map_int, ha, map_sub, d_d_int, sub_zero,
      differential_map_int, hb, map_zero]
  obtain ⟨N, hNM, a', ha'⟩ := hA m M a hda
  refine ⟨N, hNM.trans hML, (B.res hNM).f m b1 + (f.app N).f m a', ?_⟩
  rw [map_add, differential_map_int (B.res hNM), differential_map_int (f.app N), ha',
    f.naturality hNM, ha, map_sub, B.res_res hML hNM]
  exact add_sub_cancel _ _

/-- Quotients of acyclic systems are acyclic. -/
theorem acyclic_quotient {A B C : CSystem R ι} {f : Hom A B} {g : Hom B C}
    (h : ShortExact f g) (hA : A.Acyclic) (hB : B.Acyclic) : C.Acyclic := by
  intro m L c hc
  obtain ⟨b, hb⟩ := (h L (m+1)).2.2 c
  have hgdb : (g.app L).f (m+1+1) ((B.obj L).d (m+1) (m+1+1) b) = 0 := by
    rw [← differential_map_int, hb, hc]
  obtain ⟨a, ha⟩ := ((h L (m+1+1)).2.1 _).mp hgdb
  have hda : (A.obj L).d (m+1+1) (m+1+1+1) a = 0 := by
    apply (h L (m+1+1+1)).1
    rw [map_zero, ← differential_map_int, ha, d_d_int]
  obtain ⟨M, hML, a', ha'⟩ := hA (m+1) L a hda
  have hcl : (B.obj M).d (m+1) (m+1+1) ((B.res hML).f (m+1) b - (f.app M).f (m+1) a') = 0 := by
    rw [map_sub, differential_map_int (B.res hML), differential_map_int (f.app M), ha',
      f.naturality hML, ha, sub_self]
  obtain ⟨N, hNM, b', hb'⟩ := hB m M _ hcl
  refine ⟨N, hNM.trans hML, (g.app N).f m b', ?_⟩
  have hgf : (g.app M).f (m+1) ((f.app M).f (m+1) a') = 0 :=
    ((h M (m+1)).2.1 _).mpr ⟨a', rfl⟩
  rw [differential_map_int (g.app N), hb', g.naturality hNM, map_sub, g.naturality hML, hb,
    hgf, sub_zero, C.res_res hML hNM]

/-- Subsystems of acyclic systems with acyclic quotient are acyclic. -/
theorem acyclic_sub {A B C : CSystem R ι} {f : Hom A B} {g : Hom B C}
    (h : ShortExact f g) (hB : B.Acyclic) (hC : C.Acyclic) : A.Acyclic := by
  intro m L a ha
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, m = n+1 := ⟨m-1, by omega⟩
  have hfa : (B.obj L).d (n+1+1) (n+1+1+1) ((f.app L).f (n+1+1) a) = 0 := by
    rw [differential_map_int, ha, map_zero]
  obtain ⟨M, hML, b, hb⟩ := hB (n+1) L _ hfa
  have hgb : (C.obj M).d (n+1) (n+1+1) ((g.app M).f (n+1) b) = 0 := by
    rw [differential_map_int, hb, ← f.naturality hML]
    exact ((h M (n+1+1)).2.1 _).mpr ⟨_, rfl⟩
  obtain ⟨N, hNM, c, hc⟩ := hC n M _ hgb
  obtain ⟨b', hb'⟩ := (h N n).2.2 c
  have hker : (g.app N).f (n+1) ((B.res hNM).f (n+1) b - (B.obj N).d n (n+1) b') = 0 := by
    rw [map_sub, g.naturality hNM, ← differential_map_int, hb', hc, sub_self]
  obtain ⟨a', ha'⟩ := ((h N (n+1)).2.1 _).mp hker
  refine ⟨N, hNM.trans hML, a', ?_⟩
  apply (h N (n+1+1)).1
  rw [← differential_map_int, ha', map_sub, d_d_int, sub_zero,
    differential_map_int (B.res hNM), hb, ← f.naturality hML, ← f.naturality hNM,
    A.res_res hML hNM]

/-- An identification of `S` with the shift of `T`, anticommuting with `d`. -/
structure Shift (S T : CSystem R ι) where
  e : ∀ (L : ι) (n : ℤ), (S.obj L).X n ≃+ (T.obj L).X (n+1)
  d_e : ∀ (L : ι) (n : ℤ) (x : (S.obj L).X n),
    (T.obj L).d (n+1) (n+1+1) (e L n x) = -(e L (n+1) ((S.obj L).d n (n+1) x))
  res_e : ∀ {L M : ι} (h : M ≤ L) (n : ℤ) (x : (S.obj L).X n),
    (T.res h).f (n+1) (e L n x) = e M n ((S.res h).f n x)

theorem Shift.acyclic_iff {S T : CSystem R ι} (s : Shift S T) : S.Acyclic ↔ T.Acyclic := by
  constructor
  · intro hS m L z hz
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, m = n+1 := ⟨m-1, by omega⟩
    obtain ⟨x, hx⟩ := (s.e L (n+1)).surjective z
    have hdx : (S.obj L).d (n+1) (n+1+1) x = 0 := by
      apply (s.e L (n+1+1)).injective
      have h := s.d_e L (n+1) x
      rw [hx, hz] at h
      rw [map_zero]
      exact neg_eq_zero.mp h.symm
    obtain ⟨M, hML, y, hy⟩ := hS n L x hdx
    refine ⟨M, hML, -(s.e M n y), ?_⟩
    rw [map_neg, s.d_e, neg_neg, hy, ← s.res_e, hx]
  · intro hT m L z hz
    have hcl : (T.obj L).d (m+1+1) (m+1+1+1) (s.e L (m+1) z) = 0 := by
      rw [s.d_e, hz, map_zero, neg_zero]
    obtain ⟨M, hML, y, hy⟩ := hT (m+1) L _ hcl
    obtain ⟨x, hx⟩ := (s.e M m).surjective y
    refine ⟨M, hML, -x, ?_⟩
    apply (s.e M (m+1)).injective
    rw [map_neg, map_neg, ← s.d_e, hx, hy, s.res_e]

/-- The one-point system of a single complex. -/
def const (C : ComplexOf R) : CSystem R Unit where
  obj _ := C
  res _ := 𝟙 C
  res_res _ _ _ _ := rfl

def constHom {C D : ComplexOf R} (u : C ⟶ D) : Hom (const C) (const D) where
  app _ := u
  naturality _ _ _ := rfl

theorem const_shortExact {A B C : ComplexOf R} {u : A ⟶ B} {v : B ⟶ C} (h : DegExact u v) :
    ShortExact (constHom u) (constHom v) := fun _ => h

theorem const_acyclic_iff (C : ComplexOf R) : (const C).Acyclic ↔ HA.Acyclic C := by
  rw [acyclic_step_iff]
  constructor
  · intro h m z hz
    obtain ⟨_, _, y, hy⟩ := h m () z hz
    exact ⟨y, hy⟩
  · intro h m L z hz
    obtain ⟨y, hy⟩ := h m z hz
    exact ⟨L, le_rfl, y, hy⟩

theorem shiftComplex_one_d (C : ComplexOf R) (n : ℤ) (x : C.X (n+1)) :
    (shiftComplex C 1).d n (n+1) x = -(C.d (n+1) (n+1+1) x) := by
  rw [shiftComplex_d]
  change shiftSign R 1 • C.d (n+1) (n+1+1) x = _
  rw [shiftSign_one, neg_one_smul]

def constShift (C : ComplexOf R) : Shift (const (shiftComplex C 1)) (const C) where
  e _ n := AddEquiv.refl (C.X (n+1))
  d_e _ n x := by
    change C.d (n+1) (n+1+1) x = -((shiftComplex C 1).d n (n+1) x)
    rw [shiftComplex_one_d, neg_neg]
  res_e _ _ _ := rfl

end CSystem
end ImplicitAtlas.Full.HA
end
