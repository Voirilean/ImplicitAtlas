import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Systems

/-!
# The three-column total complex of (hShK2)

For a commutative square `P → Q, Q' → S` the total complex of
`P → Q ⊕ Q' → S` carries the signs +, −, + on the internal differentials.
It is indexed here by `P^(n+2) × Q^(n+1) × Q'^(n+1) × S^n`.
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R]

/-- A commutative square of cochain complexes. -/
structure CSquare (R : Type) [CommRing R] where
  P : ComplexOf R
  Q : ComplexOf R
  Q' : ComplexOf R
  S : ComplexOf R
  α : P ⟶ Q
  β : P ⟶ Q'
  γ : Q ⟶ S
  δ : Q' ⟶ S
  comm : ∀ (n : ℤ) (x : P.X n), γ.f n (α.f n x) = δ.f n (β.f n x)

namespace CSquare
variable (s : CSquare R)

abbrev TotX (n : ℤ) : Type := ↥(s.P.X (n+1+1)) × ↥(s.Q.X (n+1)) × ↥(s.Q'.X (n+1)) × ↥(s.S.X n)

/-- The total differential. -/
def totD (n : ℤ) : s.TotX n →ₗ[R] s.TotX (n+1) where
  toFun x := (s.P.d (n+1+1) (n+1+1+1) x.1,
    s.α.f (n+1+1) x.1 - s.Q.d (n+1) (n+1+1) x.2.1,
    s.β.f (n+1+1) x.1 - s.Q'.d (n+1) (n+1+1) x.2.2.1,
    s.γ.f (n+1) x.2.1 - s.δ.f (n+1) x.2.2.1 + s.S.d n (n+1) x.2.2.2)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  map_smul' r x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub, smul_add]

theorem totD_totD (n : ℤ) (x : s.TotX n) : s.totD (n+1) (s.totD n x) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact d_d_int s.P _ _ _ x.1
  · change s.α.f (n+1+1+1) (s.P.d (n+1+1) (n+1+1+1) x.1) -
      s.Q.d (n+1+1) (n+1+1+1) (s.α.f (n+1+1) x.1 - s.Q.d (n+1) (n+1+1) x.2.1) = 0
    rw [map_sub, d_d_int, sub_zero, differential_map_int, sub_self]
  · change s.β.f (n+1+1+1) (s.P.d (n+1+1) (n+1+1+1) x.1) -
      s.Q'.d (n+1+1) (n+1+1+1) (s.β.f (n+1+1) x.1 - s.Q'.d (n+1) (n+1+1) x.2.2.1) = 0
    rw [map_sub, d_d_int, sub_zero, differential_map_int, sub_self]
  · change s.γ.f (n+1+1) (s.α.f (n+1+1) x.1 - s.Q.d (n+1) (n+1+1) x.2.1) -
      s.δ.f (n+1+1) (s.β.f (n+1+1) x.1 - s.Q'.d (n+1) (n+1+1) x.2.2.1) +
      s.S.d (n+1) (n+1+1) (s.γ.f (n+1) x.2.1 - s.δ.f (n+1) x.2.2.1 +
        s.S.d n (n+1) x.2.2.2) = 0
    simp only [map_sub, map_add, d_d_int, add_zero, differential_map_int, s.comm]
    abel

/-- The total complex of the square. -/
def tot : ComplexOf R :=
  CochainComplex.of (fun n => ModuleCat.of R (s.TotX n)) (fun n => ModuleCat.ofHom (s.totD n))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact s.totD_totD n x)

theorem tot_d_apply (n : ℤ) (x : s.TotX n) : s.tot.d n (n+1) x = s.totD n x := by
  have h : s.tot.d n (n+1) = ModuleCat.ofHom (s.totD n) := CochainComplex.of_d _ _ _ n
  rw [h]
  rfl

theorem tot_acyclic_iff : Acyclic s.tot ↔
    ∀ (m : ℤ) (z : s.TotX (m+1)), s.totD (m+1) z = 0 → ∃ y : s.TotX m, s.totD m y = z := by
  rw [acyclic_step_iff]
  constructor
  · intro h m z hz
    obtain ⟨y, hy⟩ := h m z ((s.tot_d_apply (m+1) z).trans hz)
    exact ⟨y, (s.tot_d_apply m y).symm.trans hy⟩
  · intro h m z hz
    obtain ⟨y, hy⟩ := h m z ((s.tot_d_apply (m+1) z).symm.trans hz)
    exact ⟨y, (s.tot_d_apply m y).trans hy⟩

/-- The cycle condition of (hShK2), with the four degrees kept independent. -/
def MVAt (i j k l : ℤ) : Prop :=
  ∀ (z : s.P.X l) (a : s.Q.X k) (b : s.Q'.X k) (t : s.S.X j),
    s.P.d l (l+1) z = 0 →
    s.α.f l z = s.Q.d k l a →
    s.β.f l z = s.Q'.d k l b →
    s.γ.f k a - s.δ.f k b + s.S.d j k t = 0 →
    ∃ (y : s.P.X k) (u : s.Q.X j) (v : s.Q'.X j) (w : s.S.X i),
      s.P.d k l y = z ∧ s.α.f k y - s.Q.d j k u = a ∧ s.β.f k y - s.Q'.d j k v = b ∧
      s.γ.f j u - s.δ.f j v + s.S.d i j w = t

theorem mvAt_reindex : (∀ n : ℤ, s.MVAt (n-3) (n-2) (n-1) n) ↔
    ∀ m : ℤ, s.MVAt m (m+1) (m+1+1) (m+1+1+1) := by
  constructor
  · intro h m
    have h' := h (m+1+1+1)
    rw [show m+1+1+1-3 = m by omega, show m+1+1+1-2 = m+1 by omega,
      show m+1+1+1-1 = m+1+1 by omega] at h'
    exact h'
  · intro h n
    have h' := h (n-3)
    rw [show n-3+1+1+1 = n by omega, show n-3+1+1 = n-1 by omega,
      show n-3+1 = n-2 by omega] at h'
    exact h'

theorem mvAt_iff_acyclic : (∀ n : ℤ, s.MVAt (n-3) (n-2) (n-1) n) ↔ Acyclic s.tot := by
  rw [s.mvAt_reindex, s.tot_acyclic_iff]
  refine forall_congr' fun m => ?_
  constructor
  · rintro h ⟨z, a, b, t⟩ hx
    have h1 : s.P.d (m+1+1+1) (m+1+1+1+1) z = 0 :=
      congrArg (fun p : s.TotX (m+1+1) => p.1) hx
    have h2 : s.α.f (m+1+1+1) z - s.Q.d (m+1+1) (m+1+1+1) a = 0 :=
      congrArg (fun p : s.TotX (m+1+1) => p.2.1) hx
    have h3 : s.β.f (m+1+1+1) z - s.Q'.d (m+1+1) (m+1+1+1) b = 0 :=
      congrArg (fun p : s.TotX (m+1+1) => p.2.2.1) hx
    have h4 : s.γ.f (m+1+1) a - s.δ.f (m+1+1) b + s.S.d (m+1) (m+1+1) t = 0 :=
      congrArg (fun p : s.TotX (m+1+1) => p.2.2.2) hx
    obtain ⟨y, u, v, w, e1, e2, e3, e4⟩ :=
      h z a b t h1 (sub_eq_zero.mp h2) (sub_eq_zero.mp h3) h4
    exact ⟨(y, u, v, w), Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))⟩
  · intro h z a b t hz ha hb ht
    obtain ⟨⟨y, u, v, w⟩, e⟩ := h (z, a, b, t)
      (Prod.ext hz (Prod.ext (sub_eq_zero.mpr ha) (Prod.ext (sub_eq_zero.mpr hb) ht)))
    exact ⟨y, u, v, w, congrArg (fun p : s.TotX (m+1) => p.1) e,
      congrArg (fun p : s.TotX (m+1) => p.2.1) e,
      congrArg (fun p : s.TotX (m+1) => p.2.2.1) e,
      congrArg (fun p : s.TotX (m+1) => p.2.2.2) e⟩

/-- If all four corners are acyclic, so is the total complex. -/
theorem tot_acyclic_of_corners (hP : Acyclic s.P) (hQ : Acyclic s.Q) (hQ' : Acyclic s.Q')
    (hS : Acyclic s.S) : Acyclic s.tot := by
  rw [s.tot_acyclic_iff]
  rintro m ⟨z, a, b, t⟩ hx
  have h1 : s.P.d (m+1+1+1) (m+1+1+1+1) z = 0 :=
    congrArg (fun p : s.TotX (m+1+1) => p.1) hx
  have h2 : s.α.f (m+1+1+1) z - s.Q.d (m+1+1) (m+1+1+1) a = 0 :=
    congrArg (fun p : s.TotX (m+1+1) => p.2.1) hx
  have h3 : s.β.f (m+1+1+1) z - s.Q'.d (m+1+1) (m+1+1+1) b = 0 :=
    congrArg (fun p : s.TotX (m+1+1) => p.2.2.1) hx
  have h4 : s.γ.f (m+1+1) a - s.δ.f (m+1+1) b + s.S.d (m+1) (m+1+1) t = 0 :=
    congrArg (fun p : s.TotX (m+1+1) => p.2.2.2) hx
  rw [acyclic_step_iff] at hP hQ hQ' hS
  obtain ⟨y, hy⟩ := hP (m+1+1) z h1
  have hu : s.Q.d (m+1+1) (m+1+1+1) (s.α.f (m+1+1) y - a) = 0 := by
    rw [map_sub, differential_map_int, hy, sub_eq_zero.mp h2, sub_self]
  obtain ⟨u, hu'⟩ := hQ (m+1) _ hu
  have hv : s.Q'.d (m+1+1) (m+1+1+1) (s.β.f (m+1+1) y - b) = 0 := by
    rw [map_sub, differential_map_int, hy, sub_eq_zero.mp h3, sub_self]
  obtain ⟨v, hv'⟩ := hQ' (m+1) _ hv
  have hw : s.S.d (m+1) (m+1+1) (s.γ.f (m+1) u - s.δ.f (m+1) v - t) = 0 := by
    rw [map_sub, map_sub, differential_map_int, differential_map_int, hu', hv', map_sub,
      map_sub, s.comm]
    have e : s.δ.f (m+1+1) (s.β.f (m+1+1) y) - s.γ.f (m+1+1) a -
        (s.δ.f (m+1+1) (s.β.f (m+1+1) y) - s.δ.f (m+1+1) b) - s.S.d (m+1) (m+1+1) t =
        -(s.γ.f (m+1+1) a - s.δ.f (m+1+1) b + s.S.d (m+1) (m+1+1) t) := by abel
    rw [e, h4, neg_zero]
  obtain ⟨w, hw'⟩ := hS m _ hw
  refine ⟨(y, u, v, -w), Prod.ext hy (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · change s.α.f (m+1+1) y - s.Q.d (m+1) (m+1+1) u = a
    rw [hu']
    abel
  · change s.β.f (m+1+1) y - s.Q'.d (m+1) (m+1+1) v = b
    rw [hv']
    abel
  · change s.γ.f (m+1) u - s.δ.f (m+1) v + s.S.d m (m+1) (-w) = t
    rw [map_neg, hw']
    abel

/-- Morphisms of squares. -/
structure Hom (s t : CSquare R) where
  φP : s.P ⟶ t.P
  φQ : s.Q ⟶ t.Q
  φQ' : s.Q' ⟶ t.Q'
  φS : s.S ⟶ t.S
  α : ∀ (n : ℤ) (x : s.P.X n), t.α.f n (φP.f n x) = φQ.f n (s.α.f n x)
  β : ∀ (n : ℤ) (x : s.P.X n), t.β.f n (φP.f n x) = φQ'.f n (s.β.f n x)
  γ : ∀ (n : ℤ) (x : s.Q.X n), t.γ.f n (φQ.f n x) = φS.f n (s.γ.f n x)
  δ : ∀ (n : ℤ) (x : s.Q'.X n), t.δ.f n (φQ'.f n x) = φS.f n (s.δ.f n x)

def Hom.totL {s t : CSquare R} (f : Hom s t) (n : ℤ) : s.TotX n →ₗ[R] t.TotX n :=
  LinearMap.prodMap (f.φP.f (n+1+1)).hom (LinearMap.prodMap (f.φQ.f (n+1)).hom
    (LinearMap.prodMap (f.φQ'.f (n+1)).hom (f.φS.f n).hom))

/-- The induced chain map of total complexes. -/
def Hom.totMap {s t : CSquare R} (f : Hom s t) : s.tot ⟶ t.tot where
  f n := ModuleCat.ofHom (f.totL n)
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change t.tot.d i (i+1) (f.totL i x) = f.totL (i+1) (s.tot.d i (i+1) x)
    refine (t.tot_d_apply i _).trans (Eq.trans ?_ (congrArg (f.totL (i+1))
      (s.tot_d_apply i x)).symm)
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact differential_map_int f.φP (i+1+1) (i+1+1+1) x.1
    · change t.α.f (i+1+1) (f.φP.f (i+1+1) x.1) -
          t.Q.d (i+1) (i+1+1) (f.φQ.f (i+1) x.2.1) =
        f.φQ.f (i+1+1) (s.α.f (i+1+1) x.1 - s.Q.d (i+1) (i+1+1) x.2.1)
      rw [map_sub, f.α, differential_map_int]
    · change t.β.f (i+1+1) (f.φP.f (i+1+1) x.1) -
          t.Q'.d (i+1) (i+1+1) (f.φQ'.f (i+1) x.2.2.1) =
        f.φQ'.f (i+1+1) (s.β.f (i+1+1) x.1 - s.Q'.d (i+1) (i+1+1) x.2.2.1)
      rw [map_sub, f.β, differential_map_int]
    · change t.γ.f (i+1) (f.φQ.f (i+1) x.2.1) - t.δ.f (i+1) (f.φQ'.f (i+1) x.2.2.1) +
          t.S.d i (i+1) (f.φS.f i x.2.2.2) =
        f.φS.f (i+1) (s.γ.f (i+1) x.2.1 - s.δ.f (i+1) x.2.2.1 + s.S.d i (i+1) x.2.2.2)
      rw [map_add, map_sub, f.γ, f.δ, differential_map_int]

theorem Hom.totMap_degExact {s t w : CSquare R} (f : Hom s t) (g : Hom t w)
    (hP : DegExact f.φP g.φP) (hQ : DegExact f.φQ g.φQ) (hQ' : DegExact f.φQ' g.φQ')
    (hS : DegExact f.φS g.φS) : DegExact f.totMap g.totMap := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    change f.totL n x = f.totL n y at h
    exact Prod.ext ((hP (n+1+1)).1 (congrArg (fun p : t.TotX n => p.1) h))
      (Prod.ext ((hQ (n+1)).1 (congrArg (fun p : t.TotX n => p.2.1) h))
        (Prod.ext ((hQ' (n+1)).1 (congrArg (fun p : t.TotX n => p.2.2.1) h))
          ((hS n).1 (congrArg (fun p : t.TotX n => p.2.2.2) h))))
  · intro y
    change g.totL n y = 0 ↔ y ∈ Set.range (f.totL n)
    constructor
    · intro h
      obtain ⟨x1, e1⟩ := ((hP (n+1+1)).2.1 y.1).mp (congrArg (fun p : w.TotX n => p.1) h)
      obtain ⟨x2, e2⟩ := ((hQ (n+1)).2.1 y.2.1).mp (congrArg (fun p : w.TotX n => p.2.1) h)
      obtain ⟨x3, e3⟩ :=
        ((hQ' (n+1)).2.1 y.2.2.1).mp (congrArg (fun p : w.TotX n => p.2.2.1) h)
      obtain ⟨x4, e4⟩ := ((hS n).2.1 y.2.2.2).mp (congrArg (fun p : w.TotX n => p.2.2.2) h)
      exact ⟨(x1, x2, x3, x4), Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))⟩
    · rintro ⟨x, rfl⟩
      exact Prod.ext (((hP (n+1+1)).2.1 _).mpr ⟨x.1, rfl⟩)
        (Prod.ext (((hQ (n+1)).2.1 _).mpr ⟨x.2.1, rfl⟩)
          (Prod.ext (((hQ' (n+1)).2.1 _).mpr ⟨x.2.2.1, rfl⟩)
            (((hS n).2.1 _).mpr ⟨x.2.2.2, rfl⟩)))
  · intro z
    obtain ⟨y1, e1⟩ := (hP (n+1+1)).2.2 z.1
    obtain ⟨y2, e2⟩ := (hQ (n+1)).2.2 z.2.1
    obtain ⟨y3, e3⟩ := (hQ' (n+1)).2.2 z.2.2.1
    obtain ⟨y4, e4⟩ := (hS n).2.2 z.2.2.2
    exact ⟨(y1, y2, y3, y4), Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))⟩

/-- Shift all four corners by one. -/
def shift : CSquare R where
  P := shiftComplex s.P 1
  Q := shiftComplex s.Q 1
  Q' := shiftComplex s.Q' 1
  S := shiftComplex s.S 1
  α := shiftMap s.α 1
  β := shiftMap s.β 1
  γ := shiftMap s.γ 1
  δ := shiftMap s.δ 1
  comm n x := s.comm (n+1) x

/-- The sign on the middle column identifying shifted total complexes. -/
def twist (n : ℤ) : s.TotX n ≃+ s.TotX n :=
  AddEquiv.prodCongr (AddEquiv.refl _)
    (AddEquiv.prodCongr (AddEquiv.neg _) (AddEquiv.prodCongr (AddEquiv.neg _) (AddEquiv.refl _)))

theorem totD_twist (n : ℤ) (x : s.TotX (n+1)) :
    s.totD (n+1) (s.twist (n+1) x) = -(s.twist (n+1+1) (s.shift.totD n x)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change s.P.d (n+1+1+1) (n+1+1+1+1) x.1 =
      -((shiftComplex s.P 1).d (n+1+1) (n+1+1+1) x.1)
    rw [CSystem.shiftComplex_one_d, neg_neg]
  · change s.α.f (n+1+1+1) x.1 - s.Q.d (n+1+1) (n+1+1+1) (-x.2.1) =
      - -((shiftMap s.α 1).f (n+1+1) x.1 - (shiftComplex s.Q 1).d (n+1) (n+1+1) x.2.1)
    rw [neg_neg, CSystem.shiftComplex_one_d, map_neg]
    rfl
  · change s.β.f (n+1+1+1) x.1 - s.Q'.d (n+1+1) (n+1+1+1) (-x.2.2.1) =
      - -((shiftMap s.β 1).f (n+1+1) x.1 - (shiftComplex s.Q' 1).d (n+1) (n+1+1) x.2.2.1)
    rw [neg_neg, CSystem.shiftComplex_one_d, map_neg]
    rfl
  · change s.γ.f (n+1+1) (-x.2.1) - s.δ.f (n+1+1) (-x.2.2.1) +
        s.S.d (n+1) (n+1+1) x.2.2.2 =
      -((shiftMap s.γ 1).f (n+1) x.2.1 - (shiftMap s.δ 1).f (n+1) x.2.2.1 +
        (shiftComplex s.S 1).d n (n+1) x.2.2.2)
    rw [CSystem.shiftComplex_one_d, map_neg, map_neg]
    change -(s.γ.f (n+1+1) x.2.1) - -(s.δ.f (n+1+1) x.2.2.1) + s.S.d (n+1) (n+1+1) x.2.2.2 =
      -(s.γ.f (n+1+1) x.2.1 - s.δ.f (n+1+1) x.2.2.1 + -(s.S.d (n+1) (n+1+1) x.2.2.2))
    abel

def totShift : CSystem.Shift (CSystem.const s.shift.tot) (CSystem.const s.tot) where
  e _ n := s.twist (n+1)
  d_e _ n x := by
    refine (s.tot_d_apply (n+1) (s.twist (n+1) x)).trans ((s.totD_twist n x).trans ?_)
    exact congrArg (fun y => -(s.twist (n+1+1) y)) (s.shift.tot_d_apply n x).symm
  res_e _ _ _ := rfl

end CSquare
end ImplicitAtlas.Full.HA
end
