import ImplicitAtlas.Impl.Full.DR.RelativePairing.Triangle
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Existence.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Shifts.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Scalars.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

/-! Pardon A.9.12, pp. 133-135.  The strict projective replacement of the restriction
arrow (through a mapping cylinder) and the two identifications of the dual cone. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
noncomputable section
namespace ImplicitAtlas.Full.DR.DualTriangle
open ImplicitAtlas.Full.DR HomProduct

variable {R : Type} [CommRing R]

/-! ### Index transport -/

theorem move_inj (D : Cochains R) {a b : ℤ} (h : a = b) {x : D.X a} (hx : move D h x = 0) :
    x = 0 := by subst b; exact hx

theorem move_move (D : Cochains R) {a b c : ℤ} (h : a = b) (k : b = c) (x : D.X a) :
    move D k (move D h x) = move D (h.trans k) x := by subst b; subst c; rfl

theorem move_h {P E : Cochains R} (h : ∀ i j : ℤ, P.X i →ₗ[R] E.X j) (i : ℤ) {j k : ℤ}
    (e : j = k) (x : P.X i) : move E e (h i j x) = h i k x := by subst k; rfl

theorem move_fam {P N : Cochains R} {r : ℤ} (b : HomFamily P N r) {k j : ℤ} (h : k = j)
    (h' : k + r = j + r) (h'' : j = k) (y : P.X j) :
    move N h' (b k (move P h'' y)) = b j y := by subst h; rfl

/-! ### The homotopy fibre -/

theorem fiber_d {C D : Cochains R} (u : C ⟶ D) (i j : ℤ) (h : i + 1 = j)
    (x : C.X i) (y : D.X (i-1)) :
    (relativeFiber u).d i j ((x, y) : C.X i × D.X (i-1)) =
      ((C.d i j x, move D (by omega : i = j-1) (u.f i x - D.d (i-1) i y)) :
        C.X j × D.X (j-1)) := by
  subst j; rw [relativeFiber_d]; rfl

/-- A degreewise split extension of K-projective complexes, in the form needed here. -/
theorem fiber_kProjective {A B : Cochains R} (v : A ⟶ B)
    (hA : isKProjective A) (hB : isKProjective B) : isKProjective (relativeFiber v) := by
  intro E hE f
  obtain ⟨h, eh⟩ := Shifts.shiftKProjective B (-1) hB E hE (fiberConnecting v ≫ f)
  have eh' : ∀ (i : ℤ) (y : B.X (i-1)),
      f.f i ((0, y) : A.X i × B.X (i-1)) =
        E.d (i-1) i (h i (i-1) y) +
          h (i+1) i (-(move B (by omega : i = i+1-1) (B.d (i-1) i y))) := by
    intro i y
    have t := eh i y
    have e1 : (HA.shiftComplex B (-1)).d i (i+1) y =
        -(move B (by omega : i = i+1-1) (B.d (i-1) i y)) := by
      rw [HA.shiftComplex_d]
      change HA.shiftSign R (-1) • B.d (i + -1) (i+1 + -1) y = _
      rw [HA.shiftSign_neg_one, neg_one_smul, move_d]
      rfl
    rw [e1] at t
    exact t
  let g : A ⟶ E :=
    { f := fun i => ModuleCat.ofHom
        ((f.f i).hom.comp (LinearMap.inl R (A.X i) (B.X (i-1))) -
          (h (i+1) i).comp ((move B (by omega : i = i+1-1)).comp (v.f i).hom))
      comm' := by
        intro i j hij
        rw [ComplexShape.up_Rel] at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change E.d i (i+1) (f.f i ((x, 0) : A.X i × B.X (i-1)) -
              h (i+1) i (move B (by omega : i = i+1-1) (v.f i x))) =
          f.f (i+1) ((A.d i (i+1) x, 0) : A.X (i+1) × B.X (i+1-1)) -
            h (i+1+1) (i+1) (move B (by omega : i+1 = i+1+1-1) (v.f (i+1) (A.d i (i+1) x)))
        have h1 : E.d i (i+1) (f.f i ((x, 0) : A.X i × B.X (i-1))) =
            f.f (i+1) ((A.d i (i+1) x, 0) : A.X (i+1) × B.X (i+1-1)) +
              f.f (i+1) ((0, move B (by omega : i = i+1-1) (v.f i x)) :
                A.X (i+1) × B.X (i+1-1)) := by
          rw [d_map f, fiber_d v i (i+1) rfl, map_zero, sub_zero]
          refine Eq.trans ?_ (map_add (f.f (i+1)).hom _ _)
          congr 1
          exact Prod.ext (add_zero _).symm (zero_add _).symm
        have h2 := eh' (i+1) (move B (by omega : i = i+1-1) (v.f i x))
        have h3 : E.d (i+1-1) (i+1) (h (i+1) (i+1-1) (move B (by omega : i = i+1-1) (v.f i x))) =
            E.d i (i+1) (h (i+1) i (move B (by omega : i = i+1-1) (v.f i x))) := by
          rw [← move_h h (i+1) (by omega : i+1-1 = i), d_move]
        have h4 : move B (by omega : i+1 = i+1+1-1)
              (B.d (i+1-1) (i+1) (move B (by omega : i = i+1-1) (v.f i x))) =
            move B (by omega : i+1 = i+1+1-1) (v.f (i+1) (A.d i (i+1) x)) := by
          rw [d_move, d_map v]
        rw [h3, h4, map_neg] at h2
        rw [map_sub, h1, h2]
        abel }
  obtain ⟨k, ek⟩ := hA E hE g
  refine ⟨fun i j => (h i j).comp (LinearMap.snd R (A.X i) (B.X (i-1))) +
    (k i j).comp (LinearMap.fst R (A.X i) (B.X (i-1))), ?_⟩
  intro i z
  obtain ⟨x, y⟩ := z
  have hy := eh' i y
  have hx : f.f i ((x, 0) : A.X i × B.X (i-1)) -
        h (i+1) i (move B (by omega : i = i+1-1) (v.f i x)) =
      E.d (i-1) i (k i (i-1) x) + k (i+1) i (A.d i (i+1) x) := ek i x
  have hxy : f.f i ((x, y) : A.X i × B.X (i-1)) =
      f.f i ((x, 0) : A.X i × B.X (i-1)) + f.f i ((0, y) : A.X i × B.X (i-1)) := by
    refine Eq.trans ?_ (map_add (f.f i).hom _ _)
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [fiber_d v i (i+1) rfl]
  change f.f i ((x, y) : A.X i × B.X (i-1)) =
    E.d (i-1) i (h i (i-1) y + k i (i-1) x) +
      (h (i+1) i (move B (by omega : i = i+1-1) (v.f i x - B.d (i-1) i y)) +
        k (i+1) i (A.d i (i+1) x))
  rw [hxy, hy, sub_eq_iff_eq_add.1 hx, map_neg, map_add (E.d (i-1) i).hom, map_sub, map_sub]
  abel

/-! ### The mapping cylinder -/

section Cylinder
variable {P Q D : Cochains R}

def cylD (n : ℤ) : (Q.X n × P.X n × P.X (n+1)) →ₗ[R] (Q.X (n+1) × P.X (n+1) × P.X (n+1+1)) :=
  LinearMap.prod ((Q.d n (n+1)).hom.comp (LinearMap.fst R _ _))
    (LinearMap.prod
      ((P.d n (n+1)).hom.comp ((LinearMap.fst R _ _).comp (LinearMap.snd R _ _)) +
        (LinearMap.snd R _ _).comp (LinearMap.snd R _ _))
      (-((P.d (n+1) (n+1+1)).hom.comp ((LinearMap.snd R _ _).comp (LinearMap.snd R _ _)))))

theorem cylD_apply (n : ℤ) (y : Q.X n) (a : P.X n) (b : P.X (n+1)) :
    cylD n (y, a, b) =
      (Q.d n (n+1) y, P.d n (n+1) a + b, -(P.d (n+1) (n+1+1) b)) := rfl

def cyl (P Q : Cochains R) : Cochains R :=
  CochainComplex.of (fun n => ModuleCat.of R (Q.X n × P.X n × P.X (n+1)))
    (fun n => ModuleCat.ofHom (cylD (P := P) (Q := Q) n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨y, a, b⟩
      change cylD (P := P) (Q := Q) (n+1) (cylD n (y, a, b)) = 0
      rw [cylD_apply, cylD_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact d2 Q _ _ _ _
      · change P.d (n+1) (n+1+1) (P.d n (n+1) a + b) + -(P.d (n+1) (n+1+1) b) = 0
        rw [map_add, d2, zero_add, add_neg_cancel]
      · change -(P.d (n+1+1) (n+1+1+1) (-(P.d (n+1) (n+1+1) b))) = 0
        rw [map_neg, neg_neg, d2])

theorem cyl_d (n : ℤ) : (cyl P Q).d n (n+1) = ModuleCat.ofHom (cylD n) :=
  CochainComplex.of_d _ _ _ n

theorem cyl_d_apply (i j : ℤ) (h : i + 1 = j) (y : Q.X i) (a : P.X i) (b : P.X (i+1)) :
    (cyl P Q).d i j ((y, a, b) : Q.X i × P.X i × P.X (i+1)) =
      ((Q.d i j y, P.d i j a + move P h b, -(P.d (i+1) (j+1) b)) :
        Q.X j × P.X j × P.X (j+1)) := by
  subst j; rw [cyl_d]; rfl

def cylInr (P Q : Cochains R) : Q ⟶ cyl P Q where
  f n := ModuleCat.ofHom (LinearMap.inl R (Q.X n) (P.X n × P.X (n+1)))
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    rw [cyl_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change cylD (P := P) (Q := Q) i (y, 0, 0) = (Q.d i (i+1) y, 0, 0)
    rw [cylD_apply, map_zero, add_zero, map_zero, neg_zero]

def cylProj (P Q : Cochains R) : cyl P Q ⟶ Q where
  f n := ModuleCat.ofHom (LinearMap.fst R (Q.X n) (P.X n × P.X (n+1)))
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    rw [cyl_d]
    rfl

theorem cylInr_proj : cylInr P Q ≫ cylProj P Q = 𝟙 Q :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

theorem cylProj_inr : Homotopic (cylProj P Q ≫ cylInr P Q) (𝟙 (cyl P Q)) := by
  let s (i j : ℤ) : (cyl P Q).X i →ₗ[R] (cyl P Q).X j :=
    if e : i = j+1 then
      (-((LinearMap.inr R (Q.X j) (P.X j × P.X (j+1))).comp
        ((LinearMap.inr R (P.X j) (P.X (j+1))).comp ((move P e).comp
          ((LinearMap.fst R (P.X i) (P.X (i+1))).comp
            (LinearMap.snd R (Q.X i) (P.X i × P.X (i+1))))))) :
        (Q.X i × P.X i × P.X (i+1)) →ₗ[R] (Q.X j × P.X j × P.X (j+1)))
    else 0
  refine ⟨s, fun i z => ?_⟩
  obtain ⟨y, a, b⟩ := z
  have s1 : s i (i-1) ((y, a, b) : Q.X i × P.X i × P.X (i+1)) =
      ((0, 0, -(move P (by omega : i = i-1+1) a)) :
        Q.X (i-1) × P.X (i-1) × P.X (i-1+1)) := by
    have e : i = i-1+1 := by omega
    simp only [s]
    rw [dif_pos e]
    exact Prod.ext neg_zero (Prod.ext neg_zero rfl)
  have s2 : ∀ (y' : Q.X (i+1)) (a' : P.X (i+1)) (b' : P.X (i+1+1)),
      s (i+1) i ((y', a', b') : Q.X (i+1) × P.X (i+1) × P.X (i+1+1)) =
        ((0, 0, -a') : Q.X i × P.X i × P.X (i+1)) := by
    intro y' a' b'
    simp only [s]
    rw [dif_pos trivial]
    exact Prod.ext neg_zero (Prod.ext neg_zero rfl)
  change ((y, 0, 0) : Q.X i × P.X i × P.X (i+1)) - (y, a, b) =
    (cyl P Q).d (i-1) i (s i (i-1) (y, a, b)) +
      s (i+1) i ((cyl P Q).d i (i+1) (y, a, b))
  rw [s1, cyl_d_apply (i-1) i (by omega), cyl_d_apply i (i+1) rfl, s2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change y - y = Q.d (i-1) i 0 + 0
    rw [sub_self, map_zero, add_zero]
  · change 0 - a = P.d (i-1) i 0 +
      move P (by omega : i-1+1 = i) (-(move P (by omega : i = i-1+1) a)) + 0
    rw [map_zero, zero_sub, zero_add, add_zero, map_neg, move_move]
    rfl
  · change 0 - b = -(P.d (i-1+1) (i+1) (-(move P (by omega : i = i-1+1) a))) +
      -(P.d i (i+1) a + move P rfl b)
    rw [map_neg, neg_neg, d_move, move_same, zero_sub]
    abel

theorem cyl_kProjective (hQ : isKProjective Q) : isKProjective (cyl P Q) :=
  Scalars.kProjective_of_retract (cylProj P Q) (cylInr P Q) cylProj_inr hQ

theorem cylInr_quasi : HA.isQuasiIso (cylInr P Q) := by
  intro n
  have h1 : Homotopic (cylInr P Q ≫ cylProj P Q) (𝟙 Q) := by
    rw [cylInr_proj]
    exact (homotopySetoid Q Q).iseqv.refl _
  have l := Scalars.bijective_of_comp (cylInr P Q) (cylProj P Q) h1 n
  have r := Scalars.bijective_of_comp (cylProj P Q) (cylInr P Q) cylProj_inr n
  exact ⟨l.injective, r.surjective⟩

def cylLift (g : P ⟶ Q) : P ⟶ cyl P Q where
  f n := ModuleCat.ofHom (LinearMap.prod (g.f n).hom
    (LinearMap.inl R (P.X n) (P.X (n+1))))
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    rw [cyl_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change cylD (P := P) (Q := Q) i (g.f i x, x, 0) =
      (g.f (i+1) (P.d i (i+1) x), P.d i (i+1) x, 0)
    rw [cylD_apply, d_map g, add_zero, map_zero, neg_zero]

def cylDesc (q : Q ⟶ D) (φ : P ⟶ D) (s : ∀ i j : ℤ, P.X i →ₗ[R] D.X j)
    (hs : ∀ (i : ℤ) (x : P.X i),
      φ.f i x = D.d (i-1) i (s i (i-1) x) + s (i+1) i (P.d i (i+1) x)) :
    cyl P Q ⟶ D where
  f n := ModuleCat.ofHom ((q.f n).hom.comp (LinearMap.fst R (Q.X n) (P.X n × P.X (n+1))) +
    (φ.f n).hom.comp ((LinearMap.fst R (P.X n) (P.X (n+1))).comp
      (LinearMap.snd R (Q.X n) (P.X n × P.X (n+1)))) +
    (move D (by omega : n+1-1 = n)).comp ((s (n+1) (n+1-1)).comp
      ((LinearMap.snd R (P.X n) (P.X (n+1))).comp
        (LinearMap.snd R (Q.X n) (P.X n × P.X (n+1))))))
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    rw [cyl_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨y, a, b⟩
    change D.d i (i+1) (q.f i y + φ.f i a + move D (by omega : i+1-1 = i) (s (i+1) (i+1-1) b)) =
      q.f (i+1) (Q.d i (i+1) y) + φ.f (i+1) (P.d i (i+1) a + b) +
        move D (by omega : i+1+1-1 = i+1) (s (i+1+1) (i+1+1-1) (-(P.d (i+1) (i+1+1) b)))
    rw [map_add, map_add, d_map q, d_map φ, d_move, map_add (φ.f (i+1)).hom, map_neg, map_neg,
      move_h s, hs (i+1) b]
    abel

theorem cylDesc_apply (q : Q ⟶ D) (φ : P ⟶ D) (s : ∀ i j : ℤ, P.X i →ₗ[R] D.X j) (hs)
    (n : ℤ) (y : Q.X n) (a : P.X n) (b : P.X (n+1)) :
    (cylDesc q φ s hs).f n ((y, a, b) : Q.X n × P.X n × P.X (n+1)) =
      q.f n y + φ.f n a + move D (by omega : n+1-1 = n) (s (n+1) (n+1-1) b) := rfl

end Cylinder

/-! ### Quasi-isomorphisms of fibres -/

theorem fiberMap_quasi {P Q C D : Cochains R} (l : P ⟶ Q) (u : C ⟶ D) (p : P ⟶ C) (q : Q ⟶ D)
    (h : l ≫ q = p ≫ u) (hp : HA.isQuasiIso p) (hq : HA.isQuasiIso q) :
    HA.isQuasiIso (fiberMap l u p q h) := by
  obtain ⟨pinj, psur⟩ := (HA.quasi_iff_cycle_criteria p).1 hp
  obtain ⟨qinj, qsur⟩ := (HA.quasi_iff_cycle_criteria q).1 hq
  have sq : ∀ (i : ℤ) (x : P.X i), q.f i (l.f i x) = u.f i (p.f i x) := fun i x =>
    congrArg (fun k : P ⟶ D => k.f i x) h
  apply (HA.quasi_iff_cycle_criteria _).2
  constructor
  · intro n a ha ⟨b, hb⟩
    obtain ⟨x, z⟩ := a
    obtain ⟨c, d⟩ := b
    rw [fiber_d l n (n+1) rfl] at ha
    have hx : P.d n (n+1) x = 0 := congrArg Prod.fst ha
    have hz : l.f n x = Q.d (n-1) n z :=
      sub_eq_zero.1 (move_inj Q _ (congrArg Prod.snd ha))
    rw [fiber_d u (n-1) n (by omega)] at hb
    have hb1 : C.d (n-1) n c = p.f n x := congrArg Prod.fst hb
    have hb2 : u.f (n-1) c - D.d (n-1-1) (n-1) d = q.f (n-1) z := congrArg Prod.snd hb
    obtain ⟨x0, hx0⟩ := pinj n x hx ⟨c, hb1⟩
    have hc : C.d (n-1) n (c - p.f (n-1) x0) = 0 := by
      rw [map_sub, hb1, d_map p, hx0, sub_self]
    have hc' : C.d (n-1) (n-1+1) (c - p.f (n-1) x0) = 0 := by
      rw [← move_d C (by omega : n = n-1+1), hc, map_zero]
    obtain ⟨x1, hx1, c2, hc2⟩ := psur (n-1) _ hc'
    have hx1' : P.d (n-1) n x1 = 0 := by
      rw [← move_d P (by omega : n-1+1 = n), hx1, map_zero]
    have hx' : P.d (n-1) n (x0 + x1) = x := by rw [map_add, hx0, hx1', add_zero]
    have hpx : p.f (n-1) (x0 + x1) = c - C.d (n-1-1) (n-1) c2 := by
      have e1 : p.f (n-1) x1 = c - p.f (n-1) x0 - C.d (n-1-1) (n-1) c2 :=
        eq_sub_of_add_eq hc2
      rw [map_add, e1]
      abel
    have hw : Q.d (n-1) n (z - l.f (n-1) (x0 + x1)) = 0 := by
      rw [map_sub, ← hz, d_map l, hx', sub_self]
    have hw' : Q.d (n-1) (n-1+1) (z - l.f (n-1) (x0 + x1)) = 0 := by
      rw [← move_d Q (by omega : n = n-1+1), hw, map_zero]
    have hqw : D.d (n-1-1) (n-1) (u.f (n-1-1) c2 - d) =
        q.f (n-1) (z - l.f (n-1) (x0 + x1)) := by
      rw [map_sub, map_sub, ← hb2, sq, hpx, map_sub, d_map u]
      abel
    obtain ⟨y0, hy0⟩ := qinj (n-1) _ hw' ⟨_, hqw⟩
    refine ⟨((x0 + x1, -y0) : P.X (n-1) × Q.X (n-1-1)), ?_⟩
    rw [fiber_d l (n-1) n (by omega)]
    refine Prod.ext hx' ?_
    change l.f (n-1) (x0 + x1) - Q.d (n-1-1) (n-1) (-y0) = z
    rw [map_neg, sub_neg_eq_add, hy0]
    abel
  · intro n b hb
    obtain ⟨c, e⟩ := b
    rw [fiber_d u n (n+1) rfl] at hb
    have hc : C.d n (n+1) c = 0 := congrArg Prod.fst hb
    have he : u.f n c = D.d (n-1) n e :=
      sub_eq_zero.1 (move_inj D _ (congrArg Prod.snd hb))
    obtain ⟨x, hx, c', hc'⟩ := psur n c hc
    have hlx : D.d (n-1) n (e - u.f (n-1) c') = q.f n (l.f n x) := by
      rw [map_sub, ← he, d_map u, sq, ← hc', map_add]
      abel
    have hlxc : Q.d n (n+1) (l.f n x) = 0 := by rw [d_map l, hx, map_zero]
    obtain ⟨z0, hz0⟩ := qinj n (l.f n x) hlxc ⟨_, hlx⟩
    have hw : D.d (n-1) n (e - u.f (n-1) c' - q.f (n-1) z0) = 0 := by
      rw [map_sub, hlx, d_map q, hz0, sub_self]
    have hw' : D.d (n-1) (n-1+1) (e - u.f (n-1) c' - q.f (n-1) z0) = 0 := by
      rw [← move_d D (by omega : n = n-1+1), hw, map_zero]
    obtain ⟨z1, hz1, b, hb'⟩ := qsur (n-1) _ hw'
    have hz1' : Q.d (n-1) n z1 = 0 := by
      rw [← move_d Q (by omega : n-1+1 = n), hz1, map_zero]
    refine ⟨((x, z0 + z1) : P.X n × Q.X (n-1)), ?_,
      ((c', -b) : C.X (n-1) × D.X (n-1-1)), ?_⟩
    · rw [fiber_d l n (n+1) rfl]
      refine Prod.ext hx ?_
      change move Q _ (l.f n x - Q.d (n-1) n (z0 + z1)) = 0
      rw [map_add, hz0, hz1', add_zero, sub_self (l.f n x), map_zero]
    · rw [fiber_d u (n-1) n (by omega)]
      refine Prod.ext hc' ?_
      change q.f (n-1) (z0 + z1) + (u.f (n-1) c' - D.d (n-1-1) (n-1) (-b)) = e
      have e1 : q.f (n-1) z1 =
          e - u.f (n-1) c' - q.f (n-1) z0 - D.d (n-1-1) (n-1) b := eq_sub_of_add_eq hb'
      rw [map_add, map_neg, sub_neg_eq_add, e1]
      abel

/-! ### The strict resolution of the restriction arrow -/

theorem arrowResolution {C D : Cochains R} (u : C ⟶ D) : Nonempty (ArrowResolution u) := by
  obtain ⟨P⟩ := Existence.modelExists_main R C
  obtain ⟨Q⟩ := Existence.modelExists_main R D
  obtain ⟨g, hg⟩ := Scalars.lift_of_quasi P.kProjective Q.toComplex Q.quasi (P.toComplex ≫ u)
  have hφ : nullChain (P.toComplex ≫ u - g ≫ Q.toComplex) := by
    rw [← neg_sub]
    exact nullChain_neg hg
  obtain ⟨s, hs⟩ := hφ
  let q' := cylDesc Q.toComplex (P.toComplex ≫ u - g ≫ Q.toComplex) s hs
  have com : cylLift g ≫ q' = P.toComplex ≫ u := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Q.toComplex.f n (g.f n x) +
        (u.f n (P.toComplex.f n x) - Q.toComplex.f n (g.f n x)) +
        move D (by omega : n+1-1 = n) (s (n+1) (n+1-1) 0) = u.f n (P.toComplex.f n x)
    rw [map_zero, map_zero, add_zero, add_sub_cancel]
  have incl : cylInr P.source Q.source ≫ q' = Q.toComplex := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change Q.toComplex.f n y + (P.toComplex ≫ u - g ≫ Q.toComplex).f n 0 +
        move D (by omega : n+1-1 = n) (s (n+1) (n+1-1) 0) = Q.toComplex.f n y
    rw [map_zero, map_zero, map_zero, add_zero, add_zero]
  have hq' : HA.isQuasiIso q' := by
    intro n
    have hQ := Q.quasi n
    rw [← incl, HomologicalComplex.homologyMap_comp] at hQ
    exact (Function.Bijective.of_comp_iff _ (cylInr_quasi n)).1 hQ
  have hK : isKProjective (cyl P.source Q.source) := cyl_kProjective Q.kProjective
  exact ⟨{ ambient := P
           subspace := ⟨cyl P.source Q.source, hK, q', hq'⟩
           lift := cylLift g
           commute := com
           projective := fiber_kProjective _ P.kProjective hK
           quasi := fiberMap_quasi (cylLift g) u P.toComplex q' com P.quasi hq' }⟩

/-! ### The two identifications of the dual cone -/

/-- Mathlib's mapping cone is the cone of HA01. -/
def coneCompare {F G : Cochains R} (φ : F ⟶ G) : mappingCone φ ≅ HA.cone φ :=
  HomologicalComplex.Hom.isoOfComponents (fun q =>
    LinearEquiv.toModuleIso
      ({ toFun := fun z =>
           ((mappingCone.fst φ).1.v q (q+1) rfl z, (mappingCone.snd φ).v q q (add_zero q) z)
         invFun := fun w =>
           (mappingCone.inl φ).v (q+1) q (by omega) w.1 + (mappingCone.inr φ).f q w.2
         map_add' := fun z w => by
           refine Prod.ext ?_ ?_
           · exact map_add ((mappingCone.fst φ).1.v q (q+1) rfl).hom z w
           · exact map_add ((mappingCone.snd φ).v q q (add_zero q)).hom z w
         map_smul' := fun r z => by
           refine Prod.ext ?_ ?_
           · exact map_smul ((mappingCone.fst φ).1.v q (q+1) rfl).hom r z
           · exact map_smul ((mappingCone.snd φ).v q q (add_zero q)).hom r z
         left_inv := fun z =>
           congrArg (fun k : (mappingCone φ).X q ⟶ (mappingCone φ).X q => k z)
             (mappingCone.id_X φ q (q+1) rfl)
         right_inv := fun w => by
           obtain ⟨a, b⟩ := w
           have h1 := congrArg (fun k : F.X (q+1) ⟶ F.X (q+1) => k a)
             (mappingCone.inl_v_fst_v φ (q+1) q (by omega))
           have h2 := congrArg (fun k : F.X (q+1) ⟶ G.X q => k a)
             (mappingCone.inl_v_snd_v φ (q+1) q (by omega))
           have h3 := congrArg (fun k : G.X q ⟶ F.X (q+1) => k b)
             (mappingCone.inr_f_fst_v φ q (q+1) rfl)
           have h4 := congrArg (fun k : G.X q ⟶ G.X q => k b)
             (mappingCone.inr_f_snd_v φ q)
           refine Prod.ext ?_ ?_
           · refine (map_add ((mappingCone.fst φ).1.v q (q+1) rfl).hom _ _).trans ?_
             exact (congrArg₂ (· + ·) h1 h3).trans (add_zero a)
           · refine (map_add ((mappingCone.snd φ).v q q (add_zero q)).hom _ _).trans ?_
             exact (congrArg₂ (· + ·) h2 h4).trans (zero_add b) } :
        (mappingCone φ).X q ≃ₗ[R] (F.X (q+1) × G.X q))) (by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    rw [HA.cone_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change HA.coneD φ i
        ((mappingCone.fst φ).1.v i (i+1) rfl z, (mappingCone.snd φ).v i i (add_zero i) z) =
      ((mappingCone.fst φ).1.v (i+1) (i+1+1) rfl ((mappingCone φ).d i (i+1) z),
        (mappingCone.snd φ).v (i+1) (i+1) (add_zero _) ((mappingCone φ).d i (i+1) z))
    rw [HA.coneD_apply, HA.shiftSign_one, neg_one_smul]
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun k : (mappingCone φ).X i ⟶ F.X (i+1+1) => k z)
        (mappingCone.d_fst_v φ i (i+1) (i+1+1) rfl rfl)).symm
    · exact (congrArg (fun k : (mappingCone φ).X i ⟶ G.X (i+1) => k z)
        (mappingCone.d_snd_v φ i (i+1) rfl)).symm)

theorem coneCompare_inr {F G : Cochains R} (φ : F ⟶ G) :
    mappingCone.inr φ ≫ (coneCompare φ).hom = HA.coneIncl φ := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  refine Prod.ext ?_ ?_
  · exact congrArg (fun k : G.X q ⟶ F.X (q+1) => k b) (mappingCone.inr_f_fst_v φ q (q+1) rfl)
  · exact congrArg (fun k : G.X q ⟶ G.X q => k b) (mappingCone.inr_f_snd_v φ q)

theorem coneCompare_inl {F G : Cochains R} (φ : F ⟶ G) (q : ℤ) (a : F.X (q+1)) :
    (coneCompare φ).hom.f q ((mappingCone.inl φ).v (q+1) q (by omega) a) =
      ((a, 0) : F.X (q+1) × G.X q) := by
  refine Prod.ext ?_ ?_
  · exact congrArg (fun k : F.X (q+1) ⟶ F.X (q+1) => k a)
      (mappingCone.inl_v_fst_v φ (q+1) q (by omega))
  · exact congrArg (fun k : F.X (q+1) ⟶ G.X q => k a)
      (mappingCone.inl_v_snd_v φ (q+1) q (by omega))

theorem zero_d (M : ModuleCat.{0} R) (i j : ℤ) (z : (coefficientZero M).X i) :
    (coefficientZero M).d i j z = 0 := by
  unfold coefficientZero at z ⊢
  rw [HomologicalComplex.single_obj_d]
  rfl

section Dual
variable {C D : Cochains R} (u : C ⟶ D) (M : ModuleCat.{0} R)

theorem eval_apply (q : ℤ) (b : HomFamily D (coefficientZero M) (q+1))
    (a : HomFamily C (coefficientZero M) q) (i : ℤ) (x : C.X i) (y : D.X (i-1)) :
    coneEvaluation u M q b a i ((x, y) : C.X i × D.X (i-1)) =
      a i x + (-HA.shiftSign R q) •
        move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (b (i-1) y) := rfl

def dualEquiv (q : ℤ) :
    (HomFamily D (coefficientZero M) (q+1) × HomFamily C (coefficientZero M) q) ≃ₗ[R]
      HomFamily (relativeFiber u) (coefficientZero M) q where
  toFun w := coneEvaluation u M q w.1 w.2
  invFun φ :=
    (fun j => (-HA.shiftSign R q) •
        ((move (coefficientZero M) (by omega : j+1+q = j+(q+1))).comp
          ((φ (j+1)).comp ((LinearMap.inr R (C.X (j+1)) (D.X (j+1-1))).comp
            (move D (by omega : j = j+1-1))))),
      fun i => (φ i).comp (LinearMap.inl R (C.X i) (D.X (i-1))))
  map_add' w w' := by
    funext i
    apply LinearMap.ext
    intro z
    obtain ⟨x, y⟩ := z
    change (w.2 i x + w'.2 i x) + (-HA.shiftSign R q) •
        move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (w.1 (i-1) y + w'.1 (i-1) y) =
      (w.2 i x + (-HA.shiftSign R q) •
          move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (w.1 (i-1) y)) +
        (w'.2 i x + (-HA.shiftSign R q) •
          move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (w'.1 (i-1) y))
    rw [map_add, smul_add]
    abel
  map_smul' r w := by
    funext i
    apply LinearMap.ext
    intro z
    obtain ⟨x, y⟩ := z
    change r • w.2 i x + (-HA.shiftSign R q) •
        move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (r • w.1 (i-1) y) =
      r • (w.2 i x + (-HA.shiftSign R q) •
        move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (w.1 (i-1) y))
    rw [map_smul, smul_add, smul_comm r (-HA.shiftSign R q)]
  left_inv w := by
    obtain ⟨b, a⟩ := w
    refine Prod.ext ?_ ?_
    · funext j
      apply LinearMap.ext
      intro y
      change (-HA.shiftSign R q) • move (coefficientZero M) (by omega : j+1+q = j+(q+1))
        (a (j+1) 0 + (-HA.shiftSign R q) •
          move (coefficientZero M) (by omega : j+1-1+(q+1) = j+1+q)
            (b (j+1-1) (move D (by omega : j = j+1-1) y))) = b j y
      rw [map_zero, zero_add, map_smul, neg_smul, neg_smul, smul_neg, neg_neg, sign_twice,
        move_move]
      exact move_fam b (by omega : j+1-1 = j) _ _ y
    · funext i
      apply LinearMap.ext
      intro x
      change a i x + (-HA.shiftSign R q) •
        move (coefficientZero M) (by omega : i-1+(q+1) = i+q) (b (i-1) 0) = a i x
      rw [map_zero, map_zero, smul_zero, add_zero]
  right_inv φ := by
    funext i
    apply LinearMap.ext
    intro z
    obtain ⟨x, y⟩ := z
    have key : ∀ (k : ℤ) (e : k = i) (e1 : k + q = i + q) (e2 : i - 1 = k - 1),
        move (coefficientZero M) e1
            (φ k ((0, move D e2 y) : C.X k × D.X (k-1))) =
          φ i ((0, y) : C.X i × D.X (i-1)) := by
      intro k e e1 e2
      subst e
      rfl
    change φ i ((x, 0) : C.X i × D.X (i-1)) + (-HA.shiftSign R q) •
        move (coefficientZero M) (by omega : i-1+(q+1) = i+q)
          ((-HA.shiftSign R q) • move (coefficientZero M) (by omega : i-1+1+q = i-1+(q+1))
            (φ (i-1+1) ((0, move D (by omega : i-1 = i-1+1-1) y) :
              C.X (i-1+1) × D.X (i-1+1-1)))) = φ i ((x, y) : C.X i × D.X (i-1))
    rw [map_smul, neg_smul, neg_smul, smul_neg, neg_neg, sign_twice, move_move,
      key (i-1+1) (by omega)]
    refine (map_add (φ i) _ _).symm.trans ?_
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)

def dualIso : dualCone u M ≅ derivedDual (relativeFiber u) M :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (dualEquiv u M q).toModuleIso) (by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    rw [HA.cone_d, derivedHom_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    obtain ⟨b, a⟩ := w
    change delta (relativeFiber u) (coefficientZero M) i (coneEvaluation u M i b a) =
      coneEvaluation u M (i+1)
        (HA.shiftSign R 1 • (show HomFamily D (coefficientZero M) (i+1+1) from
          (derivedDual D M).d (i+1) (i+1+1) b))
        ((show HomFamily C (coefficientZero M) (i+1) from
            action u (𝟙 (coefficientZero M)) (i+1) b) +
          (show HomFamily C (coefficientZero M) (i+1) from (derivedDual C M).d i (i+1) a))
    rw [derivedHom_d, derivedHom_d]
    change delta (relativeFiber u) (coefficientZero M) i (coneEvaluation u M i b a) =
      coneEvaluation u M (i+1)
        (HA.shiftSign R 1 • delta D (coefficientZero M) (i+1) b)
        (action u (𝟙 (coefficientZero M)) (i+1) b + delta C (coefficientZero M) i a)
    funext k
    apply LinearMap.ext
    intro z
    obtain ⟨x, y⟩ := z
    have hb1 : move (coefficientZero M) (by omega : k+1-1+(i+1) = k+(i+1))
          (b (k+1-1) (move D (by omega : k = k+1-1) (u.f k x - D.d (k-1) k y))) =
        b k (u.f k x) - b k (D.d (k-1) k y) := by
      rw [move_fam b (by omega : k+1-1 = k), map_sub]
    have hb2 : move (coefficientZero M) (by omega : k-1+1+(i+1) = k+(i+1))
          (b (k-1+1) (D.d (k-1) (k-1+1) y)) = b k (D.d (k-1) k y) := by
      rw [← move_d D (by omega : k = k-1+1)]
      exact move_fam b (by omega : k-1+1 = k) _ _ _
    have lhs : delta (relativeFiber u) (coefficientZero M) i (coneEvaluation u M i b a) k
          ((x, y) : C.X k × D.X (k-1)) =
        -(HA.shiftSign R i • move (coefficientZero M) (by omega : k+1+i = k+(i+1))
          (a (k+1) (C.d k (k+1) x))) + (b k (u.f k x) - b k (D.d (k-1) k y)) := by
      rw [delta_apply, zero_d, zero_sub, fiber_d u k (k+1) rfl, eval_apply, map_add, map_smul,
        smul_add, neg_add, neg_smul (HA.shiftSign R i), smul_neg, neg_neg, sign_twice,
        move_move, hb1]
    have rhs : coneEvaluation u M (i+1)
          (HA.shiftSign R 1 • delta D (coefficientZero M) (i+1) b)
          (action u (𝟙 (coefficientZero M)) (i+1) b + delta C (coefficientZero M) i a) k
          ((x, y) : C.X k × D.X (k-1)) =
        (b k (u.f k x) + -(HA.shiftSign R i • move (coefficientZero M)
          (by omega : k+1+i = k+(i+1)) (a (k+1) (C.d k (k+1) x)))) - b k (D.d (k-1) k y) := by
      rw [eval_apply]
      have ea : (action u (𝟙 (coefficientZero M)) (i+1) b + delta C (coefficientZero M) i a) k x =
          b k (u.f k x) + -(HA.shiftSign R i • move (coefficientZero M)
            (by omega : k+1+i = k+(i+1)) (a (k+1) (C.d k (k+1) x))) := by
        change b k (u.f k x) + delta C (coefficientZero M) i a k x = _
        rw [delta_apply, zero_d, zero_sub]
      have eb : (HA.shiftSign R 1 • delta D (coefficientZero M) (i+1) b) (k-1) y =
          HA.shiftSign R (i+1) • move (coefficientZero M)
            (by omega : k-1+1+(i+1) = k-1+(i+1+1)) (b (k-1+1) (D.d (k-1) (k-1+1) y)) := by
        change HA.shiftSign R 1 • delta D (coefficientZero M) (i+1) b (k-1) y = _
        rw [delta_apply, zero_d, zero_sub, HA.shiftSign_one, neg_one_smul, neg_neg]
      rw [ea, eb, map_smul, neg_smul (HA.shiftSign R (i+1)), sign_twice, move_move, hb2,
        ← sub_eq_add_neg]
    rw [lhs, rhs]
    abel)

theorem dual_comparison : coneComparison u M (dualIso u M) := by
  refine ⟨fun q b a => rfl, ?_⟩
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change coneEvaluation u M q 0 a =
    action (fiberProj u) (𝟙 (coefficientZero M)) q a
  funext k
  apply LinearMap.ext
  intro z
  obtain ⟨x, y⟩ := z
  change a k x + (-HA.shiftSign R q) •
    move (coefficientZero M) (by omega : k-1+(q+1) = k+q) 0 = a k x
  rw [map_zero, smul_zero, add_zero]

end Dual

theorem proved (R : Type) [CommRing R] : dualTriangleStatement R := by
  intro C D u M
  exact ⟨arrowResolution u, coneCompare (dualArrow u M), dualIso u M,
    ⟨coneCompare_inr (dualArrow u M), fun q b => coneCompare_inl (dualArrow u M) q b⟩,
    dual_comparison u M,
    fun d => ⟨SA.steenrod_exact_absolute R (dualArrow u M) d,
      SA.steenrod_exact_relative R (dualArrow u M) d,
      SA.steenrod_exact_subspace R (dualArrow u M) d⟩⟩

end ImplicitAtlas.Full.DR.DualTriangle
end
