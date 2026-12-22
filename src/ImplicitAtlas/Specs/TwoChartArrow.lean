import ImplicitAtlas.Specs.TwoChartChains

/-!
# The signed arrow of two charts and the cancellation after projection

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, §2.3.4, equations (2.3.12)–(2.3.16), pp. 22–23.

Let `L` and `R` be the two outer product spaces, with obstruction projections
`p : L → ℝᵃ × ℝᵇ` and `q : R → ℝᵃ × ℝᵇ`. The maps `u` and `v` are the continuous maps
of (2.3.13) and (2.3.16). They are compatible with the projections only through the
equalities `hu`, `hv`, which are used for the cancellation and nothing else.
No embedding or duality statement is implied.

We work before the degree shift and before forming the mapping cone.
The map `twoArrow` has two columns indexed by the two endpoint fibres.
Its rows are `(L, deformation space, R)`. The columns are `(+, −, 0)` and `(0, +, −)`.
The map `twoProjection` pushes every row forward to the chains supported at the origin.
Thus `twoArrow ≫ twoProjection = 0` since both entries of each column push to the same map.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas

section Auxiliary

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

/-- Pushforwards of relative chains compose. -/
theorem relativeMap_comp (A : Set X) (B : Set Y) (C : Set W) (j : C(X, Y)) (k : C(Y, W))
    (hj : Set.MapsTo j A B) (hk : Set.MapsTo k B C) :
    relativeMap A B j hj ≫ relativeMap B C k hk = relativeMap A C (k.comp j) (hk.comp hj) := by
  apply (cancel_epi (relativeπ A)).mp
  rw [← Category.assoc, relativeMap_comm, Category.assoc, relativeMap_comm,
    ← Category.assoc, ← VFC.chainsQ.map_comp]
  exact (relativeMap_comm A C (k.comp j) (hk.comp hj)).symm

/-- The pushforward of relative chains only depends on the underlying map. -/
theorem relativeMap_congr (A : Set X) (B : Set Y) {j k : C(X, Y)} (h : j = k)
    (hj : Set.MapsTo j A B) (hk : Set.MapsTo k A B) :
    relativeMap A B j hj = relativeMap A B k hk := by
  subst h
  rfl

end Auxiliary

variable {L R Z : Type} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace Z]
  {a b : ℕ}

/-- The outer pushforward of (2.3.13) at the fibre over `t = 1`, along `u : · → L`.
The support is the pullback of the obstruction vector along `atOne`; the condition `hu`
shows that `u` maps it into the support of `p`. -/
def oneOuter (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b)) (p : C(L, VFC.Rn a × VFC.Rn b))
    (u : C(↥{z : Z | g z = 0} × VFC.Rn b, L))
    (hu : p.comp u = (obstruction f g).comp (atOne f g)) :
    relativeChains {x | (obstruction f g) ((atOne f g) x) ≠ 0} ⟶ relativeChains {l | p l ≠ 0} :=
  relativeMap _ _ u (by
    intro x hx
    change p (u x) ≠ 0
    exact fun e => hx ((DFunLike.congr_fun hu x).symm.trans e))

/-- The outer pushforward of (2.3.16) at the fibre over `t = 0`, along `v : · → R`. -/
def zeroOuter (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b)) (q : C(R, VFC.Rn a × VFC.Rn b))
    (v : C(VFC.Rn a × ↥{z : Z | f z = 0}, R))
    (hv : q.comp v = (obstruction f g).comp (atZero f g)) :
    relativeChains {x | (obstruction f g) ((atZero f g) x) ≠ 0} ⟶ relativeChains {r | q r ≠ 0} :=
  relativeMap _ _ v (by
    intro x hx
    change q (v x) ≠ 0
    exact fun e => hx ((DFunLike.congr_fun hv x).symm.trans e))

/-- The signed matrix of (2.3.12), before the degree shift. The source is the sum of
the two endpoint fibres and the target is the sum of `L`, the deformation space and `R`.
The first column is `(+, −, 0)` and the second is `(0, +, −)`. -/
def twoArrow (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b)) (p : C(L, VFC.Rn a × VFC.Rn b))
    (q : C(R, VFC.Rn a × VFC.Rn b))
    (u : C(↥{z : Z | g z = 0} × VFC.Rn b, L))
    (v : C(VFC.Rn a × ↥{z : Z | f z = 0}, R))
    (hu : p.comp u = (obstruction f g).comp (atOne f g))
    (hv : q.comp v = (obstruction f g).comp (atZero f g)) :
    biprod (relativeChains {x | (obstruction f g) ((atOne f g) x) ≠ 0})
        (relativeChains {x | (obstruction f g) ((atZero f g) x) ≠ 0}) ⟶
      biprod (relativeChains {l | p l ≠ 0})
        (biprod (relativeChains {y | (obstruction f g) y ≠ 0}) (relativeChains {r | q r ≠ 0})) :=
  biprod.desc
    (biprod.lift (oneOuter f g p u hu)
      (biprod.lift (-(obsLeg (obstruction f g) (atOne f g))) 0))
    (biprod.lift 0
      (biprod.lift (obsLeg (obstruction f g) (atZero f g)) (-(zeroOuter f g q v hv))))

/-- The pushforward of the three summands to the chains supported at the origin. -/
def twoProjection (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b)) (p : C(L, VFC.Rn a × VFC.Rn b))
    (q : C(R, VFC.Rn a × VFC.Rn b)) :
    biprod (relativeChains {l | p l ≠ 0})
        (biprod (relativeChains {y | (obstruction f g) y ≠ 0}) (relativeChains {r | q r ≠ 0})) ⟶
      relativeChains {w : VFC.Rn a × VFC.Rn b | w ≠ 0} :=
  biprod.desc (obsPush p) (biprod.desc (obsPush (obstruction f g)) (obsPush q))

/-- At `t = 1` the outer leg and the deformation leg have the same pushforward. -/
theorem oneOuter_obsPush (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))
    (p : C(L, VFC.Rn a × VFC.Rn b)) (u : C(↥{z : Z | g z = 0} × VFC.Rn b, L))
    (hu : p.comp u = (obstruction f g).comp (atOne f g)) :
    oneOuter f g p u hu ≫ obsPush p =
      obsLeg (obstruction f g) (atOne f g) ≫ obsPush (obstruction f g) := by
  rw [obsTriangle]
  unfold oneOuter obsPush
  rw [relativeMap_comp]
  exact relativeMap_congr _ _ hu _ _

/-- At `t = 0` the outer leg and the deformation leg have the same pushforward. -/
theorem zeroOuter_obsPush (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))
    (q : C(R, VFC.Rn a × VFC.Rn b)) (v : C(VFC.Rn a × ↥{z : Z | f z = 0}, R))
    (hv : q.comp v = (obstruction f g).comp (atZero f g)) :
    zeroOuter f g q v hv ≫ obsPush q =
      obsLeg (obstruction f g) (atZero f g) ≫ obsPush (obstruction f g) := by
  rw [obsTriangle]
  unfold zeroOuter obsPush
  rw [relativeMap_comp]
  exact relativeMap_congr _ _ hv _ _

/-- The signed matrix is killed by the projection: the opposite signs cancel the two
contributions from each common endpoint. -/
theorem twoArrow_projection (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))
    (p : C(L, VFC.Rn a × VFC.Rn b)) (q : C(R, VFC.Rn a × VFC.Rn b))
    (u : C(↥{z : Z | g z = 0} × VFC.Rn b, L))
    (v : C(VFC.Rn a × ↥{z : Z | f z = 0}, R))
    (hu : p.comp u = (obstruction f g).comp (atOne f g))
    (hv : q.comp v = (obstruction f g).comp (atZero f g)) :
    twoArrow f g p q u v hu hv ≫ twoProjection f g p q = 0 := by
  unfold twoArrow twoProjection
  apply biprod.hom_ext'
  · have h1 := oneOuter_obsPush f g p u hu
    simp [h1]
  · have h0 := zeroOuter_obsPush f g q v hv
    simp [h0]

end ImplicitAtlas
end
