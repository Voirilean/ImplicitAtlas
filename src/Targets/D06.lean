import ImplicitAtlas.Specs.TwoChartChains

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [Zero W]


theorem verify_d06_push (p : C(Y,W)) :
    obsPush p = relativeMap {y | p y ≠ 0} {w : W | w ≠ 0} p (fun _ h => h) := rfl

theorem verify_d06_leg (p : C(Y,W)) (j : C(X,Y)) :
    obsLeg p j = relativeMap {x | p (j x) ≠ 0} {y | p y ≠ 0} j (fun _ h => h) := rfl

theorem verify_d06_triangle (p : C(Y,W)) (j : C(X,Y)) :
    obsLeg p j ≫ obsPush p = obsPush (p.comp j) := obsTriangle p j

variable {Z : Type} [TopologicalSpace Z] {a b : ℕ}
  (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b))

theorem verify_d06_One :
    obsLeg (obstruction f g) (atOne f g) ≫ obsPush (obstruction f g) =
    obsPush ((obstruction f g).comp (atOne f g)) :=
  obsTriangle _ _

theorem verify_d06_Zero :
    obsLeg (obstruction f g) (atZero f g) ≫ obsPush (obstruction f g) =
    obsPush ((obstruction f g).comp (atZero f g)) :=
  obsTriangle _ _

end ImplicitAtlas
end
