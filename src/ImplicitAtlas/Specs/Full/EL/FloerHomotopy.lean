import ImplicitAtlas.Impl.Full.EL.FloerGluing
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Relative classes of Floer cylinders

Pardon §C.13.2, pp. 192–193, (C.13.4)–(C.13.5).  The path runs from the
negative loop q to the positive loop p.  Homotopies fix both loops pointwise,
including their parametrizations.  Concatenation is purely topological.
-/

noncomputable section
open ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

variable {T : FloerTarget} {p q r s : FloerEnd T}

/-- Actual endpoint-preserving homotopies in the compact-open loop space. -/
abbrev FloerRelativeHomotopy (U V : FloerCylinderMap T p q) :=
  U.toLoopSpacePath.Homotopy V.toLoopSpacePath

/-- The order of the indices agrees with the orientation line in (C.13.5). -/
abbrev FloerRelativeClass (T : FloerTarget) (p q : FloerEnd T) : Type :=
  Quotient (Path.Homotopic.setoid q.toLoopSpacePoint p.toLoopSpacePoint)

/-- Compactification at both ends is continuous by uniform convergence. -/
def floerRelativeClass (U : FloerCylinderMap T p q) : FloerRelativeClass T p q :=
  Quotient.mk _ U.toLoopSpacePath

theorem floerRelativeClass_eq_iff (U V : FloerCylinderMap T p q) :
    floerRelativeClass U = floerRelativeClass V ↔ Nonempty (FloerRelativeHomotopy U V) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The right input runs on the first half of the unit interval. Horizontal
composition of relative homotopies proves independence of both choices. -/
def composeFloerClass (a : FloerRelativeClass T p q) (b : FloerRelativeClass T q r) :
    FloerRelativeClass T p r :=
  Quotient.liftOn₂ a b (fun u v => Quotient.mk _ (v.trans u)) (by
    intro u v u' v' hu hv
    exact Quotient.sound (Path.Homotopic.hcomp hv hu))

/-- The concrete compactified seam of the two cylinders induces this composite. -/
theorem floerRelativeClass_glue (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r) :
    floerRelativeClass (U.glue V) = composeFloerClass (floerRelativeClass U) (floerRelativeClass V) := by
  unfold floerRelativeClass
  rw [U.glue_toLoopSpacePath V]
  rfl

/-- Equality holds on classes, via the reparametrization homotopy of paths. -/
theorem composeFloerClass_assoc (a : FloerRelativeClass T p q)
    (b : FloerRelativeClass T q r) (c : FloerRelativeClass T r s) :
    composeFloerClass (composeFloerClass a b) c = composeFloerClass a (composeFloerClass b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro u v w
  exact (Quotient.sound (s := Path.Homotopic.setoid s.toLoopSpacePoint p.toLoopSpacePoint)
    (a := (w.trans v).trans u) (b := w.trans (v.trans u))
    ⟨Path.Homotopy.transAssoc w v u⟩).symm

/-! Every path is represented by an honest continuous cylinder.  Extend the
path constantly outside its unit interval, then use the continuous inverse of
the open axial coordinate.  Uniform convergence follows from compactness of
the time circle. -/
namespace FloerCylinderMap

variable (γ : Path q.toLoopSpacePoint p.toLoopSpacePoint)

/-- A compact cylinder parametrized on the extended real axis of the path. -/
def pathCylinder (z : FloerTime × ℝ) : T.M :=
  γ.extend ((z.2 + 1) / 2) z.1

theorem pathCylinder_continuous : Continuous (pathCylinder γ) :=
  (γ.continuous_extend.comp (show Continuous (fun z : FloerTime × ℝ => (z.2 + 1) / 2)
    from by fun_prop)).eval continuous_fst

theorem pathCylinder_neg (t : FloerTime) : pathCylinder γ (t, -1) = q.loop t := by
  unfold pathCylinder
  rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num, γ.extend_zero]
  rfl

theorem pathCylinder_pos (t : FloerTime) : pathCylinder γ (t, 1) = p.loop t := by
  unfold pathCylinder
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, γ.extend_one]
  rfl

def ofLoopSpacePath : FloerCylinderMap T p q where
  u := ⟨fun z => pathCylinder γ (z.1, floerCylSection z.2),
    (pathCylinder_continuous γ).comp
      (continuous_fst.prod_mk (continuous_floerCylSection.comp continuous_snd))⟩
  negative := tendstoLoopUniformly_of_continuous (c := pathCylinder γ)
    (pathCylinder_continuous γ) (ρ₀ := -1) (pathCylinder_neg γ) tendsto_floerCylSection_atBot
  positive := tendstoLoopUniformly_of_continuous (c := pathCylinder γ)
    (pathCylinder_continuous γ) (ρ₀ := 1) (pathCylinder_pos γ) tendsto_floerCylSection_atTop

theorem ofLoopSpacePath_compactify (t : FloerTime) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (ofLoopSpacePath γ).compactify (t, ρ) = pathCylinder γ (t, ρ) := by
  rcases eq_or_lt_of_le hρ.1 with h | h
  · subst ρ
    rw [negative_value, pathCylinder_neg]
  rcases eq_or_lt_of_le hρ.2 with h' | h'
  · subst ρ
    rw [positive_value, pathCylinder_pos]
  simp only [compactify, not_le.mpr h, not_le.mpr h', if_false]
  change pathCylinder γ (t, floerCylSection (ρ / (1 - ρ ^ 2))) = _
  rw [floerCylSection_apply ⟨h, h'⟩]

@[simp] theorem toLoopSpacePath_ofLoopSpacePath :
    (ofLoopSpacePath γ).toLoopSpacePath = γ := by
  refine Path.ext (funext fun x => ContinuousMap.ext fun t => ?_)
  rw [toLoopSpacePath_apply, ofLoopSpacePath_compactify γ t
    ⟨by linarith [x.2.1], by linarith [x.2.2]⟩]
  change γ.extend ((2 * (x : ℝ) - 1 + 1) / 2) t = _
  rw [show (2 * (x : ℝ) - 1 + 1) / 2 = (x : ℝ) by ring, γ.extend_extends' x]

/-- Decompactifying the actual compactification recovers the original map. -/
@[simp] theorem ofLoopSpacePath_toLoopSpacePath (U : FloerCylinderMap T p q) :
    ofLoopSpacePath U.toLoopSpacePath = U := by
  have hu : (ofLoopSpacePath U.toLoopSpacePath).u = U.u := by
    refine ContinuousMap.ext fun z => ?_
    rcases z with ⟨t, y⟩
    obtain ⟨hmin, hmax⟩ := floerCylSection_mem y
    change U.toLoopSpacePath.extend ((floerCylSection y + 1) / 2) t = U.u (t, y)
    have h : (floerCylSection y + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith⟩
    rw [Path.extend_extends _ h, toLoopSpacePath_apply]
    change U.compactify (t, 2 * ((floerCylSection y + 1) / 2) - 1) = _
    rw [show 2 * ((floerCylSection y + 1) / 2) - 1 = floerCylSection y by ring]
    simp only [compactify, not_le.mpr hmin, not_le.mpr hmax, if_false, floerCylSection_cyl]
  generalize ofLoopSpacePath U.toLoopSpacePath = V at hu ⊢
  cases U
  cases V
  simp only at hu
  cases hu
  rfl

/-- An equivalence of underlying types before taking relative homotopy classes. -/
def loopSpacePathEquiv (T : FloerTarget) (p q : FloerEnd T) :
    FloerCylinderMap T p q ≃ Path q.toLoopSpacePoint p.toLoopSpacePoint where
  toFun := toLoopSpacePath
  invFun := ofLoopSpacePath
  left_inv := ofLoopSpacePath_toLoopSpacePath
  right_inv := toLoopSpacePath_ofLoopSpacePath

end FloerCylinderMap

theorem floerRelativeClass_surjective :
    Function.Surjective (floerRelativeClass (T := T) (p := p) (q := q)) := by
  intro a
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
  refine ⟨FloerCylinderMap.ofLoopSpacePath γ, ?_⟩
  rw [floerRelativeClass, FloerCylinderMap.toLoopSpacePath_ofLoopSpacePath]

/-- Purely topological assertions needed before determinant-line gluing. -/
def FloerRelativeAnalysis : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T),
    (∀ U : FloerCylinderMap T p q, Continuous U.compactify) ∧
    (∀ U V : FloerCylinderMap T p q, floerRelativeClass U = floerRelativeClass V ↔
      Nonempty (FloerRelativeHomotopy U V)) ∧
    (∀ a : FloerRelativeClass T p q, ∃ U : FloerCylinderMap T p q, floerRelativeClass U = a) ∧
    (∀ (r : FloerEnd T) (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r),
      floerRelativeClass (U.glue V) = composeFloerClass (floerRelativeClass U) (floerRelativeClass V)) ∧
    (∀ (r s : FloerEnd T) (a : FloerRelativeClass T p q) (b : FloerRelativeClass T q r)
      (c : FloerRelativeClass T r s),
      composeFloerClass (composeFloerClass a b) c = composeFloerClass a (composeFloerClass b c))

theorem floerRelativeAnalysis : FloerRelativeAnalysis := by
  intro T p q
  exact ⟨FloerCylinderMap.continuous_compactify, floerRelativeClass_eq_iff,
    floerRelativeClass_surjective, fun _ => floerRelativeClass_glue,
    fun _ _ => composeFloerClass_assoc⟩

end ImplicitAtlas.Full.EL
end
