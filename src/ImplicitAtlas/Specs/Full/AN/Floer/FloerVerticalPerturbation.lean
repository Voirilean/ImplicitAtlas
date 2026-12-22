import ImplicitAtlas.Specs.Full.AN.Floer.FloerUniversalCurve
import ImplicitAtlas.Specs.Full.AN.Floer.FloerObstruction

/-!
# Real vertical perturbations of a marked Floer curve

Pardon, Definition 10.3.1(iii–iv), (10.3.1), (C.1.1) and (C.1.5).
The target is the real tangent bundle of X. A real vertical form A represents
the pair (A, A ∘ j), before any projection using a target complex structure.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

variable {r : ℕ} {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IB : ModelWithCorners ℝ EB HB} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HB B] [ChartedSpace HC C]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]

namespace FloerUniversalCurve
variable (U : FloerUniversalCurve r B C IB IC)

/-- Relative covectors in real coordinates on the submersion locus. -/
abbrev RelativeForms (IX : ModelWithCorners ℝ EX HX) (X : Type)
    [TopologicalSpace X] [ChartedSpace HX X] :=
  ∀ c : U.family.family.smoothLocus IB IC, ∀ x : X,
    U.family.family.vertical IB IC c.val →ₗ[ℝ] TangentSpace IX x

def verticalDomain : Set (TangentBundle IC C) :=
  {p | p.proj ∈ U.family.family.smoothLocus IB IC ∧
    p.snd ∈ U.family.family.vertical IB IC p.proj}

/-- Smoothness is tested on vertical vectors only. No extension condition
is imposed on the values of the test function off this domain. -/
def SmoothEvaluation [IsManifold IX ∞ X] (A : U.RelativeForms IX X) : Prop :=
  letI := U.geometry.total
  ∃ g : TangentBundle IC C × X → TangentBundle IX X,
    ContMDiffOn (IC.tangent.prod IX) IX.tangent ∞ g (U.verticalDomain ×ˢ Set.univ) ∧
    ∀ c (h : c ∈ U.family.family.smoothLocus IB IC) x (v : U.family.family.vertical IB IC c),
      g (⟨c, v.val⟩, x) = ⟨x, A ⟨c, h⟩ x v⟩

/-- Multiplication by the vertical complex structure preserves the domain
and the joint smoothness of the evaluation. -/
theorem smooth_imaginary [IsManifold IX ∞ X] (A : U.RelativeForms IX X)
    (ha : U.SmoothEvaluation A) :
    U.SmoothEvaluation (IX := IX) (fun c x => (A c x).comp (U.geometry.j c.val c.property)) := by
  letI := U.geometry.total
  obtain ⟨g, hg, gv⟩ := ha
  obtain ⟨j, hj, jv⟩ := U.geometry.smooth_j
  have hi : ContMDiffOn IX IX ∞ (id : X → X) Set.univ := contMDiff_id.contMDiffOn
  refine ⟨g ∘ Prod.map j id, hg.comp (hj.prod_map hi) ?_, ?_⟩
  · rintro ⟨⟨c, v⟩, x⟩ ⟨⟨hc, hv⟩, _⟩
    change (j ⟨c, v⟩, x) ∈ U.verticalDomain ×ˢ Set.univ
    rw [jv c hc ⟨v, hv⟩]
    exact ⟨⟨hc, (U.geometry.j c hc ⟨v, hv⟩).property⟩, Set.mem_univ x⟩
  · intro c h x v
    change g (j ⟨c, v.val⟩, x) = _
    rw [jv c h v, gv c h x (U.geometry.j c h v)]
    rfl

end FloerUniversalCurve

/-- One summand of (C.1.5). The action on the target X is trivial.
The open vanishing neighbourhood is common to the finite-dimensional family. -/
structure FloerVerticalPerturbation (U : FloerUniversalCurve r B C IB IC)
    (V : FloerObstruction r) (IX : ModelWithCorners ℝ EX HX) (X : Type)
    [TopologicalSpace X] [ChartedSpace HX X] where
  manifold : IsManifold IX ∞ X
  value : V.carrier →ₗ[ℝ] U.RelativeForms IX X
  equivariant : ∀ (σ : Equiv.Perm (Fin r)) e c h x,
    (value (V.action σ e) ⟨U.relabel.total σ c, (U.relabel.smoothLocus σ c).mp h⟩ x).comp
      (U.verticalMap σ c) = value e ⟨c, h⟩ x
  smooth : ∀ e, letI := manifold; U.SmoothEvaluation (value e)
  zero_near_special : ∃ W : Set (C × X), IsOpen W ∧ U.special ×ˢ Set.univ ⊆ W ∧
    ∀ e c h x, (c, x) ∈ W → value e ⟨c, h⟩ x = 0

namespace FloerVerticalPerturbation

variable {U : FloerUniversalCurve r B C IB IC} {V : FloerObstruction r}
  (L : FloerVerticalPerturbation U V IX X)
  (e : V.carrier) (c : C) (h : c ∈ U.family.family.smoothLocus IB IC) (x : X)

/-- Antilinearity into the real pair model of a complexification:
multiplication by -i sends (a,b) to (b,-a). -/
theorem antilinear_iff
    (A D : U.family.family.vertical IB IC c →ₗ[ℝ] TangentSpace IX x) :
    (∀ v, (A.prod D) (U.geometry.j c h v) = (D v, -A v)) ↔
      D = A.comp (U.geometry.j c h) := by
  constructor
  · intro eq
    exact LinearMap.ext fun v => (congrArg Prod.fst (eq v)).symm
  · rintro rfl v
    exact Prod.ext rfl (show A (U.geometry.j c h (U.geometry.j c h v)) = -A v by
      rw [U.geometry.sq, map_neg])

def tensorValue : U.family.family.vertical IB IC c →ₗ[ℝ]
    TangentSpace IX x × TangentSpace IX x :=
  (L.value e ⟨c, h⟩ x).prod ((L.value e ⟨c, h⟩ x).comp (U.geometry.j c h))

theorem antilinear (v : U.family.family.vertical IB IC c) :
    L.tensorValue e c h x (U.geometry.j c h v) =
      ((L.tensorValue e c h x v).2, -(L.tensorValue e c h x v).1) :=
  (antilinear_iff (U := U) c h x (L.value e ⟨c, h⟩ x) _).mpr rfl v

theorem tensor_equivariant (σ : Equiv.Perm (Fin r))
    (v : U.family.family.vertical IB IC c) :
    L.tensorValue (V.action σ e) (U.relabel.total σ c)
      ((U.relabel.smoothLocus σ c).mp h) x (U.verticalMap σ c v) =
      L.tensorValue e c h x v := by
  have eq := L.equivariant σ e c h x
  apply Prod.ext
  · exact LinearMap.congr_fun eq v
  · have hj := LinearMap.congr_fun (U.verticalMap_j σ c h) v
    simp only [LinearMap.comp_apply] at hj
    change L.value (V.action σ e) ⟨U.relabel.total σ c, (U.relabel.smoothLocus σ c).mp h⟩ x
      (U.geometry.j _ ((U.relabel.smoothLocus σ c).mp h) (U.verticalMap σ c v)) = _
    rw [← hj]
    exact LinearMap.congr_fun eq (U.geometry.j c h v)

/-- For a closed target, we can shrink the curve ends independently of x.
No compactness of any moduli space is needed. -/
theorem uniform_zero_near_special [CompactSpace X] :
    ∃ D : Set C, IsOpen D ∧ U.special ⊆ D ∧
      ∀ e c h x, c ∈ D → L.value e ⟨c, h⟩ x = 0 := by
  obtain ⟨W, ho, hw, hz⟩ := L.zero_near_special
  let D := {c | ∃ d : Set C, IsOpen d ∧ c ∈ d ∧ d ×ˢ (Set.univ : Set X) ⊆ W}
  refine ⟨D, ?_, ?_, ?_⟩
  · apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨d, hd, hy, hs⟩
    exact ⟨d, fun z h => ⟨d, hd, h, hs⟩, hd, hy⟩
  · intro y hy
    have sub : ({y} : Set C) ×ˢ (Set.univ : Set X) ⊆ W :=
      Set.Subset.trans (Set.prod_mono (Set.singleton_subset_iff.mpr hy) (Set.Subset.refl _)) hw
    obtain ⟨d, t, hd, _, hdy, ht, hs⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ ho sub
    exact ⟨d, hd, hdy rfl, (Set.prod_mono (Set.Subset.refl _) ht).trans hs⟩
  · rintro a y k z ⟨d, _, hy, hs⟩
    exact hz a y k z (hs ⟨hy, Set.mem_univ _⟩)

/-- Pullback along a vertical differential, before summing over thickenings. -/
def pull {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (d : Y →ₗ[ℝ] U.family.family.vertical IB IC c) :
    V.carrier →ₗ[ℝ] (Y →ₗ[ℝ] TangentSpace IX x) where
  toFun a := (L.value a ⟨c, h⟩ x).comp d
  map_add' a b := congrArg (fun A : U.RelativeForms IX X => (A ⟨c, h⟩ x).comp d)
    (L.value.map_add a b)
  map_smul' t a := congrArg (fun A : U.RelativeForms IX X => (A ⟨c, h⟩ x).comp d)
    (L.value.map_smul t a)

theorem pull_relabel {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (d : Y →ₗ[ℝ] U.family.family.vertical IB IC c) (σ : Equiv.Perm (Fin r)) :
    L.pull (U.relabel.total σ c) ((U.relabel.smoothLocus σ c).mp h) x
      ((U.verticalMap σ c).comp d) (V.action σ e) = L.pull c h x d e :=
  LinearMap.ext fun y => LinearMap.congr_fun (L.equivariant σ e c h x) (d y)

theorem pull_tensor {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (d : Y →ₗ[ℝ] U.family.family.vertical IB IC c) (j : Y →ₗ[ℝ] Y)
    (hd : ∀ y, d (j y) = U.geometry.j c h (d y)) (y : Y) :
    L.tensorValue e c h x (d y) = (L.pull c h x d e y, L.pull c h x d e (j y)) := by
  exact Prod.ext rfl (congrArg (L.value e ⟨c, h⟩ x) (hd y).symm)

end FloerVerticalPerturbation
end ImplicitAtlas.Full.AN
