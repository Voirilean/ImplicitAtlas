import ImplicitAtlas.Impl.Full.HF.MorseEquivariantSubatlas.Partition

noncomputable section
open scoped Classical
open Set
namespace ImplicitAtlas.Full.HF

/-- An invariant divisor pulled back from M × P meets either the
whole angular family or none. An injective infinite angular family
cannot be among the finitely many marked intersections. This is why
Morse cylinders cannot be stabilized by invariant divisor marks. -/
theorem invariantDivisor_no_finite_angular_family
    {M P Q A : Type} [Infinite A] {D : Set (M × LoopCircle × P)}
    (hD : invariantDivisor D)
    (f : Q → M × LoopCircle × P)
    (hfin : {q : Q | f q ∈ D}.Finite)
    (ι : A → Q) (hi : Function.Injective ι)
    (m : M) (p : P) (z : A → LoopCircle)
    (h : ∀ t, f (ι t) = (m,z t,p)) :
    ∀ w : LoopCircle, (m,w,p) ∉ D := by
  intro w hw
  let g : A → {q : Q // f q ∈ D} :=
    fun t => ⟨ι t, by rw [h]; exact (hD m p w (z t)).mp hw⟩
  letI : Finite {q : Q // f q ∈ D} := hfin.to_subtype
  have hInj : Function.Injective g := fun _ _ ht => hi (congrArg Subtype.val ht)
  haveI : Finite A := Finite.of_injective g hInj
  exact not_finite A

/-- Actual main-cylinder points really are distinct angular/height
coordinates in the normalized domain. -/
theorem mainPoint_injective {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    Function.Injective (T.mainPoint i) := by
  intro x y h
  apply (T.mainEquiv i).symm.injective
  apply Subtype.ext
  exact congrArg Prod.snd h

/-- Non-invariant divisors are actually excluded. -/
example : ¬ invariantDivisor {z : Unit × LoopCircle × Unit | z.2.1 = circleModel 1} := by
  intro h
  let z : LoopCircle := ⟨-1, by simp⟩
  have he : z = circleModel 1 := (h () () (circleModel 1) z).mp rfl
  have hz : (-1 : ℂ) = 1 := congrArg Subtype.val he
  norm_num at hz

example : invariantDivisor (Set.univ : Set (Unit × LoopCircle × Unit)) := by
  intro m p z w
  simp

/-- The trivial circle action has no moving branch; its infinite fixed
stabilizer must not be subjected to the orbit-unit requirement. -/
example {X : Type} [TopologicalSpace X] :
    {x : X | ¬ ∀ r : Circle, (EQ.Rotation.trivial X).act r x = x} = ∅ := by
  ext x
  simp [EQ.Rotation.trivial]

/-- For a rational coefficient ring the finite stabilizer orders are
positive integers, hence units. The fixed locus is deliberately
excluded. This does not assert the same statement over Z or F_p. -/
theorem orbitUnits_rational_of_finite {X : Type} [TopologicalSpace X]
    (a : EQ.Rotation X) (V : Set X)
    (h : ∀ x ∈ V, {r : Circle | a.act r x = x}.Finite) : EQ.orbitUnits ℚ a V := by
  intro x hx
  refine ⟨h x hx, ?_⟩
  letI : Finite {r : Circle // a.act r x = x} := (h x hx).to_subtype
  letI : Nonempty {r : Circle // a.act r x = x} := ⟨⟨1,a.act_one x⟩⟩
  have hp : 0 < Nat.card {r : Circle // a.act r x = x} := Nat.card_pos
  apply isUnit_iff_ne_zero.mpr
  exact_mod_cast (Nat.ne_of_gt hp)


/-- In characteristic zero rational coefficients invert every finite
covering group order, independently of the moving orbit orders. -/
theorem unitsAt_rational {ι : Type} (L : GA.Labels ι) : GA.UnitsAt L ℚ := by
  intro a
  letI := L.group a
  letI := L.finiteGroup a
  have hp : 0 < Fintype.card (L.Γ a) := Fintype.card_pos
  apply isUnit_iff_ne_zero.mpr
  exact_mod_cast (Nat.ne_of_gt hp)

theorem MorseCircleLocalizationData.rationalCoefficients {Z : FA.SimpBase.{0}}
    {P : FA.Generators.{0,0} Z.toSemiBase} {H : Type} [Group H]
    {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H} {B : FA.EquivariantCornerAtlas E}
    (C : MorseCircleLocalizationData E B) : C.Coefficients ℚ := by
  refine ⟨fun t s => unitsAt_rational (B.atlas t s).atlas.lab, ?_⟩
  intro t
  apply orbitUnits_rational_of_finite
  intro x hx
  exact C.partition.almostFree t x hx

/-- Fixedness reflects along injective equivariant maps, so a face
map cannot turn a rotating trajectory into a fixed one. -/
theorem fixed_iff_equivariant_injective {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (a : EQ.Rotation X) (b : EQ.Rotation Y) (f : X → Y)
    (hf : Function.Injective f) (he : ∀ r x, b.act r (f x) = f (a.act r x)) (x : X) :
    (∀ r : Circle, b.act r (f x) = f x) ↔ ∀ r : Circle, a.act r x = x := by
  constructor
  · intro h r
    apply hf
    exact (he r x).symm.trans (h r)
  · intro h r
    rw [he,h r]

/-- The diagonal action on an injectively assembled product is fixed
exactly when both factors are fixed. This is not just the forward
equivariance implication. -/
theorem fixed_product_iff {X Y T : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    (a : EQ.Rotation X) (b : EQ.Rotation Y) (c : EQ.Rotation T)
    (f : X × Y → T) (hf : Function.Injective f)
    (he : ∀ r x y, c.act r (f (x,y)) = f (a.act r x,b.act r y))
    (x : X) (y : Y) :
    (∀ r : Circle, c.act r (f (x,y)) = f (x,y)) ↔
      (∀ r : Circle, a.act r x = x) ∧ (∀ r : Circle, b.act r y = y) := by
  constructor
  · intro h
    have hh (r : Circle) := hf ((he r x y).symm.trans (h r))
    exact ⟨fun r => congrArg Prod.fst (hh r), fun r => congrArg Prod.snd (hh r)⟩
  · rintro ⟨hx,hy⟩ r
    rw [he,hx r,hy r]


section ActualCylinder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)} {k : ℕ}

/-- Actual cylinder coordinate identity in the normalization. -/
theorem trajectoryMap_mainPoint (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (z : AN.AngleCircle × ℝ) :
    a.building.trajectoryMap (a.tree.mainPoint i z) =
      (a.tree.mainCylinderMap a.building.map i z, AddCircle.toCircle z.1,(a.line.line i z.2).val) := by
  have h := (a.tree.mainEquiv i).apply_symm_apply z
  change a.tree.cylinder i (a.tree.main i) ((a.tree.mainEquiv i).symm z).val = z at h
  unfold AN.FloerSmoothBuilding.trajectoryMap AN.FloerCylinderTree.mainPoint
    AN.FloerSmoothBuilding.value AN.FloerCylinderTree.mainCylinderMap
  simp only [a.tree.main_piece,h]

/-- A finite actual intersection set cannot mark even one point on a
Morse main cylinder. The only two special points of the compactified
main sphere that are omitted here are the ends, which are already
excluded by smooth intersection in Lemma 10.6.4. -/
theorem invariantDivisor_avoidsMorseCylinder [Infinite AN.AngleCircle]
    (a : FloerTrajectory σ γm γp k) (D : AN.FloerCornerSubmanifold I M n)
    (hD : InvariantFloerDivisor D) (hfin : (invariantIntersectionSet a D).Finite)
    (i : Fin k)
    (hm : ∀ (t t' : AN.AngleCircle) (s : ℝ),
      a.tree.mainCylinderMap a.building.map i (t,s) = a.tree.mainCylinderMap a.building.map i (t',s))
    (t : AN.AngleCircle) (s : ℝ) :
    a.tree.mainPoint i (t,s) ∉ invariantIntersectionSet a D := by
  let f : a.tree.Preimage → M × LoopCircle × (Fin n → ℝ) := fun q =>
    let y := a.building.trajectoryMap q
    (y.1,circleModel y.2.1,y.2.2)
  let D' : Set (M × LoopCircle × (Fin n → ℝ)) :=
    {z | (z.1,circleModel.symm z.2.1,z.2.2) ∈ D.carrier}
  have hf : {q | f q ∈ D'}.Finite := by
    convert hfin using 1
  have hno := invariantDivisor_no_finite_angular_family (D := D') hD f hf
    (fun u : AN.AngleCircle => a.tree.mainPoint i (u,s))
    (fun u v huv => congrArg Prod.fst (mainPoint_injective a.tree i huv))
    (a.tree.mainCylinderMap a.building.map i (0,s)) (a.line.line i s).val
    (fun u => circleModel (AddCircle.toCircle u)) (by
      intro u
      unfold f
      rw [trajectoryMap_mainPoint, hm u 0 s])
  intro ht
  apply hno (circleModel (AddCircle.toCircle t))
  simpa [D',invariantIntersectionSet,trajectoryMap_mainPoint,hm t 0 s] using ht

end ActualCylinder
end ImplicitAtlas.Full.HF
end
