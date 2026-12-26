import ImplicitAtlas.Specs.Full.SA.ThomEuler

/-!
# Local-to-global inputs for the Thom class (Pardon, Definition 5.3.2)

`ThomClassStatement` follows from two facts about the relative Čech groups of `SA.ThomEuler`:

* `ThomSheafStatement`: on a metrizable space, if the relative groups below degree `p` vanish on
  every open subset of the members of an open cover, then `H^p` satisfies the sheaf condition for
  that cover;
* `ThomLocalStatement`: over the domain of a local trivialization the groups below degree `r`
  vanish, restriction along the chart is injective in degree `r`, and there is a class whose
  restriction along every chart over a smaller open set is the tautological class.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] (r : ℕ)
variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- The inclusion of an open subset. -/
def opensVal {Y : Type} [TopologicalSpace Y] (W : Opens Y) : C(↥W, Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of a smaller open subset. -/
def opensIncl {Y : Type} [TopologicalSpace Y] (W' W : Opens Y) (h : W' ≤ W) : C(↥W', ↥W) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- `H^p(W, A ∩ W; (g|_W)^* o_E)`. -/
abbrev OrientedH {Y : Type} [TopologicalSpace Y] (g : C(Y, B)) (A : Opens Y) (p : ℕ)
    (W : Opens Y) : Type 1 :=
  RelCechH (orientationAlong R r (E := E) (g.comp (opensVal W))) (preOpen (opensVal W) A) p

/-- Restriction from the whole space to an open subset. -/
def orientedRestrict {Y : Type} [TopologicalSpace Y] (g : C(Y, B)) (A : Opens Y) (p : ℕ)
    (W : Opens Y) :
    RelCechH (orientationAlong R r (E := E) g) A p →ₗ[R] OrientedH R r (E := E) g A p W :=
  relPull (opensVal W) (A := preOpen (opensVal W) A) (A' := A) (fun _ h => h)
    (orientationPull R r g (opensVal W)) p

/-- The coefficient map of a restriction between open subsets. -/
def resCoeff {Y : Type} [TopologicalSpace Y] (g : C(Y, B)) {W' W : Opens Y} (h : W' ≤ W) :
    (orientationAlong R r (E := E) (g.comp (opensVal W))).Hom
      (HA.directOpen (opensIncl W' W h)
        (orientationAlong R r (E := E) (g.comp (opensVal W')))) where
  app U := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun z => σ.1 ⟨opensIncl W' W h z.1, z.2⟩, by
        intro e _ z₀ hz₀
        obtain ⟨v, hv⟩ := σ.2 e ⟨opensIncl W' W h z₀.1, z₀.2⟩ hz₀
        refine ⟨v, ?_⟩
        have hc : Continuous fun z : (⟨(opensIncl W' W h) ⁻¹' U.unop.1,
            U.unop.2.preimage (opensIncl W' W h).continuous⟩ : Opens ↥W') =>
            (⟨opensIncl W' W h z.1, z.2⟩ : U.unop) :=
          ((opensIncl W' W h).continuous.comp continuous_subtype_val).subtype_mk _
        exact hc.continuousAt.eventually hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- Restriction between open subsets. -/
def orientedRes {Y : Type} [TopologicalSpace Y] (g : C(Y, B)) (A : Opens Y) (p : ℕ)
    {W' W : Opens Y} (h : W' ≤ W) :
    OrientedH R r (E := E) g A p W →ₗ[R] OrientedH R r (E := E) g A p W' :=
  relPull (opensIncl W' W h) (A := preOpen (opensVal W') A) (A' := preOpen (opensVal W) A)
    (fun _ hx => hx) (resCoeff R r (E := E) g h) p

/-- The lowest possibly nonzero relative group is a sheaf. -/
def ThomSheafStatement (B : Type) [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] :
    Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [MetrizableSpace Y] (g : C(Y, B)) (A : Opens Y) (p : ℕ)
    (κ : Type) (U : κ → Opens Y), (∀ y, ∃ i, y ∈ U i) →
    (∀ (W : Opens Y) (i : κ), W ≤ U i → ∀ q < p,
      Subsingleton (OrientedH R r (E := E) g A q W)) →
    ∀ s : ∀ i, OrientedH R r (E := E) g A p (U i),
      (∀ i j, orientedRes R r (E := E) g A p (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
        orientedRes R r (E := E) g A p (inf_le_right : U i ⊓ U j ≤ U j) (s j)) →
      ∃! t : RelCechH (orientationAlong R r (E := E) g) A p,
        ∀ i, orientedRestrict R r (E := E) g A p (U i) t = s i

/-- The part of the total space over an open subset of the base. -/
def bundleOpen (U : Opens B) : Opens (TotalSpace (VFC.Rn r) E) :=
  preOpen (bundleProj r (E := E)) U

/-- The chart `U × ℝ^r → E|_U`. -/
def chartIn (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet) :
    C(↥U × VFC.Rn r, ↥(bundleOpen r (E := E) U)) :=
  ⟨fun y => ⟨trivialChart r e U hU y, y.1.2⟩, (trivialChart r e U hU).continuous.subtype_mk _⟩

/-- Restriction of a class on `E|_U` along the chart of a trivialization. -/
def chartPull (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet) :
    OrientedH R r (E := E) (bundleProj r) (zeroComplement r) r (bundleOpen r (E := E) U) →ₗ[R]
      RelCechH (locallyConstantOpen (↥U × VFC.Rn r) (modelOrientation R r))
        (chartPunctured r U) r :=
  relPull (chartIn r e U hU) (A := chartPunctured r U)
    (A' := preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r))
    (fun y hy => trivialChart_maps r e U hU y hy)
    (trivializationCoeff R r e ((bundleProj r).comp (opensVal (bundleOpen r (E := E) U)))
      (chartIn r e U hU) (fun y => hU y.1.2)) r

/-- `pr₂^*` of the tautological class of `(ℝ^r, ℝ^r ∖ 0)`. -/
def chartTautological (U : Opens B) :
    RelCechH (locallyConstantOpen (↥U × VFC.Rn r) (modelOrientation R r))
      (chartPunctured r U) r :=
  relPull (⟨Prod.snd, continuous_snd⟩ : C(↥U × VFC.Rn r, VFC.Rn r))
    (A := chartPunctured r U) (A' := punctured r) (fun _ hy => hy)
    (locallyConstantPull (modelOrientation R r) ⟨Prod.snd, continuous_snd⟩) r
    (tautologicalClass R r)

/-- The local computation over the domain of a trivialization. -/
def ThomLocalStatement (B : Type) [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] :
    Prop :=
  ∀ (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet),
    (∀ (W : Opens (TotalSpace (VFC.Rn r) E)), W ≤ bundleOpen r (E := E) U → ∀ q < r,
      Subsingleton (OrientedH R r (E := E) (bundleProj r) (zeroComplement r) q W)) ∧
    Function.Injective (chartPull R r (E := E) e U hU) ∧
    ∃ σ : OrientedH R r (E := E) (bundleProj r) (zeroComplement r) r (bundleOpen r (E := E) U),
      ∀ (e' : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
        [MemTrivializationAtlas e'] (U' : Opens B) (hU' : (U' : Set B) ⊆ e'.baseSet)
        (h : U' ≤ U),
        chartPull R r (E := E) e' U' hU'
            (orientedRes R r (E := E) (bundleProj r) (zeroComplement r) r
              (show bundleOpen r (E := E) U' ≤ bundleOpen r (E := E) U from fun _ hx => h hx) σ) =
          chartTautological R r U'

end ImplicitAtlas.Full.SA
end
