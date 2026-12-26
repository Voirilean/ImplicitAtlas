import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Basic

/-!
Proposition 4.4.2 for the orientation data of `X` and of its boundary.

The pieces are: the cone and the long exact sequence (Theorem 4.3.4), the boundary
identification `H⁰_vir(∂X) ≅ i_* o_{∂X}`, the two `H⁰` squares (4.4.4), and the comparison and
connecting squares. What is added here is exactness of
`0 → o_{X rel ∂} → o_X → i_* o_{∂X} → 0` on stalks, and the assembly.
-/

noncomputable section
open scoped Classical
open CategoryTheory Opposite TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair

section Vanishing

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (O : GA.OrientationSystem X R)

/-- Sections vanishing on `B` form a subsheaf: the inclusion is injective on stalks. -/
theorem vanishingIncl_stalk_injective (B : Set X) (x : X) :
    Function.Injective ⇑(HA.aroundStalkMap (vanishingIncl O B) {x}) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨V, hV, b, rfl⟩ :=
    ImplicitAtlas.Full.HA.Impl.AroundKernel.exists_rep (F := vanishingOpen O B) (S := {x}) a
  have h1 := ConcreteCategory.congr_hom
    (HA.aroundStalkMap_ι (vanishingIncl O B) {x} (op ⟨V, hV⟩)) b
  have h2 := h1.symm.trans ha
  obtain ⟨W, hW, hWV, h0⟩ :=
    (ImplicitAtlas.Full.HA.Impl.AroundKernel.around_eq_zero_iff O.openModule {x} V hV
      b.val).1 h2
  have h3 : (vanishingOpen O B).res V W hWV b = 0 := Subtype.ext h0
  refine (ImplicitAtlas.Full.HA.Impl.AroundKernel.around_ι_res (vanishingOpen O B) {x} hV hW
    hWV b).symm.trans ?_
  rw [h3]
  exact map_zero _

/-- Near a point of an open set disjoint from `B` every germ vanishes on `B`. -/
theorem vanishingIncl_stalk_surjective (B : Set X) (x : X)
    (hW : ∃ W : Opens X, x ∈ W ∧ ∀ y ∈ W, y ∉ B) :
    Function.Surjective ⇑(HA.aroundStalkMap (vanishingIncl O B) {x}) := by
  obtain ⟨W, hxW, hW⟩ := hW
  intro c
  obtain ⟨V, hV, t, rfl⟩ :=
    ImplicitAtlas.Full.HA.Impl.AroundKernel.exists_rep (F := O.openModule) (S := {x}) c
  have hU : ({x} : Set X) ⊆ (V ⊓ W : Opens X).1 :=
    Set.singleton_subset_iff.mpr ⟨hV rfl, hxW⟩
  let t' : (vanishingOpen O B).obj (V ⊓ W) :=
    ⟨O.openModule.res V (V ⊓ W) inf_le_left t, fun y hy hB => (hW y hy.2 hB).elim⟩
  refine ⟨CategoryTheory.Limits.colimit.ι (HA.openAroundDiagram (vanishingOpen O B) {x})
    (op ⟨V ⊓ W, hU⟩) t', ?_⟩
  have h1 := ConcreteCategory.congr_hom
    (HA.aroundStalkMap_ι (vanishingIncl O B) {x} (op ⟨V ⊓ W, hU⟩)) t'
  exact h1.trans (ImplicitAtlas.Full.HA.Impl.AroundKernel.around_ι_res O.openModule {x} hV hU
    inf_le_left t)

/-- The stalk at a point of `B` of the sheaf of sections vanishing on `B` is zero. -/
theorem vanishing_stalk_subsingleton (B : Set X) (x : X) (hx : x ∈ B) :
    Subsingleton (HA.aroundSections (vanishingOpen O B) {x}) := by
  have hz : ∀ a : HA.aroundSections (vanishingOpen O B) {x}, a = 0 := by
    intro a
    apply vanishingIncl_stalk_injective O B x
    rw [map_zero]
    obtain ⟨V, hV, b, rfl⟩ :=
      ImplicitAtlas.Full.HA.Impl.AroundKernel.exists_rep (F := vanishingOpen O B) (S := {x}) a
    have h1 := ConcreteCategory.congr_hom
      (HA.aroundStalkMap_ι (vanishingIncl O B) {x} (op ⟨V, hV⟩)) b
    exact h1.trans (b.property x (hV rfl) hx)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end Vanishing

/-- `0 → o_{X rel ∂} → o_X → i_* o_{∂X} → 0` is exact on stalks. -/
theorem orientationShortComplex_stalkExact {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb) :
    (orientationShortComplex A R O hb Obd e he eb heb).stalkExact := by
  intro x
  let u := HA.aroundStalkMap (coeffInclusion O (Set.empty_subset A.boundary)) {x}
  let i₀ := HA.aroundStalkMap (vanishingIncl O ∅) {x}
  let ψ := HA.aroundStalkMap (GA.boundaryRestriction A hb O Obd e he eb heb) {x}
  let v := HA.aroundStalkMap
    (vanishingIncl O ∅ ≫ GA.boundaryRestriction A hb O Obd e he eb heb) {x}
  change Function.Injective ⇑u ∧ Function.Exact ⇑u ⇑v ∧ Function.Surjective ⇑v
  have hu : ∀ a, i₀ (u a) = HA.aroundStalkMap (vanishingIncl O A.boundary) {x} a := fun a =>
    (ConcreteCategory.congr_hom (HA.aroundStalkMap_comp
      (coeffInclusion O (Set.empty_subset A.boundary)) (vanishingIncl O ∅) {x}) a).symm
  have hv : ∀ b, v b = ψ (i₀ b) := fun b =>
    ConcreteCategory.congr_hom (HA.aroundStalkMap_comp (vanishingIncl O ∅)
      (GA.boundaryRestriction A hb O Obd e he eb heb) {x}) b
  have hi₀ : Function.Bijective ⇑i₀ :=
    ⟨vanishingIncl_stalk_injective O ∅ x,
      vanishingIncl_stalk_surjective O ∅ x ⟨⊤, trivial, fun _ _ h => h⟩⟩
  have huinj : Function.Injective ⇑u := fun a a' h =>
    vanishingIncl_stalk_injective O A.boundary x (by rw [← hu, ← hu, h])
  refine ⟨huinj, ?_⟩
  have hex := GA.boundaryRestriction_exact A hb O Obd e he eb heb x
  by_cases hx : x ∈ A.boundary
  · have hF := vanishing_stalk_subsingleton O A.boundary x hx
    haveI : Subsingleton (HA.aroundSections (GA.relativeOpen A O) {x}) :=
      GA.relativeOpen_stalk_boundary A O hx
    refine ⟨fun b => ?_, fun c => ?_⟩
    · constructor
      · intro hz
        obtain ⟨r, hr⟩ := (hex.2.1 (i₀ b)).1 ((hv b).symm.trans hz)
        rw [Subsingleton.elim r 0, map_zero] at hr
        have hb0 : b = 0 := hi₀.1 (hr.symm.trans (map_zero i₀.hom).symm)
        exact ⟨0, (map_zero u.hom).trans hb0.symm⟩
      · rintro ⟨a, rfl⟩
        rw [Subsingleton.elim a 0]
        exact (congrArg v (map_zero u.hom)).trans (map_zero v.hom)
    · obtain ⟨t, ht⟩ := hex.2.2 c
      obtain ⟨b, hbt⟩ := hi₀.2 t
      exact ⟨b, (hv b).trans ((congrArg ψ hbt).trans ht)⟩
  · have husurj : Function.Surjective ⇑u := fun b => by
      obtain ⟨a, ha⟩ := vanishingIncl_stalk_surjective O A.boundary x
        ⟨GA.interiorOpens A, hx, fun _ hy => hy⟩ (i₀ b)
      exact ⟨a, hi₀.1 ((hu a).trans ha)⟩
    haveI := GA.boundaryDirect_stalk_interior A Obd hx
    haveI : Subsingleton (HA.aroundSections
        (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) {x}) :=
      GA.boundaryDirect_stalk_interior A Obd hx
    exact ⟨fun b => ⟨fun _ => husurj b, fun _ => Subsingleton.elim _ _⟩,
      fun c => ⟨0, Subsingleton.elim _ _⟩⟩

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Proposition 4.4.2 (conjunct 6 of the virtual cycle statement). -/
theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
      (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
      PairSequenceStatement (A := A) (R := R) (O := O) (hb := hb) (Obd := Obd) (e := e)
      (he := he) (eb := eb) (heb := heb) (h := h) := by
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb hlo u jr ja hjr hja
  obtain ⟨⟨φ⟩, hφ⟩ := LongExact.proved A R h
  obtain ⟨jb, hjb⟩ := BoundaryId.proved A R h O hb Obd e he eb heb hlo u
  obtain ⟨hl, hr⟩ := Squares.proved A R h O hb Obd e he eb heb hlo u jr ja hjr hja φ jb hjb
  have hst := orientationShortComplex_stalkExact A R O hb Obd e he eb heb
  obtain ⟨hsq, hconn⟩ := Connect.proved A R h O hb Obd e he eb heb hlo φ jr ja jb hjr.1 hja.1
    hjb.1 hst hl hr
  exact ⟨φ, jb, hjb, hsq, hφ φ, hst, hl, hr, hconn⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair
end
