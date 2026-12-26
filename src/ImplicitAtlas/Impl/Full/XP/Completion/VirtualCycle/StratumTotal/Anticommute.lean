import Mathlib
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.CellLike
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Orientation

/-!
# The coboundary maps anticommute

A consequence of diagram (6.1.1), the corner compatibility of the geometric boundary maps and
Lemma 6.1.5 of Pardon, *Implicit atlases and integral virtual fundamental classes*: across every
interval of codimension two there are exactly two intermediate strata.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open Set Topology
open scoped Classical TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

section CellLike

variable {M S : Type} [TopologicalSpace M] [PartialOrder S] (τ : Stratification M S) (n : ℤ)

/-- Near a point of level at most `s`, exactly two strata lie strictly between `s` and `u` when
`dim u = dim s + 2`, and both have dimension `dim s + 1`. -/
theorem exists_two_between (hτ : IsCellLike τ n) {s u : S} (hsu : s < u)
    (hdim : τ.dim u = τ.dim s + 2) (p0 : M) (hp0 : τ.level p0 ≤ s) :
    ∃ t₁ t₂ : S, t₁ ≠ t₂ ∧ (∀ t, s < t ∧ t < u ↔ t = t₁ ∨ t = t₂) ∧
      τ.dim t₁ = τ.dim s + 1 ∧ τ.dim t₂ = τ.dim s + 1 := by
  obtain ⟨p, hp⟩ : ∃ p : M, τ.level p = s := by
    rcases hp0.lt_or_eq with h | h
    · obtain ⟨z, -, hz⟩ := near_level τ n hτ h (rfl : τ.level p0 = τ.level p0) isOpen_univ trivial
      exact ⟨z, hz⟩
    · exact ⟨p0, h⟩
  have hsne : (openStratum τ s).Nonempty := ⟨p, hp⟩
  have hdimt : ∀ t, s < t → t < u → τ.dim t = τ.dim s + 1 := by
    intro t hst htu
    obtain ⟨z, -, hz⟩ := near_level τ n hτ hst hp isOpen_univ trivial
    have h1 := dim_lt τ n hτ hst hsne
    have h2 := dim_lt τ n hτ htu ⟨z, hz⟩
    omega
  let σ₁ := τ.restrictClosed u
  have h₁ : IsCellLike σ₁ (τ.dim u) := cellLike_restrictClosed τ n u hτ
  let σ₂ := σ₁.restrictBoundary
  have h₂ : IsCellLike σ₂ (τ.dim u - 1) := cellLike_restrictBoundary σ₁ (τ.dim u) h₁
  let s' : σ₁.boundary := ⟨⟨s, hsu.le⟩, show s < u from hsu⟩
  have hpu : τ.level p ≤ u := by rw [hp]; exact hsu.le
  let p1 : closedStratum τ u := ⟨p, hpu⟩
  have hp1 : p1 ∈ boundarySet σ₁ := show τ.level p < u by rw [hp]; exact hsu
  let p2 : boundarySet σ₁ := ⟨p1, hp1⟩
  have hne₂ : (openStratum σ₂ s').Nonempty :=
    ⟨p2, show σ₂.level p2 = s' from Subtype.ext (Subtype.ext hp)⟩
  have hd₂ : σ₂.dim s' = (τ.dim u - 1) - 1 := by
    show τ.dim s = _
    omega
  have hsB : s' ∉ σ₂.boundary := fun h => h
  obtain ⟨t₁, t₂, h12, hset, -⟩ := two_sided σ₂ (τ.dim u - 1) h₂ hd₂ hsB hne₂
  have hm : ∀ t : σ₁.boundary, s' < t → s < t.val.val ∧ t.val.val < u := fun t ht => ⟨ht, t.property⟩
  have h₁m : s' < t₁ := by
    have : t₁ ∈ {t | s' < t} := by rw [hset]; exact Or.inl rfl
    exact this
  have h₂m : s' < t₂ := by
    have : t₂ ∈ {t | s' < t} := by rw [hset]; exact Or.inr rfl
    exact this
  refine ⟨t₁.val.val, t₂.val.val, fun h => h12 (Subtype.ext (Subtype.ext h)), fun t => ?_,
    hdimt _ (hm _ h₁m).1 (hm _ h₁m).2, hdimt _ (hm _ h₂m).1 (hm _ h₂m).2⟩
  constructor
  · rintro ⟨hst, htu⟩
    let t' : σ₁.boundary := ⟨⟨t, htu.le⟩, show t < u from htu⟩
    have : t' ∈ {t | s' < t} := show s < t from hst
    rw [hset] at this
    rcases this with h | h
    · exact Or.inl (congrArg (fun x : σ₁.boundary => x.val.val) h)
    · exact Or.inr (congrArg (fun x : σ₁.boundary => x.val.val) h)
  · rintro (rfl | rfl)
    · exact hm _ h₁m
    · exact hm _ h₂m

end CellLike

/-- A simple tensor with a generator of a line vanishes only if the other factor vanishes. -/
theorem tmul_gen_zero {M L : Type} [AddCommGroup M] [AddCommGroup L] {m₁ : Module ℤ M}
    {m₂ : Module ℤ L} (f : M →+ ℤ) (g : M) (hg : f g = 1) (w : L) (h : g ⊗ₜ[ℤ] w = 0) :
    w = 0 := by
  obtain rfl : m₁ = AddCommGroup.toIntModule M :=
    Module.ext' _ _ fun r x => (int_smul_eq_zsmul m₁ r x).trans rfl
  obtain rfl : m₂ = AddCommGroup.toIntModule L :=
    Module.ext' _ _ fun r x => (int_smul_eq_zsmul m₂ r x).trans rfl
  have := congrArg (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (m : M) (l : L) => f m • l)
    (fun a b c => by simp only [map_add, add_smul])
    (fun c a b => by simp only [map_zsmul, smul_assoc])
    (fun a b c => smul_add _ _ _)
    (fun c a b => smul_comm _ _ _))) h
  simpa [hg] using this

/-- A stalk of an integral orientation system has a coordinate. -/
theorem exists_coordinate {Y : Type} [TopologicalSpace Y] (O : GA.OrientationSystem Y ℤ) (y : Y) :
    ∃ (g : O.fiber y) (f : O.fiber y →+ ℤ), f g = 1 := by
  obtain ⟨V, hV, σ, h⟩ := exists_frame_int O y
  let g : O.fiber y := HA.openGerm O.openModule V y hV σ
  have hb : Function.Bijective (zmultiplesHom (O.fiber y) g) := h y hV
  let b := AddEquiv.ofBijective (zmultiplesHom (O.fiber y) g) hb
  refine ⟨g, b.symm.toAddMonoidHom, ?_⟩
  have h1 : b 1 = g := one_zsmul g
  show b.symm g = 1
  rw [← h1, b.symm_apply_apply]

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-- The two intermediate strata at a regular chart point. -/
theorem two_between_chart {s u : S} (hsu : s < u)
    (hdim : SA.baseStrata.dim u = SA.baseStrata.dim s + 2) (J : Finset ι)
    (x : SA.atlas.charts.space J) (hx : x ∈ SA.atlas.charts.reg J) (hxs : SA.chartLevel J x ≤ s) :
    ∃ t₁ t₂ : S, t₁ ≠ t₂ ∧ (∀ t, s < t ∧ t < u ↔ t = t₁ ∨ t = t₂) ∧
      SA.baseStrata.dim t₁ = SA.baseStrata.dim s + 1 ∧
      SA.baseStrata.dim t₂ = SA.baseStrata.dim s + 1 := by
  have hf : GA.Foot SA.atlas.transitions J J x x := (SA.atlas.compatible.1 J x x).2 rfl
  rcases SA.stratified_lifts J J (Finset.Subset.refl J) x x hf hx with
    ⟨m, -, e, hxe, -, τ, -, hτd, hτ, hu⟩ | ⟨m, -, e, hxe, -, -, τ, -, hτd, hτ, hu⟩
  all_goals
    obtain ⟨t₁, t₂, h12, hset, h1, h2⟩ := exists_two_between τ _ hτ hsu
      (by rw [hτd, hτd, hdim]; ring) (e x).1 (by rw [← hu x hxe]; exact hxs)
    rw [hτd, hτd] at h1 h2
    exact ⟨t₁, t₂, h12, hset, by omega, by omega⟩

/-- Pardon §6.2: the coboundary maps anticommute across every interval of codimension two. -/
theorem coboundaryAnticommute : CoboundaryAnticommute (SA := SA) := by
  intro s u hdim ⟨J, x, hx, hxs⟩ v
  by_cases hsu : s ≤ u
  swap
  · exact Finset.sum_eq_zero fun t _ => dif_neg fun h => hsu (h.1.1.trans h.2.1)
  have hsu' : s < u := lt_of_le_of_ne hsu (fun h => by subst h; omega)
  obtain ⟨t₁, t₂, h12, hset, hd₁, hd₂⟩ := two_between_chart SA hsu' hdim J x hx hxs
  have m₁ := (hset t₁).2 (Or.inl rfl)
  have m₂ := (hset t₂).2 (Or.inr rfl)
  have c₁ : (s ≤ t₁ ∧ SA.baseStrata.dim t₁ = SA.baseStrata.dim s + 1) ∧
      (t₁ ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t₁ + 1) :=
    ⟨⟨m₁.1.le, hd₁⟩, m₁.2.le, by omega⟩
  have c₂ : (s ≤ t₂ ∧ SA.baseStrata.dim t₂ = SA.baseStrata.dim s + 1) ∧
      (t₂ ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim t₂ + 1) :=
    ⟨⟨m₂.1.le, hd₂⟩, m₂.2.le, by omega⟩
  rw [Finset.sum_eq_add t₁ t₂ h12 ?_ (fun h => absurd (Finset.mem_univ _) h)
    (fun h => absurd (Finset.mem_univ _) h), dif_pos c₁, dif_pos c₂]
  swap
  · rintro t - ⟨ht1, ht2⟩
    refine dif_neg fun h => ?_
    have hlt : s < t := lt_of_le_of_ne h.1.1 (fun e => by
      have := h.1.2
      rw [← e] at this
      omega)
    have htu : t < u := lt_of_le_of_ne h.2.1 (fun e => by
      have := h.2.2
      rw [e] at this
      omega)
    rcases (hset t).1 ⟨hlt, htu⟩ with h' | h'
    exacts [ht1 h', ht2 h']
  let N := SA.normalCompat
  let y : ↥(regClosedStratum SA.atlas SA.chartLevel J s) := ⟨⟨x, hx⟩, hxs⟩
  let yu : ↥(regClosedStratum SA.atlas SA.chartLevel J u) := ⟨⟨x, hx⟩, hxs.trans hsu⟩
  obtain ⟨g, f, hfg⟩ := exists_coordinate (N.stratumOrient J u) yu
  let y₁ : ↥(regClosedStratum SA.atlas SA.chartLevel J t₁) := ⟨y.val, le_trans y.property c₁.1.1⟩
  let y₂ : ↥(regClosedStratum SA.atlas SA.chartLevel J t₂) := ⟨y.val, le_trans y.property c₂.1.1⟩
  let ω := N.boundaryIso J c₁.1.1 c₁.1.2 y (N.boundaryIso J c₁.2.1 c₁.2.2 y₁ g)
  have hω : ω = N.boundaryIso J c₂.1.1 c₂.1.2 y (N.boundaryIso J c₂.2.1 c₂.2.2 y₂ (-g)) := by
    have := N.boundaryIso_anticomm J c₁.1.1 c₁.2.1 c₂.1.1 c₂.2.1 c₁.1.2 c₁.2.2 c₂.1.2 c₂.2.2
      h12 y g
    rw [map_neg, map_neg]
    exact this
  have A1 := (N.diagram_611 J c₁.2.1 c₁.2.2 y₁ ((N.boundaryIso J c₁.1.1 c₁.1.2 y).symm ω)
    (SA.orientData.coboundary c₁.1.1 c₁.1.2 v)).trans
    (N.diagram_611 J c₁.1.1 c₁.1.2 y ω v)
  have e1 : (N.boundaryIso J c₁.2.1 c₁.2.2 y₁).symm
      ((N.boundaryIso J c₁.1.1 c₁.1.2 y).symm ω) = g := by
    rw [show (N.boundaryIso J c₁.1.1 c₁.1.2 y).symm ω = N.boundaryIso J c₁.2.1 c₁.2.2 y₁ g from
      (N.boundaryIso J c₁.1.1 c₁.1.2 y).symm_apply_apply _]
    exact (N.boundaryIso J c₁.2.1 c₁.2.2 y₁).symm_apply_apply g
  have A2 := (N.diagram_611 J c₂.2.1 c₂.2.2 y₂ ((N.boundaryIso J c₂.1.1 c₂.1.2 y).symm ω)
    (SA.orientData.coboundary c₂.1.1 c₂.1.2 v)).trans
    (N.diagram_611 J c₂.1.1 c₂.1.2 y ω v)
  have e2 : (N.boundaryIso J c₂.2.1 c₂.2.2 y₂).symm
      ((N.boundaryIso J c₂.1.1 c₂.1.2 y).symm ω) = -g := by
    rw [show (N.boundaryIso J c₂.1.1 c₂.1.2 y).symm ω =
        N.boundaryIso J c₂.2.1 c₂.2.2 y₂ (-g) by
      rw [hω]; exact (N.boundaryIso J c₂.1.1 c₂.1.2 y).symm_apply_apply _]
    exact (N.boundaryIso J c₂.2.1 c₂.2.2 y₂).symm_apply_apply (-g)
  rw [e1] at A1
  rw [e2] at A2
  have B := (N.normalIso J u _).injective (A1.trans A2.symm)
  have C : ∀ (a b : (SA.orientData.line u).carrier),
      g ⊗ₜ[ℤ] a = (-g) ⊗ₜ[ℤ] b → g ⊗ₜ[ℤ] (a + b) = 0 := by
    intro a b hab
    rw [TensorProduct.tmul_add, hab, TensorProduct.neg_tmul, neg_add_cancel]
  exact tmul_gen_zero f g hfg _ (C _ _ B)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end
