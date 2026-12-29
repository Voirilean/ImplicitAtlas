import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients

open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000

section NormalSplitting
variable {n p r : ℕ}

theorem kernel_split (A : VFC.Rn n →L[ℝ] VFC.Rn r) (hs : Function.Surjective A)
    (hd : p + r = n) :
    ∃ P : VFC.Rn n →L[ℝ] VFC.Rn p, Function.Bijective (A.prod P) := by
  let L := A.toLinearMap
  have hk := L.finrank_range_add_finrank_ker
  rw [show LinearMap.range L = ⊤ from LinearMap.range_eq_top.mpr hs,finrank_top] at hk
  have hdim : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (VFC.Rn p) := by
    simp [VFC.Rn] at hk ⊢
    omega
  let e : (LinearMap.ker L) ≃ₗ[ℝ] VFC.Rn p := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨P,hP⟩ := LinearMap.exists_extend e.toLinearMap
  have he : Function.Injective (L.prod P) := by
    intro x y h
    have hL : L (x-y) = 0 := (map_sub L x y).trans (sub_eq_zero.mpr (congrArg Prod.fst h))
    have hp : P (x-y) = 0 := (map_sub P x y).trans (sub_eq_zero.mpr (congrArg Prod.snd h))
    let z : LinearMap.ker L := ⟨x-y,hL⟩
    have hz : e z = 0 := (LinearMap.congr_fun hP z).symm.trans hp
    exact sub_eq_zero.mp (congrArg Subtype.val (e.map_eq_zero_iff.mp hz))
  have he' : Module.finrank ℝ (VFC.Rn n) =
      Module.finrank ℝ (VFC.Rn r × VFC.Rn p) := by
    rw [Module.finrank_prod]
    simp [VFC.Rn]
    omega
  exact ⟨P.toContinuousLinearMap,he,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he').mp he⟩

theorem local_split (F : VFC.Rn n → VFC.Rn r) (x : VFC.Rn n)
    (hF : ContDiffAt ℝ ∞ F x) (hx : F x = 0)
    (hs : Function.Surjective (fderiv ℝ F x)) (hd : p+r=n) :
    ∃ (Q : PartialHomeomorph (VFC.Rn n) (VFC.Rn r × VFC.Rn p))
      (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p)),
      x ∈ Q.source ∧ Q x = 0 ∧ (∀ z, (Q z).1 = F z) ∧
        HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) x := by
  let A := fderiv ℝ F x
  obtain ⟨P,hP⟩ := kernel_split A hs hd
  let L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p) :=
    (LinearEquiv.ofBijective (A.prod P).toLinearMap hP).toContinuousLinearEquiv
  let G := fun z => (F z,P z - P x)
  have h : HasStrictFDerivAt G (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) x :=
    (hF.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).prod
      (P.hasStrictFDerivAt.sub_const (P x))
  refine ⟨h.toPartialHomeomorph G,L,h.mem_toPartialHomeomorph_source,?_,fun _ => rfl,h⟩
  exact Prod.ext hx (sub_self _)

end NormalSplitting

section SectionCoordinates
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) (x : ↥(VFC.zeros s)) {p : ℕ}

def sectionInChart (v : VFC.Rn n) : VFC.Rn r :=
  let y := (chartAt (VFC.Rn n) x.val).symm v
  (trivializationAt (VFC.Rn r) E x.val (TotalSpace.mk' (VFC.Rn r) y (s y))).2

omit [T2Space B] in
theorem regular_coordinates (hs : VFC.regular s) (hd : p+r=n) :
    let c := chartAt (VFC.Rn n) x.val
    let e := trivializationAt (VFC.Rn r) E x.val
    ∃ (Q : PartialHomeomorph (VFC.Rn n) (VFC.Rn r × VFC.Rn p))
      (L : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn p))
      (P : PartialHomeomorph B (VFC.Rn r × VFC.Rn p)),
      x.val ∈ P.source ∧ P x.val = 0 ∧
      (∀ y ∈ P.source, y ∈ c.source ∧ y ∈ e.baseSet ∧ P y = Q (c y) ∧
        (P y).1 = (e ((asBundleSection s).toMap r y)).2 ∧
        ((P y).1 = 0 ↔ y ∈ VFC.zeros s)) ∧
      HasStrictFDerivAt Q (L : VFC.Rn n →L[ℝ] (VFC.Rn r × VFC.Rn p)) (c x.val) := by
  intro c e
  have hxc : x.val ∈ c.source := mem_chart_source _ _
  have hxe : x.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hx : sectionInChart s x (c x.val) = 0 := by
    change (e (TotalSpace.mk' (VFC.Rn r) (c.symm (c x.val)) (s (c.symm (c x.val))))).2 = 0
    rw [c.left_inv hxc]
    change e.continuousLinearEquivAt ℝ x.val hxe (s x.val) = 0
    rw [show s x.val = 0 from x.2,map_zero]
  have hs' : ContMDiff 𝓘(ℝ,VFC.Rn n) (𝓘(ℝ,VFC.Rn n).prod 𝓘(ℝ,VFC.Rn r)) ∞
      (fun y : B => TotalSpace.mk' (VFC.Rn r) y (s y)) := s.contMDiff_toFun
  have hF : ContDiffAt ℝ ∞ (sectionInChart s x) (c x.val) := by
    have hc : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ c.symm (c x.val) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))
    exact PhaseOne.contDiffAt_fibre_comp x.val
      (fun z => TotalSpace.mk' (VFC.Rn r) (c.symm z) (s (c.symm z)))
      ((hs' _).comp _ hc) (show c.symm (c x.val) ∈ e.baseSet by rw [c.left_inv hxc];exact hxe)
  obtain ⟨Q,L,hQ,hQ0,hQf,hQd⟩ :=
    local_split (sectionInChart s x) (c x.val) hF hx (hs x.val x.2) hd
  let P := (c.restrOpen e.baseSet e.open_baseSet).trans Q
  refine ⟨Q,L,P,⟨⟨hxc,hxe⟩,hQ⟩,hQ0,?_,hQd⟩
  intro y hy
  have hc : y ∈ c.source := hy.1.1
  have he : y ∈ e.baseSet := hy.1.2
  have hf : (P y).1 = (e ((asBundleSection s).toMap r y)).2 := by
    refine (hQf (c y)).trans ?_
    change (e (TotalSpace.mk' (VFC.Rn r) (c.symm (c y)) (s (c.symm (c y))))).2 = _
    rw [c.left_inv hc]
    rfl
  refine ⟨hc,he,rfl,hf,?_⟩
  rw [hf]
  exact (e.continuousLinearEquivAt ℝ y he).map_eq_zero_iff

end SectionCoordinates
#print axioms kernel_split
#print axioms local_split
#print axioms regular_coordinates
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

