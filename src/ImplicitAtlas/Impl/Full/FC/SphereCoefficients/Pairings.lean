import ImplicitAtlas.Impl.Full.FC.SphereCoefficients.Components

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.FC
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem firstHom_spec (X : WT.ClosedTarget) (h : ∃ c, IsFirstPair X c) :
    IsFirstPair X (firstHom X) := by
  unfold firstHom
  rw [dif_pos h]
  exact h.choose_spec

theorem areaHom_spec (X : WT.ClosedTarget) (h : ∃ a, IsAreaPair X a) :
    IsAreaPair X (areaHom X) := by
  unfold areaHom
  rw [dif_pos h]
  exact h.choose_spec

/-- Existence and uniqueness of the Chern homomorphism follow
from the actual GW first Chern calculation and a tame structure. -/
theorem firstPair_existsUnique (X : WT.ClosedTarget) (ht : Nonempty (WT.Tame X))
    (h : GW.FirstChernStatement X.toClosed) : ∃! c, IsFirstPair X c := by
  obtain ⟨J⟩ := ht
  obtain ⟨φ,hφ,_⟩ := h.1 J.toTameJ
  let c : periods X →+ ℤ :=
    { toFun := fun b => φ (periodToAN X b.val)
      map_zero' := by simp
      map_add' := by intro a b; simp }
  refine ⟨c,⟨J,φ,hφ,fun _ => rfl⟩,?_⟩
  intro d hd
  obtain ⟨J',φ',hφ',he⟩ := hd
  have hEq := h.2 J'.toTameJ J.toTameJ φ' φ hφ' hφ
  ext b
  rw [he,hEq]
  rfl

/-- The old WT degree readout uses the very same Chern evaluation
on the actual integral singular class of any spherical coefficient. -/
def sphereGWInput (X : WT.ClosedTarget) (b : periods X) : WT.Input where
  g := 0
  n := 3
  stable := by decide
  X := X
  beta := b.val

theorem firstPair_eq_WT (X : WT.ClosedTarget) (b : periods X)
    (h : GW.FirstChernStatement X.toClosed) (hc : IsFirstPair X (firstHom X)) :
    firstPair X b = WT.cOnePair (sphereGWInput X b) := by
  obtain ⟨J,φ,hφ,hval⟩ := hc
  let P := sphereGWInput X b
  have hex : ∃ m : ℤ, ∃ J' : WT.Tame P.X, GW.FirstChernNumber J'.toTameJ P.homologyClass m :=
    ⟨φ (periodToAN X b.val),J,φ,hφ,rfl⟩
  change firstHom X b = WT.cOnePair P
  unfold WT.cOnePair
  rw [dif_pos hex]
  obtain ⟨J',φ',hφ',hm⟩ := hex.choose_spec
  have he := h.2 J.toTameJ J'.toTameJ φ φ' hφ hφ'
  rw [hval,he]
  exact hm

/-- Any two area homomorphisms tested on all actual smooth
component representatives coincide on the global generated group. -/
theorem areaPair_unique (X : WT.ClosedTarget) (hr : AreaRepresentatives X) (D : HF.DiskChain)
    {a b : periods X →+ ℝ} (ha : IsAreaPair X a) (hb : IsAreaPair X b) : a = b := by
  let L : AddSubgroup (HZ X.space 2) := ((a-b).ker).map (periods X).subtype
  have hle : periods X ≤ L := by
    rw [periods_eq_iSup]
    apply iSup_le
    intro x z hz
    let w : periods X := componentToGlobal X x ⟨z,hz⟩
    obtain ⟨l,u,v,f,g,hf,hg,hgeom⟩ := hr D x ⟨z,hz⟩
    have hEq : a w = b w :=
      (ha D x l u v f g hf hg w hgeom).trans (hb D x l u v f g hf hg w hgeom).symm
    refine ⟨w,?_,rfl⟩
    change (a-b) w = 0
    simp [hEq]
  ext z
  obtain ⟨w,hw,he⟩ := hle z.property
  have he' : w = z := Subtype.ext he
  subst w
  change (a-b) z = 0 at hw
  exact sub_eq_zero.mp hw

theorem sphereCoefficients_of_geometry (X : WT.ClosedTarget)
    (hc : SphereComparisonStatement X) (ht : Nonempty (WT.Tame X))
    (hC : GW.FirstChernStatement X.toClosed) (hP : HF.PeriodStatement X.toClosed)
    (hR : AreaRepresentatives X) (ha : ∃ a, IsAreaPair X a) : SphereCoefficientStatement X := by
  have hc' := firstPair_existsUnique X ht hC
  obtain ⟨D⟩ := hc.1.1
  obtain ⟨a,hA⟩ := ha
  have ha' : ∃! b, IsAreaPair X b := ⟨a,hA,fun b hB => areaPair_unique X hR D hB hA⟩
  exact ⟨hc,ht,hC,hP,hR,hc',ha',firstHom_spec X hc'.exists,areaHom_spec X ha'.exists⟩

/-- Actual injection from the based component group to the
coefficient group of the entire manifold. -/
def globalSphereLift (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) : HF.sphereGroup D x →+ periods X :=
  (componentToGlobal X x).comp (componentPeriodEquiv X h D x).symm.toAddMonoidHom

theorem globalSphereLift_readout (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) (a : HF.sphereGroup D x) :
    periodToAN X (globalSphereLift X h D x a).val = a.val := by
  exact congrArg Subtype.val ((componentPeriodEquiv X h D x).apply_symm_apply a)

theorem globalSphereLift_injective (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) : Function.Injective (globalSphereLift X h D x) :=
  (componentToGlobal_injective X x).comp (componentPeriodEquiv X h D x).symm.injective

def componentFirst (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) : HF.sphereGroup D x →+ ℤ :=
  (firstHom X).comp (globalSphereLift X h D x)

def componentArea (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) : HF.sphereGroup D x →+ ℝ :=
  (areaHom X).comp (globalSphereLift X h D x)

theorem componentFirst_actual (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) (hc : IsFirstPair X (firstHom X)) :
    HF.ChernPeriod D X.toClosed (componentFirst X h D x) := by
  obtain ⟨J,φ,hφ,hval⟩ := hc
  refine ⟨J.toTameJ,φ,hφ,?_⟩
  intro b
  change firstHom X (globalSphereLift X h D x b) = φ b.val
  rw [hval,globalSphereLift_readout]

theorem componentArea_actual (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) (ha : IsAreaPair X (areaHom X)) :
    HF.AreaPeriod D X.toClosed (componentArea X h D x) := by
  intro l u v f g hf hg b hb
  exact ha D x l u v f g hf hg (globalSphereLift X h D x b)
    ((globalSphereLift_readout X h D x b).trans hb.symm)

end ImplicitAtlas.Full.FC
end
