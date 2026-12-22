import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Specs.Full.GW.TameGeometry

/-! Pardon 9.2.1–2. Normal tests on the normalization and presentations of
open substacks of the moduli of curves with auxiliary unordered markings. -/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

variable {g n r : ℕ}

def markedRange (g n r : ℕ) : Prop := 2 * g + n + r > 2

theorem markedRange_iff : markedRange g n r ↔ stableRange g (n+r) := by
  simp only [markedRange, stableRange, Nat.add_assoc]

def incidence {C X : Type} (u : C → X) (D bd : Set X) (special : Set C)
    {T Q : C → Type} (normal : ∀ z : C, u z ∈ D → T z → Q z) (r : ℕ) : Prop :=
  u ⁻¹' bd = ∅ ∧ (∀ z, ∀ h : u z ∈ D, z ∉ special ∧ Function.Surjective (normal z h)) ∧
    Nonempty (↥(u ⁻¹' D) ≃ Fin r)

section Incidence
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]

/-- Unlike the local model (B.1.2), the divisor in 9.2.1(i) is compact. -/
structure IncidenceDivisor (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : Type) [TopologicalSpace X] [ChartedSpace V X] extends
    AN.CodimTwoSubmanifold 𝓘(ℝ, V) X where
  compact : IsCompact carrier

def specialPoints (A : MarkedCurve g n) : Set A.curve.C :=
  A.curve.nodes ∪ Set.range A.mark

def branchAt (A : MarkedCurve g n) (z : A.curve.C) : A.curve.N :=
  (A.curve.ν_surjective z).choose

@[simp] theorem branchAt_spec (A : MarkedCurve g n) (z : A.curve.C) :
    A.curve.ν (branchAt A z) = z := (A.curve.ν_surjective z).choose_spec

theorem branchAt_unique (A : MarkedCurve g n) (z : A.curve.C)
    (hz : z ∉ specialPoints A) (b : A.curve.N) (hb : A.curve.ν b = z) :
    branchAt A z = b := by
  by_contra h
  exact hz (Or.inl ⟨_,_,h,branchAt_spec A z,hb⟩)

variable (D : IncidenceDivisor V X) (A : MarkedCurve g n) (u : A.curve.C → X)

/-- The tangent plane at a nonsingular point is the tangent plane on its
unique branch. At a node the incidence test fails before this value is used. -/
abbrev branchTangent (z : A.curve.C) := TangentSpace 𝓘(ℝ, ℂ) (branchAt A z)

abbrev IncidenceDivisor.normalSpace (x : X) :=
  TangentSpace 𝓘(ℝ, V) x ⧸ D.tangent x

def curveDerivative (z : A.curve.C) :
    branchTangent A z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u z) :=
  let d := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (branchAt A z)).toLinearMap
  (congrArg (fun x => branchTangent A z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u x))
    (branchAt_spec A z)) ▸ d

def normalDerivative (z : A.curve.C) :
    branchTangent A z →ₗ[ℝ] D.normalSpace (u z) :=
  (D.tangent (u z)).mkQ.comp (curveDerivative A u z)

def TransverseToDivisor : Prop :=
  A.curve.IsSmooth 𝓘(ℝ, V) u ∧ u ⁻¹' D.bdry = ∅ ∧
  ∀ z, u z ∈ D.carrier → z ∉ specialPoints A ∧ Function.Surjective (normalDerivative D A u z)

def MeetsExactly (r : ℕ) : Prop :=
  A.curve.IsSmooth 𝓘(ℝ, V) u ∧
    incidence u D.carrier D.bdry (specialPoints A)
      (T := branchTangent A) (Q := fun z => D.normalSpace (u z))
      (fun z _ => normalDerivative D A u z) r

theorem meetsExactly_iff (r : ℕ) :
    MeetsExactly D A u r ↔ TransverseToDivisor D A u ∧
      Nonempty (↥(u ⁻¹' D.carrier) ≃ Fin r) := by
  unfold MeetsExactly incidence TransverseToDivisor
  tauto

theorem meetsExactly_zero :
    MeetsExactly D A u 0 ↔ A.curve.IsSmooth 𝓘(ℝ, V) u ∧ u ⁻¹' D.carrier = ∅ := by
  constructor
  · rintro ⟨hu,_,_,⟨e⟩⟩
    exact ⟨hu,Set.eq_empty_of_subset_empty fun {z} hz => Fin.elim0 (e ⟨z,hz⟩)⟩
  · rintro ⟨hu,h⟩
    have he (z) : u z ∉ D.carrier := fun hz => by
      have hy : z ∈ u ⁻¹' D.carrier := hz
      rw [h] at hy
      exact hy
    haveI : IsEmpty ↥(u ⁻¹' D.carrier) := ⟨fun z => he z.val z.property⟩
    exact ⟨hu,Set.eq_empty_of_subset_empty fun {z} hz => (he z (D.bdry_subset hz)).elim,
      fun z hz => (he z hz).elim,⟨Equiv.equivOfIsEmpty _ _⟩⟩

/-- Test the quotient derivative by the sum of the two tangent images. -/
theorem normalDerivative_surjective_iff (z : A.curve.C) :
    Function.Surjective (normalDerivative D A u z) ↔
      LinearMap.range (curveDerivative A u z) ⊔ D.tangent (u z) = ⊤ := by
  let S := D.tangent (u z)
  let L := curveDerivative (V := V) A u z
  constructor
  · intro h
    apply top_unique
    intro v _
    obtain ⟨t,ht⟩ := h (S.mkQ v)
    have hdiff : L t - v ∈ S := (Submodule.Quotient.eq S).mp ht
    exact Submodule.mem_sup.mpr ⟨L t,⟨t,rfl⟩, -(L t - v),S.neg_mem hdiff,by abel⟩
  · intro h y
    obtain ⟨v,rfl⟩ := S.mkQ_surjective y
    obtain ⟨w,⟨t,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ LinearMap.range L ⊔ S from h.symm ▸ Submodule.mem_top)
    refine ⟨t, (Submodule.Quotient.eq S).mpr ?_⟩
    change L t - (L t + b) ∈ S
    simpa using S.neg_mem hb
end Incidence

/-- Arrows of the moduli problem with unordered last r points. Only the
target labels are changed. The underlying map of curves is unchanged. -/
abbrev AuxiliaryIso (A B : StableMarked g (n+r)) (σ : Equiv.Perm (Fin r)) :=
  MarkedCurve.Iso A.val (reindex (n := n) B.val σ)

theorem auxiliaryClass_eq_iff (A B : StableMarked g (n+r)) :
    auxiliaryClass (n := n) (r := r) A = auxiliaryClass (n := n) (r := r) B ↔
      ∃ σ : Equiv.Perm (Fin r), Nonempty (AuxiliaryIso (n := n) A B σ) := by
  letI := auxAction g n r
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := Quotient.exact h
    refine ⟨σ, markedIso_iff_nonemptyIso.mp ?_⟩
    exact (DMcoarsePoint_eq _ A (reindexStable B σ)).mp hσ.symm
  · rintro ⟨σ,he⟩
    have h := (DMcoarsePoint_eq _ A (reindexStable B σ)).mpr
      (markedIso_iff_nonemptyIso.mpr he)
    exact Quotient.sound ⟨σ,h.symm⟩

/-- A smooth presentation of a family of stable curves with the final r
points unordered. The chosen indexing at each point is purely set-theoretic:
there need not be a global ordering of the auxiliary multisection. F carries
zero *global* sections; the actual n+r marks are recorded by obj and
local charts below. No effectiveness condition on the base action. -/
structure ThickeningFamily (g n r : ℕ) where
  Γ : Type
  [grp : Group Γ]
  [fin : Finite Γ]
  M : Type
  [topM : TopologicalSpace M]
  [chartsM : ChartedSpace (BaseModel g (n+r)) M]
  [countM : SecondCountableTopology M]
  C : Type
  [topC : TopologicalSpace C]
  [chartsC : ChartedSpace (TotalModel g (n+r)) C]
  [countC : SecondCountableTopology C]
  F : AN.NodalCurveFamily M C 0
  geom : AN.NodalGeometry F 𝓘(ℝ, BaseModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r))
  proper : ∀ K : Set M, IsCompact K → IsCompact (F.proj ⁻¹' K)
  obj : M → StableMarked g (n+r)
  realise : ∀ m, (obj m).val.curve.C ≃ₜ ↥(F.fibre m)
  norm : ∀ m, (obj m).val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (geom.norm m).surface.carrier
  descent : ∀ m z, realise m ((obj m).val.curve.ν z) = (geom.norm m).ν (norm m z)
  [baseAction : MulAction Γ M]
  [totalAction : MulAction Γ C]
  actM : ∀ γ : Γ, ContMDiff 𝓘(ℝ, BaseModel g (n+r)) 𝓘(ℝ, BaseModel g (n+r)) ∞ (fun m : M => γ • m)
  actC : ∀ γ : Γ, ContMDiff 𝓘(ℝ, TotalModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r)) ∞ (fun z : C => γ • z)
  equivariant : ∀ (γ : Γ) z, F.proj (γ • z) = γ • F.proj z
  actsByIso : ∀ (γ : Γ) m, ∃ (σ : Equiv.Perm (Fin r))
      (e : AuxiliaryIso (n := n) (obj m) (obj (γ • m)) σ),
    ∀ x, γ • (realise m x).val = (realise (γ • m) (e.hom x)).val
  full : ∀ m b (σ : Equiv.Perm (Fin r)) (e : AuxiliaryIso (n := n) (obj m) (obj b) σ),
    ∃! γ : Γ, γ • m = b ∧ ∀ x, γ • (realise m x).val = (realise b (e.hom x)).val

attribute [instance] ThickeningFamily.grp ThickeningFamily.fin ThickeningFamily.topM
  ThickeningFamily.chartsM ThickeningFamily.topC ThickeningFamily.chartsC
  ThickeningFamily.baseAction ThickeningFamily.totalAction

namespace ThickeningFamily
variable (P : ThickeningFamily g n r)

def base (m : P.M) : AuxiliaryQuotient g n r := auxiliaryClass (P.obj m)

theorem base_eq_iff (m b : P.M) :
    P.base m = P.base b ↔ ∃ γ : P.Γ, γ • m = b := by
  unfold base
  rw [auxiliaryClass_eq_iff]
  constructor
  · rintro ⟨σ,⟨e⟩⟩
    obtain ⟨γ,⟨h,_⟩,_⟩ := P.full m b σ e
    exact ⟨γ,h⟩
  · rintro ⟨γ,rfl⟩
    obtain ⟨σ,e,_⟩ := P.actsByIso γ m
    exact ⟨σ,⟨e⟩⟩

/-- The underlying quotient is computed, not an independent identification. -/
def orbitEquiv : Quotient (MulAction.orbitRel P.Γ P.M) ≃ Set.range P.base :=
  Equiv.ofBijective (Quotient.lift (fun m : P.M => (⟨P.base m,m,rfl⟩ : Set.range P.base))
    (fun a b h => Subtype.ext ((P.base_eq_iff b a).mpr h).symm)) (by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          intro h
          exact Quotient.sound ((P.base_eq_iff b a).mp (congrArg Subtype.val h).symm)
    · rintro ⟨y,m,rfl⟩
      exact ⟨Quotient.mk _ m,rfl⟩)

/-- Local isomorphisms over the full inverse image of the base overlap.
The map on total spaces identifies actual fibres, including the prescribed
central arrow. It preserves the original labels and the unordered set
of additional labels. Compare DM.CurvePatch.compatible. -/
def localPullback (Q : CurvePatch g (n+r)) : Prop :=
  ∀ m b (σ : Equiv.Perm (Fin r)) (e : AuxiliaryIso (n := n) (P.obj m) (Q.obj b) σ),
    ∃ (f : PartialHomeomorph P.M Q.B) (u : PartialHomeomorph P.C Q.T),
    m ∈ f.source ∧ f m = b ∧
    u.source = P.F.proj ⁻¹' f.source ∧ u.target = Q.F.proj ⁻¹' f.target ∧
    ContMDiffOn 𝓘(ℝ, BaseModel g (n+r)) 𝓘(ℝ, BaseModel g (n+r)) ∞ f f.source ∧
    ContMDiffOn 𝓘(ℝ, BaseModel g (n+r)) 𝓘(ℝ, BaseModel g (n+r)) ∞ f.symm f.target ∧
    ContMDiffOn 𝓘(ℝ, TotalModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r)) ∞ u u.source ∧
    ContMDiffOn 𝓘(ℝ, TotalModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r)) ∞ u.symm u.target ∧
    (∀ x, u (P.realise m x).val = (Q.realise b (e.hom x)).val) ∧
    (∀ a ∈ f.source, ∃ (τ : Equiv.Perm (Fin r)) (i : AuxiliaryIso (n := n) (P.obj a) (Q.obj (f a)) τ),
      ∀ x, u (P.realise a x).val = (Q.realise (f a) (i.hom x)).val)

/-- Openness on the quotient tested on DM's ordered charts. Together with
full faithfulness and local family isomorphisms this is the open orbifold
condition of Def. 9.2.1(iv), footnotes 31–32. -/
def openPresentation (atlas : StableClasses g (n+r) → CurvePatch g (n+r)) : Prop :=
  ∀ y, P.localPullback (atlas y) ∧
    ∀ U : Set P.M, IsOpen U →
      IsOpen {b : (atlas y).B | auxiliaryClass (n := n) (r := r) ((atlas y).obj b) ∈ P.base '' U}

def markedLocus : Set P.C :=
  {z | ∃ m i, z = (P.realise m ((P.obj m).val.mark i)).val}

abbrev regular := P.F.smoothLocus 𝓘(ℝ, BaseModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r))

abbrev vertical := P.F.vertical 𝓘(ℝ, BaseModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r))

end ThickeningFamily
end ImplicitAtlas.Full.GW
end
