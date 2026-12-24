import ImplicitAtlas.Specs.Full.DM.GeometricCurveAtlas

/-!
# Analytic input for the versal family of a stable curve (split of PRC02A1)

* `diffSpace M k D`: meromorphic `k`-differentials `q` on a Riemann surface with `ord_p q ≥ -D p`.
  The value `q y` is the coefficient of `(dz)^k` in the preferred chart at `y`.
* `CurveFamilyData`: a holomorphic nodal family of stable curves, namely `DM.CurvePatch` without the
  group action (the group and `full` are produced from universality).
* `KSInjective`: injectivity of the Kodaira–Spencer map at a point, in the form "a tangent vector
  of the base admitting a holomorphic lift along the fibre (tangent to the marks) vanishes".
* `LocalClassification`: a local holomorphic classifying map of a family near a given fibre.
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.DM
open GW

section Differentials

variable (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Derivative, at the coordinate `z` of the chart at `p`, of the change to the preferred chart at
the point with that coordinate. -/
def chartFactor (p : M) (z : ℂ) : ℂ :=
  deriv (fun w => chartAt ℂ ((chartAt ℂ p).symm z) ((chartAt ℂ p).symm w)) z

/-- `ord_p q ≥ -D p`, read in the chart at `p` (the value at `p` is fixed by the same formula). -/
def HasOrderBound (k : ℕ) (D : M → ℤ) (q : M → ℂ) (p : M) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ p p),
      q ((chartAt ℂ p).symm z) * chartFactor M p z ^ k = (z - chartAt ℂ p p) ^ (-D p) * h z

/-- Meromorphic `k`-differentials `q` with `div q ≥ -D`. -/
def diffSpace (k : ℕ) (D : M → ℤ) : Submodule ℂ (M → ℂ) where
  carrier := {q | ∀ p, HasOrderBound M k D q p}
  zero_mem' p := ⟨fun _ => 0, analyticAt_const, by simp⟩
  add_mem' {q r} hq hr p := by
    obtain ⟨h, hh, e⟩ := hq p
    obtain ⟨h', hh', e'⟩ := hr p
    refine ⟨fun z => h z + h' z, hh.add hh', ?_⟩
    filter_upwards [e, e'] with z a b
    rw [Pi.add_apply, add_mul, a, b, mul_add]
  smul_mem' c q hq p := by
    obtain ⟨h, hh, e⟩ := hq p
    refine ⟨fun z => c * h z, analyticAt_const.mul hh, ?_⟩
    filter_upwards [e] with z a
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, a]
    ring

end Differentials

/-- A holomorphic nodal family of stable curves of type `(g, n)`: the data of `CurvePatch` except
the finite group action, with holomorphic normalization maps. -/
structure CurveFamilyData (g n : ℕ) where
  B : Type
  [topB : TopologicalSpace B]
  [chartsB : ChartedSpace (BaseModel g n) B]
  [analyticB : IsManifold 𝓘(ℂ, BaseModel g n) ω B]
  T : Type
  [topT : TopologicalSpace T]
  [chartsT : ChartedSpace (TotalModel g n) T]
  [analyticT : IsManifold 𝓘(ℂ, TotalModel g n) ω T]
  F : AN.NodalCurveFamily B T n
  geom : AN.NodalGeometry F 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
  hol : ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω F.proj
  proper : ∀ K : Set B, IsCompact K → IsCompact (F.proj ⁻¹' K)
  sections : ∀ i, ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (F.mark i)
  obj : B → StableMarked g n
  realise : ∀ b, (obj b).val.curve.C ≃ₜ ↥(F.fibre b)
  mark : ∀ b i, (realise b ((obj b).val.mark i)).val = F.mark i b
  norm : ∀ b, (obj b).val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (geom.norm b).surface.carrier
  descent : ∀ b z, realise b ((obj b).val.curve.ν z) = (geom.norm b).ν (norm b z)
  holNorm : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun z => ((geom.norm b).ν z).val)

attribute [instance] CurveFamilyData.topB CurveFamilyData.chartsB CurveFamilyData.analyticB
  CurveFamilyData.topT CurveFamilyData.chartsT CurveFamilyData.analyticT

variable {g n : ℕ}

/-- Forget the group action of a holomorphic curve chart. -/
def CurvePatch.toData (P : CurvePatch g n) (h : ImplicitAtlas.Full.WT.HolomorphicPatch P) :
    CurveFamilyData g n :=
  { B := P.B, T := P.T, F := P.F, geom := P.geom, hol := P.hol, proper := P.proper,
    sections := P.sections, obj := P.obj, realise := P.realise, mark := P.mark, norm := P.norm,
    descent := P.descent, holNorm := h }

/-- Injectivity of the Kodaira–Spencer map at `b`. -/
def KSInjective (P : CurveFamilyData g n) (b : P.B) : Prop :=
  ∀ (v : BaseModel g n) (ξ : (P.geom.norm b).surface.carrier → TotalModel g n),
    ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
      (fun z => (⟨((P.geom.norm b).ν z).val, ξ z⟩ :
        TangentBundle 𝓘(ℂ, TotalModel g n) P.T)) →
    (∀ z z', (P.geom.norm b).ν z = (P.geom.norm b).ν z' → ξ z = ξ z') →
    (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) P.F.proj
      ((P.geom.norm b).ν z).val (ξ z)) = v) →
    (∀ i z, ((P.geom.norm b).ν z).val = P.F.mark i b →
      ξ z = (show TotalModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (P.F.mark i) b v)) →
    v = 0

/-- A holomorphic classifying map of `Q` into `P` near `c`, with its lift to the total spaces,
restricting on the central fibre to the inverse of `e`. -/
structure LocalClassification (P Q : CurveFamilyData g n) (b : P.B) (c : Q.B)
    (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val) where
  U : Set Q.B
  isOpen : IsOpen U
  mem : c ∈ U
  f : Q.B → P.B
  u : Q.T → P.T
  base_eq : f c = b
  holBase : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f U
  holTotal : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω u (Q.F.proj ⁻¹' U)
  over : ∀ z ∈ Q.F.proj ⁻¹' U, P.F.proj (u z) = f (Q.F.proj z)
  fibre : ∀ a ∈ U, ∃ i : MarkedCurve.Iso (Q.obj a).val (P.obj (f a)).val,
    ∀ x, u (Q.realise a x).val = (P.realise (f a) (i.hom x)).val
  central : ∀ x, u (Q.realise c (e.hom x)).val = (P.realise b x).val

end ImplicitAtlas.Full.DM
end
