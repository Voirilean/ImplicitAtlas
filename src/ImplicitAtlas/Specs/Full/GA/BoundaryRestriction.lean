import Mathlib
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.GA.OrientationDescent
import ImplicitAtlas.Specs.Full.GA.RelativeExtension

/-!
# Pardon A.6.3, Remark 4.4.1 · 边界限制：茎识别、偶性与 `RelativeBoundaryExact`（SPEC）

VO02 子卡 C：只含陈述（`Prop` 值定义），不含证明；不预设结论。

* `BoundaryStalkId A Obd σ`：`i_* o_{∂X}` 的茎经 `σ` 识别为 `o_{∂X}` 的茎——截面
  `s ∈ o_{∂X}(i⁻¹U)` 的芽对应同一截面的芽。
* `BoundaryRestrictionEven A h O Obd e eb ψ σ β`：Remark 4.4.1 取偶（`o_X → i_* o_{∂X} ⊗ o_ℝ`
  不带符号），逐图陈述：对 `x ∈ ∂X`、`(I, y' ∈ ∂X_I^reg)` 与 `L : ObsLine → chartLine A I y'`，
  `eb ∘ σ_x ∘ ψ_x ∘ e⁻¹ (L) = β ∘ L`，其中 `β` 是 `∂X_I^reg` 的定向线在 `X` 图卡
  （GA06 的 `chartLine A`）与 `∂X` 图卡（`chartLine (boundaryAtlas A h)`）两个模型间的比较。
* `RelativeBoundaryExact A h O Obd e he eb heb`：存在 `φ ψ σ β` 使 (4.4.2) 的茎正合
  （`RelativeStalkExact`）、相对截面的开集与紧集描述（`RelativeOpenSections`、
  `RelativeCompactSections`）、茎识别与取偶同时成立。
  拓扑与光滑情形统一以 `OrientationIdentification` 的 `e`（及相容性 `he`、`heb`）为输入。
-/

noncomputable section
-- `he` and `heb` only delimit the context of the packaged statement (the identifications are
-- orientation data), they are not used in its body.
set_option linter.unusedVariables false
open CategoryTheory TopologicalSpace
namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
variable (A : Atlas X ι d)

/-- Stalk identification: the stalk of `i_* o_{∂X}` at a boundary point is identified through `σ`
with the stalk of `o_{∂X}`, compatibly with germs of sections over `i⁻¹ U`. -/
def BoundaryStalkId (Obd : OrientationSystem ↥A.boundary R)
    (σ : ∀ x : ↥A.boundary,
      HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R]
        Obd.fiber x) : Prop :=
  ∀ (x : ↥A.boundary) (U : Opens X) (hx : x.val ∈ U),
    ∀ s : (HA.directOpen (boundaryInclusion A) Obd.openModule).obj U,
      ⇑(σ x) (HA.openGerm (HA.directOpen (boundaryInclusion A) Obd.openModule) U x.val hx s)
        = HA.openGerm Obd.openModule
            ⟨Subtype.val ⁻¹' U.1, U.2.preimage continuous_subtype_val⟩ x hx s

/-- Remark 4.4.1, restriction to the boundary taken even (without sign): in every chart `I`
at a regular boundary point `y'`, the boundary restriction `ψ`, the stalk identification `σ`
and the orientation identifications `e`, `eb` are compared through `β`, the comparison of the
orientation line of `∂X_I^reg` between the charts of `X` and of `∂X`. -/
def BoundaryRestrictionEven (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule))
    (σ : ∀ x : ↥A.boundary,
      HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R]
        Obd.fiber x)
    (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
      chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R) :
    Prop :=
  ∀ (x : ↥A.boundary) (I : Finset ι) (y' : (boundaryAtlas A h).Regular I)
    (hf : Foot A.transitions ∅ I y'.val.val (A.base x.val))
    (hfb : Foot (boundaryAtlas A h).transitions ∅ I y'.val ((boundaryAtlas A h).base x)),
    ∀ L : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y'.val.val, y'.property⟩ R,
      ⇑(eb I x y' hfb) (⇑(σ x) (⇑(HA.aroundStalkMap ψ {x.val})
          (⇑(e I x.val ⟨y'.val.val, y'.property⟩ hf).symm L)))
          = (β I y').toLinearMap ∘ₗ L

/-- (4.4.2) together with Remark 4.4.1: the relative orientation sequence is exact on stalks, the
relative sections are described on opens and on compact sets, and the last map is the boundary
restriction, identified on stalks and even on charts. -/
def RelativeBoundaryExact (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) : Prop :=
  ∃ (φ : (relativeOpen A O).Hom O.openModule)
    (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule))
    (σ : ∀ x : ↥A.boundary,
      HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R]
        Obd.fiber x)
    (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
      chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R),
    RelativeStalkExact A O Obd φ ψ ∧ RelativeOpenSections A O φ ∧
      RelativeCompactSections A O φ ∧ BoundaryStalkId A Obd σ ∧
      BoundaryRestrictionEven A h O Obd e eb ψ σ β

end ImplicitAtlas.Full.GA
end
