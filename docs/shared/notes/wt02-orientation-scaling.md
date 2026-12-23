# WT02 复定向缺少归一化，导致 WT03 的 `GWFull` 不成立

卡片：implicit-atlas WT03（session 734cbca2）。记录日期按服务器时间。

## 问题

`WT.IsCanonicalComplexOrientation`（`Specs/Full/WT/RepresentedPush.lean`）只要求：

* `GA.CompatibleIdentification A ℚ O e`、`GA.IsOrientation A ℚ O`；
* 某个 GW07 图册实现（`ChartMatchesGW`、`Vertical.OpenOriented`），两者都不涉及 `e`、`θ`；
* 整体截面 `θ` 处处非零。

没有任何条件把 `e` 或 `θ` 与实际的复定向（Pardon Prop. 9.2.6(iii)）联系起来。
`CompatibleIdentification` 的三条条件对 `e` 是齐次线性的。

## 已编译验证（见下面源码，LEAN 单文件检查 PASSED，job bd1bb3d4）

* `compatible_smul`：`e ↦ a·e`（`a : ℚˣ`）保持 `CompatibleIdentification`；
* `canonical_theta_smul`：`θ ↦ a·θ` 仍是“canonical complex orientation”；
* `canonical_frames_smul`、`atlasRealization_smul`：`e ↦ a·e` 同样保持。

## 由定义推出（未编译）

`represented` 中其余条件对 `(e, v, z, c)` 联合缩放保持：`j ↦ a⁻¹·j`（`IsRelativeOrientationIdentification`
只看 `e ∘ j`），于是比较同构 `c ↦ a⁻¹·c`，`v ↦ a·v`；`VirtualResolution` 中 `μ, μ₀, y ↦ a·(…)`，
`z_rel, z_loc, z ↦ a·(…)`；`τ`、`e_const` 的归一化与 `e` 无关。`pullTest` 里 `θ` 由
`Classical.choose` 从同一个谓词取出（谓词与 `e` 的缩放无关），所以两条推前方程对 `a·c` 仍成立。
即 `represented P J c → represented P J (a • c)`。

## 后果

WT03 target 锁定
`GWFull ↔ ∀ P, (∀ J, ∃! c, IsClass P J c) ∧ …`，`IsClass P J c ↔ ∃ k t, represented P J k t c`。
由缩放不变性，`∃!` 迫使唯一类为 0，即全部 Gromov–Witten 类为零。取 `g = 0, n = 3, β = 0`：
类应为 `Δ_*[X] ≠ 0`。所以 `GWFull` 在数学上为假，WT02 的 `RepresentedPushStatement` 唯一性条款同样为假。
WT03 无权修改 WT02 文件，也不能改 `IsClass` 的含义。

## 修复建议（需要维护卡，由项目管理员决定）

在 WT02 里用实际复定向固定 `e` 与 `θ`：对每张图的正则点，`e_I(x,y)(θ_x(1))` 把障碍空间的标准定向类
送到线性化 ∂̄ 给出的复定向局部类。注意现有 `GW.Vertical.OpenOriented` 只断言“任一连续定向可唯一延拓”，
也没有写出复定向本身，需要一并定义。

## 源码

```lean
import ImplicitAtlas.Specs.Full.WT.RepresentedPush

/-! Scaling invariance of the data in `WT.represented` (WT02). -/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped Classical

namespace WT03Scale
open ImplicitAtlas.Full ImplicitAtlas.Full.GA

section Frames
variable {X R : Type} [TopologicalSpace X] [CommRing R] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas X ι d) (O : OrientationSystem X R)

/-- The frames `e` multiplied by the unit `a`. -/
def smulFrames (a : Rˣ) (e : OrientationIdentification A R O) : OrientationIdentification A R O :=
  fun I x y p => (DistribMulAction.toLinearEquiv R (O.fiber x) a).trans (e I x y p)

theorem smulFrames_apply (a : Rˣ) (e : OrientationIdentification A R O) (I x y p) (v : O.fiber x) :
    smulFrames A O a e I x y p v = e I x y p ((a : R) • v) := rfl

theorem compatible_smul (a : Rˣ) {e : OrientationIdentification A R O}
    (he : CompatibleIdentification A R O e) :
    CompatibleIdentification A R O (smulFrames A O a e) := by
  obtain ⟨hs, ⟨ht, hst⟩, u, h1, h2, h3, h4, h5, hn⟩ := he
  refine ⟨?_, ⟨?_, ?_⟩, u, h1, h2, h3, h4, h5, ?_⟩
  · intro I S hS
    refine ⟨fun s hsec => ?_, fun t htr => ?_⟩
    · intro z₀
      obtain ⟨K, hK, hc⟩ := (hs I S hS).1 s hsec z₀
      refine ⟨K, hK, fun w => ?_⟩
      obtain ⟨c, hc⟩ := hc ((a : R) • w)
      refine ⟨c, fun z hz => ?_⟩
      have key : smulFrames A O a e I z.1.base z.1.chart z.1.foot (s z) w =
          e I z.1.base z.1.chart z.1.foot (s z) ((a : R) • w) := by
        rw [smulFrames_apply, map_smul, LinearMap.smul_apply, map_smul]
      rw [key]
      exact hc z hz
    · have hreg : IsRegularSection A I R S (fun z => ((a⁻¹ : Rˣ) : R) • t z) := by
        intro z₀
        obtain ⟨K, hK, hc⟩ := htr z₀
        refine ⟨K, hK, fun w => ?_⟩
        obtain ⟨c, hc⟩ := hc (((a⁻¹ : Rˣ) : R) • w)
        refine ⟨c, fun z hz => ?_⟩
        have key : (((a⁻¹ : Rˣ) : R) • t z) w = t z (((a⁻¹ : Rˣ) : R) • w) := by
          rw [LinearMap.smul_apply, map_smul]
        rw [key]
        exact hc z hz
      have h := (hs I S hS).2 _ hreg
      have key : ∀ z : S, (smulFrames A O a e I z.1.base z.1.chart z.1.foot).symm (t z) =
          (e I z.1.base z.1.chart z.1.foot).symm (((a⁻¹ : Rˣ) : R) • t z) := by
        intro z
        rw [map_smul]
        rfl
      simp only [key]
      exact h
  · intro I x y p g p' v w
    exact ht I x y p g p' ((a : R) • v) w
  · intro I x y p g h v w
    exact hst I x y p g h ((a : R) • v) w
  · intro I J h y z x pI pJI c v
    have := hn I J h y z x pI pJI c ((a : R) • v)
    simp only [smulFrames_apply, map_smul] at this ⊢
    exact this

end Frames

section Canonical
open ImplicitAtlas.Full.WT
variable (P : Input) (J : Tame P.X) [CompactSpace (maps P J)] [T2Space (maps P J)]
  (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
  (e : GA.ChartIdentification A ℚ O)
  (θ : (HA.constantOpen (X := maps P J) (ModuleCat.of ℚ ℚ)).diagram ≅ O.openModule.diagram)

/-- Multiplication by the unit `a` on the orientation presheaf. -/
def smulDiagram (a : ℚˣ) : O.openModule.diagram ≅ O.openModule.diagram :=
  NatIso.ofComponents
    (fun U => (DistribMulAction.toLinearEquiv ℚ (O.openModule.diagram.obj U) a).toModuleIso)
    (fun f => by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact (map_smul (O.openModule.diagram.map f).hom (a : ℚ) x).symm)

/-- Any nonzero rational multiple of a "canonical complex orientation" is again one. -/
theorem canonical_theta_smul (a : ℚˣ) (h : IsCanonicalComplexOrientation P J A O e θ) :
    IsCanonicalComplexOrientation P J A O e (θ ≪≫ smulDiagram P J O a) := by
  obtain ⟨hc, ho, D, hD, h1, h2, h3, atlas, S, data, τ, hs, hl, hst, hb, hf, hA, hcompact, hcov,
    hm, hor, hne⟩ := h
  refine ⟨hc, ho, D, hD, h1, h2, h3, atlas, S, data, τ, hs, hl, hst, hb, hf, hA, hcompact, hcov,
    hm, hor, fun x U hx h0 => hne x U hx ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  have h1 : (HA.openGerm O.openModule U x hx).hom
      ((a : ℚ) • (θ.hom.app (op U)).hom q) = 0 :=
    congrArg (fun m => m.hom q) h0
  rw [map_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left a.ne_zero

/-- Rescaled frames keep the same "canonical complex orientations". -/
theorem canonical_frames_smul (a : ℚˣ) (h : IsCanonicalComplexOrientation P J A O e θ) :
    IsCanonicalComplexOrientation P J A O (smulFrames A O a e) θ :=
  ⟨compatible_smul A O a h.1, h.2⟩

theorem atlasRealization_smul (a : ℚˣ) (h : atlasRealization P J A O e) :
    atlasRealization P J A O (smulFrames A O a e) := by
  obtain ⟨hb, θ, hθ⟩ := h
  exact ⟨hb, θ, canonical_frames_smul P J A O e θ a hθ⟩

end Canonical
end WT03Scale
```
