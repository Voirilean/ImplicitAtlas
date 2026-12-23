# FIX_WT02 分析（2026-12-23）：比缩放不变性更强的缺陷，以及建议拆分

## 1. 已编译验证：现行规格下 `represented P J c → c = 0`

`CechPairsWithSteenrod P α z val` 只在子句 `∀ w, w = α → True` 中提到 `α`，因此与 `α` 无关。
于是 `∃! α, CechRepresentsFunctional P α η` 只有在 `compactCechH` 为单点时才成立，
`cechOfFunctional P η = 0` 恒成立，`pullTest = 0`，推前方程第一条给出 `η c = 0`（对所有 `η`），故 `c = 0`。

后果：WT02 的唯一性条款平凡成立；存在性退化为“0 被表示”；WT03 的 `∃! c` 只能取 `c = 0`。
所以缺陷 2 必须先修，否则无论缺陷 1、3 如何修，GW 类都恒为零。

诊断源码（`vl.sh check --kind LEAN` 通过，job 270a5242-00d8-4eed-9d8e-6f64eb78b395）：

```lean
import ImplicitAtlas.Specs.Full.WT.RepresentedPush

/-! Diagnostic for FIX_WT02: in the current `WT02` specification, `represented` forces `c = 0`. -/

noncomputable section
open CategoryTheory
open scoped Classical

namespace ImplicitAtlas.Full.WT.FixDiag
open scoped Manifold ContDiff

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000
open ImplicitAtlas.Full

theorem cech_indep (P : Input) [CompactSpace (destination P)] [T2Space (destination P)] :
    ∀ α α' z val, CechPairsWithSteenrod P α z val → CechPairsWithSteenrod P α' z val := by
  intro α α' z val h
  simp only [CechPairsWithSteenrod, implies_true] at h ⊢
  exact h

theorem cechOfFunctional_eq_zero (P : Input)
    [CompactSpace (destination P)] [T2Space (destination P)] (η : Output P →ₗ[ℚ] ℚ) :
    cechOfFunctional P η = 0 := by
  unfold cechOfFunctional
  split
  next h =>
    have h0 : CechRepresentsFunctional P 0 η :=
      ⟨h.choose_spec.1.1, fun c z hz => cech_indep P _ _ z _ (h.choose_spec.1.2 c z hz)⟩
    exact (h.choose_spec.2 0 h0).symm
  next => rfl

theorem pullTest_eq_zero (P : Input) (J : Tame P.X) [CompactSpace (maps P J)] [T2Space (maps P J)]
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) (f : C(maps P J, destination P)) (η : Output P →ₗ[ℚ] ℚ) :
    pullTest P J A O e f η = 0 := by
  unfold pullTest
  split
  next hY =>
    letI : CompactSpace (destination P) := hY.1.some
    letI : T2Space (destination P) := hY.2.some
    split
    next hB =>
      split
      next hθ =>
        rw [cechOfFunctional_eq_zero, map_zero]
      next => rfl
    next => rfl
  next => rfl

theorem represented_eq_zero (P : Input) (J : Tame P.X)
    [CompactSpace (maps P J)] [T2Space (maps P J)] (c : Output P) (h : represented P J c) :
    c = 0 := by
  obtain ⟨A, O, e, hu, v, z, -, -, -, -, hpush⟩ := h
  refine (Module.forall_dual_apply_eq_zero_iff ℚ c).mp fun η => ?_
  rw [hpush.1 η, pullTest_eq_zero, map_zero]

end ImplicitAtlas.Full.WT.FixDiag
```

## 2. 三处修复的难度

* 缺陷 2（Čech 配对）：需要把 `α_rig : (RigidCech.kCech (singleK F)).homology d` 与
  `α : HA.compactCechH (GW.constRationalComplex Y) d` 用典范比较映射连起来。按声明名检索
  （`rigidCechToCompact`、`kCechIso`）未找到现成映射（未逐文件核对），很可能需要在
  `Specs/Full/SA` 侧或本卡 ownedPaths 内定义。
* 缺陷 3（`ChangeTrivialization` 与 `θ` 相容）：依赖 SA05 的局部神经系统接口，可在本卡范围内处理。
* 缺陷 1（复定向归一化）：GW 层目前只有光滑截面上的 `GW.linearizedDbar` 与其 Sobolev 闭包
  `IsSobolevValue`，没有复线性部分、没有到复线性算子的同伦、没有行列式线，也没有
  “核的复定向 → 图表局部同调类”的对应。`GW.Vertical.OpenOriented` 只说任一连续定向可唯一延拓。
  EL05 的 `fredholmOrientation`、`operatorKernel`、`FredholmStabilization` 可复用，但整条链需要新定义。

## 3. 建议

1. 单开一张 SPEC 卡定义“GW 复定向”：对正则光滑点，(a) 取 `linearizedDbar` 的复线性部分
   `D^C`；(b) 用有限维复稳定化沿 `(1-t)D + tD^C` 传递核的定向，`t = 1` 端取复定向；
   (c) 把图表切空间与 `ker(D ⊕ λ)`、曲线模方向对应起来；(d) 给出局部同调中的定向类。
2. 维护卡拆成两张：A 修缺陷 2、3（完成后应不能再证出第 1 节的 `represented → c = 0`）；
   B 在 SPEC 卡之后修缺陷 1。
