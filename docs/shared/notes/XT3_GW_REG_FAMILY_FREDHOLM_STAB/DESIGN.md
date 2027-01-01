# STAB 装配路线（仅供参考）

目标：对 `D.Good` 的 `S.Same` 给出的规范化域 a，证明纵向 chart 的 `fderiv b.F b.center` 满射。
步骤后标 [有代码] 的部分见同目录模块；标 [未写] 的部分没有编译过。

1. 半径与邻域 [未写]：由 `w.Good` 的 Embedded 取 r_E，令 r := r_E/2；对参数 p 最终有 p∈Ω、`SpacesAt p`、`EquationAt p`。
   对 ‖ξ‖≤r 和任意 ζ，小的 s 有 ξ+sζ ∈ dom p。
2. 取域 [有代码]：`S.Same` + `ADomain.exists_adomain` ⇒ a、e、参数公式、映射公式、lifting 一致。
3. 图表 [有代码]：`Vertical.exists_cover a.val` ⇒ H；`Charts.exists_chart`（正则阶 D.k+6）⇒ M : Model a.val k 2、chart b，M.H = H。
4. 右端输送 [有代码，装配未写]：对 y' : M.Y，`EtaSmooth.target_form` ⇒ `Target.target_sq_of_smooth` ⇒ `SpacesAt` 给出
   h（h 的 form 在正则点等于输送后的 η，其余为 0）。F 的导数满射 ⇒ ζ 使 fderiv F ξ ζ = h。
   （F 在 ξ 不可微时 fderiv = 0，满射迫使目标空间平凡，单独处理。）
5. 映射族 [有代码]：`Family`。
6. 关联点与移动根 [有代码]：`Roots.moving_pts`。`mem_interior` 是按 k = index⟨i,j⟩ 叙述的，用时以
   `Equiv.apply_symm_apply` 改写。
7. λ 项 [引理有代码，装配未写]：`LambdaDeriv.exists_lambda_rep` / `hasDerivAt_rep`，代入 κ = psi ∘ H.coord⁻¹、
   移动根 x_k(s) 和参数 e(s) = center.param + coeff p ξ + s·coeff p ζ，得导数 λ'(y) = B(y)(frame zf y) + η_aff(y)。
8. W 侧残差 [未写]：在 ξ+sζ 处用 `ResidueAt`，R_s = ∂̄_J S_p(map_s) + λ_s，R_0 = 0；用 `DbarTransfer` 搬到 a 的定义域，
   `FamilyDbar` 求导得 dbarOp(frame zf)。总导数 r'_W = dbarOp u_src + B u_src + η_aff，其中 u_src = H.source v0。
   用 `SpecL2.ae_identify` + `Transport.deriv_transport` 得 a.e. 有 H.target(M.η y') = r'_W，再由连续性在整个图表域上成立。
9. 正则性 [未写]：`weak_of_classical` ⇒ `ChartNodeRemovability`（k = D.k+6）⇒ u_src ∈ W^{k,2}_loc；
   `source_sobolev_of_loc` ⇒ H.sobolev ⇒ M.source ⇒ v0 = M.ξ v̂。
10. 匹配 [未写]：e_m := M.coeff.symm(S.coeff(w.coeff p ζ))。model 侧残差对 t 求导，∂̄ 部分用 `hasDerivAt_normalizedDbar_zero`；
    `ModelLift.lift_moving`（前提由 `Roots.exists_enum`、`Roots.central` 提供）给出 model 侧的移动根；
    它和 W 侧根满足同一隐函数方程（`vary_chart_hasStrictFDerivAt`，M.ξ v̂ = v0），用 `FamilyRoot.family_root`
    的唯一性知两者相同，于是 λ 项导数一致，model 残差导数 = r'_W = H.target(M.η y')。
11. 收尾 [未写]：`hasDerivAt_transport_zero` + `hasDerivAt_target_raw_cover` ⇒
    H.target(M.η(fderiv b.F b.center (v̂, e_m))) = H.target(M.η y')，`form_eq_of_target_zero` 与 M.η 单射 ⇒ 满射。

可参照的现成证明：`AtlasRegularity/Change/Up/Boot.lean` 的 `change_up`（收尾部分结构相同）。
