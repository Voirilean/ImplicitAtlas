# PR_ANALYSIS_EL2-ASY-EST 汇点组装思路（父卡 Estimate/Basic.lean）

子卡：-GRAD（小振幅梯度界）、-BOOT（任意阶导数界）、-LIN（变系数线性内估计）。以下组装步骤尚未用 Lean 验证。

1. 取 l₀ = 2，l k = k + 5。
2. 给定 n、B₀：由 gradientBound 得 δ；取 r = min (1/4) (δ/(2(B₀+1)))，ε = min (δ/2) 1。ε 不依赖 k。
3. closedBall localCentre r ⊂ interior localSquare；u 在其上 B₀-Lipschitz（‖Du‖ ≤ B₀，凸性），故 w = u+ξ 满足 ‖w x − u(localCentre)‖ ≤ δ。
4. GRAD（半径 r）⇒ ‖Dw‖ ≤ K₁ 于 ball (r/2)。BOOT（半径 r/2，阶 k+3，常数 max B K₁，需 j 到 k+5 阶）⇒ D^m w (m ≤ k+3) 在 ball (r/4) 上有界。
5. LIN（半径 r/8）：Bx := j (w x)，复合导数界用 norm_iteratedFDerivWithin_comp_le。
   方程：ξ_x + j(w) ξ_y = (j u − j w) u_y。
6. 需要一个引理：对任意在单位球上有界导数的光滑 G，‖D^m (G∘(u+ξ) − G∘u)‖ ≤ C Σ_{i≤m} ‖D^i ξ‖。
   对 m 归纳（对所有 G 同时）：D(G∘w − G∘u) = (DG∘w − DG∘u)(Du) + (DG∘w)(Dξ)，两项分别用双线性 Leibniz 界（norm_iteratedFDeriv_clm_apply）。m = 0 用单位球凸性的中值不等式。
7. ∫_{ball (r/8)} ‖ξ‖² ≤ ∫_{localSquare} ‖ξ‖²（ξ 在紧集 localSquare 上连续，故可积）。
