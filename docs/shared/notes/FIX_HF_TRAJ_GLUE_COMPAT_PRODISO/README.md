# FIX_HF_TRAJ_GLUE_COMPAT_PRODISO 的现成补丁

`ProdIso.lean` 以当前主线 `Impl/.../TrajProduct/ProdIso.lean` 为底，只改第 160、354 两行（给 `let mb` 补类型
`(concatTree a.tree b.tree).Branch → AN.RiemannSphere ≃ AN.RiemannSphere`），命题与声明未动，照抄即可。

已编译通过（dq-worker-3）：

- `FIX_HF_TRAJ_NODE_SIDES` 的新定义下：单编 `2b9d429a-9afe-4025-b6e3-aafad3264b60`；
  连同 GromovContinuity、Basic、`Targets/XT3_HF_TRAJ_PRODUCT` 连编 `50c46c4b-2195-44f2-a3c5-c239f9a2123a`。
- 当前主线旧定义下：单编 `4820de6e-0bb9-4da1-bef0-1572200f1f63`。
