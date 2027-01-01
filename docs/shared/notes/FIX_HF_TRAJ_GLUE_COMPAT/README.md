# FIX_HF_TRAJ_GLUE_COMPAT 参考补丁

仅供参考，是否采用由持卡者决定。

五个文件是 `src/ImplicitAtlas/Impl/Full/XP/Completion/HamiltonianFloer/` 下同名模块的完整改后文本，文件名中的下划线对应目录分隔。只改证明脚本（`first | 旧写法 | 新写法`），声明、类型、定义都没动。基线与 2027-01-01 10:20（北京时间）的主线逐文件一致，动手前请再核对一次。

已验证：

- `TrajProduct/ProdMap`、`TrajProduct/ProdIso`：旧定义和新定义下都编译通过。
- 其余三个文件：改动处在新定义下试过；整条依赖链的合并编译只因超时没跑完，没有出现 Lean 报错。最终以本卡的检查为准。

改动位置可直接与主线文件做 diff 查看。
