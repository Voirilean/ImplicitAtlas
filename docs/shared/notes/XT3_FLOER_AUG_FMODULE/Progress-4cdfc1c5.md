# XT3_FLOER_AUG_FMODULE / 4cdfc1c5-0786-4a5e-94d5-25c0eec037b5

目标 SHA256 7f75d4c26eed0ca01b344a6b826d8a4a507fdb0e9bc44dfc9760361e80b8db0e。工作区 src/ImplicitAtlas/Impl/Full/FA/AugmentedCoherence/FModule。Pardon arXiv 1309.2370v6 §7.3 (7.3.3)–(7.3.10) 见 docs/shared/papers/pardon-1309.2370v6-implicit-atlases-and-vfc.txt 第2476–2553行。无支集时旗标直和为零，零环同样不构成反例。复合的位置和方向见 FModuleDef.lean 第295–320行。

Support.lean 已过 LEAN 31c17f0c-7ddc-48f7-a11e-d656c5478bdc，SHA256 93016d04e20eea9d9e11731438e38dc4bc7f142c0f17c3b2c577149f75f67673。obsFree 用已有 UnitsAt 给出每一项的自由性再取旗标直和。suppOfZero 用最小支集归纳，finiteStrata 沿同一分解嵌入底层空间的有限层集。

Tensor.lean 正在检查 d32bac45-a9b1-4594-8f27-d2d87fe733e2。Factor.lean、Pin.lean、Assembly.lean 为未验草稿，均只写本人目录。Factor 由 M→L→K 两段分解产生运算，用中间箭头 M→K 比较复合，避免重复处理相对和边界两份等式。Pin 处理移位、张量、s_*。Assembly 只是归约，未交付目标。还须分别对转入边界的虚拟运算、障碍运算证明 Compositions 中各四个等式，即结合、面交换和左右相容。上游 FaceData 与 ProdData 只保证单次运算的自然性与 s_*，不能推成上述八个等式。不要把这两组比较当前提交付。

查到的接口有 XP/Completion/VirtualCycle/Product/Associator/Basic.lean 的 ez_assoc 和 AugmentedFlow/Signs.lean 的 prodTermSign_assoc、prodTermSign_face_left/right。RelativeExteriorProductAssocStatement 涉及纯积图，需同时核对 CornerIdentification 的复合、额外障碍坐标的种子和重标记。
