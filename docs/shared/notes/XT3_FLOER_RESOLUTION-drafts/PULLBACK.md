# XT3_FLOER_RESOLUTION_PULLBACK 事实笔记(dq-worker-5 读码所得, 除注明外未编译)

## 结构现状
- 主线没有任何拉回构造: FlowCategoryDiagram/CornerAtlas/CoherentOrientation 的 PullbackStatement 都只有陈述(Specs/Full/FA)。
- 已有: FModule.pullback(Specs/Full/FA/FModuleDef.lean:556)及其 pullback_prodMap / pullback_faceMap; FModule.pullback_comp(Impl/Full/FA/FModuleDef/PullbackFunctoriality.lean)。
- FlowTriple.along(FlowIndex.lean:219): ⟨t.n, f.app t.σ, cast t.p, cast t.q, _⟩; along_left/right/omit, ProdDatum.along, FaceDatum.along 在 FModuleDef.lean。
- VA.Stratification 字段: level, upper_open, boundary, boundary_downward, dim。

## 建议的流图拉回做法
1. alongFactors : FlowFactors t → FlowFactors (t.along f): m/ell/j/a 不变, label i := castVertexAt f t.σ _ (label i); label_first/last 由 FlowFactors.total_cast、congrArg (Generators.pullbackTotal f)、along_p_total 拼出; 反向用逆 cast。
2. Coarsens 同样搬(ιa, ιj 不变, label_comp 用 total_cast)。得 OrderIso; codim 定义相等。
3. factor: (alongFactors u).factor i = (u.factor i).along f 用 FlowTriple.ext_total + FactorPos.face_comm(一般 f 下非 rfl)。
4. 支集: FModule.supp_iff_exists(FModuleStrata.lean:123) + 第 3 条。
5. stratumHomeo: tensorFactors 的两边只命题相等; compose 用 Classical.choice 选初等步定义(FModuleCompose.lean:30), 需用 elemStep_compose 按 codim 归纳证与拉回交换。
6. level_face / level_prod: FModule.Strata.innerFace / product(PosetOfStrata.lean)与 alongFactors 交换(insertVertex, concat)。
7. H 作用: (gen'.triple g t).along f 与 E.gen.triple g (t.along f) 命题相等, act 带 cast。
8. worker-9 编译过的事实: Generators.pullback δ (Generators.pullback f P) 与 pullback (f∘δ) P 定义相等; 面映射 δ 下 FlowTriple.along、obj 的复合是 rfl, 一般半单纯映射不是。FModule.pullback 复合可证: 先证 toFModuleData 相等(simp [FModuleData.pullback]; congr 1; prod 项 funext 后 simp only [eqToHom_refl, MonoidalCategory.tensor_id, Category.id_comp]; rfl), 再 simp only [FModule.pullback, FModule.mk.injEq]。

## 图册与定向
- cornerIndex 是 Σ 型(位置 × Ā), 拉回前后只有典范双射; 所以图册必须按指标双射搬运(TATLAS)。
- 搬运定义带参数 J 与 hJ : J = fun I => I.image r, 复合律对 hJ 做 subst(maintain 建议)。"通用复合律 ⇒ 逐点相等数据下的复合律"这一步已编译通过(Homeomorph.ext / DFunLike.ext / Equiv.ext 后 subst)。
- 定向层拉回用 HA.directOpen g.symm(沿同胚取原像), 不造 Σ 型、不选代表。
