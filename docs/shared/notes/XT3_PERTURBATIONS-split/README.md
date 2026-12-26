# XT3_PERTURBATIONS 拆卡说明

子卡：XT3_PERTURBATIONS_DATA / _NORM / _AGREE（命题在 Specs/Full/XP/PerturbationSteps.lean），均依赖 XT3_STEENROD。
子卡完成后，父卡只需写 Impl/Full/XP/Completion/Perturbations/Basic.lean，内容见同目录 Assembly.lean.txt
（`of_steps` 已于拆卡时经 check job 754c7ef7 通过）：import 三个子模块后

    theorem proved : ImplicitAtlas.Full.XP.comparePerturbations :=
      of_steps PerturbationData.proved PerturbationNormalised.proved PerturbationAgreement.proved

子卡没有带 `SteenrodAndComparison` 前提：拆卡时该命题因 FiniteCW 项缺条件而为假
（修复卡 FIX_SA_STEENROD_FINITE_CW 进行中），带它作前提会让子卡可以靠空真通过。
