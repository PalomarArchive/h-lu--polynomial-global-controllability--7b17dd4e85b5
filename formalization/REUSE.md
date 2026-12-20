# 定理 1.3 的复用核查

首次核查日期为 2026-12-20。核查顺序是冻结件与本地副本、锁定版 Mathlib、公开项目和检索平台。所有编译都在本工作树内进行。下文记录接入前的边界，证明进度另见 [README](README.md)。

## 本地材料

* 冻结根提交为 `866a85e06625c326592e82b219bcfdd37d5bf9af`，独立分支为 `lean/theorem-1-3-v1.1.0`。[v1.1.0 存档标识](https://doi.org/10.5281/zenodo.25454345) 由任务指定。本地 PDF 经 pdfinfo 读出 26 页，SHA-256 为 `b2c9f4891f267b538d0cf65ba5810a31dec57a29be96ee4f9912a7b16afc0a01`。冻结清单 60 项均通过。没有用远端可变版本覆盖冻结件。
* 旧副本对应 23 页稿 `b3770b2bb21a6429c335de3c776b41bae20221aa`，稿件的提交号不标识未跟踪的 Lean 工作目录。35 个 Bridge 子模块逐个比对相同。[初始哈希](records/legacy.sha256) 精确标识本地输入。[初次重编记录](records/legacy-build.txt) 包括 84 个公理查询。使用授权复制的项目内材料，不推定其有对外再许可。
* `GC.reach_iff_trajectory`、`GC.Target.general_trajectory`、`restricted_trajectory` 处理整段绝对连续、几乎处处方程与正时长词。`GC.Arithmetic.total_complete`、`prefix_re` 给出真正的程序语义和可枚举前缀。`GC.Test.Codes.projection_pi` 给出固定矩阵形状的上界。`GC.Test.proposition_3_4` 给出式 (3.4) 的两种可控性等价，`GC.Test.five` 的段数只属于这一步。`GC.Test.extended` 处理输入积分器。`GC.Multi.integer_bridge` 和 `GC.Target.integer_codes` 从已是有理二次多输入的系统出发。它们在初始版本中缺少 A.2 以及机器指标到最终码的可计算性。`GC.Euler.checked_endpoint` 是单向误差证书，`GC.Boxes.ordinary_iff` 和 `timed_iff` 需要另证局部可靠性与完备性。原 `GC.Target.theorem_1_3` 是命题定义。
* 冻结补充包 `reproduce/lean` 使用 Lean 4.33.0，`python3 -B reproduce/run.py --lean-only` 实际通过 35 + 8 个声明及其公理检查。`ReachabilityAudit.signed_recovery`、`signed_overshoot` 等含先决假设。只作交叉核查，不导入。原包未另行授权对外发布。
* 只读核对四维 STLC 的 Palomar 版 `694312c2aa9bd99a387e7d20326bd5344886e262`，Lean 4.36.0，代码 Apache-2.0。`FourDimensionalSTLC.theorem_1_1` 的控制有界可测，结论是原点小时间局部可控及其扰动。不采用该结论，未移植或重编。

## Mathlib

采用 [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，Lean 4.36.0，Apache-2.0。锁文件和构建缓存复制到本树，未向原项目写入。[试编文件](ReuseProbe.lean) 及[实际输出](records/reuse-probe.txt) 以本地版本为准。在线文档仅作索引。

| 来源 | 声明、适用范围与限制 |
| --- | --- |
| [Dioph](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Dioph.html)，[Carneiro 1802.01795v1](https://arxiv.org/abs/1802.01795v1) | `Dioph.pow_dioph` 给出幂函数图的表示。`Dioph` 允许任意见证指标类型。此文件没有从 REPred 到有限元整数方程的定理。`Nat.sum_four_squares` 来自 SumFourSquares，可在整数上强制非负。 |
| [PartrecCode](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/PartrecCode.html)，[Halting](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/Halting.html)，[Reduce](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/Reduce.html) | `Nat.Partrec.Code.primrec_evaln`、`evaln_complete`、`eval_curry`、`Partrec.dom_re`。`ManyOneReducible` 明确要求全域 Computable 与双向等价。 |
| [PicardLindelof](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/PicardLindelof.html)，[ExistUnique](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/ExistUnique.html)，Gronwall | `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`、`ODE_solution_unique_of_mem_Icc_right`、`dist_le_of_approx_trajectories_ODE`。需逐次提供作用域和估计，不能预设任意多项式流全局存在。 |
| 逆函数与紧性 | `ContDiffAt.to_localInverse`、`HasStrictFDerivAt.map_nhds_eq_of_equiv`、`isCompact_closedBall`、`IsCompact.elim_finite_subcover`。后者不提供有限覆盖的可判定性。 |
| 拓扑与秩 | `ContractingWith.fixedPoint` 需要压缩性，单有自映射不够。`Differentiable.dense_compl_range_of_finrank_lt_finrank` 只处理低维定义域。任意长词的秩论证与闭立方体自映射另引下面两项证明。 |

## 外部 Lean 源码与试编

通过只读 GitHub 文件接口取各固定提交，逐文件按 Git blob SHA 核查。只保留实际所需导入闭包及许可证。原件和本地 SHA-256 并列于 [vendor.sha256](records/vendor.sha256)，全部修改见 [port.diff](records/port.diff)。不使用上游的工作流、二进制文件或自动化检查结果。

| 固定来源 | 本地导入与试编 |
| --- | --- |
| [Cameron Freer, hilbert10 2.4.0](https://github.com/cameronfreer/hilbert10/tree/53313aa90c6b75c43eb3b16b64ad32fce33042cf)，4.35.0-rc4，Mathlib `d3739f06187591e81887886ca767b6a2dc1416ea`，[Apache-2.0](Vendor/Hilbert10/LICENSE) | 46 个模块。`Hilbert10.REPred.dioph` 与 `Hilbert10.dioph_iff_exists_fin_mvPolynomial`。原版在 SelectorRegsDioph 第 129 行推断有限合取的集合族失败，显式给出该族后通过。PrimrecInt 增加 module 和公开导入，供本工程使用。没有导入 Experimental。 |
| [Yury Kudryashov, SardMoreira](https://github.com/urkud/SardMoreira/tree/2786449df1be8e744079aec91b2fdc7e9715264b)，4.36.0，Mathlib `883bd4ca0e5833c055051316e60e5ee67590ea61`，[Apache-2.0](Vendor/SardMoreira/LICENSE) | 19 个模块，未改代码。成功编译 `dimH_image_le_sardMoreiraBound_of_finrank_le`，需验证点态光滑性、秩界并比较 Hausdorff 维数。 |
| [harfe, fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c)，4.35.0，Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，[MIT](Vendor/FixedPointTheorems/LICENSE) | 5 个模块，未改代码。成功编译 `brouwer_fixed_point`。适用于非空凸紧集上的连续自映射。 |

[外部声明试编](ExternalProbe.lean) 的[记录](records/external-probe.txt) 显示四个结果仅依赖 propext、Classical.choice、Quot.sound。上游普通导入和部分旧名称在当前版有警告。

DPRM 的量词很重要。把 `Prefix e N` 当作一个二元关系，一次取得固定的自然数见证数和整数多项式。这样多项式的选择在输入机器编号之前。还需转为整数见证、保留指定坐标及其非负性、固定形状二次化，再证明随 e 的专门化可计算。上游 `Hilbert10.exists_universal_quartic_code`、`Hilbert10.evalInt_eq_zero_iff_exists_aux_from` 等候选的源码亦已核对，单用根存在性不保留所需的投影。未将这些候选作为本工程的试编结论。

## 同口径检索

用 global controllability、polynomial、DPRM、Hilbert's tenth、Brouwer、Sard 等检索公开 Lean 仓库及 [Palomar](https://palomar-registry.org/) 和 [Hexagon](https://hexagonmath.org/) 的公开索引。[线性随机系统的 Kalman 型分类](https://palomar-registry.org/entry?id=PALOMAR-2026-10-19-000002&version=1)、[四维 STLC](https://hexagonmath.org/2612.04359v1) 和[正特征函数域上的第十问题](https://hexagonmath.org/2612.04094v1) 的问题、输入或结论不同。未检到与本题同口径的完整证明。这是公开检索所及的范围，未穷尽未索引条目。不从这些条目导入或再许可代码。

## 接入后的核对

上表的试编记录只说明各来源的接口。接入后的证据如下。

* [DPRM](Bridge/DPRM.lean) 把所有 (e,N) 一次交给 `Hilbert10.REPred.dioph`，再用 `dioph_iff_exists_fin_mvPolynomial` 得到固定有限表示。[Quadratize](Bridge/Quadratize.lean) 和 [ProjectionCode](Bridge/ProjectionCode.lean) 先恢复非负性和指定坐标，再把一个系数专门化为 −e。[Lower](Bridge/Lower.lean) 给出最终有限表的存在证明，[Programs](Bridge/Programs.lean) 给出实际程序的求值规格。外部表示定理只负责最初的表示步骤。
* [Sard](Bridge/Sard.lean) 使用 SardMoreira 控制临界值像的维数，[Brouwer](Bridge/Brouwer.lean) 用不动点定理得到命中参数。它们与 DPRM 都在 `GC.theorem_1_3` 的证明依赖内。[Replay](Replay.lean) 核对常量的实际依赖路径。
* 对 70 个外部 Lean 文件及三份许可证，复算了上游 Git blob 编号、上游与本地 SHA-256、两处移植差异。记录见 [vendor-blobs.txt](records/vendor-blobs.txt)、[vendor.sha256](records/vendor.sha256) 和 [port.diff](records/port.diff)。blob 表第二列为随附路径，第三列为上游仓库内路径。SardMoreira 的上游 `LICENSE.txt` 在本地名为 `LICENSE`，内容相同。
* [补充包复跑](records/supplement.txt) 使用独立的 Lean 4.33.0。原 43 个声明的地位及复用限制保持不变。新证明的语义、所需定理与覆盖范围见[逐项矩阵](COVERAGE.md)。
