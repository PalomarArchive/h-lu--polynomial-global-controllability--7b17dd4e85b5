# 冻结稿 v1.1.0 的定理 1.3

[主定理 `GC.theorem_1_3`](Bridge.lean#L14) 在 Lean 4 中证明了[论文第 2 页](../output/pdf/global-controllability.pdf#page=2)的四组八项结论。对一般有理多项式系统，以及同一个固定正维数中整系数、次数至多二的漂移加单个末坐标输入，分别考察自由到达和每个预定正时间的精确到达。四个可控集合均为 Π⁰₂ 完备，四个有效码内的失败集合均为 Σ⁰₂ 完备。归约为全域可计算多一归约。

- [逐项覆盖矩阵](COVERAGE.md) 从论文的定义和公式定位到 Lean 声明，说明两种秩条件、有限逃逸、紧盒判定、DPRM 专门化和附录 A 的轨迹构造。
- [独立表述](records/PaperCheck.lean#L67) 在一个文件中给出两种语法、逐坐标方程、分点控制、整段轨迹和完备性的完整定义。陈述部分只需 Mathlib。[核对程序](records/check_statement.py) 比较导入项目前后的定义并用主证明推出该陈述。
- [复用审计](REUSE.md) 记录旧副本、锁定依赖、外部代码的版本和许可证。旧稿的 35 个子模块原样保留，原始根文件、说明和核验输出保存在 [records/legacy](records/legacy/)。
- [检查脚本](check.py)、[公理查询](Audit.lean)、[内核重放](Replay.lean) 和[回归测试](Smoke.lean) 可独立运行。[检查记录索引](records/README.md) 给出本次结果及复核方法。
- [导出证明复核](records/check_kernels.py) 把主审计、独立表述和补充包算例的 413 个目标及依赖交给六个检查器。[运行记录](records/kernels.txt) 包括二进制文件指纹、正反测试和各自的结果。

## 如何读结论

根声明直接展开八个集合，不带外加假设。对一般系统，`inputOK` 检查维数、行数、分母和索引。对受限系统，`driftOK` 检查漂移，输入项由定义固定为 `u • Pi.single (Fin.last k) 1`。两种语法各自与相应的多元多项式表示双向对应，见 [DriftSyntax](Bridge/DriftSyntax.lean)。同一系统允许多个有限描述。

[轨迹定义](Bridge/AC.lean) 要求一个有限控制词及一条在整个闭区间绝对连续、几乎处处满足微分方程的曲线。幅值为任意实向量或实数，每段时长为任意正实数。终点等式包含每个状态坐标。自由时间允许空词，预定正时间量词覆盖每个正实数。

[Classification](Bridge/Classification.lean) 中的 `GC.Target.theorem_1_3_proved` 证明了沿用的命题定义 `GC.Target.theorem_1_3`。`GC.Target.theorem_1_3_AC` 给出四组整段轨迹形式。根声明和八个单项使用同一组证明。`GC.reach_iff_trajectory` 给出两种轨迹表述之间的等价。

[严格分点版](Bridge/Frozen.lean#L37) `GC.Frozen.theorem_1_3_partition` 把八个结论与判定程序放在一起。它用 [Control 和 Steers](Bridge/Partition.lean#L19) 直接量化严格递增的有限实分点，每段左闭右开，末段包含终点。微分方程使用限制在 [0,T] 的勒贝格测度。`GC.Frozen.steers_iff` 证明这一约定与上面的控制词表述等价。[JointRank](Bridge/JointRank.lean) 显式给出两种不同的端点微分满射。

## 有效性

[统一编译器 `GC.Frozen.one_compiler`](Bridge/Compiler.lean#L55) 同时给出固定维数、一个有限整数程序表及两个总停机的输出程序。它们都在源判定机编号 a 和实例编号 e 之前选定。两个程序读取同一个自然数 `Nat.pair a e`。第一个给出单输入漂移码，第二个给出它的一般系统码。即使 a 对应的机器部分停机，编译本身也仍然停机。对于任何计算三元谓词 R 的判定机，两种输出的两种可达性都与 ∀i ∃j R(e,i,j) 等价。反例在两种输出中都排除了所有非负时间的传送。

[Programs](Bridge/Programs.lean) 中的 `GC.Target.simultaneous_programs` 和 `simultaneous_failure_programs` 直接以 Mathlib 的 `Nat.Partrec.Code.eval` 陈述。每个源集合有两个总停机程序，分别输出受限码和由它嵌入的一般码。相同输出同时满足两种时间规格。对一个判定程序的编号和输入，`GC.Target.compileSearch` 构造搜索机器并调用 `compilePair`。编译本身是原始递归的，无须先知道搜索会不会停机。

固定维数及其有限系数表从已证的存在命题一次选定。记固定二次方程组有 d 个整数未知量、ℓ 条方程，D = d + 1。Lean 证明了

- n = 9D + ℓ + 4，m = 6D + ℓ + 3，
- n∗ = n + 2⌈m/2⌉ + 1。

[下界](Bridge/Lower.lean) 证明了所需表的存在、生成码的有效性和动力学等式。表与输入编号共同作为参数时，求值器仍是原始递归的。与论文的存在量词一致，未提取通用表 `tableIndex` 或 n∗ 的十进制常数。小例的 55 或 58 维只属于各自的回归测试。

[Verifier](Bridge/Verifier.lean) 的两个布尔函数 `GC.Cert.accept`、`reject` 检查三元组 `(e,j,a)`。系统编号为 e，实际盒半径为 j + 1，候选证书编号为 a。两者都先要求有效码。`GC.Target.verifier_specs` 证明了两种判定均原始递归，并给出可控的“每盒存在成功证书”和失败的“存在一盒所有证书都被拒绝”。[BoxGuarantees](Bridge/BoxGuarantees.lean) 证明一次成功就保证该闭盒内全部所需的精确传送。单份证书被拒不能判定系统失败。这里证明可计算性，不给出可行的复杂度上限。

[checked_covers](Bridge/RationalCover.lean#L124) 证明在每个半径上，存在通用证书与存在第 4 节所需的有限有理闭盒覆盖等价。[general_words](Bridge/RecordedWord.lean#L140) 和 [scalar_words](Bridge/RecordedWord.lean#L152) 把命中的实际控制词限定在该份证书列出的仿射族内，并从证书计算整盒统一的段数上界。预定时间情形同时命中时钟。命中的实参数由存在性证明给出，判定器只对有限有理数据运算。

[BoxTest](Bridge/BoxTest.lean) 还接受一类可以直接运行的四整数短证书。小证书给出轨迹所处的管半径、输入幅度、对角线性系数和余项界。通用证书可用 `coverCode` 嵌入。[BoxPrograms](Bridge/BoxPrograms.lean#L73) 给出四组判定程序的停机与输出规格。[ShortExamples](Bridge/ShortExamples.lean) 证明了下面两份具体证书的结论。[运行测试](Smoke.lean) 直接从数码执行判定。

| 示范 | 证书编号 | 保证 |
|---|---|---|
| 论文例 4.1，含有限逃逸的多项式系统 | `899852526041764` | [−1,1] 内每对状态都能在时间 1 精确传送 |
| 一维受限积分器 | `163686436` | [−2,2] 内每对状态都能在 [1/2,2] 的每个时间精确传送 |

[四个整数方程小例](Bridge/SignedExamples.lean#L88) 还从指定坐标的正向无界、负向无界、有界但有无穷多个解以及无解四种情形出发，证明同一编译器产生的 55 维单输入系统的可达或不可达结论。[补充包对照](records/check_examples.py) 另由冻结 JSON 生成 Lean 等式，核对各阶段的系数、两种三次项分组的差量和高度回代。

## 直接检查一份证书

构建后在 `formalization/` 运行[命令行判定器](records/Query.lean)。例如，一维积分器在受限语法中的码为 1，按 `includeCode` 嵌入一般语法得到 100907449936048901。下面两条命令用相同的短证书检查半径 2 的状态盒，第一条要求每个预定时间 T ∈ [1/2,2]，第二条允许自由时间。

```sh
lake --no-cache env lean --run records/Query.lean scalar 1 timed 1 1 163686436
lake --no-cache env lean --run records/Query.lean general free 100907449936048901 1 short 25 10 1 1
```

起首用 `general` 或 `scalar n`，其中 n 是实际正维数。随后依次输入 `free` 或 `timed`、系统码 e、盒编号 j 和证书。半径 J = j+1。证书位置可以给出 `boxTest` 的自然数码，或用 `short R M c E` 生成短证书。若持有 `generalTest` 或 `scalarTest` 的通用证书码 a，写作 `cover a`。通用证书的网格和算术量可能很大。

[运行记录](records/queries.txt) 中退出码 0 表示整盒通过，1 表示只拒绝这一个候选，2 表示无效系统码，64 表示参数格式错误。将第一条命令的盒编号换成 2，原证书会被拒绝。[integrator_certificates](Bridge/Examples.lean#L68) 仍保证每个盒都有成功的通用证书。

## 本地复跑

从冻结工作树根目录执行。依赖为 Python 3.10 或更新版本、Git、pdfinfo、[锁定的 Lean 4.36.0](lean-toolchain) 及配套 Lake 和 leanchecker。本树的 `.lake/packages` 内有 [Lake 清单](lake-manifest.json) 指定的九个本地 Git 检出。复跑时保留这些源码及各自的 Git 元数据。脚本在构建前后核对版本和洁净状态，不调用远程 CI。

若在单独解包的 `theorem-1-3-v1.1.0/` 目录中复跑，先执行 `python3 -B formalization/records/offline.py restore`。这会从包内数据恢复九个锁定检出。[离线复核说明](records/README.md#离线复跑包) 列出包内材料、所需本机工具和重建方法。直接使用现有工作树时跳过恢复。

```sh
cd formalization
python3 -B check.py --clean-deps --rebuild-paper --per-module
python3 -B records/check_statement.py
python3 -B records/check_examples.py
python3 -B records/check_queries.py
python3 -B records/check_kernels.py
python3 -B records/check_records.py
```

第一条 Python 命令将当前项目及九项依赖的构建目录、Lake 配置缓存移入本树 `.scratch/before-clean-*`，确认没有留用的项目或依赖 olean，再以 `lake --no-cache --rehash --reconfigure build Bridge` 从源码编译整个导入闭包。旧构建保留，需预留磁盘空间。`--rebuild-paper` 还需要[冻结稿的 TeX 环境](../source/README.md)，在临时副本中重编并逐字节比较 PDF。没有这个环境时可省略此选项，清单哈希、PDF 哈希和页数检查仍会执行。其余命令分别核对独立陈述、补充包算例、命令行判定器、导出的证明项和已保存的验证记录。导出检查使用官方 Linux 工具链附带的六个检查器，也可以用[单独的导出文件](records/README.md#导出证明的独立核验)复核。

以下命令各自独立，按复核范围选用。

```sh
python3 -B check.py --clean --per-module
python3 -B check.py
lake --no-cache env lean Audit.lean
lake --no-cache env lean Smoke.lean
```

第一条只重建本项目和随附外部源码，并逐模块重放。第二条做增量构建。两者都检查冻结件、锁文件、本地源码清单、实际证明依赖、公理集合、布尔回归、联合重放和空环境重放。最后两条在构建后单独显示公理与测试结果。检查脚本失败时以非零状态退出。

## 对应版本和范围

任务指定的 [Zenodo 版本](https://doi.org/10.5281/zenodo.25454345) 对应本树冻结件。定理以本地字节为准，未另取远端 PDF。分支为 `lean/theorem-1-3-v1.1.0`，冻结基点为 `866a85e06625c326592e82b219bcfdd37d5bf9af`。

| 对象 | SHA-256 |
|---|---|
| 26 页 PDF | `b2c9f4891f267b538d0cf65ba5810a31dec57a29be96ee4f9912a7b16afc0a01` |
| 冻结清单 SHA256SUMS，60 项 | `ee3b49e0ea9fb7d2b9bd1fbc04db968c0946383eda26fdcfc6fd00542203c52d` |
| 本地证明与检查源码清单 | `13759d65a8e5056822134b4911f3a6edf640eb48c6d10a9dd55b167ffe91b473` |

范围为定理 1.3 及所需论证，包括附录 **第 A.2 节**的两次高度变换。第 24 页另有**推论 A.2**，涉及两个指定盒的分离承诺，属于独立结论。这里没有主张证明该推论、定理 1.4 或命题 5.2。补充包独立复跑的结果见 [supplement.txt](records/supplement.txt)，主证明不依赖其中的假设或测试。
