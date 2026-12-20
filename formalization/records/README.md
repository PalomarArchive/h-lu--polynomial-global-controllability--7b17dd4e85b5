# 核验记录

定理和逐条对应关系见[项目说明](../README.md)与[覆盖矩阵](../COVERAGE.md)。以下路径均在本地，检查不需要 GitHub Actions。

## 本次构建

2026-12-20 UTC 在 Linux x86-64 上使用 Lean 4.36.0，提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。清理项目和依赖构建目录后，Lake 完成 18,598 项作业。根模块可达的 174 个模块包括 104 个本项目模块和 70 个随附外部模块。九个锁定依赖全部核对了版本。Mathlib 编译出 8,713 个模块。Cli 在锁文件中，实际导入闭包没有使用它。

| 检查 | 结果 |
|---|---|
| 冻结稿 | 60 项哈希通过，三遍 TeX 重编的 26 页 PDF 与指定文件逐字节相同。 |
| 项目公理和执行 | 372 条公理查询、44 项执行测试通过。另有 38 条从冻结算例生成的等式及辅助结果单独核对。 |
| 联合重放 | 5,039 条本地逻辑声明通过，包括随附外部源码。 |
| 空环境重放 | 计入传递依赖的 67,947 条逻辑声明逐项匹配，公理仅有 `propext`、`Classical.choice`、`Quot.sound`。 |
| 单独重放 | 除根模块外的 173 个模块分别在新进程执行 LeanChecker，全部通过。 |
| 独立表述 | 17 个定义在仅有 Mathlib 和导入项目后打印结果相同。另核对 3 条公理报告。 |
| 导出证明 | 413 个具名定理及其依赖交给六个检查器，六次均返回成功。 |
| [命令行判定器](Query.lean) | [11 次调用](queries.txt) 覆盖两类编码、两种时间、三种证书写法及四种退出状态。用 [check_queries.py](check_queries.py) 可复跑。 |

原始构建日志中有 104 条警告，均定位在 `Vendor/`。其中 Hilbert10 有 88 条导入方式提示和 13 条无用策略提示，FixedPointTheorems 有 3 条旧名称提示。警告按日志出现次数统计，保留在原始记录里。

预检使用接手时的依赖编译件，传递闭包有 67,946 项。对照依赖图，多出的一项来自 Mathlib 的 `Nat.Partrec.Code.evaln_mono._f`。从源码重建后，闭包少了 `Option.map_eq_some_iff._simp_1`，增加了该证明的两个私有化简引理 `_simp_1_20` 和 `_simp_1_21`。本地声明的直接依赖没有变化。用两次从源码重建的依赖分别检查同一套 174 个模块，67,947 项的名称、类型指纹和直接依赖一致。验收以从源码构建及空环境逐项重放为准。

## 三种复核

在工作树根目录运行下列命令。第一组只核对保留的字节和输出记录。它不调用 Lean，不触发编译，也不修改记录。

```sh
cd formalization
python3 -B records/check_records.py
sha256sum --check records/sources.sha256
sha256sum --check records/artifacts.sha256
```

第二组直接向本地 Lean 查询声明和公理，运行布尔程序及补充包的逐式对照。先保证导入模块已编译。

```sh
lake --no-cache env lean Audit.lean
lake --no-cache env lean Smoke.lean
lake --no-cache env lean ReuseProbe.lean
lake --no-cache env lean ExternalProbe.lean
python3 -B records/check_statement.py
python3 -B records/check_examples.py
```

第三组重做完整核验。上面和下面的命令都从 `formalization/` 执行，只有第一组开头需切换目录。日志写到新文件，保留原始核验记录。

```sh
python3 -B check.py --clean-deps --rebuild-paper --per-module > rerun.log 2>&1
tail -n 10 rerun.log
```

运行环境和较快的选项见[本地复跑](../README.md)。完整检查核对 Lean 工具链、Lake 锁文件、九个依赖的本地 Git 检出、外部移植、旧副本和本次源码。然后将已有项目、依赖构建树及 Lake 配置缓存移到本树 `.scratch/`，在没有旧 olean 的情况下构建。日志中的作业号、耗时、临时目录、并行顺序可以变化。验收应检查退出状态和最后一行的成功摘要。重编 TeX 在临时副本进行。

## 离线复跑包

在保有九个源码检出的树中，从 `formalization/` 运行 `python3 -B records/offline.py pack`。命令先核对已存记录，再在本树的 `.scratch/verified-174/` 生成带哈希前缀的压缩包并打印完整 SHA-256。包内有冻结清单及其 60 个文件、两份核验清单及所列文件、九份依赖对象包及各自的 SHA-256。每份依赖只取锁定提交、该提交的目录和文件对象。原 Git 配置、历史父提交、开发临时文件、预编译产物和工具链均不打包。本地备份沿用各来源的使用与再许可限制。

先比对压缩包的 SHA-256，再解到空目录，进入 `theorem-1-3-v1.1.0/formalization/`。本机需有[项目说明](../README.md#本地复跑)列出的工具。以下命令从包中还原源码并重新证明和检查。

```sh
python3 -B records/offline.py restore
python3 -B check.py --clean-deps --rebuild-paper --per-module
python3 -B records/check_statement.py
python3 -B records/check_examples.py
python3 -B records/check_queries.py
python3 -B records/check_kernels.py
python3 -B records/check_records.py
```

[恢复脚本](offline.py) 禁止 Git 网络协议，在新目录写入单个提交的浅检出，并执行 `git fsck --full --strict`。依赖的来源地址取自锁文件，供 Lake 核对。遇到已有检出，只验证其版本和洁净状态。开发时逐项比对了恢复后的 10,384 个受跟踪路径、文件模式及内容，包括 batteries 的相对符号链接。没有本地 TeX 环境时可省略 `--rebuild-paper`。

## 如何核对证据

[verification.txt](../verification.txt) 是完整命令的原始合并输出。以下五个文件直接取自其中连续的文本块。[check_records.py](check_records.py) 逐字节复核提取内容，对照源码清单和 `Audit.lean` 中的全部公理查询，再检查逐模块覆盖、重放计数及结束状态。

| 记录 | 读法 |
|---|---|
| [statement.txt](statement.txt) | [根声明](statement.txt#L104)、[编译场公式](statement.txt#L347)、[严格分点版](statement.txt#L504)、[联合秩](statement.txt#L526)、[有限有理盒](statement.txt#L566)、[统一编译程序](statement.txt#L646)。保留 Lean 实际打印的隐参数和量词顺序。 |
| [axioms.txt](axioms.txt) | 逐条 `#print axioms`，最后是两种形式的分类和根定理。只允许 `propext`、`Classical.choice` 和 `Quot.sound` 的子集。 |
| [smoke.txt](smoke.txt) | 输入码判定、带符号编译、搜索、严格不等式、证书解码和短证书的肯定与否定算例。括号里是实际布尔值，只有与预期相符才记录 OK。 |
| [replay.txt](replay.txt) | 逐个列出被排除的编译器辅助实现，报告共同公理集、实际依赖路径、联合重放及空环境比对。 |
| [modules.txt](modules.txt) | 非根模块逐个调用 `leanchecker --verbose` 所得的原始输出。根模块在联合重放和空环境重放中检查。 |

[Replay.lean](../Replay.lean) 读入包括私有部分的 olean，拒绝本地新增公理。它从项目外部的导入环境出发重放全部本地逻辑声明，追踪每个声明的常量依赖，再把这些依赖和本地声明一起交给空内核环境。每个条目均与重放结果比较，包含定理的证明项。重建商类型时由 `Quot` 自动生成 `Quot.mk`、`Quot.lift` 和 `Quot.ind`，生成后仍逐项比较。

重放范围遵从 Lean 的逻辑声明语义。编译器生成的 17 项递归实现和 2 项构造子编号实现只用于执行。脚本按完整名称检查这 19 项，并拒绝任何逻辑声明依赖它们。与基础环境重复的自动生成声明 `MeasureTheory.Measure.addHaar.congr_simp` 通过全条目相等性检查。执行测试另由 [Smoke.lean](../Smoke.lean) 完成。

## 从原文独立阅读结论

[PaperCheck.lean](PaperCheck.lean) 在前 73 行给出一个不使用项目定义的陈述。[check_statement.py](check_statement.py) 先从导入路径去除本地构建目录，仅用 Mathlib 编译这部分，再导入 Bridge 编译全文件，比较 [17 个定义的实际打印结果](paper-check.txt)。[validity](PaperCheck.lean#L74) 证明两种语法的有效性可判定，[last_coordinate](PaperCheck.lean#L77) 把末坐标向量公式改写成逐坐标分支。最后的 [theorem_1_3](PaperCheck.lean#L87) 从严格分点版直接导出全部八项。这里独立核对的是陈述及其与项目定义的对应关系，数学证明沿用项目内核验过的结果。

## 导出证明的独立核验

[check_kernels.py](check_kernels.py) 先编译上面的独立表述和下面的算例，再用 Lean 4.36.0 的 `leanexport` 导出三份输入中所有公理查询所指的定理，连同证明及其依赖。它按名称逐项要求 372 + 3 + 38 = 413 个目标均为带证明体的定理，逐一检查公理的名字。检查器只接收导出文件，运行时不加载项目的 olean。工具和导出的 SHA-256、各次退出结果见[核验日志](kernels.txt)。

在已有构建的 `formalization/` 目录，下面的命令从当前源码与构建产物生成导出，检查通过后保留压缩文件。省略 `--save-export` 也会重做导出和全部检查。

```sh
python3 -B records/check_kernels.py --save-export
```

单独保存的文件解压后的 SHA-256 为 `cc12d02c015d96c46a2dff2a85239a9cea4aba58b1ee69ce0447c62f0d7b24e4`。若已取得这份压缩文件，可在解开的源码包根下进入 `formalization/`，把该文件放在其 `.scratch/` 中后运行下列命令。这种模式校验导出文件与记录的哈希，只需要本机的相同工具链、Python 和 pdfinfo。它不依赖项目构建或 Mathlib 检出。要验证从源码生成导出的过程，请用上一条命令。

```sh
python3 -B records/check_kernels.py --from-export .scratch/theorem-1-3-cc12d02c015d.ndjson.gz
```

六个程序分别是 `nanoda_bin`、`leanchecker`、`leanchecker-paranoid`、`con-ron`、`con-leche` 和 `lean4lean`。每一个都先接受 `Nat.succ_ne_zero` 的原始小导出，再拒绝把最后一项证明替换为命题本身的临时副本。后者仍能解析，但给出的项类型为 Prop，无法证明所需命题。正式导出与这对测试文件分开，送检前后核对同一份正式文件的哈希。全程使用本机工具链中的可执行文件。

三种计数应分别读。上面的 67,947 项来自所有项目逻辑声明及其依赖。导出从 413 个具名定理出发，包含两个独立检查文件，展开归纳类型的构造子和递归子后共有 67,201 项。文件中有 64,911 条声明记录，其中四条属于商类型。把四条合为一次商类型声明得到 64,908，单独计其余记录得到 64,907，分别对应 `lean4lean` 和两个 `con-*` 程序的输出。后两者还报告对 `Lean.Syntax` 在进程内生成并检查了 30 条记录，未计入导出文件记录数。

## 从冻结 JSON 生成的附加检查

[check_examples.py](check_examples.py) 先核对冻结发布件，再调用原补充包的有符号编译器。它把有限系数展开成关于任意实变量的等式，交给 Lean 证明。可以检查[生成的完整 Lean 输入](examples.lean.txt)和[38 条附加公理报告](examples.txt)。这组输入只作交叉检查，主证明没有导入它。重新生成和独立检查的命令如下。

```sh
python3 -B records/check_examples.py --emit | cmp - records/examples.lean.txt
lake --no-cache env lean --stdin < records/examples.lean.txt
```

按 `negative-projection`、`unbounded`、`bounded`、`empty` 排列，后缀 0 到 3 标记四个算例。四个整系数输出都与发布件的 JSON 解析结果一致。另有 `unbounded` 的三个中间阶段文件，也逐个比对。其余算例的中间系数用冻结程序重算。

| 声明 | 实际核对的范围 |
|---|---|
| `matrix_i`、`constant_i` | 36 个齐次矩阵条目和 4 个 K 值。 |
| `base_i`、`height_i`、`pullback_i` | 40 行原系统和每个算例的两次高度回代。 |
| `affine_i`、`grouping_zero` | 128 行二次多输入系统。每例 6 个 ζ 分量按两种提取次序的显式差量比较，并证明差量与 (x,u) 的内积为零。 |
| `cut_order`、`re_shift`、`im_shift`、`re_rot`、`im_rot`、`scalar_i` | 实虚部交错、平移和旋转。以补充包命名的 22 个输入的次序验证其从二次多输入场到单输入场的 220 行系数等式。 |
| `integer_i` | 220 行清分母和高度归一化恒等式。时间因子为正，末项仅为标量输入。 |

这些是四个有限算例的代数检查。[覆盖矩阵](../COVERAGE.md) 另述统一编译器、实轨迹及两种序列化的区别。

## 版本、来源和独立回归

| 文件 | 范围 |
|---|---|
| [sources.sha256](sources.sha256) | 根文件、全部子模块、导入的外部源码及许可证、探针、审计和检查程序、工具链与清单、移植记录。 |
| [artifacts.sha256](artifacts.sha256) | 说明、完整日志、上面的源码清单和核验记录。清单不列自身。 |
| [frozen.txt](frozen.txt) | 60 个冻结文件、三遍 TeX 编译、页数和 PDF 字节比较。 |
| [supplement.txt](supplement.txt) | 在本工作树内的独立临时副本上复跑冻结补充包及 `checks/finite.py`、`checks/pullback.py`。Lean 4.33.0 仅用于补充包。 |
| [legacy.sha256](legacy.sha256)、[legacy-build.txt](legacy-build.txt)、[legacy/](legacy/) | 接手时的 35 个子模块及三个根目录 Lean 文件。原始根文件连同当时的说明、脚本和输出单独保存。旧哈希中不含斜杠的三个名字从 `records/legacy/` 读，其余从 `formalization/` 读。 |
| [reuse-probe.txt](reuse-probe.txt)、[external-probe.txt](external-probe.txt) | 锁定的 Mathlib 接口及外部 DPRM、Sard 和 Brouwer 试编。 |
| [vendor.sha256](vendor.sha256)、[vendor-blobs.txt](vendor-blobs.txt)、[port.diff](port.diff)、[upstream/](upstream/) | 外部源码的上游及本地哈希、原始 Git blob 编号、两处移植差异与原版文本。固定提交和许可见[复用审计](../REUSE.md)。 |

`sources.sha256` 仅纳入送检源码。`.scratch/` 放置开发试验、临时复本、旧构建备份与复跑过程日志，均不在最终导入路径内。`.lake/packages/` 中的外部依赖由 [lake-manifest.json](../lake-manifest.json) 的精确提交另行锁定。文中 SHA-256 标识本地字节，不提供来源方的数字签名。
