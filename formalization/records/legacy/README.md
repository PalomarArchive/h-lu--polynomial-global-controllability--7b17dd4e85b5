# 定理 1.3 的 Lean 阶段验收

**定理 1.3 尚未证完。** 本批已证明命题 3.4 的双向等价和五段精确转移，已把式（3.4）推进到输入积分器扩张。另已证明从式（A.6）到整系数二次单输入系统的动态转移定理。两段之间还缺附录 A.2 的两次高度变换。

冻结输入为 [23 页 PDF](../output/pdf/global-controllability.pdf)，SHA-256 为 `90a6955562640e9952888a45155c7fd3d4cea0225445e50931a60e6f1f8e15c8`。本目录是独立 Lake 项目，未导入 `reproduce/lean`。下文省略命名空间 `GC.`。

**验收记录**　[原始输出](verification.txt) 包含构建、9 个依赖的提交号、声明类型、84 项公理打印与 35 个证明模块的逐项重放。冻结版清单的 56 项校验通过。全部本地证明只依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 精确转移的范围

[Multi.integer_bridge](Bridge/Obstruction.lean) 和 [Target.integer_codes](Bridge/Expansion.lean) 对每个有理多输入系统 `S : Multi n m` 给出一个有效的式（1.2）系统码。旧系统为 `g(X) + B(X)w`，漂移次数至多二，输入矩阵为仿射函数。正反两项共用一个新漂移，维数为 `n + 2⌈m/2⌉ + 1`，输入只加到末坐标。

- **正向**　若旧系统满足带时钟的 `NoPatch` 且可在每个给定正时间转移，则新系统对任意完整初末状态、每个给定的 `T > 0` 都有精确轨迹。所有新增坐标均可任取，包括奇数个旧输入时多出的平面分量。控制为有限分段常值，幅值可取有理数，无统一幅值界，各段时长为正实数，总和恰为 `T`。
- **负向**　若旧系统有非空真子集，对每个连续输入下的整段经典解正向不变，则存在一对新状态，对所有 `T ≥ 0` 都无法转移。这里甚至允许任意标量输入，只要求轨迹整段绝对连续且几乎处处满足方程。投影产生连续的有效输入 `C(y−αc)`。这解释了负向所需的旧系统条件，不能只用旧系统的分段常值不可控性。
- **精确性**　[模拟](Bridge/Simulation.lean) 在状态与时间的联合闭包中令 `α=0`、`Cy=w`，以零标量输入保持旧控制段的时长。[开集证明](Bridge/Patch.lean) 在实际反向端点中取最大维局部浸入片，横向的短正时间流会提高维数，故片上各场相切。由满维性得到非空开集，和实际正向端点相交。反排反向词并恢复场的符号，拼接两段实际时长 `t` 与 `T−t`。[折叠证明](Bridge/FoldTangent.lean) 同时导出新系统的切向条件和闭包覆盖。整个推导没有预设新系统的局部可达性。
- **条件边界**　`NoPatch` 对局部 C² 浸入参数化量化，相切指在参数点邻域内取值属于微分的像。采用这一充分条件，未证明它与稿中对光滑嵌入子流形的式（A.1）一般等价。已对式（3.4）及其积分器扩张直接验证。尚未构造该族对应的具体 `Multi` 实例并把这些性质传到它上面。

## 冻结稿编号对照

| 页与编号 | 已通过的声明与范围 | 尚欠 |
| --- | --- | --- |
| 2，定义 1.1，式（1.1）与（1.2） | [Words](Bridge/Words.lean)、[AC](Bridge/AC.lean) 的 `reach_iff_trajectory`，以及 `Target.general_trajectory`、`restricted_trajectory`。整段绝对连续、几乎处处方程与逐段解等价。零时长只允许空词 | 一般可测控制类的等价见下 |
| 2，定义 1.2 | [Hierarchy](Bridge/Hierarchy.lean) 用 `ComputablePred` 与 Mathlib 的可计算多一归约定义 `Pi2`、`Sigma2`、`Complete`。[Targets](Bridge/Targets.lean) 证明两种码的有效性可计算 | 完备性见下表 |
| 4–7，定理 1.4，引理 2.1，构造 2.2 | [Test.rounding](Bridge/Rounding.lean) 证明式（2.3）推出整数零点和逐坐标误差 ≤ 4/(KR)。[Test.cost_bound](Bridge/Forcing.lean) 证明式（2.8） | 构造 2.2 的独立归约与定理 1.4 |
| 8，引理 3.1 | `Arithmetic.total_complete`、`not_total_complete`、`prefix_re`、`initial_complete` 处理全停机和含端点 0 至 N 的前缀。[Test.Codes.projection_pi](Bridge/Codes.lean) 证明固定形状整数矩阵的式（3.1）属于 Π⁰₂ | 将可枚举关系表示为整数多项式零点投影的 DPRM 定理，统一二次化与专门化的有效归约 |
| 9–11，构造 3.2，引理 3.3，命题 3.4 | [Test.positive](Bridge/Forcing.lean)、[V_deriv、damping、obstruction](Bridge/Damped.lean)、[moving](Bridge/Pieces.lean)、[gain、reset_piece](Bridge/Wait.lean)、[five、proposition_3_4](Bridge/Five.lean) 给出双向等价。五段分别取 γ、c、γ、2c−2γ、c，c=T/4。用指数比较下界在 γ=0 处的连续性选取严格正的 γ | 从任意输入多项式生成该矩阵族的统一编译 |
| 11–14，式（4.1）至（4.5） | [Euler.checked_endpoint](Bridge/Euler.lean) 从顶点、局部场界、Lipschitz 界和误差条件证明整段解存在、真端点误差小于 B·3^(kL)/N。[Boxes](Bridge/Boxes.lean) 证明两种紧盒穷尽及给定可靠、局部完备开覆盖时的有限子覆盖归约 | 满秩词、Brouwer 覆盖、证书存在性、区间算术判定与完整编码。误差界本身不推出精确命中 |
| 15–16，引理 5.1，命题 5.2 | `Patch.has_interior` 证明附录需要的正时间内点结论。[rational_prescribed](Bridge/Amplitudes.lean) 处理满足相应条件的标量仿射输入 | 任意符号时长的完整片引理，一般系统更换控制类的等价 |
| 17–18，A.1，式（A.1）至（A.2） | `past_open`、`exact_arrival`、[Adjoin](Bridge/Adjoin.lean)、[Integrator](Bridge/Integrator.lean)。[Test.extended](Bridge/DampedPaths.lean) 已验证实际式（3.4）的输入二次性、光滑性、切向条件、正例及负例 | 尚未证明所有多项式系统的一般扩张命题 |
| 18–19，A.2，式（A.3）至（A.7） | 已有扩张操作和（A.6）的类型 [Multi](Bridge/Rational.lean) | 两次消去高次项，坐标变换、切向和不变集传递，维数计数 |
| 19–22，A.3 至 A.4，式（A.8）至（A.10） | [Reflection](Bridge/Reflection.lean) 在有限参数下处理各半转，极限中反走 X 路径。[Rotations](Bridge/Rotations.lean) 以不同频率的平方消元。最后清分母并双射重标时间和幅值，`Target.restricted_cases` 同时覆盖两种时间 | 折叠给出有效码存在性，尚无机器指标到该码的可计算函数。另未证推论 A.1 的固定盒分离 |

整数矩阵用齐次坐标表示，`solution` 要求 `k 0 = 1`，其余坐标为原整数元。纸面指定的坐标取 `r = 1`、`d ≥ 1`。一般系统用每行的有限单项式表编码，重复下标表示指数，分母为正。二次漂移码的单项式只含至多两个状态因子。`Target.encode_drift` 与 `decode_drift` 已核对这一语法和整系数次数界的两个方向。

## 定理 1.3 的八项结论

[Target.theorem_1_3](Bridge/Targets.lean) 仅定义待证命题。每行都要求可控码 Π⁰₂ 完备、有效码内失败集 Σ⁰₂ 完备。无效码不属于任一侧。受限两行共用同一正维数。

| 目标 | 成功集合 | 失败集合 | 当前进度 |
| --- | --- | --- | --- |
| 一般，普通 | `Global` | 有效且 ¬`Global` | 两项均未闭合 |
| 一般，预定 | `Prescribed` | 有效且 ¬`Prescribed` | 两项均未闭合 |
| 二次单输入，普通 | `Global` | 有效且 ¬`Global` | 已证折叠的两种情形，完备性未闭合 |
| 二次单输入，预定 | `Prescribed` | 有效且 ¬`Prescribed` | 已证折叠的两种情形，完备性未闭合 |

另有无附加证书假设的 [Test.Codes.damped_upper](Bridge/Codes.lean)。对固定形状的全体整数矩阵码，式（3.4）的两种成功集合属于 Π⁰₂，两种失败集合属于 Σ⁰₂。该结果只覆盖此四次系统族。

## 复跑

Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。工具链、直接与间接依赖分别见 [lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml)、[lake-manifest.json](lake-manifest.json)。本次复用了锁定版本的本地依赖和 Mathlib 构建缓存，移开本项目的构建目录后重编译。未测试联网下载。若从无依赖缓存的副本开始，可在项目目录按锁文件运行 `lake exe cache get`。

Mathlib 的 `IsPicardLindelof` 给出局部解和初值估计，[Flow](Bridge/Flow.lean) 用有限分段把估计延到已有轨迹的终时，并在紧集上应用 `ODE_solution_unique_of_mem_Icc_right`。[Path](Bridge/Path.lean) 在连续曲线空间用逆函数定理得到局部光滑端点映射。[Euler](Bridge/Euler.lean) 单独验证 `dist_le_of_approx_trajectories_ODE` 所需的近似导数残差及原方程有效区域。

从仓库根目录运行下列命令。

```bash
sha256sum --check --quiet SHA256SUMS
cd formalization
python3 -B check.py
```

[check.py](check.py) 复核 PDF、源码、依赖提交，执行 `lake build` 和 `lake env lean Audit.lean`，核对 [Audit.lean](Audit.lean) 中具名声明的公理输出，并逐模块运行 Lean 内核重放。单独查看折叠结论可运行 `lake env leanchecker --verbose Bridge.Obstruction`。重放基于各模块的导入环境，未从空环境重验全部 Mathlib。

直接执行整库命令 `lake env leanchecker --verbose Bridge` 在本机以 139 退出，单线程复测相同。逐模块命令均成功。另用 [Replay.lean](Replay.lean) 调用 Lean 4.36 的 `Kernel.Environment.replay`，在只含外部导入的环境中合并重放全部 807 条本地逻辑声明，并沿证明体追踪公理。读取的 810 条目中有 3 个编译器生成的 `_unsafe_rec` 辅助项，按内核重放规则排除并逐名打印。
