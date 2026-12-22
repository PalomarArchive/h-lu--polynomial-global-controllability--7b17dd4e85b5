# 定理 1.3 的逐项覆盖

页码取自[冻结 PDF](../output/pdf/global-controllability.pdf)。[根声明](Bridge.lean#L14) 为 `GC.theorem_1_3`。下表单项及编译器的命名空间为 `GC.Target`。下文省去共同前缀 `GC.`。本文件说明证明与原文的对应关系，可用[公理查询](Audit.lean)及[检查记录](records/README.md)核对。

## 四组八项

每行左列的集合是“有效且具有性质”，右列是“有效且没有该性质”。两列的每一项同时包含所属层级和对该层级全部集合的多一困难性。

| 第 2 页系统和时间 | 可控 Π⁰₂ 完备 | 失败 Σ⁰₂ 完备 | 判定器与归约输出 |
|---|---|---|---|
| (1.1)  自由时间 | [general_free_pi2](Bridge/Classification.lean#L119) | [general_free_failure_sigma2](Bridge/Classification.lean#L121) | `generalTest false`，第二输出 |
| (1.1)  每个预定正时间 | [general_timed_pi2](Bridge/Classification.lean#L123) | [general_timed_failure_sigma2](Bridge/Classification.lean#L125) | `generalTest true`，第二输出 |
| (1.2)  自由时间 | [scalar_free_pi2](Bridge/Classification.lean#L127) | [scalar_free_failure_sigma2](Bridge/Classification.lean#L130) | `scalarTest kStar false`，第一输出 |
| (1.2)  每个预定正时间 | [scalar_timed_pi2](Bridge/Classification.lean#L133) | [scalar_timed_failure_sigma2](Bridge/Classification.lean#L136) | `scalarTest kStar true`，第一输出 |

[合取证明](Bridge/Classification.lean#L107) 使用同一个 `kStar`。根声明只在四个受限项之前绑定一次 `∃ k : ℕ, 0 < k+1 ∧ …`，把维数放在系统编号、目标点和时间量词之外。[维数计算](Bridge/Classification.lean#L71) 与第 21、24 页一致。[归约的两个输出](Bridge/Programs.lean) 满足第二个等于第一个的 `includeCode`。对任一源谓词，两种时间规格共用同一对输出。

## 定义和量词

| 论文要求 | Lean 定义和证明 | 核对点 |
|---|---|---|
| (1.1) 有限的有理多项式描述 | [Targets](Bridge/Targets.lean) 的 `System`、`valid`、`inputOK`、`field`，[GeneralSyntax](Bridge/GeneralSyntax.lean) 与 [general_syntax](Bridge/DriftSyntax.lean#L85) | n、m 正，恰有 n 行。整数分子、正分母，两个索引表分别表示状态与输入，重复为幂，空积为 1。与 `MvPolynomial (Fin n ⊕ Fin m) ℚ` 的逐行求值双向对应。无次数限制。 |
| (1.2) 固定漂移格式 | [scalar_syntax](Bridge/DriftSyntax.lean#L69)、[scalar_polynomial](Bridge/Programs.lean) | `Drift` 每项至多两个状态因子。与总次数 ≤ 2 的 `MvPolynomial (Fin (k+1)) ℤ` 双向对应。常数、一次、平方和混合项均允许。标量实输入只加在最后一行，系数恰为 1。 |
| 有效码内取反 | [Targets](Bridge/Targets.lean) 的 `valid_rec`、`drift_rec`、`classification`，[Boxes](Bridge/Boxes.lean) 的 `restricted_upper` 与 [Include](Bridge/Include.lean) 的 `classify` | 解码和有效性判定原始递归。非法码不进入任一集合。归约的每个输出码都有效。 |
| 定义 1.1 的控制 | [Words](Bridge/Words.lean#L61)、[AC](Bridge/AC.lean) 的 `Word`、`Run`、`Plays`、`AEFlow`、`Trajectory` | 有限列表，元素顺序为幅值、时长。实幅无统一界，正实段长，切换点取值不影响几乎处处方程。轨迹是整个区间上的一条绝对连续曲线，端点为等式。 |
| 整段语义和零时长 | [reach_iff_trajectory](Bridge/AC.lean)、[Expansion](Bridge/Expansion.lean) 的 `Target.general_trajectory`、`Target.restricted_trajectory`，[BoxGuarantees](Bridge/BoxGuarantees.lean) 的 `Plays.zero_iff`、`Trajectory.nonneg`、`trajectory_zero_iff` | 两个方向均证明。拼接时控制有限段的 Lipschitz 常数，反向由绝对连续性与积分恢复逐段方程。零时长只允许空词，状态不变。 |
| 自由与预定时间 | [FreeAC、TimedAC](Bridge/Classification.lean#L77) | `∀ p q, ∃ T ≥ 0, Trajectory F p T q` 及 `∀ p q, ∀ T > 0, Trajectory F p T q`。每次都要求全状态精确命中。 |
| 定义 1.2 | [Hierarchy](Bridge/Hierarchy.lean) 的 `Arithmetic.Pi2`、`Sigma2`、`Complete` | 矩阵为三元组上的 `ComputablePred`。Σ⁰₂ 由补集定义。困难性使用 Mathlib `ManyOneReducible` 即 `≤₀`，其中有全域 `Computable` 和逐输入双向等价。 |

### 分点形式的独立核对

[Partition](Bridge/Partition.lean) 的 `Frozen.Control` 显式量化自然数 k、严格递增的 `Fin (k+1) → ℝ` 和幅值向量 `Fin k → U`。第一分点为 0，最后分点为 T。切换点取右段幅值，末端取最后一段幅值。k = 0 时没有幅值，T 必须为 0。`control_of_plays` 只改动零测集上的值，`plays_of_control` 逐段作差恢复正时长。`Control.finite`、`Control.bounded` 与 `no_common_bound` 区分每个控制自身有界和控制类没有共同上限。

[steers_iff](Bridge/Partition.lean#L176) 证明 `Frozen.Steers` 与 `Trajectory` 的逐点等价。前者直接使用 `volume.restrict (Icc 0 T)`。[theorem_1_3_partition](Bridge/Frozen.lean#L37) 在这一约定下给出同维数、同量词的八个结论，并附带 `boxTest`、`scalarBoxTest` 的布尔与机器求值规格。

## 第 4 节的上界

这里的证书是为 Lean 证明选用的有限编码。它与补充包中的 JSON 证书采用不同的有理算术和覆盖方式，保证的是相同的整盒精确传送结论。

### 从全局性质得到局部控制族

| 页码 | 声明 | 用途 |
|---|---|---|
| 12–13 | [Analytic](Bridge/Analytic.lean) 的 `Target.field_analytic`、`APaths.flow`，[AnalyticFlow](Bridge/AnalyticFlow.lean) 的 `Segment.astable`、`JointAnalytic.piece`，[Endpoint](Bridge/Endpoint.lean) 的 `family`、`word`、`invertible` | 在连续路径空间上处理多项式代入及局部积分方程。围绕一条已存在的词轨迹建立联合解析性与存在邻域。用反向词取得初态微分的可逆性。没有假定多项式流在所有参数处存在。 |
| 13，式 (4.1) | [regular_point](Bridge/Sard.lean#L44)、[JointAnalytic.append_rank、rank、slice](Bridge/Rank.lean) | 对词长可数并，定义域维数为 r 时用光滑阶数 2(r+1) 得到临界像的统一 Hausdorff 维数上界 n−1/2。含开集的像有正则点。先在中间开集取正则前缀，再接到指定目标的固定后缀。 |
| 13，15–16 | [ordinary_rank、clock_rank](Bridge/BoxGuarantees.lean#L55)、[Clock](Bridge/Clock.lean) 的 `tick`、`stamped_iff`、`timed_cross` | 自由时间是 n 维端点微分满射。预定时间对增广终点联合满射，秩为 n+1。把时钟排在首位，初时为 0，终时为 T，中间开集满足 0 < t < T。两者都给出正词长。求满秩时段长可以变，求最终命中时同时命中时钟。 |
| 13–14，式 (4.2) | [RationalSlice](Bridge/RationalSlice.lean) 的 `rational_slice`，[AffineWord](Bridge/AffineWord.lean) 的 `has_script`、`script_sound`，[Brouwer](Bridge/Brouwer.lean) 的 `Tracks`、`JointAnalytic.brouwer` | 对满射微分取右逆，缩小后用有理仿射系数逼近。对整个闭单位立方体使用同一控制族和正半径 ρ，保证真轨迹存在且终点与 q+ρw 的距离严格小于 ρ。Brouwer 不动点给出终点恰为 q 的一个实参数。 |

[JointRank](Bridge/JointRank.lean) 还把秩直接写成原词参数的导数。[free_endpoint_rank](Bridge/JointRank.lean#L37) 对 Φ 求导。[joint_endpoint_rank](Bridge/JointRank.lean#L60) 在 Φ = q、∑ tᵢ = T 处，对 (Φ, ∑ tᵢ) 的全部时长和幅值参数求导。后者将时钟从首位重排到末位，结论是到状态空间与实数的乘积的满射。`OnDomain` 要求在参数邻域内长度均正、且真实轨迹存在至终点。因而 `finish` 在不存在解处所取的占位值不影响任何秩结论。

### 如何排除有限逃逸

1. [FieldBounds](Bridge/FieldBounds.lean) 中 `scaled_bounds` 用有限系数和半径算出正整数界 K = `cap s R`，同时控制归一化场的大小和 Lipschitz 常数。每段归一为单位时长，分为 N+1 步。盒半径、跟踪半径与这一步的管半径 R 是不同数据。
2. [Euler](Bridge/Euler.lean) 的 `extension`、`whole_arc`、`step` 先对截断场求解，用 Grönwall 估计与相邻顶点的严格余量保证整步留在原场区域。[Scan](Bridge/Scan.lean) 的 `Scan.sound` 逐步构造真解。[RefineWord](Bridge/RefineWord.lean) 的 `recombine` 将细分还原到原词。
3. [EulerTest](Bridge/EulerTest.lean) 的 `pointTest` 对 k 段使用误差上界 K·3^(kK)/(N+1)。要求 R > 1，段长正且小于 R，幅值范数小于 R，全部顶点范数小于 R−1，误差界小于 1，最终残差范数加误差界严格小于 ρ。由 `point_sound` 得真轨迹和严格跟踪。
4. 对逆向完备性，`safe_eventually` 从实际轨迹取足够大的 R 使真顶点都小于 R−3。`scan_complete` 先证明下一数值顶点的余量，才使用局部误差估计。`point_complete` 证明先取充分大的 R，再取充分大的 N 即通过。`point_iff` 合并两个方向。
5. [Examples](Bridge/Examples.lean#L136) 的 `finite_escape`、`escape_rejected` 用第 15 页例 4.1 验证边界情形。当 x₀ > 0 且 u = 0，方程 x′ = x²/4096 + 8u + u³ 无法延续到 4096/x₀。对该单段，任何 R、N 都不能让上述测试通过。其他控制可以产生不同轨迹。

### 有限有理检查和边界覆盖

[SymbolicField](Bridge/SymbolicField.lean) 和 [CompileScan](Bridge/CompileScan.lean) 的 `checks_iff` 把逐点扫描条件编译为有限组严格多项式符号条件。所有系数由[有理数算术](Bridge/Fractions.lean)计算。采用精确分数和显式变差余量，免去确定二进制向外舍入位数。内核已证明的等价覆盖两种时间规格。

令 x 编码外层起终点及所需时间，w 为内层跟踪参数，c 为有理仿射控制族及半径，t 为一对 R、N。所需的顺序为

```text
∀ x ∈ Cube, ∃ c, ∀ w ∈ Cube, ∃ t, Signs (program c t) (mix x w).
```

- [Grid](Bridge/Grid.lean) 的 `mix` 交错两列坐标。每个多项式只读取有限项。网格阶数 k 同时限制坐标索引和网格间距。`grid_near` 覆盖整个闭立方体，包括各维的面。
- [Signs](Bridge/Signs.lean) 的 `Pol.variation` 及 [Margins](Bridge/Margins.lean) 的 `Tight.sound`、`checkAt_iff` 把顶点处大于 `Pol.size p / (k+1)` 的余量推至整个邻域。等号不通过。
- [CompactTest](Bridge/CompactTest.lean) 的 `Nested.uniform` 依次对内外层使用紧性，中间用管状邻域引理保持外层的开性。`passes` 仅遍历有限网格和证书列表。每个外层网格点固定一个 c 覆盖**整个**内层网格，t 可因内层格点而异。`passes_sound`、`passes_complete`、`passes_pr` 分别证明可靠性、完备性和原始递归性。
- [Certificate](Bridge/Certificate.lean) 的 `cert_sound`、`cert_complete`、`certificate_pr` 处理完整自然数证书。[PairBoxes](Bridge/PairBoxes.lean) 的 `realize_pair`、`clock_onto` 覆盖半径 J = j+1 的所有有序点对和闭时间段 [1/J,J]，包括 J = 1 时的单点。
- [Upper](Bridge/Upper.lean) 的 `Cert.ordinary_iff`、`timed_iff` 用 `Boxes.exhaust_pair`、`exhaust_clock` 从各盒恢复全空间。`freeCheck_pr`、`timeCheck_pr` 及 [Verifier](Bridge/Verifier.lean) 给出实际布尔判定器。[general_box、scalar_box](Bridge/BoxGuarantees.lean) 从一次接受推出该盒全部整段绝对连续轨迹。完备性方向从全局性质推出每个盒有证书，没有要求单盒可达性本身蕴含该盒有正则证书。

对表中每一行，[verifier_specs](Bridge/Programs.lean) 同时证明下面两个等价及两种布尔测试的原始递归性。这里 `v` 检查对应语法，`b` 取表中的判定器。

```text
有效(e) ∧   P(e)  ↔  ∀ j, ∃ a, accept v b (e,j,a) = true
有效(e) ∧ ¬ P(e)  ↔  ∃ j, ∀ a, reject v b (e,j,a) = true
```

### 从一份证书读出可用的控制族

[Neighborhoods](Bridge/Neighborhoods.lean) 的 `outer_iff` 把最大范数下的闭球写成逐坐标有理闭区间。[neighborhood](Bridge/Neighborhoods.lean#L98) 保留给定的有理仿射族。对单位立方体内的所有实参数 w，它把起终点处的严格余量推广到一对有理闭盒上。原点对在内部，两盒共用的正有理半径还给出统一误差余量。[supported_nonempty](Bridge/Neighborhoods.lean#L145) 在正维数下排除了空词，即使起点和终点相同。

[checked_covers](Bridge/RationalCover.lean#L124) 证明对每个系统编号和每个盒编号，存在成功证书当且仅当所需集合可由有限多个上述闭盒的内部覆盖。`ordinary_using` 和 `timed_using` 进一步允许限定控制族的集合 S。时钟情形取增广空间中从初时 0 到目标时刻的点对，内部在这个增广空间中取。即使 J = 1，目标时刻只有 1，也仍然成立。

[certificate_with](Bridge/FamilyList.lean#L31) 在正向取出实际证书中所列的族，在反向只用给定集合 S 中的族构造证书。S 是这条等价中的数学限制，通用算法无需调用任意集合的成员判定。[family_hit](Bridge/FamilyList.lean#L64) 由 Brouwer 定理取得该族内精确命中的参数 w。

[general_words](Bridge/RecordedWord.lean#L140) 和 [scalar_words](Bridge/RecordedWord.lean#L152) 对表内四种通用判定器分别保留这个参数和它生成的控制词。[WordTrajectory](Bridge/RecordedWord.lean#L18) 规定这个词的总时长、切换值以外的实控制、整段绝对连续曲线及限制测度下的几乎处处方程。单输入系统用 `embed_field` 逐段读取唯一实分量，时长和曲线均保持不变。[pieces_pr](Bridge/RecordedWord.lean#L73) 给出从证书算得的统一段数上界，即证书中所有族的词长总和。此界依赖于证书，不把第 3 节的五段结论延伸到最终系统。

## 第 3 节的算术下界与多输入系统

### 一次编码整个二元关系

| 页码 | 声明 | 形式化内容 |
|---|---|---|
| 2、10 | [Hierarchy](Bridge/Hierarchy.lean) 的 `Arithmetic.total_complete`、`not_total_complete` | 机器 e 是 `Denumerable.ofNat Nat.Partrec.Code e`。用有界求值的完备性判定停机见证。由可计算三元判定关系构造无界搜索程序，用参数专门化实现归约。 |
| 10，式 (3.2) | `prefix_bound`、`prefix_re`、`unbounded_iff_total` | `Prefix e N` 包括输入 0 到 N 两端。有限个停机计算可取统一步数界。能找到任意大的合格 N 等价于总停机。 |
| 10，引理 3.1 | [DPRM](Bridge/DPRM.lean) 的 `prefix_presentation` | 在 `Fin 2 → ℕ` 上只调用一次 [Hilbert10.REPred.dioph](Vendor/Hilbert10/DPRM.lean) 及 [dioph_iff_exists_fin_mvPolynomial](Vendor/Hilbert10/NormalForm.lean)，同时保留 e、N 两个自由位置。见证元数、系数和次数先于 e 固定。 |
| 6、10 | [Quadratize](Bridge/Quadratize.lean) 的 `Presented.graph`、`has_squares`、`nonneg`，[ProjectionCode](Bridge/ProjectionCode.lean) 的 `represent`、`Q.matrix` | 用四平方和约束所有原自然数位置，包括自由变量和存在见证。对多项式求值图逐门引入整数辅助量，得到有限二次方程，再按 k₀ = 1 齐次化。 |
| 6、10 | `upper_val`、`specialize`、[Effective](Bridge/Effective.lean) 的 `pinCode_prim`、[pinned_prefix](Bridge/DPRM.lean) | 先把混合项合到上三角，随后才用双线性型。第一方程固定机器编号，形如 X₀Xₛ−eX₀²。其左上角为 −e，其余矩阵项在所有输入间固定。编号实现为 `Nat.pair (Nat.pair 0 e) tail`。指定投影的索引值恰为 1。 |
| 10，式 (3.1) | `Quad.Realizes`、`total_of_prefix`、`total_matrices`、`lemma_3_1` | 对每个整数 t 证明 `(∃ k, solution (A e) k ∧ k r = t) ↔ ∃ N : ℕ, t = ↑N ∧ Prefix e N`。由此得到绝对值无界的双向等价，覆盖负整数和空解的边界。由 [Codes](Bridge/Codes.lean) 的 `projection_pi` 给出矩阵问题的上界。 |

这里的 DPRM 是戴维斯、普特南、罗宾逊和马季亚谢维奇的丢番图表示定理。上述专门化只依赖一个已证明存在的固定表示，无须在输入时求解多项式，也无须对每台机器重新选择多项式。

### 从整数坐标到精确控制

- **第 6–7 页，引理 2.1**。[Rounding](Bridge/Rounding.lean) 的 `solution`、`form`、`L`、`K`、`rounding` 分别落实 k₀ = 1、矩阵双线性型、各矩阵绝对系数和与 1 的最大值、K = 100L 和带距离估计的整数恢复。
- **第 10–11 页，构造 3.2 与引理 3.3**。[Forcing](Bridge/Forcing.lean) 的 `loss`、`forcing`、`positive`、`bounded` 和 [Damped](Bridge/Damped.lean) 的 `damped`、`V_deriv` 给出 (3.3)–(3.7)。使用 A = K+1 及指定坐标的平方乘 W(x₀)。每个平面用 `true` 表示第一分量，`false` 表示第二分量。由 F > 0 恢复整数解并控制偏差。若绝对投影有界，则对所有状态和控制都有统一上界 (7B+1)²/4。
- **第 11 页，反向蕴含**。[Damped](Bridge/Damped.lean#L86) 的 `damping` 对整条绝对连续轨迹积分。`obstruction`、`barrier` 给出不可达状态对及前向不变集。只要求投影非无界，因此也包括解集非空、可能有无穷多个解而指定坐标有界的情形。
- **第 11–12 页，命题 3.4**。[Pieces](Bridge/Pieces.lean) 和 [Wait](Bridge/Wait.lean) 构造移动段、驻留段及高度调节段。[five](Bridge/Five.lean#L43) 取 c = T/4，依次用 γ、c、γ、2c−2γ、c，证明各段严格为正、总时长为 T 且所有坐标同时到达。[proposition_3_4](Bridge/Five.lean#L74) 及 `Arithmetic.damped_complete` 同时处理两种时间。五段的结论仅用于 (3.4)。

## 附录 A 的单输入系统

### 第 19–20 页，精确命中和增广

[Patch](Bridge/Patch.lean) 的 `NoPatch` 用具有单射微分的局部 C² 参数化表示 (A.1) 所需的切向条件。`Patch.has_interior` 选最大维参数片，用局部流排除横截方向。[past_open](Bridge/Patch.lean#L164) 构造从目标和时钟 T 出发、总倒退时间小于 T 的非空开集。[exact_arrival](Bridge/Patch.lean#L187) 取开集与实际正向词终点的交点，再反转后半词并拼接。这样得到目标时钟恰为 T 的有限词。

[Integrator](Bridge/Integrator.lean) 的 `ramp`、`simulate`、`noPatch`、`prescribed` 在初值、末值和切换处加入短斜坡。斜坡参数极限用于证明状态与时间的联合闭包条件。通过上段的引理恢复精确到达。[DampedPaths](Bridge/DampedPaths.lean#L205) 的 `Test.extended` 将这些条件逐项用于 (A.2)。[Adjoin](Bridge/Adjoin.lean) 和 [Conjugacy](Bridge/Conjugacy.lean) 依次处理独立控制的新变量和双射坐标变换。`Transfer` 同时保存切向条件、正例的预定时间可达及反例的不变集。

### 第 20–21 页，两次高度变换

| 公式 | Lean 源码与声明 | 对照 |
|---|---|---|
| (A.3)–(A.4) | [Height](Bridge/Height.lean) 的 `left`、`right`、`low`、`middle`、`quartic` | 原输入 (u,v,b,Y) 全部成为状态。三组四次项分别使用 ‖x‖²、x₀² 和 xᵀAⱼY 为右因子。保留 ℓ+2 个 ρ 槽。 |
| (A.5) | `dRight`、`cubic`、`grouped`，[HeightDeriv](Bridge/HeightDeriv.lean) 中的 `right_deriv` | 以固定次序从三次项抽出 x 或 u 分量，按 2D 个坐标分组。每组都有 ζ 槽，系数为零也保留。 |
| (A.6) | `newHeight`、`identity`，[HeightSystem](Bridge/HeightSystem.lean) 的 `aux_transfer`、`shear`、`along`、`conjugate`、`transfer` | 新增方程与高度无关，故把两次代换合成为 H = h₂ + ρ·Q* + ζ·(x,u)。显式给出全空间逆映射，证明正反向所需的 C² 性、逐轨迹链式法则和向量场变换，初末辅助状态均任意。 |
| (A.6)–(A.7) | [HeightRows](Bridge/HeightRows.lean)、[CubicRows](Bridge/CubicRows.lean)、[Flatten](Bridge/Flatten.lean)、[HeightCompiler](Bridge/HeightCompiler.lean) 的 `rows_ok`、`flattened`、`dimensions`、`scalar_dimension`、`compile` | 逐行控制漂移次数 ≤ 2、输入系数次数 ≤ 1。用线性同构展开乘积，h₂ 沿用原高度的位置。证明 n = 9D+ℓ+4，m = 6D+ℓ+3，最后为 n+2⌈m/2⌉+1 维。 |

### 第 22–25 页，旋转、精确化与整系数

| 步骤 | 证明位置 | 核对点 |
|---|---|---|
| (A.8) | [Rotations](Bridge/Rotations.lean)、[Coordinates](Bridge/Coordinates.lean)、[UniformFold](Bridge/UniformFold.lean) 的 `Target.rotate` | 取 p = ⌈m/2⌉ 个平面。按实部、虚部交错，取前 m 个分量，奇数 m 也满射。正奇数频率，Ωc = −β，半周同时取负。α 在最后，输入只进入 α′。 |
| (A.9)–(A.10) | [Fold](Bridge/Fold.lean) 的 `Plant.reset`、`positive`，[Reflection](Bridge/Reflection.lean) 的 `retrace`、`reflection`、`beta_mem` | 在联合闭包中重设 α、沿 β 正向平移。四段旋转的极限中最后一段逆向重走此前的 X 路径，消去 X 位移，得到反射，继而得到反向平移。 |
| 任意平移及模拟 | `Plant.omega_positive`、`Rotations.total`、[Simulation](Bridge/Simulation.lean) 的 `all_directions`、`lift_reach`、`joint_density` | 在不同的 −ωⱼ² 上用拉格朗日消元分离平面，作用与原文的范德蒙德论证相同。在闭包中逐段模拟多输入词，保持各段时长，末端可调所有附加坐标。 |
| 从联合闭包恢复精确词 | [Tangent](Bridge/Tangent.lean)、[FoldTangent](Bridge/FoldTangent.lean) 的 `beta_axis`、`omega_axis`、`fold_noPatch`、`exact_fold`，[Integer](Bridge/Integer.lean) 的 `Multi.fold_positive` | 验证沿 α 及平面方向的切向微分，推到所有平面方向，再投影到增广基系统。应用 `exact_arrival`，得到每个指定正时间的实际单输入词。 |
| 反例的实际输入 | [Obstruction](Bridge/Obstruction.lean) 的 `AnyTransfer`、`Multi.actual_cont`、`projection`、`no_transfer` | 最后一级输入可以任意，只要存在整段绝对连续且几乎处处解方程的轨迹。投影到基系统的控制 C(y−αc) 连续，足以应用 `Barrier`。反例给出一对状态在所有非负时间均不可达，不需要把投影控制当作分段常值。 |
| 清分母与时间 | [Param](Bridge/Param.lean) 的 `Target.uniform_drift`、[Integer](Bridge/Integer.lean#L74) 的 `scaled_field`、`scaled_equiv`、[Scale](Bridge/Scale.lean) 的 `time_properties` | 对整族选同一正整数 b 清分母。时间乘 b，输入按 b 同步变换，正实时间双射，末方向系数仍为 1。定理 1.3 不需为推论 A.2 的两个指定盒另行平移缩放高度。 |

## 从机器编号到两种码

1. [Template](Bridge/Template.lean) 明确给出有限整数指令及求值器。指令为常数、−e、加、乘、绝对值和自然数最大值。`Formula.Emits` 证明生成的程序在任意已有栈上正确压入一个结果。`instantiate_pr` 证明表和机器编号上的联合原始递归性。
2. [Lower](Bridge/Lower.lean) 的 `total_reduction` 用 `pinned_prefix` 和 `Height.compile` 证明存在一个表，同时满足 `FollowsPaper` 和 `Implements`。[Classification](Bridge/Classification.lean#L41) 中 `template_spec`、`reduction_spec`、`reduction_formula`、`template_length` 确认所选表满足全部条件。对每个 e、u、x，解码场等于 b 倍 (A.8) 的零输入漂移加末坐标输入。b、d、ℓ、投影位置、表和固定矩阵部分都在 e 之前绑定。
3. [Instantiate](Bridge/Instantiate.lean) 的 `compilePair_prim`、[Include](Bridge/Include.lean) 的 `include_valid`、`include_free`、`include_timed` 证明两种码的联合计算和语义保持。`hard_both` 把有效性与正反归约一起带入四个目标。
4. [Search](Bridge/Search.lean) 的 `Decides` 对输入三元组要求判定机总停机，以 0 表示肯定。由任意 `ComputablePred` 得到 `decision_code`。`search_dom`、`machine_iff`、`compileSearch_pr` 验证生成机器的搜索语义及编译器的总性。无界搜索发生在生成的机器运行时。
5. [Programs](Bridge/Programs.lean) 的 `pair_spec`、`search_spec`、`uniform_reductions`、`total_programs`、`simultaneous_programs` 和 `simultaneous_failure_programs` 给出程序的实际 `eval` 等式及全部性质。固定表通过 `Classical.choose` 从已证存在性选取，未输出其数值展开。这一选择不依赖输入，无额外的有效编码假设。
6. [Compiler](Bridge/Compiler.lean#L55) 的 `Frozen.one_compiler` 把所有数据写入同一存在命题。先取 d、ℓ、表 t、程序 c 和 g，再对所有 a、e 给出两次 `eval (Nat.pair a e)` 的停机值。两种输出始终满足 [Outputs](Bridge/Compiler.lean#L32) 对搜索机总性的规格。若编号 a 判定 R，搜索机总性恰为 ∀ i ∃ j R(e,i,j)。在否定情形，`embed_obstruction` 还将排除任意实输入的状态对搬到一般系统语法。这里的全称规格独立于 `templateStar` 这个具体选择的名称。

## 交叉检查

- [Examples](Bridge/Examples.lean) 的 `integrator_certificates` 证明积分器在两种规格的每个盒都有证书。`asymmetric_certificates` 证明 x′ = 1−u² 自由时间每盒都有证书，但预定时间首盒所有证书均拒绝。从 −1 到 1 在 T = 1 时违反速度上界。
- [compiled_examples](Bridge/SignedExamples.lean#L88) 用同一原始递归编译器及正整数清分母系数处理补充包的四个二元单方程。采用 [homogenize](../reproduce/code/reduction.py#L98) 的上三角齐次化约定。对每个编码这些矩阵的自然数，证明编译后 55 维系统的下列性质。比较的是方程、场公式及可达性，不要求 Lean 和 Python 具有相同的序列化字节。

| 冻结输入 | 对 k₁ 投影的核验 | 55 维单输入系统 |
|---|---|---|
| [negative-projection](../reproduce/code/negative-projection.json) | k₁ = −k₂²，恒非正，绝对值无界 | 每对状态在每个预定正时间精确可达 |
| [unbounded](../reproduce/code/examples/unbounded.json) | k₁ = k₂²，绝对值无界 | 同上 |
| [bounded](../reproduce/code/examples/bounded.json) | k₁ = 3，k₂ 可取每个整数 | 有状态对在所有非负时间均不可达 |
| [empty](../reproduce/code/examples/empty.json) | k₁² + k₂² + 1 = 0 无整数解 | 同上 |

- [Smoke](Smoke.lean) 运行小规模编码、编译、搜索、严格不等式和无效码的测试。所用小表表示 x′ = −e + u，供核对两个解码器。
- [冻结补充包](records/supplement.txt) 另测具体 JSON、例 4.1 的重叠盒、退化时钟区间、奇数输入的高度回代。主定理的证明依赖由 [Replay](Replay.lean) 直接从内核声明核查。

### 与冻结补充包的系数对照

[附加核验](records/check_examples.py) 从冻结的有符号编译器读出四组系数，以[实际生成的 Lean 定理](records/examples.lean.txt)逐项验证。基础系统每行对任意实变量完全相符。论文第 A.2 节允许固定三次项的提取次序。[Lean 分组](Bridge/Height.lean#L59) 从 13x₁²x₀ 抽取 x₁，从含 xᵢuᵢ 的两类项抽取 xᵢ。[补充包分组](../reproduce/code/reduction.py#L244) 取排序后第一个允许的因子，分别为 x₀ 和 uᵢ。因而辅助方程的六个 ζ 分量有所不同，其余 26 行逐行相同。

具体地，记 D₀ = ρ₀+ρ₁，D₁ = D₂ = ρ₀。补充包与 Lean 的 ζ 导数之差在 x 槽为 (13x₁², −13x₁x₀, 0) + (2Dᵢuᵢ)ᵢ，在 u 槽为 (−2Dᵢxᵢ)ᵢ。`grouping_zero` 证明该差与 (x,u) 的内积恒为零，这正是回代到高度方程需要的等式。它不要求两套辅助状态的轨迹相同。

补充包的旋转按命名输入次序配对，Lean 的 `Flat.pi` 可使用任意固定的有限坐标枚举。附加检查在补充包次序下验证全部旋转方程，并复核其为分离指定盒而使用的高度归一化和整数时间因子。四例分别取 (高度系数, 时间因子) 为 (19, 276441165)、(19, 276441165)、(21, 101846745)、(20, 58198140)。定理 1.3 的统一构造使用固定的坐标枚举和整族共用的清分母系数，所需的场等式是 `Target.reduction_formula`。没有把两套编译器的逐字节输出相同性作为前提。

## 可直接运行的短证书

[DirectBounds](Bridge/DirectBounds.lean) 和 [Direct](Bridge/Direct.lean) 还给出一条只用四个自然数的充分条件，可在普通机器上实际运行正例。[BoxTest](Bridge/BoxTest.lean) 将两种证书用自然数配对编码。标签 0 使用短证书，其余标签沿用第 4 节的通用证书。`boxTest_cover` 保留通用证书的每个结果，`box_specs` 对合并判定器重证四组等价。短证书单独不主张完备。

设实际盒半径为 J，预定时间模式取 H = J，自由时间取 H = 1。证书 (R,M,a,E) 给出管半径、输入幅度、对角线性项系数和余项界。检查输入数至少等于状态数，M ≤ R，各行中关于 uᵢ 的纯线性项系数和恰为 a。其余各单项式在半径 R、M 处的绝对值上界之和要严格小于 E。还要求

```text
2JH + E < aM
J + H(aM+E) < R
```

令输入的前 n 个分量为 Mw，剩余分量为零，‖w‖∞ ≤ 1。对 1/H ≤ T ≤ H，截断场轨迹与 x₀+taMw 的偏差至多 tE，由第二式可知全程在原场区域。终点相对目标 q 加 TaMw 的误差至多 2J+TE，第一式保证其严格小于 TaM。由 `JointAnalytic.brouwer_parameter` 取实际参数 w，得到同一时长 T 的一段常值输入精确命中 q。这个方法不需要先求出命中的实数 w。

| 系统和规格 | 证书内容 | 自然数码 | 已证结果 |
|---|---|---|---|
| 例 4.1，J = 1 | (13,1,8,2) | `899852526041764` | [escape_accepts、escape_transfers](Bridge/ShortExamples.lean) 证明两种规格通过，盒内所有点对均可在 T = 1 传送。与零输入的有限逃逸共存。 |
| 受限码的一维积分器，J = 2 | (25,10,1,1) | `163686436` | [timed_accepts、integrator_timed_box](Bridge/ShortExamples.lean) 证明时间段 [1/2,2] 上全部点对均可传送。 |
| 例 4.1，令 R 降为 11 | (11,1,8,2) | `shortCode (11,1,8,2)` | `escape_boundary_rejected` 证明管边界恰好取等时该证书被拒。 |

[BoxPrograms](Bridge/BoxPrograms.lean) 中 `Target.all_decision_programs` 将四组规格落实为总停机程序。采用 `Nat.pair e (Nat.pair j a)` 编码输入。每个程序的实际求值均为 `Part.some 0` 或 `Part.some 1`，0 表示相应检查成立。逐盒搜索停机当且仅当存在成功证书。把肯定检查程序送入同一个 `compileSearch` 后，输出的两种有效系统码同时表示原来的“有效且可控”谓词。
