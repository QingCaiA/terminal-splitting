# 主伪完全数的因子替换上界与五项替换反例

**Erdős 第 313 题的无穷性仍然未决。** 本轮给出了任意项数下的整数最优界，证明了取等时的唯一性，并用一个已知主伪完全数检验 Wang 的五素数替换假设。

[英文证明与定理索引](RESULTS.md) · [逐项查新](PRIORITY.md) · [Lean 验证记录](verification.txt)

## 一个可以直接核查的反例

[1980 年原书第 40 页](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=36)问，能否无穷多次用互异素数的倒数之和加上一个正整数的倒数得到 1。[Wang 在 2026 年 5 月 18 日提交的预印本](https://arxiv.org/pdf/2605.21518v1#page=17)提出一种递推思路，每步把一个素数替换成五个更大的素数，同时把最后一个分母改成所有新旧素因子的乘积。

考虑文中的十素因子解

$$N=35979351189199316534587473905773572006.$$

保留除 11 之外的九个素因子，记它们的集合为 $A$，乘积为 $R$。本轮证明，对任何五个大于 11 的整数 $x_1,\ldots,x_5$，都有

$$\sum_{q\in A}\frac1q+\sum_{i=1}^5\frac1{x_i}+\frac1{R x_1x_2x_3x_4x_5}\ne1.$$

即使允许合数和重复项也无解。对应的多项式方程却在每个正整数模下都有各坐标可逆的解，并且在所有坐标大于 11 的区域内有光滑无界实连通分支。[原始倒数等式](Splitting/Replacement.lean)、[素性和因子核验](Splitting/Ambient.lean)、[受限于真实解的反例](Splitting/Application.lean)均已形式化。

这里的 11 小于若干保留的素因子。Wang 定义 19.1 允许这样选择，但本例不能否定仅替换最大素因子的方案，也没有证明从某个特定起点出发的所有递推都会失败。

## 任意替换项数的最优界

设 $p\ge2$、$k\ge2$ 是整数，$cp=R+1$，每个整数 $x_i>p$。记 $P=\prod_i x_i$，$D=\sum_i\prod_{j\ne i}x_j$。原问题中的替换要满足 $cP=1+RD$。

令 $s_0=p$，$s_{j+1}=s_j(s_j+1)$，取 $u=s_{k-1}$。所有这样的整数解都满足

$$\boxed{p(R+p)\le u(u-1)}.$$

对每一对 $p,k$，在上述整数方程中都能取等。取等时把分母从小到大排序，唯一可能的序列是

$$(s_0+1,s_1+1,\ldots,s_{k-2}+1,u-1).$$

若 $p$ 为奇素数且所有替换项均为素数，左侧还可加强为 $p(R+2p)$。**整数方程的界已经证明最优，素数情形的最优界尚未确定。** 整数构造也没有要求 $R$ 本身来自主伪完全数。

证明中还得到单位分数的一个联合极值定理。若一列非降正整数分母的倒数和在最后一项才首次严格超过 $1/p$，所有真前缀和都严格小于 $1/p$，上面的序列同时使超出量最小、分母乘积最大，且唯一。两个极值分别为 $1/(u(u-1))$ 和 $u(u-1)/p$。详见[极值定理](Splitting/Extrema.lean)、[整数上界](Splitting/Bound.lean)、[取等构造](Splitting/Attain.lean)、[唯一性](Splitting/Rigidity.lean)和[素数推论](Splitting/Prime.lean)。

## 假设的两种读法

* 若在 $(p,\infty)^5$ 内取最大连通分支，Wang 假设 19.2 的全称命题为假。每个素数 $p>3$ 都有任意大的反例参数 $R$。这个无限族属于一般参数，前述取 11 的例子另行证明了真实主伪完全数中的失败。
* 若在整个正实解集中取最大连通分支，并要求该分支的每个点都满足 $x_i>p$，那么实数前提无法满足。因为整个正实解集连通，且有点的一个坐标等于 $p$。这个读法下蕴含式空真，引理 19.4 所需的存在性失败。

[实数证明](Splitting/Real.lean)使用 Lean 的 `connectedComponentIn` 和无穷次可微的局部图像。[假设与反例族](Splitting/Hypothesis.lean)保留了原来的素数、互异和分支归属条件。[公开归约的两个输入](Splitting/Reduction.lean)分别得到 H1 成立、H2 不成立。

## 优先权与验证

[Trureturing 2026 年 9 月的工作](https://github.com/the-omega-institute/trureturing/blob/b28fd704fe9c5d07bae1fabb9f21716b26ea3b9e/Blueprint/D5/S3/PrimeForms/TerminalPortFiveSplitCompatibilityRefutation.md)已用 $(14,3,5)$ 反驳过抽象版本。其例未满足来自真实主伪完全数的附加条件。[Lagarias 2007 年的预印本](https://arxiv.org/pdf/0712.3954#page=8)也有密切相关的强界和同型分母构造。本轮没有证据支持“首次发现五项替换漏洞”或“全球首次形式化”的说法。

Lean 4.19.0 与 Mathlib v4.19.0 下，`lake build` 和 `lake env python verify.py` 均通过。56 条公开定理逐项输出类型和公理依赖，19 个模块共 275 个声明送入新环境重放。只涉及 `propext`、`Classical.choice`、`Quot.sound` 三个标准公理。复现步骤见[首页](README.md)。
