# 双曲 Bugma 的计算复杂度

本仓库研究将 Bugma（バグと魔法使い）的规则推广至正则双曲铺砌 $\{4,5\}$ 后的两个复杂度问题。地图以有限开放格的精确地址表示，格数不设固定上限。动画和镜头不参与获胜判定。

## PSPACE 完全性

给定一个有限的双曲 Bugma 关卡，判定是否存在获胜的有限方向串是 PSPACE 完全的。

证明由完整稳定状态的多项式空间判定及有界带宽锁网络的多项式时间归约组成。归约使用原游戏的移动、携心、战斗和地板规则。

- [书面证明](papers/广义双曲%20Bugma%20的%20PSPACE%20完全性.pdf)
- [Lean 主定理](lean/src/PackedPSPACEProof.lean)：`actual_pspace_reduction`
- [多项式空间上界](lean/src/InputLength.lean)（参见验证入口 `VerifyPSPACE.lean`）

硬度归约的外部起点：[Hardness of Traversing Gadget Systems with Small Bandwidth](https://doi.org/10.4230/LIPIcs.SAND.2025.11)，SAND 2025。

## 指数长度关卡

对 $n\ge 2$，周期双锁计时器关卡的开放格数与最短通关步数为

$$N(I_n)=18171n-12160,\qquad \operatorname{Opt}(I_n)=11894\cdot 2^n-20356.$$

因此关卡规模为线性，最短解长为指数阶。精确步数公式未进行 Lean 形式化。

- [书面证明](papers/双曲指数关卡的精确最短步数.pdf)
- [Lean 主定理](lean/src/QualAllVerified.lean)：`actual_timer_exponential_unconditional`（$n\ge 3$）

- [指数关卡通关演示](https://www.bilibili.com/video/BV1vgSTzWEWZ/)

## 形式化验证

Lean 4.19.0，无 Mathlib 依赖。两个证明共用一套规则和几何实现。有限核验使用 `native_decide`。PSPACE 证明给出合法关卡、可达性等价、输入长度及工作空间的多项式界；复杂度按通常的二进制运算模型计量。

```sh
cd lean
lake build
lake env lean -s 65536 VerifyPSPACE.lean
lake env lean -s 65536 VerifyExponential.lean
```

本项目的 Lean 形式化主要借助 ChatGPT Dot 完成，Plus只能用6Luna。一开始没明说导致证明过度贴近原版程序实现，代码量明显膨胀。

两册 TeX 源文件及必要图件位于 `papers/source/`。

游戏本体：[Hyperbolic Bugma](https://github.com/4454aa/Hyperbolic-Bugma)。
