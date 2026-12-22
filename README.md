# Erdős–Füredi–Loebl–Sós 猜想（p580）· 正则性路线 v3

本仓库是 Erdős–Füredi–Loebl–Sós 猜想（p580）"路线一（Zhao 正则性路线）" v3 版材料的公开归档。
三个文件与私有开发仓库 `Long-jia-x/p580-route1-paper` 提交 `6bd9ff5d52c3255007f512f45ce54521b1c59dec` 根目录下的对应文件逐字节一致。

## 文件

| 文件 | 说明 |
|---|---|
| [`p580-route1-paper.html`](p580-route1-paper.html) | 论文原稿（离线 HTML）：《Erdős–Füredi–Loebl–Sós 猜想（p580）的正则性路线：完整重构、显式界与障碍》 |
| [`P580Route1.lean`](P580Route1.lean) | Lean 4 形式化核心：树嵌入、贪心嵌入、参数链单调性与显式阈值 `N0` |
| [`tighten_v3.py`](tighten_v3.py) | v3 参数链取值的精确有理数验证脚本（修正 v2 的 `rho1` 取值并补入约束 36–39；仅用 Python 标准库） |

## 说明

- 本仓库只包含 v3 基准版本，后续 v4 稿不在其中。
- 参考文献：Yi Zhao, *Proof of the (n/2 − n/2 − n/2) Conjecture for large n*, Electronic Journal of Combinatorics 18 (2011), P27.
